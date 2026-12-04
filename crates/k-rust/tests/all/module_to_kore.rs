// The embedded standard prelude loads in the portable build to the same definition as in the
// z3-inference build (inner_rules::the_standard_prelude_loads_to_the_same_definition_in_both_builds).
// Fixtures gated on `z3-inference` below are gated for their own rules or pinned results, not for
// the prelude: parametric sort inference, an ambiguous forest outside the portable decision, or
// an assertion not yet checked against the portable build.

use indoc::indoc;
use k_rust::definition::ResolvedDefinition;
use k_rust::kast::convert::{ConversionError, Converter, convert_sort};
use k_rust::kompile::{
    TermConverter, declaration_modules, declaration_modules_from_resolved_with_options,
    encode_kore_label, encode_kore_sort, module_to_kore,
};
use k_rust::kore::ast::{Pattern, Sentence};
use k_rust::kore::parser::{parse_definition, parse_module, parse_sentence};
use k_rust::kore::printer::Printer;
#[cfg(feature = "z3-inference")]
use k_rust::{
    builtin::embedded,
    definition::CheckMode,
    kompile::{CompilationBackend, CompileOptions, compile_loaded_definition},
    outer::{LoadOptions, ResolvedSource, load_with_options},
};
use k_rust::{kast, kast::Label, outer};
use serde::Deserialize;
use serde_json::json;

/// The KAST conversion of a pattern that holds no domain value, which needs no sort hook.
fn convert(pattern: &Pattern) -> Result<kast::Term, ConversionError> {
    Converter::new(&std::collections::HashMap::new()).convert(pattern)
}

fn lowered(source: &str, main_module: &str) -> k_rust::definition::Definition {
    let parsed = outer::parse("declarations.k", source).expect("definition should parse");
    outer::lower(&parsed, main_module).expect("definition should lower")
}

fn rules(source: &str, main_module: &str) -> k_rust::definition::Definition {
    let definition = k_rust::inner::resolve_rule_bubbles(&lowered(source, main_module))
        .expect("rule bubbles should resolve");
    k_rust::kompile::resolve_semantic_casts(&definition)
        .expect("semantic casts should lower to sort metadata before KORE emission")
}

#[test]
fn a_production_with_sort_parameters_has_no_subsort_axiom() {
    let source = indoc! {r#"
        module MAIN
          syntax Foo ::= "g"
          syntax {S} KItem ::= S
        endmodule
    "#};
    let definition = k_rust::kompile::subsort_kitem(&rules(source, "MAIN"))
        .expect("the per-sort KItem subsorts should generate");
    let modules = module_to_kore(&definition, "MAIN").expect("KORE modules should emit");
    let printer = Printer::pretty(100);
    for module in [&modules.semantics, &modules.syntax] {
        let kore = printer.print_module(module);
        assert!(!kore.contains("subsort{SortS"), "{kore}");
        assert!(!kore.contains("SortS}"), "{kore}");
        assert!(kore.contains("subsort{SortFoo{}, SortKItem{}}"), "{kore}");
    }
}

#[cfg(feature = "z3-inference")]
#[derive(Deserialize)]
struct StrictnessAttributeOracle {
    heat_labels: Vec<String>,
    cool_labels: Vec<String>,
    heat_attributes: Vec<String>,
    cool_attributes: Vec<String>,
}

#[cfg(feature = "z3-inference")]
#[test]
fn strictness_rules_do_not_emit_frontend_only_production_attributes() {
    // reference: k/result/bin/kompile --backend haskell --main-module ASSOC-STRICT test.k
    let source = include_str!("../fixtures/reference/kompile/assoc-strict/test.k");
    let oracle: StrictnessAttributeOracle = toml::from_str(include_str!(
        "../fixtures/reference/kompile/assoc-strict/attributes.toml"
    ))
    .expect("reference attribute oracle should parse");
    let prelude = embedded("prelude.md").expect("embedded prelude should exist");
    let mut resolver = |_: &str, required: &str| {
        embedded(required).ok_or_else(|| format!("unexpected require {required}"))
    };
    let loaded = load_with_options(
        ResolvedSource::new("assoc-strict.k", source),
        "ASSOC-STRICT",
        &mut resolver,
        &LoadOptions {
            implicit_sources: vec![prelude],
            excluded_module_attributes: vec![
                CompilationBackend::Rust.excluded_module_attribute().into(),
            ],
            ..LoadOptions::default()
        },
    )
    .expect("reference fixture should load");
    let artifacts = compile_loaded_definition(&loaded, CompileOptions::default())
        .expect("reference fixture should compile");
    let definition =
        parse_definition(&artifacts.definition_kore).expect("emitted KORE should parse");

    let expected = oracle
        .heat_labels
        .into_iter()
        .map(|label| (label, oracle.heat_attributes.clone()))
        .chain(
            oracle
                .cool_labels
                .into_iter()
                .map(|label| (label, oracle.cool_attributes.clone())),
        )
        .collect::<std::collections::BTreeMap<_, _>>();
    let actual = definition
        .modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| {
            let Sentence::Axiom { attributes, .. } = sentence else {
                return None;
            };
            let label = attributes.0.iter().find_map(|attribute| match attribute {
                Pattern::Application { symbol, arguments }
                    if symbol.name == "label"
                        && matches!(arguments.as_slice(), [Pattern::String(_)]) =>
                {
                    let [Pattern::String(label)] = arguments.as_slice() else {
                        unreachable!()
                    };
                    Some(label.as_utf8().unwrap().to_owned())
                }
                _ => None,
            })?;
            expected.contains_key(&label).then(|| {
                let mut names = attributes
                    .0
                    .iter()
                    .filter_map(|attribute| match attribute {
                        Pattern::Application { symbol, .. } => Some(symbol.name.clone()),
                        _ => None,
                    })
                    .collect::<Vec<_>>();
                names.sort();
                (label, names)
            })
        })
        .collect::<std::collections::BTreeMap<_, _>>();
    let expected = expected
        .into_iter()
        .map(|(label, names)| {
            let mut names = names
                .into_iter()
                .map(|name| kast::identifier::encode(&name))
                .collect::<Vec<_>>();
            names.sort();
            (label, names)
        })
        .collect::<std::collections::BTreeMap<_, _>>();

    assert_eq!(actual, expected);
}

macro_rules! declaration_snapshot {
    ($name:ident, $source:expr, $module:expr) => {
        #[test]
        fn $name() {
            let source = indoc!($source);
            let declarations = declaration_modules(&lowered(source, $module), $module)
                .expect("declarations should emit");
            let printer = Printer::pretty(120);
            let semantics = printer.print_module(&declarations.semantics);
            let syntax = printer.print_module(&declarations.syntax);
            assert_eq!(
                parse_module(&semantics).expect("semantic declarations should reparse"),
                declarations.semantics,
            );
            assert_eq!(
                parse_module(&syntax).expect("syntax declarations should reparse"),
                declarations.syntax,
            );
            let emitted = format!("// semantics\n{semantics}\n\n// syntax\n{syntax}");
            insta::with_settings!({
                description => format!("K definition:\n\n{source}"),
                omit_expression => true,
                prepend_module_to_snapshot => true,
            }, {
                insta::assert_snapshot!(emitted);
            });
        }
    };
}

macro_rules! module_snapshot {
    ($name:ident, $source:expr, $module:expr) => {
        #[test]
        fn $name() {
            let source = indoc!($source);
            let modules = module_to_kore(&rules(source, $module), $module)
                .expect("KORE modules should emit");
            let printer = Printer::pretty(100);
            let semantics = printer.print_module(&modules.semantics);
            let syntax = printer.print_module(&modules.syntax);
            let macros = modules
                .macros
                .iter()
                .map(|sentence| printer.print_sentence(sentence))
                .collect::<Vec<_>>()
                .join("\n\n");
            assert_eq!(
                parse_module(&semantics).expect("semantic module should reparse"),
                modules.semantics,
            );
            assert_eq!(
                parse_module(&syntax).expect("syntax module should reparse"),
                modules.syntax,
            );
            for (source, sentence) in macros.split("\n\n").zip(&modules.macros) {
                assert_eq!(
                    parse_sentence(source).expect("macro sentence should reparse"),
                    *sentence,
                );
            }
            let emitted = format!(
                "// semantics\n{semantics}\n\n// syntax\n{syntax}\n\n// macros\n{macros}"
            );
            insta::with_settings!({
                description => format!("K definition:\n\n{source}"),
                omit_expression => true,
                prepend_module_to_snapshot => true,
            }, {
                insta::assert_snapshot!(emitted);
            });
        }
    };
}

macro_rules! definition_snapshot {
    ($name:ident, $source:expr, $module:expr) => {
        #[test]
        fn $name() {
            let source = indoc!($source);
            let declarations = declaration_modules(&lowered(source, $module), $module)
                .expect("declarations should emit");
            let definition = declarations.semantics_definition();
            let emitted = Printer::pretty(100).print_definition(&definition);
            assert_eq!(
                parse_definition(&emitted).expect("complete definition should reparse"),
                definition,
            );
            insta::with_settings!({
                description => format!("K definition:\n\n{source}"),
                omit_expression => true,
                prepend_module_to_snapshot => true,
            }, {
                insta::assert_snapshot!(emitted);
            });
        }
    };
}

declaration_snapshot!(
    emits_sort_and_symbol_declarations,
    r#"
        module MAIN
          syntax Int [hook(INT.Int)]
          syntax Exp
          syntax Bool

          syntax Int ::= r"[0-9]+" [token]
          syntax Exp ::= Exp "*" Exp [left, symbol(_*_)]
                       > Exp "+" Exp [left, symbol(_+_)]
                       | "box(" value:Int ")" [color(red), format(%1 %2 %3), symbol(box)]
          syntax Bool ::= Exp "==" Exp [function, hook(KEQUAL.eq), symbol(eq), total]
        endmodule
    "#,
    "MAIN"
);

#[test]
fn omits_syntax_relations_only_from_unlabeled_brackets() {
    let source = indoc! {r#"
        module MAIN
          syntax Exp ::= "(" Exp ")" [bracket, color(red)]
                       | "[" Exp "]" [bracket, symbol(group)]
        endmodule
    "#};
    let declarations =
        declaration_modules(&lowered(source, "MAIN"), "MAIN").expect("declarations should emit");

    let attribute_names = |label: &str| {
        let encoded = encode_kore_label(&Label::new(label));
        declarations
            .syntax
            .sentences
            .iter()
            .find_map(|sentence| match sentence {
                Sentence::SymbolDeclaration {
                    symbol, attributes, ..
                } if symbol == &encoded => Some(
                    attributes
                        .0
                        .iter()
                        .filter_map(|attribute| match attribute {
                            Pattern::Application { symbol, .. } => Some(symbol.name.as_str()),
                            _ => None,
                        })
                        .collect::<Vec<_>>(),
                ),
                _ => None,
            })
            .expect("bracket symbol should be declared in the syntax module")
    };

    let unlabeled = attribute_names("(_)_MAIN_Exp_Exp");
    for retained in ["bracket", "colors", "format", "terminals"] {
        assert!(
            unlabeled.contains(&retained),
            "missing `{retained}` attribute"
        );
    }
    for relation in ["priorities", "left", "right"] {
        assert!(
            !unlabeled.contains(&relation),
            "unlabeled bracket retained `{relation}` attribute"
        );
    }

    let labeled = attribute_names("group");
    for relation in ["priorities", "left", "right"] {
        assert!(
            labeled.contains(&relation),
            "labeled bracket omitted `{relation}` attribute"
        );
    }

    // A bracket's label names only its syntax-module symbol: no term contains a bracket.
    let group = encode_kore_label(&Label::new("group"));
    assert!(
        !declarations
            .semantics
            .sentences
            .iter()
            .any(|sentence| matches!(
                sentence,
                Sentence::SymbolDeclaration { symbol, .. } if symbol == &group
            )),
        "labeled bracket was declared in the semantic module"
    );
}

#[test]
fn unit_attribute_naming_no_production_is_an_error() {
    let source = indoc! {r#"
        module MAIN
          syntax KItem
          syntax MyMap [hook(MAP.Map)]
          syntax MyMap ::= KItem "|->" KItem
            [function, hook(MAP.element), symbol(element)]
          syntax MyMap ::= MyMap MyMap
            [function, hook(MAP.concat), symbol(concat), unit(.MyMap), element(element)]
        endmodule
    "#};
    let error = declaration_modules(&lowered(source, "MAIN"), "MAIN")
        .expect_err("a collection label must resolve to exactly one production");
    assert_eq!(
        error.to_string(),
        "Expected to find exactly one production for KLabel: .MyMap found: 0"
    );
}

#[test]
fn schematic_labels_cannot_escape_through_symbol_attributes() {
    let source = indoc! {r#"
        module MAIN
          syntax Value
          syntax {S} Value ::= member(S) [symbol(member)]
          syntax Value ::= Value "join" Value [symbol(join), element(member)]
        endmodule
    "#};
    let error = declaration_modules(&lowered(source, "MAIN"), "MAIN")
        .expect_err("an attribute names one symbol, rather than a schematic family");
    let diagnostic = format!("{error:?}");
    assert!(
        diagnostic.contains("SchematicAttributeLabel"),
        "{diagnostic}"
    );
    assert!(diagnostic.contains("label: \"member\""), "{diagnostic}");
    assert!(
        diagnostic.contains(&format!("parameters: {:?}", [kast::Sort::new("S")])),
        "{diagnostic}"
    );
}

fn compiled_probe(source: &str, module: &str) -> k_rust::kore::ast::Definition {
    let artifacts = compile_probe(source, module).expect("collection probe should compile");
    parse_definition(&artifacts.definition_kore).expect("emitted KORE should parse")
}

/// The compile of the probe `source` with main module `module`, against the embedded prelude.
fn compile_probe(
    source: &str,
    module: &str,
) -> Result<k_rust::kompile::CompiledKoreArtifacts, k_rust::kompile::CompileError> {
    use k_rust::{
        builtin::embedded,
        kompile::{CompilationBackend, CompileOptions, compile_loaded_definition},
        outer::{LoadOptions, ResolvedSource, load_with_options},
    };

    let prelude = embedded("prelude.md").expect("embedded prelude should exist");
    let mut resolver = |_: &str, required: &str| {
        embedded(required).ok_or_else(|| format!("unexpected require {required}"))
    };
    let loaded = load_with_options(
        ResolvedSource::new("collection-probe.k", source),
        module,
        &mut resolver,
        &LoadOptions {
            implicit_sources: vec![prelude],
            excluded_module_attributes: vec![
                CompilationBackend::Rust.excluded_module_attribute().into(),
            ],
            ..LoadOptions::default()
        },
    )
    .expect("collection probe should load");
    compile_loaded_definition(&loaded, CompileOptions::default())
}

/// The outer `\exists` variables of the right side of the rule labelled `label` in `definition`,
/// as `name:sort`, each checked to occur free in its own binder's body (K3).
fn lifted_existentials(definition: &k_rust::kore::ast::Definition, label: &str) -> Vec<String> {
    let pattern = labelled_axiom(definition, label);
    let Pattern::Rewrites { right, .. } = pattern else {
        panic!("the rule {label} should be a rewrite axiom: {pattern}");
    };
    let mut lifted = Vec::new();
    let mut right = right.as_ref();
    // Invariant: `lifted` holds the variables of the outer binders above `right`, outermost first.
    while let Pattern::Exists { variable, body, .. } = right {
        assert!(
            body.free_variables().contains(variable),
            "the lifted binder over {}:{} binds nothing in {body}",
            variable.name,
            variable.sort
        );
        lifted.push(format!("{}:{}", variable.name, variable.sort));
        right = body;
    }
    lifted
}

/// The pattern of the axiom labelled `label` in `definition`.
fn labelled_axiom<'d>(definition: &'d k_rust::kore::ast::Definition, label: &str) -> &'d Pattern {
    definition
        .modules
        .iter()
        .flat_map(|module| &module.sentences)
        .find_map(|sentence| match sentence {
            Sentence::Axiom {
                pattern,
                attributes,
                ..
            } if attributes.0.iter().any(|attribute| {
                matches!(
                    attribute,
                    Pattern::Application { symbol, arguments }
                        if symbol.name == "label" && arguments == &[Pattern::String(label.into())]
                )
            }) =>
            {
                Some(pattern.as_ref())
            }
            _ => None,
        })
        .unwrap_or_else(|| panic!("the rule {label} should be emitted"))
}

/// The rule `D2.r`, `done(X) => go(X)` with the given `ensures`.
fn d2_rule(ensures: &str) -> String {
    format!(
        "module D2\n  imports INT\n  imports BOOL\n  syntax KItem ::= go(Int) | done(Int)\n  rule [r]: <k> done(X) => go(X) ... </k> ensures {ensures}\nendmodule\n"
    )
}

/// The D2 probe: a quantifier inside the `ensures` binds its own `?` variable there, so
/// existential lifting builds no outer binder over a quantifier's binder (`?_` is resolved to
/// `?_Gen0`, at the binder's default sort K), and no lifted binder is vacuous: the body's `?_`
/// (`?_Gen1`) is free in the `ensures`, since the binder binds only its own variable, and is
/// lifted.
#[test]
fn existential_lifting_skips_an_anonymous_ensures_binder() {
    let lifted = lifted_existentials(
        &compiled_probe(&d2_rule("#Exists ?_ . (X ==Int ?_)"), "D2"),
        "D2.r",
    );
    assert!(
        !lifted.iter().any(|variable| variable.ends_with(":SortK{}")),
        "{lifted:?}"
    );
}

/// The D2 probe's named twin: `?B` is bound by its quantifier only, so nothing is lifted.
#[test]
fn existential_lifting_skips_a_question_variable_an_ensures_binder_binds() {
    assert_eq!(
        lifted_existentials(
            &compiled_probe(&d2_rule("#Exists ?B . (X ==Int ?B)"), "D2"),
            "D2.r"
        ),
        Vec::<String>::new()
    );
}

/// The q-shadow shape: an `ensures` binder spelled like the right side's free `?Y`. Renaming
/// apart gives the binder its own name; only the free `?Y` is lifted.
#[test]
fn existential_lifting_quantifies_a_free_question_variable_beside_a_shadowing_binder() {
    for ensures in [
        "#Exists ?Y:Int . {?Y #Equals ?Y +Int X}",
        "#Forall ?Y:Int . {?Y +Int ?Y #Equals ?Y +Int X}",
    ] {
        let source = format!(
            "module QS\n  imports INT\n  imports BOOL\n  syntax KItem ::= go(Int) | done(Int)\n  rule [p]: <k> go(X) => done(?Y) ... </k> ensures {ensures}\nendmodule\n"
        );
        assert_eq!(
            lifted_existentials(&compiled_probe(&source, "QS"), "QS.p"),
            vec!["Var'Ques'Y:SortInt{}".to_owned()],
            "{ensures}"
        );
    }
}

/// A module `name` with `go`/`done`, a configuration, and `sentences`.
fn existential_probe(name: &str, sentences: &str) -> String {
    format!(
        "module {name}\n  imports INT\n  imports BOOL\n  syntax KItem ::= go(Int) | done(Int)\n  configuration <k> $PGM:K </k>\n{sentences}endmodule\n"
    )
}

/// The function, `anywhere` and macro probes whose only `?` variable, `?B`, is bound by a
/// quantifier in the `ensures` or the right side, with `extra` of the rule's variable conjoined
/// to that quantifier: each probe's module, the label of its rule (none for the macro), and its
/// sentences.
fn bound_question_sentences(
    extra: impl Fn(&str) -> String,
) -> [(&'static str, Option<&'static str>, String); 3] {
    [
        (
            "FUN",
            Some("FUN.fq"),
            format!(
                "  syntax Int ::= f(Int) [function]\n  rule [fq]: f(X) => X +Int 1 ensures (#Exists ?B:Int . {{?B #Equals X}}){}\n  rule [p]: <k> go(X) => done(f(X)) ... </k>\n",
                extra("X")
            ),
        ),
        (
            "ANY",
            Some("ANY.aq"),
            format!(
                "  syntax Foo ::= g(Int) | h(Int)\n  syntax KItem ::= box(Foo)\n  rule [aq]: g(X) => h(X) ensures (#Exists ?B:Int . {{?B #Equals X}}){} [anywhere]\n  rule [p]: <k> go(X) => box(g(X)) ... </k>\n",
                extra("X")
            ),
        ),
        (
            "MAC",
            None,
            format!(
                "  syntax Bool ::= m(Int) [macro]\n  rule m(N) => (#Exists ?B:Int . {{?B #Equals N}}){}\n  rule [p]: <k> go(X) => done(X) ... </k> requires m(X)\n",
                extra("N")
            ),
        ),
    ]
}

/// A function, `anywhere` or macro rule whose `?` variables are all bound by quantifiers in its
/// right side or `ensures` has no variable to quantify around its right side (none is free), so
/// it is emitted as an equation or a macro axiom: its binder's sigil means nothing outside the
/// binder.
#[test]
fn an_equation_whose_question_variables_are_all_bound_is_emitted() {
    for (module, label, sentences) in bound_question_sentences(|_| String::new()) {
        let artifacts = compile_probe(&existential_probe(module, &sentences), module)
            .unwrap_or_else(|error| panic!("{module} should compile: {error}"));
        let Some(label) = label else {
            let macros: String = artifacts.macros_kore.split_whitespace().collect();
            assert!(
                macros.contains("\\exists{SortBool{}}(Var'Ques'B:SortInt{},"),
                "{module}: {}",
                artifacts.macros_kore
            );
            continue;
        };
        let definition =
            parse_definition(&artifacts.definition_kore).expect("emitted KORE should parse");
        let pattern = labelled_axiom(&definition, label);
        assert!(
            !matches!(pattern, Pattern::Rewrites { .. }),
            "{module} should be an equation: {pattern}"
        );
    }
}

/// The refusal of a function or `anywhere` rule with a free `?` variable names the free `?`
/// variables only: `?B`, bound by its quantifier, is not an existential of the rule. A macro is
/// textual substitution, so its free `?Y` is an existential of its text (BIND/A8): its axiom
/// quantifies `?Y` existentially around the right side, binding exactly the free `?Y`, and the
/// macro is used with `?Y` existential at the use site.
#[test]
fn the_equation_existentials_refusal_names_only_the_free_question_variables() {
    for (module, _, sentences) in
        bound_question_sentences(|variable| format!(" #And {{?Y #Equals {variable}}}"))
    {
        if module == "MAC" {
            let artifacts = compile_probe(&existential_probe(module, &sentences), module)
                .unwrap_or_else(|error| panic!("MAC should compile: {error}"));
            let macros: String = artifacts.macros_kore.split_whitespace().collect();
            assert!(
                macros.contains("\\exists{SortBool{}}(Var'Ques'Y:"),
                "{}",
                artifacts.macros_kore
            );
            continue;
        }
        let sentences = sentences.replace(" requires m(X)", "");
        let error = compile_probe(&existential_probe(module, &sentences), module)
            .err()
            .unwrap_or_else(|| panic!("{module} should be refused"));
        assert_eq!(
            error.message, "cannot encode equations with existential variables: ?Y",
            "{module}"
        );
    }
}

fn assert_unit_instance(module: &k_rust::kore::ast::Module, expected: &str) {
    let printer = Printer::pretty(1000);
    let unit_axioms = module
        .sentences
        .iter()
        .filter_map(|sentence| match sentence {
            Sentence::Axiom {
                pattern,
                attributes,
                ..
            } if attributes.0.iter().any(|attribute| {
                matches!(
                    attribute,
                    Pattern::Application { symbol, arguments }
                        if symbol.name == "unit" && arguments.is_empty()
                )
            }) =>
            {
                Some(printer.print_pattern(pattern))
            }
            _ => None,
        })
        .filter(|pattern| pattern.contains("Lblcat"))
        .collect::<Vec<_>>();
    assert_eq!(unit_axioms.len(), 2, "both unit axioms must be emitted");
    for axiom in unit_axioms {
        assert!(axiom.contains(expected), "{axiom}");
    }

    let unit_attribute = module
        .sentences
        .iter()
        .find_map(|sentence| match sentence {
            Sentence::SymbolDeclaration {
                symbol, attributes, ..
            } if symbol.name == "Lblcat" => {
                attributes.0.iter().find_map(|attribute| match attribute {
                    Pattern::Application { symbol, arguments } if symbol.name == "unit" => {
                        let [instance] = arguments.as_slice() else {
                            panic!("unit attribute must name exactly one symbol instance");
                        };
                        Some(printer.print_pattern(instance))
                    }
                    _ => None,
                })
            }
            _ => None,
        })
        .expect("cat must carry a unit attribute");
    assert_eq!(unit_attribute, expected);
}

#[test]
fn schematic_function_unit_is_instantiated_at_the_naming_result_sort() {
    let source = indoc! {r#"
        module UNIT-PARAM-FN
          imports INT
          syntax {S} S ::= "eps" [symbol(eps)]
          syntax Foo ::= Int
          syntax Foo ::= Foo "++" Foo [symbol(cat), function, assoc, unit(eps)]
        endmodule
    "#};
    let definition = compiled_probe(source, "UNIT-PARAM-FN");
    let module = definition
        .modules
        .iter()
        .find(|module| module.name == "UNIT-PARAM-FN")
        .expect("main module should be emitted");
    assert_unit_instance(module, "Lbleps{SortFoo{}}()");
}

#[test]
fn schematic_unit_uses_the_naming_productions_binder() {
    let source = indoc! {r#"
        module MAIN
          syntax {T} Box{T}
          syntax {S} S ::= "eps" [symbol(eps)]
          syntax {T} Box{T} ::= Box{T} "++" Box{T}
            [symbol(cat), function, assoc, unit(eps)]
        endmodule
    "#};
    let modules = module_to_kore(&rules(source, "MAIN"), "MAIN")
        .expect("a unit can be instantiated with the naming production's own formals");
    assert_unit_instance(&modules.semantics, "Lbleps{SortBox{SortT}}()");
    for sentence in &modules.semantics.sentences {
        if let Sentence::Axiom {
            parameters,
            pattern,
            ..
        } = sentence
            && Printer::pretty(1000)
                .print_pattern(pattern)
                .contains("Lbleps{SortBox{SortT}}()")
        {
            assert!(parameters.iter().any(|parameter| parameter == "SortT"));
        }
    }
}

#[test]
fn map_ceil_instantiates_in_keys_from_the_closed_element_key_sort() {
    let source = indoc! {r#"
        module MAP-IK-PARAM
          syntax V
          syntax MyMap [hook(MAP.Map)]
          syntax MyMap ::= item(V, V) [function, hook(MAP.element), symbol(item)]
          syntax MyMap ::= ".MyMap" [function, hook(MAP.unit), symbol(unit)]
          syntax MyMap ::= MyMap MyMap
            [function, hook(MAP.concat), symbol(concat), element(item), unit(unit), assoc, comm]
          syntax {W} Bool ::= keys(W, MyMap) [function, hook(MAP.in_keys), symbol(keys)]
        endmodule
    "#};
    let definition = compiled_probe(source, "MAP-IK-PARAM");
    let module = definition
        .modules
        .iter()
        .find(|module| module.name == "MAP-IK-PARAM")
        .expect("main module should be emitted");
    let printer = Printer::pretty(1000);
    let map_ceil_axioms = module
        .sentences
        .iter()
        .filter_map(|sentence| match sentence {
            Sentence::Axiom { pattern, .. } => Some(printer.print_pattern(pattern)),
            _ => None,
        })
        .filter(|pattern| pattern.contains("\\ceil{SortMyMap{}") && pattern.contains("Lblkeys"))
        .collect::<Vec<_>>();
    assert_eq!(map_ceil_axioms.len(), 1);
    assert!(
        map_ceil_axioms[0].contains("Lblkeys{SortV{}}"),
        "{}",
        map_ceil_axioms[0]
    );
}

#[test]
fn sort_heads_sharing_a_kore_name_are_an_error() {
    let error = declaration_modules(
        &lowered(
            "module MAIN\n  syntax MInt{8}\n  syntax MInt\nendmodule\n",
            "MAIN",
        ),
        "MAIN",
    )
    .expect_err("distinct sort heads must have distinct KORE names");
    assert_eq!(
        error.to_string(),
        "cannot emit sort declarations: the sorts MInt and MInt{S0} are both named SortMInt in KORE"
    );

    declaration_modules(
        &lowered("module MAIN\n  syntax MInt{8}\nendmodule\n", "MAIN"),
        "MAIN",
    )
    .expect("a single sort head should emit successfully");
}

#[test]
fn numeral_instance_arguments_of_any_length_have_nat_declarations() {
    let source = "module MAIN\n  syntax MInt{4294967296}\nendmodule\n";
    let declarations =
        declaration_modules(&lowered(source, "MAIN"), "MAIN").expect("declarations should emit");

    for module in [&declarations.semantics, &declarations.syntax] {
        let attributes = module
            .sentences
            .iter()
            .find_map(|sentence| match sentence {
                Sentence::SortDeclaration {
                    name,
                    parameters,
                    attributes,
                    ..
                } if name == "Sort4294967296" && parameters.is_empty() => Some(attributes),
                _ => None,
            })
            .expect("Sort4294967296 must be declared");
        assert!(attributes.0.iter().any(|attribute| matches!(attribute,
            Pattern::Application { symbol, arguments }
                if symbol.name == "nat"
                    && symbol.sort_parameters.is_empty()
                    && arguments == &[Pattern::String("4294967296".into())]
        )));
    }
}

#[test]
fn fu19_standalone_schematic_sort_emits_its_head_and_hook_in_both_modules() {
    for hooked in [false, true] {
        let attribute = if hooked { " [hook(MINT.MInt)]" } else { "" };
        let source = format!("module MAIN\n  syntax {{W}} MInt{{W}}{attribute}\nendmodule\n");
        let definition = rules(&source, "MAIN");
        let resolved = ResolvedDefinition::resolve(&definition).unwrap();
        let catalog = resolved.sort_catalog(resolved.main_module_id());
        assert!(
            catalog.all_sorts().is_empty(),
            "a schematic family selects no instance"
        );
        let modules = module_to_kore(&definition, "MAIN").expect("KORE modules should emit");
        for module in [&modules.semantics, &modules.syntax] {
            let declarations = module
                .sentences
                .iter()
                .filter_map(|sentence| match sentence {
                    Sentence::SortDeclaration {
                        hooked,
                        name,
                        parameters,
                        attributes,
                    } => Some((hooked, name, parameters, attributes)),
                    _ => None,
                })
                .collect::<Vec<_>>();
            assert_eq!(declarations.len(), 1, "only the MInt head is declared");
            let (actual_hooked, name, parameters, attributes) = declarations[0];
            assert_eq!(name, "SortMInt");
            assert_eq!(parameters.len(), 1);
            assert_eq!(*actual_hooked, hooked);
            let hooks = attributes
                .0
                .iter()
                .filter_map(|attribute| match attribute {
                    Pattern::Application { symbol, arguments } if symbol.name == "hook" => {
                        assert!(symbol.sort_parameters.is_empty());
                        Some(arguments.as_slice())
                    }
                    _ => None,
                })
                .collect::<Vec<_>>();
            if hooked {
                assert_eq!(hooks, vec![&[Pattern::String("MINT.MInt".into())][..]]);
            } else {
                assert!(hooks.is_empty());
            }
            assert!(
                !module
                    .sentences
                    .iter()
                    .any(|sentence| matches!(sentence, Sentence::SymbolDeclaration { .. })),
                "a schematic declaration invents no concrete-instance helpers"
            );
        }
    }
}

#[test]
fn fu19_unused_binders_preserve_ground_and_nullary_declarations() {
    for (body, expected) in [
        ("syntax {W} MInt{8}", vec![("Sort8", 0), ("SortMInt", 1)]),
        ("syntax {W} Foo", vec![("SortFoo", 0)]),
    ] {
        let source = format!("module MAIN\n  {body}\nendmodule\n");
        let modules =
            module_to_kore(&rules(&source, "MAIN"), "MAIN").expect("KORE modules should emit");
        for module in [&modules.semantics, &modules.syntax] {
            let declarations = module
                .sentences
                .iter()
                .filter_map(|sentence| match sentence {
                    Sentence::SortDeclaration {
                        hooked,
                        name,
                        parameters,
                        attributes,
                    } => {
                        assert!(!hooked);
                        if name == "Sort8" {
                            assert!(attributes.0.iter().any(|attribute| matches!(attribute,
                                Pattern::Application { symbol, arguments }
                                    if symbol.name == "nat"
                                        && symbol.sort_parameters.is_empty()
                                        && arguments == &[Pattern::String("8".into())]
                            )));
                        }
                        Some((name.as_str(), parameters.len()))
                    }
                    _ => None,
                })
                .collect::<Vec<_>>();
            assert_eq!(declarations, expected);
        }
    }
}

#[test]
fn bracket_declarations_accept_klabel_objects_and_legacy_strings() {
    let source = indoc! {r#"
        module MAIN
          syntax {S} Box{S} ::= "(" Box{S} ")" [bracket]
        endmodule
    "#};

    for (representation, expected_parameter_count) in [
        (
            json!({
                "node": "KLabel",
                "name": "paren",
                "params": [{"node": "KSort", "name": "S", "params": []}],
            }),
            1,
        ),
        (json!("paren"), 1),
    ] {
        let mut definition = lowered(source, "MAIN");
        let bracket = definition.modules[0]
            .local_sentences
            .iter_mut()
            .find(|sentence| sentence.attributes().get("bracket").is_some())
            .expect("expected a bracket production");
        k_rust::definition::sentence_mut(bracket)
            .attributes_mut()
            .insert("bracketLabel", representation);

        let declarations = declaration_modules(&definition, "MAIN").unwrap();
        let symbol = declarations
            .syntax
            .sentences
            .iter()
            .find_map(|sentence| match sentence {
                Sentence::SymbolDeclaration { symbol, .. }
                    if symbol.name == encode_kore_label(&Label::new("paren")).name =>
                {
                    Some(symbol)
                }
                _ => None,
            })
            .expect("the structured bracket label should declare a syntax symbol");
        assert_eq!(symbol.sort_parameters.len(), expected_parameter_count);
    }
}

#[test]
fn embedded_priority_separator_labels_reach_syntax_relations_intact() {
    let source = indoc! {r#"
        module MAIN
          syntax Exp ::= Exp "|->" Exp [symbol(_|->_)]
                       | Exp Exp [symbol(_Map_)]
                       | ".Map" [symbol(.Map)]
          syntax priority _|->_ > _Map_ .Map
        endmodule
    "#};
    let declarations = declaration_modules(&lowered(source, "MAIN"), "MAIN").unwrap();
    let source_symbol = encode_kore_label(&Label::new("_|->_"));
    let priorities = declarations
        .syntax
        .sentences
        .iter()
        .find_map(|sentence| match sentence {
            Sentence::SymbolDeclaration {
                symbol, attributes, ..
            } if symbol == &source_symbol => attributes.0.iter().find_map(|attribute| {
                let Pattern::Application { symbol, arguments } = attribute else {
                    return None;
                };
                (symbol.name == "priorities").then_some(arguments)
            }),
            _ => None,
        })
        .expect("the source symbol should carry a priorities relation");
    let related = priorities
        .iter()
        .filter_map(|pattern| match pattern {
            Pattern::Application { symbol, .. } => Some(symbol.clone()),
            _ => None,
        })
        .collect::<Vec<_>>();

    assert_eq!(related.len(), 2);
    for label in ["_Map_", ".Map"] {
        assert!(related.contains(&encode_kore_label(&Label::new(label))));
    }
}

definition_snapshot!(
    wraps_generated_modules_in_the_standard_backend_definition,
    r#"
        module MAIN
          syntax GeneratedTopCell ::= "init"
            [function, initializer, symbol(initGeneratedTopCell)]
        endmodule
    "#,
    "MAIN"
);

declaration_snapshot!(
    emits_bracket_symbols_only_in_the_syntax_definition,
    r#"
        module MAIN
          syntax Exp ::= "value" [symbol(value)]
                       | "(" Exp ")" [bracket]
        endmodule
    "#,
    "MAIN"
);

module_snapshot!(
    emits_ordinary_rewrite_rules_and_claims,
    r#"
        module MAIN
          syntax Int ::= r"[0-9]+" [token]
          syntax Exp ::= Int
          syntax Exp ::= Exp "+" Exp [symbol(_+_)]
          syntax Bool ::= Exp "==" Exp [function, symbol(eq)]
          syntax GeneratedTopCell ::= "<top>" Exp "</top>" [symbol(top)]

          rule <top> X:Exp + 0 </top> => <top> X:Exp </top>
            requires X:Exp == 0
            ensures X:Exp == 1
            [label(step), priority(42)]

          claim <top> X:Exp </top> => <top> ?Y:Exp </top>
            ensures ?Y:Exp == X:Exp
            [label(reachable)]

          claim <top> X:Exp </top>
            requires X:Exp == 0
            [label(invariant)]
        endmodule
    "#,
    "MAIN"
);

#[test]
fn emits_rewrite_and_claim_concrete_variables_as_kore_variables() {
    let source = indoc! {r#"
        module MAIN
          syntax Int ::= r"[0-9]+" [token]
          syntax GeneratedTopCell ::= "foo(" Int ")" [symbol(foo)]
                                    | "bar(" Int ")" [symbol(bar)]

          rule foo(X:Int) => bar(X:Int) [concrete(X), label(foo-rule)]
          claim foo(X:Int) => bar(X:Int) [symbolic(X), label(bar-claim)]
        endmodule
    "#};
    let modules = module_to_kore(&rules(source, "MAIN"), "MAIN").unwrap();

    let attribute_argument = |label: &str, attribute_name: &str| {
        modules
            .semantics
            .sentences
            .iter()
            .find_map(|sentence| {
                let attributes = match sentence {
                    Sentence::Axiom { attributes, .. } => attributes,
                    Sentence::Claim { attributes, .. } => attributes,
                    _ => return None,
                };
                let has_label = attributes.0.iter().any(|attribute| {
                    matches!(
                        attribute,
                        Pattern::Application { symbol, arguments }
                            if symbol.name == "label"
                                && arguments == &[Pattern::String(label.into())]
                    )
                });
                if !has_label {
                    return None;
                }
                attributes.0.iter().find_map(|attribute| match attribute {
                    Pattern::Application { symbol, arguments } if symbol.name == attribute_name => {
                        arguments.first()
                    }
                    _ => None,
                })
            })
            .expect("the requested rule attribute should be emitted")
    };

    for (label, attribute_name) in [("foo-rule", "concrete"), ("bar-claim", "symbolic")] {
        assert_eq!(
            attribute_argument(label, attribute_name),
            &Pattern::Variable(k_rust::kore::ast::Variable {
                kind: k_rust::kore::ast::VariableKind::Element,
                name: "VarX".into(),
                sort: encode_kore_sort(&k_rust::kast::Sort::new("Int")),
            })
        );
    }
}

#[test]
fn rejects_concrete_variable_not_free_on_rewrite_lhs() {
    let source = indoc! {r#"
        module MAIN
          syntax Int ::= r"[0-9]+" [token]
          syntax GeneratedTopCell ::= "foo(" Int ")" [symbol(foo)]
                                    | "bar(" Int ")" [symbol(bar)]

          rule foo(X:Int) => bar(Y:Int) [concrete(Y)]
        endmodule
    "#};
    let error = module_to_kore(&rules(source, "MAIN"), "MAIN").unwrap_err();
    assert!(
        error
            .to_string()
            .contains("concrete attribute refers to missing free variable")
    );
}

#[test]
fn rejects_non_rewrite_rules() {
    let source = indoc! {r#"
        module MAIN
          syntax Int ::= r"[0-9]+" [token]
          syntax GeneratedTopCell ::= "<top>" Int "</top>" [symbol(top)]

          rule <top> 0 </top> [label(stutter)]
        endmodule
    "#};
    let error = module_to_kore(&rules(source, "MAIN"), "MAIN").unwrap_err();

    assert_eq!(error.to_string(), "cannot emit rule without a rewrite body");
}

module_snapshot!(
    emits_function_anywhere_and_simplification_equations,
    r#"
        module MAIN
          syntax Int ::= r"[0-9]+" [token]
          syntax Exp ::= Int
          syntax Exp ::= Exp "+" Exp [symbol(_+_)]
          syntax Exp ::= "inc(" Exp ")" [function, symbol(inc)]
          syntax Exp ::= "double(" Exp ")" [symbol(double)]
          syntax Bool ::= Exp "==" Exp [function, symbol(eq)]

          rule inc(X:Exp + 0) => X:Exp
            requires X:Exp == 1
            ensures X:Exp == 2
            [label(eval-inc)]

          rule X:Exp + 0 => X:Exp
            [simplification, label(plus-zero)]

          rule double(X:Exp + 0) => double(X:Exp)
            [anywhere, label(double-zero)]

          claim inc(X:Exp) => X:Exp
            [label(inc-claim)]
        endmodule
    "#,
    "MAIN"
);

module_snapshot!(
    emits_owise_equations_with_refreshed_competitors,
    r#"
        module MAIN
          syntax Int ::= r"[0-9]+" [token]
          syntax Exp ::= Int
          syntax Exp ::= "choose(" Exp "," Exp ")" [function, symbol(choose)]
          syntax Bool ::= Exp "==" Exp [function, symbol(eq)]

          rule choose(0, Y:Exp) => Y:Exp
            [label(left-zero)]

          rule choose(X:Exp, 0) => X:Exp
            requires X:Exp == 1
            [label(right-zero)]

          rule choose(X:Exp, Y:Exp) => X:Exp
            requires X:Exp == Y:Exp
            [label(equal-arguments)]

          rule choose(1, Z:Exp) => Z:Exp
            [non-executable, label(ignored-non-executable)]

          rule choose(A:Exp, B:Exp) => A:Exp
            [simplification, label(ignored-simplification)]

          rule choose(_Gen0:Exp, Y:Exp) => Y:Exp
            requires _Gen0:Exp == Y:Exp
            [owise, label(otherwise)]
        endmodule
    "#,
    "MAIN"
);

#[test]
fn emits_owise_competitors_as_a_right_nested_binary_disjunction() {
    let source = indoc! {r#"
        module MAIN
          syntax Exp ::= "a" [symbol(a)]
                       | "b" [symbol(b)]
                       | "choose(" Exp ")" [function, symbol(choose)]

          rule choose(a) => a [label(choose-a)]
          rule choose(b) => b [label(choose-b)]
          rule choose(X:Exp) => X:Exp [owise, label(otherwise)]
        endmodule
    "#};
    let modules = module_to_kore(&rules(source, "MAIN"), "MAIN").unwrap();
    let owise = modules
        .semantics
        .sentences
        .iter()
        .find_map(|sentence| match sentence {
            Sentence::Axiom {
                pattern,
                attributes,
                ..
            } => attributes
                .0
                .iter()
                .any(|attribute| {
                    matches!(
                        attribute,
                        Pattern::Application { symbol, arguments }
                            if symbol.name == "label"
                                && arguments == &[Pattern::String("otherwise".into())]
                    )
                })
                .then_some(pattern.as_ref()),
            _ => None,
        })
        .expect("the owise equation should be emitted");
    let Pattern::Implies { left, .. } = owise else {
        panic!("owise equation should be an implication")
    };
    let Pattern::And { arguments, .. } = left.as_ref() else {
        panic!("owise equation should conjoin its match conditions")
    };
    let disjunction = arguments
        .iter()
        .find_map(|argument| match argument {
            Pattern::Not { argument, .. } => Some(argument.as_ref()),
            _ => None,
        })
        .expect("the owise equation should negate its competitors");

    let mut disjunction = disjunction;
    let mut competitors = 0;
    loop {
        match disjunction {
            Pattern::Or { arguments, .. } => {
                assert_eq!(arguments.len(), 2, "KORE disjunctions must be binary");
                competitors += 1;
                disjunction = &arguments[1];
            }
            Pattern::Bottom { .. } => break,
            pattern => panic!("right-nested disjunction must end in bottom, found {pattern:?}"),
        }
    }
    assert_eq!(competitors, 2);
}

/// The disjuncts of the competitor guard `\not(C1 \or .. \or \bottom)` of the owise equation
/// labelled `label` in the semantic module emitted from `source`, each printed without
/// whitespace.
fn owise_competitor_disjuncts(source: &str, label: &str) -> Vec<String> {
    let modules = module_to_kore(&rules(source, "MAIN"), "MAIN").unwrap();
    let owise = modules
        .semantics
        .sentences
        .iter()
        .find_map(|sentence| match sentence {
            Sentence::Axiom {
                pattern,
                attributes,
                ..
            } => attributes
                .0
                .iter()
                .any(|attribute| {
                    matches!(
                        attribute,
                        Pattern::Application { symbol, arguments }
                            if symbol.name == "label"
                                && arguments == &[Pattern::String(label.into())]
                    )
                })
                .then_some(pattern.as_ref()),
            _ => None,
        })
        .expect("the owise equation should be emitted");
    let Pattern::Implies { left, .. } = owise else {
        panic!("owise equation should be an implication")
    };
    let Pattern::And { arguments, .. } = left.as_ref() else {
        panic!("owise equation should conjoin its match conditions")
    };
    let mut disjunction = arguments
        .iter()
        .find_map(|argument| match argument {
            Pattern::Not { argument, .. } => Some(argument.as_ref()),
            _ => None,
        })
        .expect("the owise equation should negate its competitors");
    let printer = Printer::compact();
    let mut disjuncts = Vec::new();
    // Invariant: `disjuncts` holds the printed disjuncts to the left of `disjunction`.
    while let Pattern::Or { arguments, .. } = disjunction {
        disjuncts.push(
            printer
                .print_pattern(&arguments[0])
                .chars()
                .filter(|character| !character.is_whitespace())
                .collect::<String>(),
        );
        disjunction = &arguments[1];
    }
    assert!(
        matches!(disjunction, Pattern::Bottom { .. }),
        "the competitor disjunction should end in bottom"
    );
    disjuncts
}

/// An owise equation of `g` states its right side exactly where no other equation of `g` in the
/// emitted theory applies, so its guard negates the equations that generated axioms state of `g`
/// as well as the rules of `g` (CS-07-2).
///
/// - `hExp` is the greater element of the overload pair `(hVal, hExp)`, so the theory holds the
///   overload axiom `hExp(inj(K0)) = inj(hVal(K0))`. Without it in the guard, the owise axiom
///   would state `hExp(X0) = inj(zero)` at `X0 = inj(K0)` too, and the two axioms together would
///   equate the distinct constructors `one` and `zero`.
/// - `_+_` carries `unit(.L)`, so the theory holds `K + .L = K` and `.L + K = K`; without them in
///   the guard, the owise axiom would state `a + .L = .L` beside `a + .L = a`.
#[test]
fn an_owise_guard_negates_the_generated_equations_of_its_head() {
    let overload = indoc! {r#"
        module MAIN
          syntax Val ::= "one" [symbol(one)] | "zero" [symbol(zero)]
          syntax Exp ::= Val
          syntax Val ::= "h(" Val ")" [function, overload(h), symbol(hVal)]
          syntax Exp ::= "h(" Exp ")" [function, overload(h), symbol(hExp)]
          rule h(_:Val) => one
          rule h(_:Exp) => zero [owise, label(otherwise)]
        endmodule
    "#};
    let disjuncts = owise_competitor_disjuncts(overload, "otherwise");
    assert!(
        disjuncts.iter().any(|disjunct| {
            disjunct.starts_with(r"\exists{R}(K0:SortVal{},")
                && disjunct.contains(
                    r"\in{SortExp{},R}(X0:SortExp{},inj{SortVal{},SortExp{}}(K0:SortVal{}))",
                )
        }),
        "the overload axiom of hExp should compete with its owise equation: {disjuncts:?}"
    );

    let unit = indoc! {r#"
        module MAIN
          syntax L ::= ".L" [symbol(.L)]
                     | "a" [symbol(a)]
                     | L "+" L [function, unit(.L), symbol(plus)]
          rule _:L + _:L => .L [owise, label(otherwise)]
        endmodule
    "#};
    let disjuncts = owise_competitor_disjuncts(unit, "otherwise");
    for position in ["X0", "X1"] {
        let unit_match = format!(r"\in{{SortL{{}},R}}({position}:SortL{{}},Lbl'Stop'L{{}}())");
        assert!(
            disjuncts
                .iter()
                .any(|disjunct| disjunct.contains(&unit_match)),
            "the unit axiom with .L at {position} should compete with the owise equation: {disjuncts:?}"
        );
    }
    assert_eq!(disjuncts.len(), 2, "{disjuncts:?}");
}

module_snapshot!(
    routes_macro_and_alias_axioms_to_the_standalone_sentence_list,
    r#"
        module MAIN
          syntax Exp ::= "done(" Exp ")" [symbol(done)]
          syntax Exp ::= "plain(" Exp ")" [symbol(plain)]
          syntax Exp ::= "macro(" Exp ")" [macro, symbol(macro)]
          syntax Exp ::= "macroRec(" Exp ")" [macro-rec, symbol(macroRec)]
          syntax Exp ::= "alias(" Exp ")" [alias, symbol(alias)]
          syntax Exp ::= "aliasRec(" Exp ")" [alias-rec, symbol(aliasRec)]
          syntax Exp ::= "functionMacro(" Exp ")" [function, macro, symbol(functionMacro)]

          rule macro(X:Exp) => done(X:Exp)
          rule macroRec(X:Exp) => done(X:Exp)
          rule alias(X:Exp) => done(X:Exp)
          rule aliasRec(X:Exp) => done(X:Exp)
          rule functionMacro(X:Exp) => done(X:Exp)
          rule plain(X:Exp) => done(X:Exp) [macro, priority(17)]
          rule macro(done(X:Exp)) => X:Exp [simplification]
        endmodule
    "#,
    "MAIN"
);

module_snapshot!(
    emits_one_path_and_all_path_reachability_claims,
    r#"
        module MAIN [all-path]
          syntax Int ::= r"[0-9]+" [token]
          syntax Exp ::= Int
          syntax Bool ::= Exp "==" Exp [function, symbol(eq)]
          syntax GeneratedTopCell ::= "<top>" Exp "</top>" [symbol(top)]

          claim <top> X:Exp </top> => <top> ?Y:Exp </top>
            requires X:Exp == 0
            ensures ?Y:Exp == X:Exp
            [one-path, label(one-step)]

          claim <top> X:Exp </top> => <top> X:Exp </top>
            [all-path, label(all-step)]

          claim <top> X:Exp </top> => <top> X:Exp </top>
            [label(module-default)]
        endmodule
    "#,
    "MAIN"
);

module_snapshot!(
    propagates_impurity_through_function_dependencies,
    r#"
        module MAIN
          syntax Exp ::= "done" [symbol(done)]
          syntax Exp ::= "source" [function, impure, symbol(source)]
          syntax Exp ::= "middle" [function, symbol(middle)]
          syntax Exp ::= "top" [function, symbol(top)]
          syntax Exp ::= "clean" [function, symbol(clean)]
          syntax Exp ::= "guarded" [function, symbol(guarded)]
          syntax Bool ::= "isDone(" Exp ")" [function, symbol(isDone)]
          syntax Exp ::= "impureAnywhere(" Exp ")" [impure, symbol(impureAnywhere)]
          syntax Exp ::= "usesAnywhere" [function, symbol(usesAnywhere)]
          syntax Exp ::= "macroAnywhere(" Exp ")" [impure, symbol(macroAnywhere)]
          syntax Exp ::= "usesMacroAnywhere" [function, symbol(usesMacroAnywhere)]

          rule source => done
          rule middle => source
          rule top => middle
          rule clean => done
          rule guarded => done requires isDone(source)
          rule impureAnywhere(X:Exp) => X:Exp [anywhere]
          rule usesAnywhere => impureAnywhere(done)
          rule macroAnywhere(X:Exp) => X:Exp [anywhere, macro]
          rule usesMacroAnywhere => macroAnywhere(done)
        endmodule
    "#,
    "MAIN"
);

module_snapshot!(
    emits_subsort_and_overload_axioms,
    r#"
        module MAIN
          syntax Int ::= r"[0-9]+" [token]
          syntax Number ::= Int
          syntax Value ::= Number
          syntax K ::= Value

          syntax Int ::= "narrow(" Int ")" [overload(project), symbol(narrow)]
          syntax Number ::= "wide(" Number ")" [overload(project), symbol(wide)]
          syntax Value ::= "widest(" Value ")" [overload(project), symbol(widest)]

          syntax Value ::= "asInt(" Int ")" [overload(view), symbol(asInt)]
          syntax Value ::= "asNumber(" Number ")" [overload(view), symbol(asNumber)]

          syntax Int ::= "fromInt(" Int ")" [overload(promote), symbol(fromInt)]
          syntax Number ::= "fromNumber(" Int ")" [overload(promote), symbol(fromNumber)]
        endmodule
    "#,
    "MAIN"
);

/// An application is impure exactly when evaluating it may perform an effect: when a rule that
/// evaluation can apply to it (a function, anywhere or simplification rule, or a macro's own
/// rule, which expansion applies before evaluation) applies an impure label in its right side,
/// `requires` or `ensures`. `eff` is declared `impure`; `viaAny` reaches it through an anywhere
/// rule and `fa` and `callsFa` through `viaAny`; `viaEns` through its `ensures`; `simp` through a
/// simplification; `m` is a macro whose right side applies it; `fu` calls `myRead`, which is hooked
/// to a console read (`IO.getc`) without being declared `impure`. `clean` and `callsClean` reach
/// no impure label, nor does `pure`, whose simplification restates a value, nor `lhsS`, whose
/// simplification applies `eff` only on its left side, where it is matched, not evaluated.
#[test]
fn impure_attribute_closes_over_every_rule_evaluation_applies() {
    let source = indoc! {r#"
        module MAIN
          syntax Exp ::= "done" [symbol(done)]
          syntax Exp ::= "eff(" Exp ")" [function, impure, symbol(eff)]
          syntax Bool ::= "isDone(" Exp ")" [function, symbol(isDone)]
          syntax Exp ::= "viaAny(" Exp ")" [symbol(viaAny)]
          syntax Exp ::= "fa" [function, symbol(fa)]
          syntax Exp ::= "callsFa" [function, symbol(callsFa)]
          syntax Exp ::= "viaEns(" Exp ")" [function, symbol(viaEns)]
          syntax Exp ::= "simp(" Exp ")" [function, symbol(simp)]
          syntax Exp ::= "m(" Exp ")" [macro, symbol(m)]
          syntax Exp ::= "clean(" Exp ")" [symbol(clean)]
          syntax Exp ::= "callsClean" [function, symbol(callsClean)]
          syntax Exp ::= "pure(" Exp ")" [function, symbol(pure)]
          syntax Exp ::= "myRead(" Exp ")" [function, hook(IO.getc), symbol(myRead)]
          syntax Exp ::= "fu" [function, symbol(fu)]
          syntax Exp ::= "lhsS(" Exp ")" [function, symbol(lhsS)]

          rule eff(X:Exp) => X:Exp
          rule viaAny(X:Exp) => eff(X:Exp) [anywhere]
          rule fa => viaAny(done)
          rule callsFa => fa
          rule viaEns(X:Exp) => X:Exp ensures isDone(eff(X:Exp))
          rule simp(X:Exp) => eff(X:Exp) [simplification]
          rule m(X:Exp) => eff(X:Exp)
          rule clean(X:Exp) => X:Exp [anywhere]
          rule callsClean => clean(done)
          rule pure(X:Exp) => X:Exp [simplification]
          rule fu => myRead(done)
          rule lhsS(X:Exp) => X:Exp
          rule lhsS(eff(X:Exp)) => X:Exp [simplification]
        endmodule
    "#};
    let modules = module_to_kore(&rules(source, "MAIN"), "MAIN").expect("KORE modules should emit");
    let impure = |module: &k_rust::kore::ast::Module, symbol: &str| {
        module
            .sentences
            .iter()
            .find_map(|sentence| match sentence {
                Sentence::SymbolDeclaration {
                    symbol: declared,
                    attributes,
                    ..
                } if declared.name == symbol => Some(attributes.0.iter().any(|attribute| {
                    matches!(attribute, Pattern::Application { symbol, .. } if symbol.name == "impure")
                })),
                _ => None,
            })
            .unwrap_or_else(|| panic!("{symbol} should be declared"))
    };
    for module in [&modules.semantics, &modules.syntax] {
        for symbol in [
            "Lbleff",
            "LblviaAny",
            "Lblfa",
            "LblcallsFa",
            "LblviaEns",
            "Lblsimp",
            "Lblm",
            "LblmyRead",
            "Lblfu",
        ] {
            assert!(impure(module, symbol), "{symbol} in {}", module.name);
        }
        for symbol in [
            "Lbldone",
            "Lblclean",
            "LblcallsClean",
            "Lblpure",
            "LblisDone",
            "LbllhsS",
        ] {
            assert!(!impure(module, symbol), "{symbol} in {}", module.name);
        }
    }
}

/// `injective` is an axiom of the emitted theory, so it is declared only for productions whose
/// equations cannot identify two applications with different arguments.
#[test]
fn declares_injective_only_where_no_equation_can_identify_applications() {
    let source = indoc! {r#"
        module MAIN
          syntax Nat ::= "z" [symbol(z)]
                       | "s(" Nat ")" [symbol(s)]
          syntax Number ::= Nat
          syntax Value ::= Number
          syntax K ::= Value

          syntax Value ::= "wrap(" Nat ")" [symbol(wrap)]
          rule wrap(s(X:Nat)) => wrap(X:Nat) [anywhere]

          syntax Nat ::= "narrow(" Nat ")" [overload(project), symbol(narrow)]
          syntax Number ::= "wide(" Number ")" [overload(project), symbol(wide)]

          syntax Nat ::= "low(" Nat ")" [overload(collapse), symbol(low)]
          syntax Number ::= "middle(" Number ")" [overload(collapse), symbol(middle)]
          syntax Value ::= "high(" Value ")" [overload(collapse), symbol(high)]
          rule low(s(X:Nat)) => low(X:Nat) [anywhere]

          syntax Value ::= "expand(" Nat ")" [macro, symbol(expand)]
          rule expand(X:Nat) => wrap(X:Nat)
        endmodule
    "#};
    let modules = module_to_kore(&rules(source, "MAIN"), "MAIN").expect("KORE modules should emit");
    let declared = |module: &k_rust::kore::ast::Module, symbol: &str| {
        module
            .sentences
            .iter()
            .find_map(|sentence| match sentence {
                Sentence::SymbolDeclaration {
                    symbol: declared,
                    attributes,
                    ..
                } if declared.name == symbol => Some(attributes.0.iter().any(|attribute| {
                    matches!(attribute, Pattern::Application { symbol, .. } if symbol.name == "injective")
                })),
                _ => None,
            })
            .unwrap_or_else(|| panic!("{symbol} should be declared"))
    };
    for module in [&modules.semantics, &modules.syntax] {
        // Constructors, and an overload family whose only equations lower to them.
        for symbol in ["Lblz", "Lbls", "Lblnarrow", "Lblwide"] {
            assert!(declared(module, symbol), "{symbol} in {}", module.name);
        }
        // An anywhere head (`wrap(s(z)) = wrap(z)`), every production above an anywhere-ruled
        // lesser production (`middle(s(z)) = middle(z)`, transitively `high`), and a macro head.
        for symbol in ["Lblwrap", "Lbllow", "Lblmiddle", "Lblhigh", "Lblexpand"] {
            assert!(!declared(module, symbol), "{symbol} in {}", module.name);
        }
    }
}

/// What an emitted declaration states about the totality of an equation head.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum HeadClaim {
    /// `functional{}()` on the declaration and the functional axiom in the semantic module.
    Functional,
    /// Neither, and `function{}()`: a partial function evaluated by its equations.
    PartialFunction,
    /// Neither, and `function{}(), value-production{}(), anywhere{}()`: normal forms are values.
    PartialValueProduction,
    /// Neither, and `function{}(), value-production{}(), macro{}()`: residual expansion head.
    PartialMacroProduction,
}

/// Compiles `source` through the normal pipeline, asserts each symbol's declared claims in the
/// semantic and the syntax definition, and returns the semantic definition loaded by the backend.
fn assert_equation_head_functional(
    source: &str,
    symbols: &[(&str, HeadClaim)],
) -> k_rust_backend::definition::BackendDefinition {
    assert_equation_head_functional_for_backend(
        source,
        symbols,
        k_rust::kompile::CompilationBackend::Rust,
    )
}

fn assert_equation_head_functional_for_backend(
    source: &str,
    symbols: &[(&str, HeadClaim)],
    backend: k_rust::kompile::CompilationBackend,
) -> k_rust_backend::definition::BackendDefinition {
    let mut resolver = |_: &str, required: &str| {
        k_rust::builtin::embedded(required).ok_or_else(|| format!("unexpected require {required}"))
    };
    let loaded = outer::load_with_options(
        outer::ResolvedSource::new("equation-totality.k", source),
        "A",
        &mut resolver,
        &outer::LoadOptions {
            implicit_sources: vec![k_rust::builtin::embedded("prelude.md").unwrap()],
            excluded_module_attributes: vec![backend.excluded_module_attribute().into()],
            ..outer::LoadOptions::default()
        },
    )
    .expect("equation-totality probe should load");
    let artifacts = k_rust::kompile::compile_loaded_definition(
        &loaded,
        k_rust::kompile::CompileOptions {
            backend,
            ..k_rust::kompile::CompileOptions::default()
        },
    )
    .expect("equation-totality probe should compile");
    let semantics = parse_definition(&artifacts.definition_kore).unwrap();
    let syntax = parse_definition(&artifacts.syntax_definition_kore).unwrap();
    let has_functional = |attributes: &k_rust::kore::ast::Attributes| {
        attributes.0.iter().any(|attribute| {
            matches!(attribute, Pattern::Application { symbol, arguments }
                if symbol.name == "functional" && arguments.is_empty())
        })
    };
    for &(name, claim) in symbols {
        for definition in [&semantics, &syntax] {
            let module = definition
                .modules
                .iter()
                .find(|module| module.name == "A")
                .expect("probe module A should be emitted in both definitions");
            let actual = module
                .sentences
                .iter()
                .find_map(|sentence| match sentence {
                    Sentence::SymbolDeclaration {
                        symbol, attributes, ..
                    } if symbol.name == name => Some(attributes),
                    _ => None,
                })
                .unwrap_or_else(|| panic!("{name} should be declared in {}", module.name));
            let has = |attribute_name: &str| {
                actual.0.iter().any(|attribute| {
                    matches!(attribute, Pattern::Application { symbol, arguments }
                        if symbol.name == attribute_name
                            && symbol.sort_parameters.is_empty()
                            && arguments.is_empty())
                })
            };
            assert_eq!(
                has_functional(actual),
                claim == HeadClaim::Functional,
                "{name} functional declaration in {}",
                module.name
            );
            assert_eq!(
                has("function"),
                match claim {
                    // A source function declared `total` carries both claims.
                    HeadClaim::Functional => has("total"),
                    HeadClaim::PartialFunction => true,
                    HeadClaim::PartialValueProduction | HeadClaim::PartialMacroProduction => {
                        match backend {
                            k_rust::kompile::CompilationBackend::Rust => true,
                            k_rust::kompile::CompilationBackend::Llvm => false,
                        }
                    }
                },
                "{name} function declaration in {}",
                module.name
            );
            assert_eq!(
                has("value-production"),
                matches!(
                    claim,
                    HeadClaim::PartialValueProduction | HeadClaim::PartialMacroProduction
                ),
                "{name} value-production declaration in {}",
                module.name
            );
            match claim {
                HeadClaim::PartialValueProduction => assert!(
                    has("anywhere"),
                    "{name} partial equation head without anywhere in {}",
                    module.name
                ),
                HeadClaim::PartialMacroProduction => assert!(
                    has("macro"),
                    "{name} partial macro head without macro in {}",
                    module.name
                ),
                HeadClaim::Functional | HeadClaim::PartialFunction => {}
            }
        }
        let functional_axiom = semantics.modules.iter().flat_map(|module| &module.sentences).any(|sentence| {
            let Sentence::Axiom { pattern, attributes, .. } = sentence else {
                return false;
            };
            let Pattern::Exists { variable, body, .. } = pattern.as_ref() else {
                return false;
            };
            let Pattern::Equals { left, right, .. } = body.as_ref() else {
                return false;
            };
            has_functional(attributes)
                && matches!(left.as_ref(), Pattern::Variable(value) if value == variable.as_ref())
                && matches!(right.as_ref(), Pattern::Application { symbol, .. } if symbol.name == name)
        });
        assert_eq!(
            functional_axiom,
            claim == HeadClaim::Functional,
            "{name} functional axiom"
        );
    }
    k_rust_backend::definition::BackendDefinition::internalize(&semantics, "A")
        .expect("emitted partial declarations should load in the backend")
}

/// An anywhere base head states its value by its declaration (kk:t491#is-value), whatever its
/// equation's right side. Moved: the partial right side withheld `functional` (cause: krust
/// VPROD-B, 93a00a142f).
#[test]
fn an_anywhere_equation_with_a_partial_rhs_keeps_the_declarations_functional() {
    assert_equation_head_functional(
        indoc! {r#"
        module A
          imports INT
          syntax S ::= mk(Int) [symbol(mk)] | wrap(Int) [symbol(wrap)]
          rule wrap(X) => mk(X /Int 0) requires X ==Int 0 [anywhere]
        endmodule
    "#},
        &[("Lblwrap", HeadClaim::Functional)],
    );
}

/// Moved: the partial right side withheld `functional` (cause: krust VPROD-B, 93a00a142f: an
/// anywhere base head states its value by its declaration, kk:t491#is-value), so both right
/// sides now give a functional head.
#[test]
fn a_deprecated_source_functional_on_a_value_head_follows_the_equation_judgement() {
    for (right, claim) in [
        ("X /Int 0", HeadClaim::Functional),
        ("X +Int 1", HeadClaim::Functional),
    ] {
        let source = format!(
            "module A
               imports INT
               syntax S ::= mk(Int) [symbol(mk)]
                          | wrap(Int) [symbol(wrap), functional]
               rule wrap(X) => mk({right}) [anywhere]
             endmodule"
        );
        assert_equation_head_functional(&source, &[("Lblwrap", claim)]);
    }
}

/// A hooked `function` production declared `functional` (or `total`) is emitted with its
/// one-value sentence (form F1) written in the semantic module of the KORE text the backend
/// evaluates, so the fact reader reads one value of its symbol from the text itself: constant
/// folding, which folds such applications before emission, may take it as total
/// (`kompile::passes::constant_folding`). The contrast without the attribute differs only in
/// the attribute, and no sentence states its one value.
#[cfg(feature = "z3-inference")]
#[test]
fn a_hooked_functional_function_is_emitted_with_its_one_value_sentence() {
    let one_value = |attributes: &str| {
        let source = format!(
            "module A
               imports INT
               syntax Int ::= myAdd(Int, Int) [function, {attributes}hook(INT.add), symbol(myAdd)]
             endmodule"
        );
        let mut resolver = |_: &str, required: &str| {
            k_rust::builtin::embedded(required)
                .ok_or_else(|| format!("unexpected require {required}"))
        };
        let loaded = outer::load_with_options(
            outer::ResolvedSource::new("functional-hook.k", &source),
            "A",
            &mut resolver,
            &outer::LoadOptions {
                implicit_sources: vec![k_rust::builtin::embedded("prelude.md").unwrap()],
                excluded_module_attributes: vec![
                    CompilationBackend::Rust.excluded_module_attribute().into(),
                ],
                ..outer::LoadOptions::default()
            },
        )
        .expect("the probe should load");
        let artifacts = compile_loaded_definition(
            &loaded,
            CompileOptions {
                backend: CompilationBackend::Rust,
                ..CompileOptions::default()
            },
        )
        .expect("the probe should compile");
        let semantics = parse_definition(&artifacts.definition_kore).unwrap();
        k_rust::kore::stated_facts::stated_facts(&semantics, "A").one_value("LblmyAdd")
    };
    assert!(one_value("functional, "));
    assert!(one_value("total, "));
    assert!(!one_value(""));
}

#[test]
fn an_anywhere_equation_with_a_defined_rhs_keeps_functional() {
    assert_equation_head_functional(
        indoc! {r#"
        module A
          imports INT
          syntax S ::= mk(Int) [symbol(mk)] | wrap(Int) [symbol(wrap)]
          rule wrap(X) => mk(X +Int 1) requires X ==Int 0 [anywhere]
        endmodule
    "#},
        &[("Lblwrap", HeadClaim::Functional)],
    );
}

/// LLVM treats `function` applications left irreducible as stuck calls. A partial value
/// production must therefore omit it for LLVM; the Rust consumer restores values via the marker.
#[test]
fn partial_value_production_declarations_follow_the_target_consumer() {
    let source = indoc! {r#"
        module A
          imports INT
          syntax A ::= "a" [symbol(a)]
          syntax B ::= "b" [symbol(b)]
          syntax Base ::= A | B
          syntax Foo ::= foo(Base) [symbol(foo)]
          rule foo(a => b) [anywhere]
          syntax S ::= mk(Int) [symbol(mk)] | wrap(Int) [symbol(wrap)]
                     | half(Int) [symbol(half), macro]
          rule wrap(X) => mk(X /Int 0) [anywhere]
          rule half(X) => mk(X /Int 0)
          syntax Exp ::= Int
          syntax Exp ::= fe(Exp) [symbol(fE), overload(f)]
          syntax Int ::= fi(Int) [symbol(fI), overload(f), function]
          rule fi(I) => I /Int 0
        endmodule
    "#};
    for backend in [
        k_rust::kompile::CompilationBackend::Llvm,
        k_rust::kompile::CompilationBackend::Rust,
    ] {
        assert_equation_head_functional_for_backend(
            source,
            &[
                // Moved: anywhere base heads state their value by the declaration (cause:
                // krust VPROD-B, 93a00a142f; kk:t491#is-value).
                ("Lblfoo", HeadClaim::Functional),
                ("Lblwrap", HeadClaim::Functional),
                ("LblfE", HeadClaim::PartialValueProduction),
                ("Lblhalf", HeadClaim::PartialMacroProduction),
                ("LblfI", HeadClaim::PartialFunction),
            ],
            backend,
        );
    }
}

/// The compile-corpus case `anywhere2`: `foo(a) = foo(b)` reapplies its own head, so the least
/// fixed point gives no evidence; `foo` is an anywhere base head, whose value its declaration
/// states (kk:t491#is-value), so it is functional all the same. Moved: `foo` stayed a partial
/// equation head (cause: krust VPROD-B, 93a00a142f).
#[test]
fn a_self_referential_anywhere_equation_states_functional_by_its_declaration() {
    assert_equation_head_functional(
        indoc! {r#"
        module A
          syntax A ::= "a" [symbol(a)]
          syntax B ::= "b" [symbol(b)]
          syntax Base ::= A | B
          syntax Foo ::= foo(Base) [symbol(foo)]
          rule foo(a => b) [anywhere]
        endmodule
    "#},
        &[("Lblfoo", HeadClaim::Functional)],
    );
}

#[test]
fn anywhere_equations_with_injected_rhs_preserve_the_arguments_definedness() {
    assert_equation_head_functional(
        indoc! {r#"
        module A
          imports INT
          syntax Exp ::= Int
                       | wrap(Int) [symbol(wrap)]
                       | partialWrap(Int) [symbol(partialWrap)]
          rule wrap(X) => X +Int 1 [anywhere]
          rule partialWrap(X) => X /Int 0 [anywhere]
        endmodule
    "#},
        &[
            ("Lblwrap", HeadClaim::Functional),
            // Moved: an anywhere base head states its value by its declaration whatever its
            // right side (cause: krust VPROD-B, 93a00a142f; kk:t491#is-value).
            ("LblpartialWrap", HeadClaim::Functional),
        ],
    );
}

#[test]
fn an_overload_equation_with_a_partial_lesser_withholds_functional() {
    assert_equation_head_functional(
        indoc! {r#"
        module A
          imports INT
          syntax Exp ::= Int
          syntax Exp ::= fe(Exp) [symbol(fE), overload(f)]
          syntax Int ::= fi(Int) [symbol(fI), overload(f), function]
          rule fi(I) => I /Int 0
        endmodule
    "#},
        &[
            ("LblfE", HeadClaim::PartialValueProduction),
            ("LblfI", HeadClaim::PartialFunction),
        ],
    );
}

#[test]
fn a_declared_total_overload_greater_over_a_partial_lesser_keeps_functional() {
    assert_equation_head_functional(
        indoc! {r#"
        module A
          imports INT
          syntax Exp ::= Int
          syntax Exp ::= fe(Exp) [symbol(fE), overload(f), function, total]
          syntax Int ::= fi(Int) [symbol(fI), overload(f), function]
          rule fi(I) => I /Int 0
          rule fe(E) => E
        endmodule
    "#},
        &[
            ("LblfE", HeadClaim::Functional),
            ("LblfI", HeadClaim::PartialFunction),
        ],
    );
}

#[test]
fn a_constructor_only_overload_chain_keeps_functional() {
    assert_equation_head_functional(
        indoc! {r#"
        module A
          syntax Digit
          syntax Small ::= Digit
          syntax Medium ::= Small
          syntax Large ::= Medium
          syntax K ::= Large
          syntax Small ::= narrow(Small) [overload(project), symbol(narrow)]
          syntax Medium ::= wide(Medium) [overload(project), symbol(wide)]
          syntax Large ::= widest(Large) [overload(project), symbol(widest)]
          syntax Large ::= asSmall(Small) [overload(view), symbol(asSmall)]
          syntax Large ::= asMedium(Medium) [overload(view), symbol(asMedium)]
          syntax Small ::= fromSmall(Small) [overload(promote), symbol(fromSmall)]
          syntax Medium ::= fromMedium(Small) [overload(promote), symbol(fromMedium)]
        endmodule
    "#},
        &[
            ("Lblwide", HeadClaim::Functional),
            ("Lblwidest", HeadClaim::Functional),
            ("LblasMedium", HeadClaim::Functional),
            ("LblfromMedium", HeadClaim::Functional),
        ],
    );
}

#[test]
fn a_macro_expansion_with_a_partial_rhs_withholds_functional() {
    assert_equation_head_functional(
        indoc! {r#"
        module A
          imports INT
          syntax S ::= mk(Int) [symbol(mk)] | half(Int) [symbol(half), macro]
          rule half(X) => mk(X /Int 0)
        endmodule
    "#},
        &[("Lblhalf", HeadClaim::PartialMacroProduction)],
    );
}

#[test]
fn an_alias_expansion_with_a_partial_rhs_withholds_functional() {
    assert_equation_head_functional(
        indoc! {r#"
        module A
          imports INT
          syntax S ::= mk(Int) [symbol(mk)] | half(Int) [symbol(half), alias]
          rule half(X) => mk(X /Int 0)
        endmodule
    "#},
        &[("Lblhalf", HeadClaim::PartialMacroProduction)],
    );
}

#[test]
fn a_macro_expansion_with_a_defined_rhs_keeps_functional() {
    assert_equation_head_functional(
        indoc! {r#"
        module A
          imports INT
          syntax S ::= mk(Int) [symbol(mk)] | next(Int) [symbol(next), macro]
          rule next(X) => mk(X +Int 1)
        endmodule
    "#},
        &[("Lblnext", HeadClaim::Functional)],
    );
}

/// Moved (cause: krust VPROD-B, 93a00a142f "an anywhere base head states its value by
/// functional{}() and its functional axiom", kk:t491-anywhere-production-value#is-value, the
/// registry default): the anywhere base heads `wrap` and `foo` are now functional by their
/// declaration whatever their equations' right sides; the heads below keep the old reading.
///
/// A head whose `functional` the judgement withholds loads with the type and role the backend
/// gives a declaration that carries only the same equation marker: an anywhere head (the
/// overload-greater `fE`) is plain, since `anywhere{}()` states
/// no fact of a symbol, and stays an equation head, whose normal-form applications are values of
/// its sort; a macro head is a partial symbol and stays residual.
#[test]
fn partial_emitted_heads_load_with_the_roles_of_unclaimed_equation_heads() {
    use k_rust_backend::term::{HeadRole, SymbolAttributes};
    let declared_type = |attributes: &SymbolAttributes| {
        (
            attributes.is_plain(),
            attributes.is_partial_function(),
            attributes.owes_definedness(),
        )
    };
    let definition = assert_equation_head_functional(
        indoc! {r#"
        module A
          imports INT
          syntax S ::= mk(Int) [symbol(mk)]
                     | wrap(Int) [symbol(wrap)]
                     | half(Int) [symbol(half), macro]
          rule wrap(X) => mk(X /Int 0) [anywhere]
          rule half(X) => mk(X /Int 0)
          syntax Exp ::= Int
          syntax Exp ::= fe(Exp) [symbol(fE), overload(f)]
          syntax Int ::= fi(Int) [symbol(fI), overload(f), function]
          rule fi(I) => I /Int 0
          syntax A ::= "a" [symbol(a)]
          syntax B ::= "b" [symbol(b)]
          syntax Base ::= A | B
          syntax Foo ::= foo(Base) [symbol(foo)]
          rule foo(a => b) [anywhere]
        endmodule
        "#},
        &[
            ("Lblwrap", HeadClaim::Functional),
            ("Lblhalf", HeadClaim::PartialMacroProduction),
            ("LblfE", HeadClaim::PartialValueProduction),
            ("LblfI", HeadClaim::PartialFunction),
            ("Lblfoo", HeadClaim::Functional),
        ],
    );
    // The declarations a definition states for a head with no claim and only its equation
    // marker, which the backend reads as partial equation heads.
    let unclaimed = k_rust_backend::definition::BackendDefinition::internalize(
        &parse_definition(
            r"[]
            module MAIN
              sort SortS{} []
              symbol anywhereHead{}(SortS{}) : SortS{} [anywhere{}()]
              symbol macroHead{}(SortS{}) : SortS{} [macro{}()]
            endmodule []",
        )
        .unwrap(),
        "MAIN",
    )
    .expect("unclaimed equation heads should load");
    let unclaimed_role = |name: &str| {
        let attributes = &unclaimed.symbols()[name].attributes;
        (declared_type(attributes), attributes.head_role())
    };
    // A plain anywhere head is computed (its anywhere rules are equations of it), and with no
    // one-value sentence it owes definedness: a partial computed head, which is still plain.
    assert_eq!(
        unclaimed_role("anywhereHead"),
        ((true, true, true), HeadRole::EquationHead)
    );
    assert_eq!(
        unclaimed_role("macroHead"),
        ((false, true, true), HeadRole::Residual)
    );
    // `wrap` and `foo` are anywhere base heads, which state their value by the declaration
    // (VPROD-B), so they are no longer among the unclaimed heads compared here.
    for (name, unclaimed_head) in [("LblfE", "anywhereHead"), ("Lblhalf", "macroHead")] {
        // The emitted head declares `function{}()`, so it is a computed partial head with at
        // most one value by that attribute's convention, and not plain; the hand-written
        // anywhere head carries no such attribute and is plain. Both owe definedness and have
        // the same role.
        let attributes = &definition.symbols()[name].attributes;
        let ((_, partial, owes), role) = unclaimed_role(unclaimed_head);
        assert_eq!(
            (declared_type(attributes), attributes.head_role()),
            ((false, partial, owes), role),
            "{name} backend type and head role"
        );
    }
}

/// A macro-like rule on a production without a macro attribute is the emitted equation
/// `plain(X) = done(X)`, so `plain` is not a free constructor: declaring it `constructor` with
/// no-confusion axioms against `done` would make the theory inconsistent. The same holds when
/// the rule's left side covers only some arguments (`part(z) = done(z)`), whose other
/// applications survive expansion and so are not declared `macro` either.
#[test]
fn a_production_rewritten_by_a_macro_rule_is_not_a_constructor() {
    let source = indoc! {r#"
        module MAIN
          syntax Exp ::= "z" [symbol(z)]
          syntax Exp ::= "done(" Exp ")" [symbol(done)]
          syntax Exp ::= "plain(" Exp ")" [symbol(plain)]
          syntax Exp ::= "part(" Exp ")" [symbol(part)]
          syntax Exp ::= "other(" Exp ")" [symbol(other)]

          rule plain(X:Exp) => done(X:Exp) [macro]
          rule part(z) => done(z) [alias]
        endmodule
    "#};
    let modules = module_to_kore(&rules(source, "MAIN"), "MAIN").expect("KORE modules should emit");
    let attributes = |module: &k_rust::kore::ast::Module, symbol: &str| {
        module
            .sentences
            .iter()
            .find_map(|sentence| match sentence {
                Sentence::SymbolDeclaration {
                    symbol: declared,
                    attributes,
                    ..
                } if declared.name == symbol => Some(
                    attributes
                        .0
                        .iter()
                        .filter_map(|attribute| match attribute {
                            Pattern::Application { symbol, .. } => Some(symbol.name.to_string()),
                            _ => None,
                        })
                        .collect::<Vec<_>>(),
                ),
                _ => None,
            })
            .unwrap_or_else(|| panic!("{symbol} should be declared"))
    };
    for module in [&modules.semantics, &modules.syntax] {
        for symbol in ["Lblz", "Lbldone", "Lblother"] {
            let attributes = attributes(module, symbol);
            assert!(
                attributes.iter().any(|name| name == "constructor"),
                "{symbol} in {}: {attributes:?}",
                module.name
            );
        }
        for symbol in ["Lblplain", "Lblpart"] {
            let attributes = attributes(module, symbol);
            for absent in ["constructor", "injective", "macro"] {
                assert!(
                    !attributes.iter().any(|name| name == absent),
                    "{symbol} in {} carries {absent}: {attributes:?}",
                    module.name
                );
            }
            assert!(
                attributes.iter().any(|name| name == "functional"),
                "{symbol} in {}: {attributes:?}",
                module.name
            );
        }
    }
    let printer = Printer::compact();
    let no_confusion = modules
        .semantics
        .sentences
        .iter()
        .filter(|sentence| {
            matches!(sentence, Sentence::Axiom { attributes, .. }
                if attributes.0.iter().any(|attribute| matches!(attribute,
                    Pattern::Application { symbol, .. } if symbol.name == "constructor")))
        })
        .map(|sentence| printer.print_sentence(sentence))
        .collect::<Vec<_>>();
    assert!(
        no_confusion
            .iter()
            .any(|axiom| axiom.contains("Lbldone") && axiom.contains("Lblother")),
        "{no_confusion:#?}"
    );
    for axiom in &no_confusion {
        if axiom.contains("\\not") || axiom.contains("\\implies") {
            assert!(
                !axiom.contains("Lblplain") && !axiom.contains("Lblpart"),
                "{axiom}"
            );
        }
    }
}

/// An alias `P #as V` matches exactly the terms `P` matches and binds `V` to the whole term, so
/// it leaves the symbol that heads a rule's left side unchanged. `wrap(X) #as _V => done(X)
/// [anywhere]` is the equation `wrap(X) = done(X)` and `plain(X) #as _W => done(X) [macro]` the
/// macro axiom `plain(X) = done(X)`, so neither head is a free constructor: declaring either
/// `constructor` or `injective`, or stating its disjointness from `done`, would contradict its
/// own equation.
#[test]
fn an_aliased_rule_head_heads_its_equation() {
    let source = indoc! {r#"
        module MAIN
          syntax Exp ::= "z" [symbol(z)]
          syntax Exp ::= "done(" Exp ")" [symbol(done)]
          syntax Exp ::= "wrap(" Exp ")" [symbol(wrap)]
          syntax Exp ::= "plain(" Exp ")" [symbol(plain)]

          rule wrap(X:Exp) #as _V:Exp => done(X:Exp) [anywhere]
          rule plain(X:Exp) #as _W:Exp => done(X:Exp) [macro]
        endmodule
    "#};
    let modules = module_to_kore(&rules(source, "MAIN"), "MAIN").expect("KORE modules should emit");
    let attributes = |module: &k_rust::kore::ast::Module, symbol: &str| {
        module
            .sentences
            .iter()
            .find_map(|sentence| match sentence {
                Sentence::SymbolDeclaration {
                    symbol: declared,
                    attributes,
                    ..
                } if declared.name == symbol => Some(
                    attributes
                        .0
                        .iter()
                        .filter_map(|attribute| match attribute {
                            Pattern::Application { symbol, .. } => Some(symbol.name.to_string()),
                            _ => None,
                        })
                        .collect::<Vec<_>>(),
                ),
                _ => None,
            })
            .unwrap_or_else(|| panic!("{symbol} should be declared"))
    };
    for module in [&modules.semantics, &modules.syntax] {
        for symbol in ["Lblz", "Lbldone"] {
            let attributes = attributes(module, symbol);
            assert!(
                attributes.iter().any(|name| name == "constructor"),
                "{symbol} in {}: {attributes:?}",
                module.name
            );
        }
        for symbol in ["Lblwrap", "Lblplain"] {
            let attributes = attributes(module, symbol);
            for absent in ["constructor", "injective"] {
                assert!(
                    !attributes.iter().any(|name| name == absent),
                    "{symbol} in {} carries {absent}: {attributes:?}",
                    module.name
                );
            }
        }
    }
    let printer = Printer::compact();
    for sentence in &modules.semantics.sentences {
        let Sentence::Axiom { attributes, .. } = sentence else {
            continue;
        };
        if attributes.0.iter().any(|attribute| {
            matches!(attribute, Pattern::Application { symbol, .. } if symbol.name == "constructor")
        }) {
            // The no-confusion axioms; the no-junk axiom still lists both as generators.
            let axiom = printer.print_sentence(sentence);
            if axiom.contains("\\not") || axiom.contains("\\implies") {
                assert!(
                    !axiom.contains("Lblwrap") && !axiom.contains("Lblplain"),
                    "{axiom}"
                );
            }
        }
    }
}

module_snapshot!(
    emits_algebraic_axioms,
    r#"
        module MAIN
          syntax Exp ::= ".Exp" [function, symbol(.Exp)]
          syntax Exp ::= Exp "++" Exp
            [assoc, comm, function, idem, symbol(_++_), unit(.Exp)]
          syntax Exp ::= Exp "~" Exp [symbol(_~_), unit(.Exp)]

          syntax {S} Box{S}
          syntax {S} Box{S} ::= Box{S} "merge" Box{S}
            [assoc, idem, symbol(merge)]
        endmodule
    "#,
    "MAIN"
);

module_snapshot!(
    emits_comm_axiom_for_non_function_productions,
    r#"
        module MAIN
          syntax Exp ::= Exp "&&&" Exp [comm, symbol(c3)]
          syntax Exp ::= Exp "+++" Exp [function, comm, symbol(p3)]
          syntax Exp ::= ".E" [symbol(dotE)]
            | Exp "**" Exp [assoc, unit(dotE), symbol(s2)]
        endmodule
    "#,
    "MAIN"
);

module_snapshot!(
    emits_functional_axioms,
    r#"
        module MAIN
          syntax Exp ::= "zero" [symbol(zero)]
          syntax Exp ::= "pair(" Exp "," Exp ")" [symbol(pair)]
          syntax Exp ::= "partial(" Exp ")" [function, symbol(partial)]
          syntax Exp ::= "total(" Exp ")" [function, symbol(total), total]

          syntax {S} Box{S}
          syntax {S} Box{S} ::= "box(" S ")" [symbol(box)]
        endmodule
    "#,
    "MAIN"
);

module_snapshot!(
    emits_constructor_no_confusion_axioms,
    r#"
        module MAIN
          syntax Exp ::= "zero" [symbol(zero)]
          syntax Exp ::= "one" [symbol(one)]
          syntax Exp ::= "wrap(" Exp ")" [symbol(wrap)]
          syntax Exp ::= "pair(" Exp "," Exp ")" [symbol(pair)]
          syntax Exp ::= "evaluate(" Exp ")" [function, symbol(evaluate)]
          syntax Exp ::= Exp "++" Exp [assoc, symbol(_++_)]
        endmodule
    "#,
    "MAIN"
);

module_snapshot!(
    emits_sort_no_junk_axioms,
    r#"
        module MAIN
          syntax Atom ::= r"[a-z]+" [token]
          syntax Exp ::= Atom
          syntax Exp ::= "zero" [symbol(zero)]
          syntax Exp ::= "pair(" Exp "," Exp ")" [symbol(pair)]
          syntax Exp ::= "evaluate(" Exp ")" [function, symbol(evaluate)]
          syntax Exp ::= "expand(" Exp ")" [macro, symbol(expand)]
          syntax Empty
          syntax TokenSort [token]
          syntax K ::= Exp
        endmodule
    "#,
    "MAIN"
);

fn assert_axiom_sort_variables_are_bound(sentences: &[Sentence]) {
    for sentence in sentences {
        if let Sentence::Axiom {
            parameters,
            pattern,
            attributes,
        } = sentence
        {
            let mut variables = pattern.sort_variables();
            for attribute in &attributes.0 {
                variables.extend(attribute.sort_variables());
            }
            assert!(
                variables.iter().all(|name| parameters.contains(name)),
                "unbound sort variables {variables:?} in {}",
                Printer::compact().print_sentence(sentence)
            );
        }
    }
}

fn disjointness_pair(sentences: &[Sentence], left: &str, right: &str) -> Vec<String> {
    sentences
        .iter()
        .filter(|sentence| {
            matches!(sentence, Sentence::Axiom { pattern, .. }
            if matches!(pattern.as_ref(), Pattern::Not { .. })
                && pattern.find_application(|symbol, _| symbol.name == left).is_some()
                && pattern.find_application(|symbol, _| symbol.name == right).is_some())
        })
        .map(|sentence| Printer::compact().print_sentence(sentence))
        .collect()
}

#[test]
fn disjointness_unifies_a_closed_result_with_a_parametric_constructor() {
    let source = indoc! {r#"
        module MAIN
          syntax A
          syntax {W} MInt{W}
          syntax MInt{A}
          syntax MInt{A} ::= "ka" [symbol(ka)]
          syntax {W} MInt{W} ::= "mk" [symbol(mk)]
        endmodule
    "#};
    let modules = module_to_kore(&lowered(source, "MAIN"), "MAIN").unwrap();
    assert_eq!(
        disjointness_pair(&modules.semantics.sentences, "Lblka", "Lblmk"),
        [
            r"axiom{} \not{SortMInt{SortA{}}}(\and{SortMInt{SortA{}}}(Lblka{}(), Lblmk{SortA{}}())) [constructor{}()]"
        ]
    );
    assert_axiom_sort_variables_are_bound(&modules.semantics.sentences);
    assert_axiom_sort_variables_are_bound(&modules.syntax.sentences);
}

#[test]
fn disjointness_renames_independent_formals_before_unifying_results() {
    for (result, argument, remaining) in [("W", "V", "SortV'1"), ("V", "W", "SortW'1")] {
        let source = format!(
            r#"module MAIN
              syntax {{W}} MInt{{W}}
              syntax {{W}} MInt{{W}} ::= "mk" [symbol(mk)]
              syntax {{W, V}} MInt{{{result}}} ::= "mk2(" {argument} ")" [symbol(mk2)]
            endmodule"#
        );
        let modules = module_to_kore(&lowered(&source, "MAIN"), "MAIN").unwrap();
        let symbol_parameters = if result == "W" {
            format!("SortW, {remaining}")
        } else {
            format!("{remaining}, SortW")
        };
        let mut parameters = [remaining, "SortW"];
        parameters.sort();
        let parameters = parameters.join(", ");
        assert_eq!(
            disjointness_pair(&modules.semantics.sentences, "Lblmk", "Lblmk2"),
            [format!(
                r"axiom{{{parameters}}} \not{{SortMInt{{SortW}}}}(\and{{SortMInt{{SortW}}}}(Lblmk{{SortW}}(), Lblmk2{{{symbol_parameters}}}(Y0:{remaining}))) [constructor{{}}()]"
            )]
        );
        assert_axiom_sort_variables_are_bound(&modules.semantics.sentences);
        assert_axiom_sort_variables_are_bound(&modules.syntax.sentences);
    }
}

#[test]
fn disjointness_omits_constructors_at_non_unifying_closed_results() {
    let source = indoc! {r#"
        module MAIN
          syntax A
          syntax B
          syntax {W} MInt{W}
          syntax MInt{A} ::= "ka" [symbol(ka)]
          syntax MInt{B} ::= "kb" [symbol(kb)]
        endmodule
    "#};
    let modules = module_to_kore(&lowered(source, "MAIN"), "MAIN").unwrap();
    assert_eq!(
        disjointness_pair(&modules.semantics.sentences, "Lblka", "Lblkb"),
        Vec::<String>::new()
    );
    assert_axiom_sort_variables_are_bound(&modules.semantics.sentences);
    assert_axiom_sort_variables_are_bound(&modules.syntax.sentences);
}

/// The fixture declares constructors on instances of `MInt`, which MINT-SYNTAX hooks; the
/// fixture's syntax module does not import it, but the compiled definition does. A constructor
/// of a hooked sort has no model, so the compilation stops at the definition checks, at each
/// such production, instead of emitting their no-confusion axioms. Disjointness over unified
/// result instances is covered by the emission tests on definitions without the hook above.
#[cfg(feature = "z3-inference")]
#[test]
fn result_instance_fixture_constructors_on_the_hooked_mint_are_rejected() {
    let prelude = embedded("prelude.md").unwrap();
    let mut resolver = |_: &str, required: &str| {
        embedded(required).ok_or_else(|| format!("unexpected require {required}"))
    };
    let loaded = load_with_options(
        ResolvedSource::new(
            "result-instance.k",
            include_str!("../fixtures/sort-check/result-instance.k"),
        ),
        "RESULT-INSTANCE",
        &mut resolver,
        &LoadOptions {
            implicit_sources: vec![prelude],
            excluded_module_attributes: vec![
                CompilationBackend::Rust.excluded_module_attribute().into(),
            ],
            ..LoadOptions::default()
        },
    )
    .unwrap();
    let error = compile_loaded_definition(&loaded, CompileOptions::default()).unwrap_err();
    assert_eq!(error.stage, "definition checks");
    let mut rejected = error
        .diagnostics
        .iter()
        .filter(|diagnostic| {
            diagnostic
                .message
                .starts_with("Cannot add new constructors to hooked sort MInt{")
        })
        .map(|diagnostic| diagnostic.location.expect("located").start_line)
        .collect::<Vec<_>>();
    rejected.sort_unstable();
    // ka, kb, the MInt{B} ::= MInt{A} subsort, mk, inner2, outer, mk2.
    assert_eq!(rejected, [10, 11, 14, 18, 19, 20, 21], "{error:?}");
}

#[test]
fn disjointness_binds_phantom_symbol_parameters_independently() {
    let source = indoc! {r#"
        module MAIN
          syntax A
          syntax {W} MInt{W}
          syntax {P} MInt{A} ::= "ka" [symbol(ka)]
          syntax {P} MInt{A} ::= "kb" [symbol(kb)]
        endmodule
    "#};
    let modules = module_to_kore(&lowered(source, "MAIN"), "MAIN").unwrap();
    assert_eq!(
        disjointness_pair(&modules.semantics.sentences, "Lblka", "Lblkb"),
        [
            r"axiom{SortP, SortP'1} \not{SortMInt{SortA{}}}(\and{SortMInt{SortA{}}}(Lblka{SortP}(), Lblkb{SortP'1}())) [constructor{}()]"
        ]
    );
    assert_axiom_sort_variables_are_bound(&modules.semantics.sentences);
    assert_axiom_sort_variables_are_bound(&modules.syntax.sentences);
}

// The snapshot also shows that a labelled token production is not a constructor: `strLit` and
// `idLit` carry no `constructor` attribute and appear in no no-confusion axiom.
module_snapshot!(
    labelled_token_productions_contribute_only_top_to_no_junk,
    r#"
        module MAIN
          syntax Str ::= r"[a-z]+" [token, symbol(strLit)]
          syntax Str ::= r"[A-Z]+" [token, symbol(idLit)]
          syntax Exp ::= "wrap(" Str ")" [symbol(wrap)]
        endmodule
    "#,
    "MAIN"
);

module_snapshot!(
    labelled_token_productions_contribute_only_top_to_no_junk_in_reverse_order,
    r#"
        module MAIN
          syntax Str ::= r"[A-Z]+" [token, symbol(idLit)]
          syntax Str ::= r"[a-z]+" [token, symbol(strLit)]
          syntax Exp ::= "wrap(" Str ")" [symbol(wrap)]
        endmodule
    "#,
    "MAIN"
);

/// The printed axioms of the semantic module whose top pattern is a disjunction over `sort`:
/// the sort's no-junk axiom.
///
/// The selection ignores whitespace, so an axiom the printer breaks across lines is selected too.
fn no_junk_axioms_of(source: &str, sort: &str) -> Vec<String> {
    let modules = module_to_kore(&rules(source, "MAIN"), "MAIN").expect("KORE modules should emit");
    let printer = Printer::pretty(100);
    let prefix = format!(r"axiom{{}}\or{{{sort}}}(");
    modules
        .semantics
        .sentences
        .iter()
        .filter(|sentence| matches!(sentence, Sentence::Axiom { .. }))
        .map(|sentence| printer.print_sentence(sentence))
        .filter(|printed| {
            printed
                .split_whitespace()
                .collect::<String>()
                .starts_with(&prefix)
        })
        .collect()
}

/// A variable written as the whole content of `<workers>`, whose one child is the
/// `multiplicity="*"` cell `<worker>`, stands for the bag of workers: the left side matches any
/// number of workers, and `total(W)` reads all of them: the rule holds `W` at `WorkerCellMap` in
/// the cell and in the function's argument alike. A variable written at the cell sort
/// `WorkerCell` stands for one worker. Two collection terms written side by side outside a cell
/// body are still the collection's concatenation: the relation that lets `W` be a collection is
/// for variables alone, not one by which a collection term is a group of cells there.
#[test]
fn a_variable_that_is_the_content_of_a_cell_collection_parent_is_the_collection() {
    let source = indoc! {r#"
        module WORKERS
          imports INT
          syntax KItem ::= "go" | "go1" | "go2"
          configuration <T> <k> $PGM:K </k> <m> 0 </m>
              <workers> <worker multiplicity="*" type="Map"> <wid> 0 </wid> <cnt> 0 </cnt> </worker> </workers> </T>
          syntax WorkerCellMap
          syntax Int ::= total(WorkerCellMap) [function, total]
          rule total(.WorkerCellMap) => 0
          rule total(<worker> <wid> _ </wid> <cnt> C </cnt> </worker> W) => C +Int total(W)
          rule [inferred]: <k> go => .K ... </k> <m> _ => total(W) </m> <workers> W </workers>
          rule [one]: <k> go1 => .K ... </k> <m> _ => total(W) </m> <workers> W:WorkerCell </workers>
          syntax WorkerCellMap ::= mk(Int) [function]
          rule mk(I) => WorkerCellMapItem(<wid> I </wid>, <worker> <wid> I </wid> <cnt> 0 </cnt> </worker>)
          rule [pair]: <k> go2 => mk(0) mk(1) ... </k>
        endmodule
    "#};
    let definition = compiled_probe(source, "WORKERS");
    let printer = Printer::compact();
    let printed = |label: &str| {
        printer
            .print_pattern(labelled_axiom(&definition, label))
            .split_whitespace()
            .collect::<String>()
    };
    let inferred = printed("WORKERS.inferred");
    for expected in [
        "Lbl'-LT-'workers'-GT-'{}(VarW:SortWorkerCellMap{})",
        "Lbltotal'LParUndsRParUnds'WORKERS'Unds'Int'Unds'WorkerCellMap{}(VarW:SortWorkerCellMap{})",
    ] {
        assert!(
            inferred.contains(expected),
            "WORKERS.inferred lacks {expected}: {inferred}"
        );
    }
    assert!(
        !inferred.contains("VarW:SortWorkerCell{}"),
        "WORKERS.inferred reads W as one worker: {inferred}"
    );
    let one = printed("WORKERS.one");
    assert!(
        one.contains("LblWorkerCellMapItem{}(")
            && one.contains("VarW:SortWorkerCell{}")
            && !one.contains("VarW:SortWorkerCellMap{}"),
        "WORKERS.one should read W as one worker: {one}"
    );
    let pair = printed("WORKERS.pair");
    assert!(
        pair.contains("Lbl'Unds'WorkerCellMap'Unds'{}(Lblmk"),
        "WORKERS.pair should concatenate the two maps: {pair}"
    );
}

/// In a `type="List"` collection, a variable at the list sort is a part of the list, not one
/// item of it: the whole list, or the instances after a written item. Beside the frame `...` it
/// is a second part, and the rule does not state how the two divide the instances, so it is
/// rejected as a `Bag` variable there is.
#[test]
fn a_variable_at_a_cell_list_sort_is_a_part_of_the_list() {
    let source = |rule: &str| {
        format!(
            r#"
            module FRAMES
              imports INT
              syntax KItem ::= "go"
              configuration <T> <k> $PGM:K </k> <m> 0 </m>
                  <stack> <fr multiplicity="*" type="List"> <v> 0 </v> </fr> </stack> </T>
              syntax FrCellList
              syntax Int ::= len(FrCellList) [function, total]
              rule len(.FrCellList) => 0
              rule len(<fr> _ </fr> F) => 1 +Int len(F)
              rule [probe]: <k> go => .K ... </k> <m> _ => len(F) </m> {rule}
            endmodule
            "#
        )
    };
    let printer = Printer::compact();
    for (rule, stack) in [
        (
            "<stack> F </stack>",
            "Lbl'-LT-'stack'-GT-'{}(VarF:SortFrCellList{})",
        ),
        (
            "<stack> <fr> <v> 1 </v> </fr> F </stack>",
            "Lbl'-LT-'stack'-GT-'{}(Lbl'Unds'FrCellList'Unds'{}(LblFrCellListItem{}(Lbl'-LT-'fr'-GT-'{}(Lbl'-LT-'v'-GT-'{}(\\dv{SortInt{}}(\"1\")))),VarF:SortFrCellList{}))",
        ),
    ] {
        let definition = compiled_probe(&source(rule), "FRAMES");
        let printed = printer
            .print_pattern(labelled_axiom(&definition, "FRAMES.probe"))
            .split_whitespace()
            .collect::<String>();
        for expected in [
            stack,
            "Lbllen'LParUndsRParUnds'FRAMES'Unds'Int'Unds'FrCellList{}(VarF:SortFrCellList{})",
        ] {
            assert!(
                printed.contains(expected),
                "{rule} lacks {expected}: {printed}"
            );
        }
    }
    let rule = "<stack> F ... </stack>";
    let Err(error) = compile_probe(&source(rule), "FRAMES") else {
        panic!("{rule} should be rejected");
    };
    assert!(
        format!("{error:?}").contains("is written with `F` and `...` among the items"),
        "{rule}: {error:?}"
    );
}

#[test]
fn a_cell_map_key_projection_emits_totality_only_for_a_sole_cell_generator() {
    for (schema, expected_attributes, expected_functional_axioms) in [
        (
            "syntax {S} S ::= wrap(S) [symbol(wrap)]",
            "[function{}()]",
            0,
        ),
        ("", "[function{}(), functional{}(), total{}()]", 1),
    ] {
        let source = format!(
            r#"
            module MAIN
              syntax Int ::= r"[0-9]+" [token]
              {schema}
              configuration <items> <item multiplicity="*" type="Map"> <id> 0 </id> </item> </items>
              syntax K
              syntax Map
            endmodule
            "#
        );
        let mut resolver = |_: &str, required: &str| Err(format!("unexpected require {required}"));
        let loaded = outer::load(
            outer::ResolvedSource::new("cell-map.k", &source),
            "MAIN",
            &mut resolver,
        )
        .expect("cell-map configuration should load and expand");
        let definition = k_rust::kompile::generate_sort_predicate_syntax(&loaded.into_definition())
            .expect("sort predicate syntax should generate");
        let definition = k_rust::kompile::generate_sort_projections(&definition)
            .expect("cell-map key totality should be judged");
        let definition = k_rust::kompile::concretize_cells(&definition)
            .expect("generated cell rules should have their declared arities");
        let definition = k_rust::kompile::subsort_kitem(&definition)
            .expect("generated projections should have their KItem subsort paths");
        let modules = module_to_kore(&definition, "MAIN").expect("KORE modules should emit");
        let printer = Printer::compact();
        let declaration = modules
            .semantics
            .sentences
            .iter()
            .find(|sentence| {
                matches!(sentence, Sentence::SymbolDeclaration { symbol, .. }
                    if symbol.name == "LblItemCellMapKey")
            })
            .expect("cell-map key symbol should be declared");
        let expected = format!(
            "symbol LblItemCellMapKey{{}}(SortItemCell{{}}) : SortIdCell{{}} {expected_attributes}"
        );
        assert_eq!(
            printer
                .print_sentence(declaration)
                .split_whitespace()
                .collect::<String>(),
            expected.split_whitespace().collect::<String>(),
            "schema {schema:?}",
        );
        let functional_axioms = modules
            .semantics
            .sentences
            .iter()
            .filter(|sentence| {
                let Sentence::Axiom { attributes, .. } = sentence else {
                    return false;
                };
                attributes.0.iter().any(|attribute| {
                    matches!(attribute, Pattern::Application { symbol, .. }
                        if symbol.name == "functional")
                }) && printer
                    .print_sentence(sentence)
                    .contains("LblItemCellMapKey{}(")
            })
            .count();
        assert_eq!(
            functional_axioms, expected_functional_axioms,
            "schema {schema:?}"
        );
    }
}

#[test]
fn a_sort_polymorphic_generator_is_listed_after_the_sorts_own_generators() {
    let source = indoc! {r#"
        module MAIN
          syntax Foo ::= "g" [symbol(g)]
          syntax {S} S ::= wrap(S) [symbol(wrap)]
        endmodule
    "#};
    let axioms = no_junk_axioms_of(source, "SortFoo{}")
        .into_iter()
        .map(|axiom| axiom.split_whitespace().collect::<String>())
        .collect::<Vec<_>>();
    assert_eq!(
        axioms,
        vec![concat!(
            r"axiom{}\or{SortFoo{}}(Lblg{}(),",
            r"\exists{SortFoo{}}(X0:SortFoo{},Lblwrap{SortFoo{}}(X0:SortFoo{})),",
            r"\bottom{SortFoo{}}())[constructor{}()]",
        )]
    );
}

#[test]
fn a_polymorphic_result_parameter_named_like_a_sort_has_no_disjointness_pairing() {
    let source = indoc! {r#"
        module MAIN
          syntax Foo ::= "g" [symbol(g)]
          syntax {Foo} Foo ::= w(Foo) [symbol(w)]
        endmodule
    "#};
    let modules = module_to_kore(&rules(source, "MAIN"), "MAIN").expect("KORE modules should emit");
    let printer = Printer::compact();
    let disjoint_pairs = modules
        .semantics
        .sentences
        .iter()
        .filter(|sentence| matches!(sentence, Sentence::Axiom { .. }))
        .map(|sentence| printer.print_sentence(sentence))
        .filter(|axiom| {
            axiom.contains(r"\not") && axiom.contains("Lblg{") && axiom.contains("Lblw{")
        })
        .collect::<Vec<_>>();
    assert_eq!(disjoint_pairs, Vec::<String>::new());
    let axioms = no_junk_axioms_of(source, "SortFoo{}")
        .into_iter()
        .map(|axiom| axiom.split_whitespace().collect::<String>())
        .collect::<Vec<_>>();
    assert_eq!(
        axioms,
        vec![concat!(
            r"axiom{}\or{SortFoo{}}(Lblg{}(),",
            r"\exists{SortFoo{}}(X0:SortFoo{},Lblw{SortFoo{}}(X0:SortFoo{})),",
            r"\bottom{SortFoo{}}())[constructor{}()]",
        )]
    );
}

#[test]
fn token_productions_contribute_only_top_to_no_junk_in_any_order() {
    // Property: a token production parses to domain values, which no symbol generates, so no
    // no-junk axiom lists a token production's symbol, and the axiom of a sort does not depend
    // on the order of its token productions.
    let lower_first = indoc! {r#"
        module MAIN
          syntax Str ::= r"[a-z]+" [token, symbol(strLit)]
          syntax Str ::= r"[A-Z]+" [token, symbol(idLit)]
          syntax Str ::= r"[0-9]+" [token]
          syntax Exp ::= "wrap(" Str ")" [symbol(wrap)]
        endmodule
    "#};
    let upper_first = indoc! {r#"
        module MAIN
          syntax Str ::= r"[0-9]+" [token]
          syntax Str ::= r"[A-Z]+" [token, symbol(idLit)]
          syntax Str ::= r"[a-z]+" [token, symbol(strLit)]
          syntax Exp ::= "wrap(" Str ")" [symbol(wrap)]
        endmodule
    "#};
    let expected = vec![
        r"axiom{} \or{SortStr{}}(\top{SortStr{}}(), \bottom{SortStr{}}()) [constructor{}()]"
            .to_owned(),
    ];
    assert_eq!(no_junk_axioms_of(lower_first, "SortStr{}"), expected);
    assert_eq!(no_junk_axioms_of(upper_first, "SortStr{}"), expected);
}

#[test]
fn a_sort_with_a_generator_leaving_a_sort_parameter_free_gets_no_no_junk_axiom() {
    // Property: `pick{W}` is a value of `Foo` for every sort `W`, so no finite disjunction lists
    // `Foo`'s values and `Foo` gets no no-junk axiom, whether `W` occurs in an argument or nowhere;
    // `Bar`, whose generator is closed, keeps its axiom.
    let open = indoc! {r#"
        module MAIN
          syntax {W} MInt{W} [hook(MINT.MInt)]
          syntax Bar ::= "b" [symbol(b)]
          syntax {W} Foo ::= pick(MInt{W}, Bar) [symbol(pick)]
          syntax Foo ::= "g" [symbol(g)]
        endmodule
    "#};
    let phantom = indoc! {r#"
        module MAIN
          syntax {W} MInt{W} [hook(MINT.MInt)]
          syntax Bar ::= "b" [symbol(b)]
          syntax {W} Foo ::= pick(Bar) [symbol(pick)]
          syntax Foo ::= "g" [symbol(g)]
        endmodule
    "#};
    let bar = vec![
        r"axiom{} \or{SortBar{}}(Lblb{}(), \bottom{SortBar{}}()) [constructor{}()]".to_owned(),
    ];
    for source in [open, phantom] {
        assert_eq!(
            no_junk_axioms_of(source, "SortFoo{}"),
            Vec::<String>::new(),
            "{source}"
        );
        assert_eq!(no_junk_axioms_of(source, "SortBar{}"), bar, "{source}");
    }
}

#[test]
fn rejects_non_binary_associative_productions() {
    let source = indoc! {r#"
        module MAIN
          syntax Exp ::= "single(" Exp ")" [assoc, symbol(single)]
        endmodule
    "#};
    let error = module_to_kore(&rules(source, "MAIN"), "MAIN").unwrap_err();
    assert_eq!(
        error.to_string(),
        "cannot emit assoc axiom for production #0: expected arity 2, found 1"
    );
}

#[test]
fn rejects_ill_sorted_associative_productions() {
    let source = indoc! {r#"
        module MAIN
          syntax Small ::= "mix(" Small "," Large ")" [assoc, symbol(mix)]
          syntax Large
        endmodule
    "#};
    let error = module_to_kore(&rules(source, "MAIN"), "MAIN").unwrap_err();
    assert_eq!(
        error.to_string(),
        "cannot emit assoc axiom for production #0: the result sort must be a subsort of both argument sorts"
    );
}

#[test]
fn rejects_ill_sorted_idempotent_productions() {
    let source = indoc! {r#"
        module MAIN
          syntax Small ::= "merge(" Small "," Large ")" [idem, symbol(merge)]
          syntax Large
        endmodule
    "#};
    let error = module_to_kore(&rules(source, "MAIN"), "MAIN").unwrap_err();
    assert_eq!(
        error.to_string(),
        "cannot emit idem axiom for production #0: the result and both argument sorts must be equal"
    );
}

#[test]
fn rejects_non_binary_commutative_productions() {
    let source = indoc! {r#"
        module MAIN
          syntax Exp ::= "single(" Exp ")" [comm, symbol(single)]
        endmodule
    "#};
    let error = module_to_kore(&rules(source, "MAIN"), "MAIN").unwrap_err();
    assert_eq!(
        error.to_string(),
        "cannot emit comm axiom for production #0: expected arity 2, found 1"
    );
}

#[test]
fn rejects_ill_sorted_commutative_productions() {
    let source = indoc! {r#"
        module MAIN
          syntax Small ::= "mix(" Small "," Large ")" [comm, symbol(mix)]
          syntax Large
        endmodule
    "#};
    let error = module_to_kore(&rules(source, "MAIN"), "MAIN").unwrap_err();
    assert_eq!(
        error.to_string(),
        "cannot emit comm axiom for production #0: both argument sorts must be equal"
    );
}

#[test]
fn rejects_injective_algebraic_productions() {
    for attribute in ["assoc", "comm", "idem"] {
        for function in ["", "function, "] {
            let source = format!(
                r#"
                module MAIN
                  syntax Exp ::= Exp "mix" Exp [{function}{attribute}, injective, symbol(mix)]
                endmodule
                "#
            );
            let error = module_to_kore(&rules(&source, "MAIN"), "MAIN").unwrap_err();
            assert_eq!(
                error.to_string(),
                format!(
                    "cannot emit {attribute} axiom for production #0: injective contradicts the {attribute} axiom, which identifies applications with different arguments"
                ),
                "{source}"
            );
        }
    }
}

#[test]
fn rejects_non_binary_function_units() {
    let source = indoc! {r#"
        module MAIN
          syntax Exp ::= ".Exp" [function, symbol(.Exp)]
          syntax Exp ::= "wrap(" Exp ")" [function, symbol(wrap), unit(.Exp)]
        endmodule
    "#};
    let error = module_to_kore(&rules(source, "MAIN"), "MAIN").unwrap_err();
    assert_eq!(
        error.to_string(),
        "cannot emit unit axiom for production #1: expected arity 2, found 1"
    );
}

#[test]
fn rejects_ill_sorted_function_units() {
    let source = indoc! {r#"
        module MAIN
          syntax Small ::= ".Small" [function, symbol(.Small)]
          syntax Small ::= Small "join" Large
            [function, symbol(join), unit(.Small)]
          syntax Large
        endmodule
    "#};
    let error = module_to_kore(&rules(source, "MAIN"), "MAIN").unwrap_err();
    assert_eq!(
        error.to_string(),
        "cannot emit unit axiom for production #1: the result and both argument sorts must be equal"
    );
}

#[test]
fn rejects_non_top_cell_semantic_rules() {
    let source = indoc! {r#"
        module MAIN
          syntax Int ::= r"[0-9]+" [token]
          rule 0 => 1
        endmodule
    "#};
    let error = module_to_kore(&rules(source, "MAIN"), "MAIN").unwrap_err();
    assert_eq!(
        error.to_string(),
        "ordinary semantic rules must rewrite GeneratedTopCell, found Int in rule #token(\"0\",\"Int\")=>#token(\"1\",\"Int\")"
    );
}

#[test]
fn rejects_existential_variables_in_equations() {
    let source = indoc! {r#"
        module MAIN
          syntax Int ::= r"[0-9]+" [token]
          syntax Exp ::= Int
          syntax Exp ::= "inc(" Exp ")" [function, symbol(inc)]
          rule inc(X:Exp) => ?Y:Exp
        endmodule
    "#};
    let error = module_to_kore(&rules(source, "MAIN"), "MAIN").unwrap_err();
    assert_eq!(
        error.to_string(),
        "cannot encode equations with existential variables: ?Y"
    );
}

declaration_snapshot!(
    emits_visible_imported_declarations_in_declaration_order,
    r#"
        module BASE
          syntax Atom ::= "atom" [symbol(atom)]
        endmodule

        module MAIN
          imports BASE
          syntax Result ::= "wrap" Atom [symbol(wrap)]
          syntax Result ::= "done" [symbol(done)]
        endmodule
    "#,
    "MAIN"
);

#[test]
fn rebases_imported_rule_productions_into_the_target_module_catalog() {
    let source = indoc! {r#"
        module BASE
          syntax Int ::= r"[0-9]+" [token]
          syntax GeneratedTopCell ::= "<top>" Int "</top>" [symbol(top)]
          rule <top> 0 </top> => <top> 1 </top>
        endmodule

        module MAIN
          imports BASE
          syntax Extra ::= "extra" [symbol(extra)]
        endmodule
    "#};
    let modules = module_to_kore(&rules(source, "MAIN"), "MAIN")
        .expect("imported rule metadata should rebase before KORE emission");
    let semantics = Printer::pretty(100).print_module(&modules.semantics);

    assert_eq!(
        parse_module(&semantics).expect("semantic module should reparse"),
        modules.semantics
    );
    assert!(
        semantics.contains("Lbltop") && semantics.contains("\\rewrites"),
        "the imported rewrite should be emitted: {semantics}"
    );
}

declaration_snapshot!(
    emits_parametric_declarations,
    r#"
        module MAIN
          syntax {S} Box{S}
          syntax {S} Box{S} ::= "box(" S ")" [symbol(box)]
        endmodule
    "#,
    "MAIN"
);

declaration_snapshot!(
    derives_hooked_collection_sort_attributes,
    r#"
        module MAIN
          syntax Map [hook(MAP.Map)]
          syntax MapItem
          syntax MapItem ::= "item" [symbol(MapItem)]
          syntax Map ::= ".Map" [function, hook(MAP.unit), symbol(.Map), total]
          syntax Map ::= Map Map [element(MapItem), symbol(_Map_), unit(.Map)]
        endmodule
    "#,
    "MAIN"
);

#[test]
fn backend_dispatched_namespaces_are_emitted_as_real_hooks() {
    #[derive(Deserialize)]
    struct Manifest {
        backend_namespaces: Vec<String>,
    }

    let manifest: Manifest = toml::from_str(include_str!("../fixtures/hook-capabilities.toml"))
        .expect("hook capability manifest must be valid TOML");
    let mut source = "module MAIN\n  syntax Value\n".to_owned();
    for (index, namespace) in manifest.backend_namespaces.iter().enumerate() {
        source.push_str(&format!(
            "  syntax Value ::= \"probe{index}\" [function, hook({namespace}.probe), symbol(probe{index})]\n"
        ));
    }
    source.push_str("endmodule\n");
    let declarations = declaration_modules(&lowered(&source, "MAIN"), "MAIN").unwrap();

    for module in [&declarations.semantics, &declarations.syntax] {
        for (index, namespace) in manifest.backend_namespaces.iter().enumerate() {
            let label = format!("probe{index}");
            let hook = format!("{namespace}.probe");
            let symbol = encode_kore_label(&Label::new(&label));
            let (hooked, attributes) = module
                .sentences
                .iter()
                .find_map(|sentence| match sentence {
                    Sentence::SymbolDeclaration {
                        hooked,
                        symbol: declared,
                        attributes,
                        ..
                    } if declared == &symbol => Some((*hooked, attributes)),
                    _ => None,
                })
                .unwrap_or_else(|| panic!("missing declaration for {label}"));
            assert!(hooked, "{hook} was emitted as an ordinary symbol");
            assert!(
                attributes.0.iter().any(|attribute| matches!(
                    attribute,
                    Pattern::Application { symbol, arguments }
                        if symbol.name == "hook"
                            && arguments == &[Pattern::String(hook.clone().into())]
                )),
                "{label} dropped hook({hook})"
            );
        }
    }
}

#[test]
fn plugin_hook_namespaces_are_hooked_only_when_admitted() {
    let source = indoc! {r#"
        module MAIN
          syntax Bytes
          syntax String
          syntax String ::= "keccak(" Bytes ")"
            [function, hook(KRYPTO.keccak256), symbol(keccak)]
          syntax Bytes ::= "concat(" Bytes "," Bytes ")"
            [function, hook(BYTES.concat), symbol(concat)]
        endmodule
    "#};
    let resolved = ResolvedDefinition::resolve(&lowered(source, "MAIN")).unwrap();
    let hooked = |namespaces: &[&str], label: &str| {
        let namespaces = namespaces
            .iter()
            .map(|namespace| (*namespace).to_owned())
            .collect::<Vec<_>>();
        let declarations =
            declaration_modules_from_resolved_with_options(&resolved, "MAIN", &namespaces).unwrap();
        let symbol = encode_kore_label(&Label::new(label));
        [&declarations.semantics, &declarations.syntax].map(|module| {
            module
                .sentences
                .iter()
                .find_map(|sentence| match sentence {
                    Sentence::SymbolDeclaration {
                        hooked,
                        symbol: declared,
                        attributes,
                        ..
                    } if declared == &symbol => Some((
                        *hooked,
                        attributes.0.iter().any(|attribute| {
                            matches!(
                                attribute,
                                Pattern::Application { symbol, .. } if symbol.name == "hook"
                            )
                        }),
                    )),
                    _ => None,
                })
                .unwrap_or_else(|| panic!("missing declaration for {label}"))
        })
    };

    // K's builtin hook namespaces are hooked regardless of the plugin allow-list.
    assert_eq!(hooked(&[], "concat"), [(true, true), (true, true)]);
    // A plugin namespace is an ordinary symbol until `--hook-namespaces` admits it.
    assert_eq!(hooked(&[], "keccak"), [(false, false), (false, false)]);
    assert_eq!(hooked(&["KRYPTO"], "keccak"), [(true, true), (true, true)]);
    assert_eq!(
        hooked(&["HASH"], "keccak"),
        [(false, false), (false, false)]
    );
}

#[test]
fn out_of_catalog_hook_namespaces_are_not_emitted_as_hooked_symbols() {
    let source = indoc! {r#"
        module MAIN
          syntax Value
          syntax Value ::= "probe"
            [function, hook(NOTANAMESPACE.probe), symbol(probe)]
        endmodule
    "#};
    let declarations = declaration_modules(&lowered(source, "MAIN"), "MAIN").unwrap();
    let symbol = encode_kore_label(&Label::new("probe"));

    for module in [&declarations.semantics, &declarations.syntax] {
        let (hooked, attributes) = module
            .sentences
            .iter()
            .find_map(|sentence| match sentence {
                Sentence::SymbolDeclaration {
                    hooked,
                    symbol: declared,
                    attributes,
                    ..
                } if declared == &symbol => Some((*hooked, attributes)),
                _ => None,
            })
            .expect("missing probe declaration");
        assert!(!hooked, "unknown hook namespace emitted as hooked-symbol");
        assert!(
            !attributes.0.iter().any(|attribute| matches!(
                attribute,
                Pattern::Application { symbol, .. } if symbol.name == "hook"
            )),
            "unknown hook attribute survived ordinary-symbol emission"
        );
    }
}

#[test]
fn encodes_labels_and_parametric_sorts() {
    assert_eq!(
        encode_kore_label(&kast::Label::new("inj")).to_string(),
        "inj{}"
    );
    let label = kast::Label::with_parameters("box(_)", vec![kast::Sort::new("S")]);
    assert_eq!(
        encode_kore_label(&label).to_string(),
        "Lblbox'LParUndsRPar'{SortS{}}"
    );
    let sort = kast::Sort::with_parameters(
        "Map",
        vec![kast::Sort::new("Key"), kast::Sort::new("Value")],
    );
    assert_eq!(
        encode_kore_sort(&sort).to_string(),
        "SortMap{SortKey{}, SortValue{}}"
    );
}

#[test]
fn round_trips_compiler_produced_kore_identifiers() {
    let names = [
        "plain-ASCII9",
        "éα",
        "😀",
        "_é+😀z",
        "\0\n\u{7f}",
        "module",
        "endmodule",
        "sort",
        "hooked-sort",
        "symbol",
        "hooked-symbol",
        "alias",
        "axiom",
    ];

    for name in names {
        let label = Label::new(name);
        let pattern = Pattern::Application {
            symbol: encode_kore_label(&label),
            arguments: Vec::new(),
        };
        assert_eq!(
            convert(&pattern).expect("compiler-produced label should convert"),
            kast::Term::Apply {
                label,
                arguments: Vec::new(),
            },
            "label {name:?}",
        );
    }
}

#[test]
fn round_trips_compiler_produced_kore_sort_identifiers() {
    let sort = kast::Sort::with_parameters(
        "é😀_",
        vec![
            kast::Sort::new("module"),
            kast::Sort::with_parameters("#Foo", vec![kast::Sort::new("α")]),
        ],
    );
    assert_eq!(
        convert_sort(&encode_kore_sort(&sort)).expect("compiler-produced sort should convert"),
        sort,
    );
}

#[test]
fn round_trips_variables_through_the_public_term_converters() {
    let definition = lowered("module MAIN\n  syntax #Foo\nendmodule", "MAIN");
    let resolved = ResolvedDefinition::resolve(&definition).expect("definition should resolve");
    let converter = TermConverter::new(&resolved, "MAIN").expect("converter should build");

    for name in ["Vé😀_", "@module"] {
        let variable = kast::Term::Variable {
            name: name.into(),
            sort: Some(kast::Sort::new("#Foo")),
        };
        let pattern = converter
            .convert(&variable)
            .expect("variable should convert to KORE");
        assert_eq!(
            convert(&pattern).expect("compiler-produced variable should convert to KAST"),
            variable,
            "variable {name:?}",
        );
    }
}

#[test]
fn parsed_hash_sort_round_trips_through_kore() {
    let definition = lowered(
        r#"
module MAIN
  syntax #Foo
endmodule
"#,
        "MAIN",
    );
    let source_sort = definition
        .main_module()
        .expect("main module should exist")
        .local_sentences
        .iter()
        .find_map(|sentence| match &**sentence {
            k_rust::definition::Sentence::SyntaxSort { sort, .. } if sort.name == "#Foo" => {
                Some(sort)
            }
            _ => None,
        })
        .expect("parsed #Foo declaration should lower");
    let encoded = encode_kore_sort(source_sort);
    assert_eq!(encoded.to_string(), "Sort'Hash'Foo{}");
    assert_eq!(
        convert_sort(&encoded).expect("parsed source sort should convert from KORE"),
        *source_sort,
    );
}

#[test]
fn decoded_sort_names_drive_hook_lookup() {
    let sort = kast::Sort::new("#String");
    let pattern = Pattern::DomainValue {
        sort: encode_kore_sort(&sort),
        value: "line\n".into(),
    };
    let hooks = std::collections::HashMap::from([("#String".into(), "STRING.String".into())]);
    assert_eq!(
        Converter::new(&hooks)
            .convert(&pattern)
            .expect("encoded hooked sort should convert"),
        kast::Term::Token {
            token: "\"line\\n\"".into(),
            sort,
        },
    );
}

#[test]
fn rejects_malformed_utf16_in_kore_identifiers() {
    for name in ["Lbl'd83d'", "Lbl'de00'", "Lbl'd83dSpce'"] {
        let pattern = Pattern::Application {
            symbol: k_rust::kore::ast::Symbol {
                name: name.into(),
                sort_parameters: Vec::new(),
            },
            arguments: Vec::new(),
        };
        let error = convert(&pattern).expect_err("malformed UTF-16 should be rejected");
        assert!(
            error.to_string().contains("invalid UTF-16"),
            "unexpected error for {name:?}: {error}",
        );
    }
}

/// A specification module emits every claim visible from it that the definition module does
/// not already contain, not only its local claims.
#[cfg(feature = "z3-inference")]
#[test]
fn emits_claims_imported_into_the_specification_module() {
    let source = indoc!(
        r#"
        module DEF
          syntax State ::= "a" [symbol(a)]
                         | "b" [symbol(b)]
          configuration <k> $PGM:State </k>
          rule <k> a => b </k>
        endmodule

        module LEMMAS
          imports DEF
          claim [reach]: <k> a => b </k>
        endmodule

        module SPEC
          imports LEMMAS
        endmodule
        "#
    );
    let prelude = embedded("prelude.md").expect("embedded prelude should exist");
    let mut resolver = |_: &str, required: &str| {
        embedded(required).ok_or_else(|| format!("unexpected require {required}"))
    };
    let loaded = load_with_options(
        ResolvedSource::new("spec.k", source),
        "SPEC",
        &mut resolver,
        &LoadOptions {
            implicit_sources: vec![prelude],
            excluded_module_attributes: vec![
                CompilationBackend::Rust.excluded_module_attribute().into(),
            ],
            ..LoadOptions::default()
        },
    )
    .expect("two-module specification should load");
    let artifacts = compile_loaded_definition(
        &loaded,
        CompileOptions {
            default_claims_to_all_path: true,
            check_mode: CheckMode::Proof {
                definition_module: "DEF".into(),
            },
            ..CompileOptions::default()
        },
    )
    .expect("two-module specification should compile");
    let definition =
        parse_definition(&artifacts.definition_kore).expect("emitted KORE should parse");

    let spec = definition
        .modules
        .iter()
        .find(|module| module.name == "SPEC")
        .expect("the specification module should be emitted");
    let claim_labels = spec
        .sentences
        .iter()
        .filter_map(|sentence| {
            let Sentence::Claim { attributes, .. } = sentence else {
                return None;
            };
            attributes.0.iter().find_map(|attribute| match attribute {
                Pattern::Application { symbol, arguments } if symbol.name == "label" => {
                    let [Pattern::String(label)] = arguments.as_slice() else {
                        return None;
                    };
                    Some(label.clone())
                }
                _ => None,
            })
        })
        .collect::<Vec<_>>();
    assert_eq!(claim_labels, ["LEMMAS.reach"]);
}

/// A source claim over a definition whose rules instantiate `!` variables says nothing about the
/// generated counter: the emitted claim rewrites an arbitrary initial counter to an existential
/// final one, so the claim gains one universal and one more leading `\exists`.
#[cfg(feature = "z3-inference")]
#[test]
fn claims_rewrite_the_generated_counter_to_an_existential() {
    let source = indoc!(
        r#"
        module DEF
          imports INT
          syntax State ::= "start" [symbol(start)]
                         | st(Int) [symbol(st)]
          configuration <k> $PGM:State </k>
          rule <k> start => st(!N:Int) </k>
        endmodule

        module SPEC
          imports DEF
          claim [fresh-value]: <k> start => st(?B:Int) </k>
        endmodule
        "#
    );
    let prelude = embedded("prelude.md").expect("embedded prelude should exist");
    let mut resolver = |_: &str, required: &str| {
        embedded(required).ok_or_else(|| format!("unexpected require {required}"))
    };
    let loaded = load_with_options(
        ResolvedSource::new("spec.k", source),
        "SPEC",
        &mut resolver,
        &LoadOptions {
            implicit_sources: vec![prelude],
            excluded_module_attributes: vec![
                CompilationBackend::Rust.excluded_module_attribute().into(),
            ],
            ..LoadOptions::default()
        },
    )
    .expect("specification should load");
    let artifacts = compile_loaded_definition(
        &loaded,
        CompileOptions {
            check_mode: CheckMode::Proof {
                definition_module: "DEF".into(),
            },
            ..CompileOptions::default()
        },
    )
    .expect("specification should compile");
    let definition =
        parse_definition(&artifacts.definition_kore).expect("emitted KORE should parse");
    let spec = definition
        .modules
        .iter()
        .find(|module| module.name == "SPEC")
        .expect("the specification module should be emitted");
    let printer = Printer::pretty(100);
    let claims = spec
        .sentences
        .iter()
        .filter_map(|sentence| match sentence {
            Sentence::Claim { pattern, .. } => Some(printer.print_pattern(pattern)),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(claims.len(), 1);
    insta::assert_snapshot!(claims[0]);
}

/// Compile `source` for the Rust backend with the embedded prelude.
fn compile_for_backend(
    source: &str,
    module: &str,
) -> Result<k_rust::kompile::CompiledKoreArtifacts, k_rust::kompile::CompileError> {
    let mut resolver = |_: &str, required: &str| {
        k_rust::builtin::embedded(required).ok_or_else(|| format!("unexpected require {required}"))
    };
    let loaded = outer::load_with_options(
        outer::ResolvedSource::new("backend-admission.k", source),
        module,
        &mut resolver,
        &outer::LoadOptions {
            implicit_sources: vec![k_rust::builtin::embedded("prelude.md").unwrap()],
            excluded_module_attributes: vec![
                k_rust::kompile::CompilationBackend::Rust
                    .excluded_module_attribute()
                    .into(),
            ],
            ..outer::LoadOptions::default()
        },
    )
    .expect("probe should load");
    k_rust::kompile::compile_loaded_definition(&loaded, k_rust::kompile::CompileOptions::default())
}

/// Compile `source` and load both emitted definitions into the backend; the artefacts are
/// returned for a test that also inspects what was emitted.
fn assert_compiles_and_loads(source: &str, module: &str) -> k_rust::kompile::CompiledKoreArtifacts {
    let artifacts = compile_for_backend(source, module)
        .unwrap_or_else(|error| panic!("{source} should compile: {error:?}"));
    for kore in [
        &artifacts.definition_kore,
        &artifacts.syntax_definition_kore,
    ] {
        let definition = parse_definition(kore).unwrap();
        k_rust_backend::definition::BackendDefinition::internalize(&definition, module)
            .unwrap_or_else(|error| panic!("{source} should load in the backend: {error:?}"));
    }
    artifacts
}

/// The single error diagnostic compiling `source` reports, as (line, message).
fn compile_error(source: &str, module: &str) -> (u32, String) {
    let error = compile_for_backend(source, module).expect_err("probe should be rejected");
    let errors = error
        .diagnostics
        .iter()
        .filter(|diagnostic| diagnostic.severity == k_rust::diagnostic::Severity::Error)
        .collect::<Vec<_>>();
    assert_eq!(errors.len(), 1, "{error:?}");
    let location = errors[0]
        .location
        .unwrap_or_else(|| panic!("the error should be located: {error:?}"));
    (location.start_line, errors[0].message.clone())
}

/// One test per case of a check: `case_tests! { module => check { name: (arguments), ... } }`
/// defines `mod module` with a `#[test] fn name` calling `super::check(arguments)` for each case,
/// so each case runs and is reported on its own, and a filter on `module` selects them all.
/// Items after the cases, such as a test of a case of another shape, go into the module too.
macro_rules! case_tests {
    (
        $module:ident => $check:ident { $($case:ident: ($($argument:expr),* $(,)?),)* }
        $($item:item)*
    ) => {
        mod $module {
            $(
                #[test]
                fn $case() {
                    super::$check($($argument),*);
                }
            )*
            $($item)*
        }
    };
}

/// B4 of the generated-input experiment: a hook names the builtin implementation of a function,
/// so a hooked production that declares a non-function symbol is rejected at the production,
/// before emission writes a declaration the backend cannot interpret.
///
/// `Foo` gets an operator with `attributes`, and the error is reported at line `line`.
fn assert_hooked_operator_is_a_located_error(attributes: &str, line: u32) {
    let operator = if attributes.contains("bracket") {
        r#""(" Foo ")""#
    } else {
        r#"Foo "~" Foo"#
    };
    let source = format!(
        "module MAIN\n  syntax Foo ::= \"a\"\n  syntax Foo ::= {operator} {attributes}\nendmodule\n"
    );
    let (start_line, message) = compile_error(&source, "MAIN");
    assert_eq!(start_line, line, "{attributes}: {message}");
    assert!(
        message.contains("hook(BOOL.and)") && message.contains("not a function"),
        "{attributes}: {message}"
    );
}

case_tests! {
    a_hook_on_a_declared_non_function_symbol_is_a_located_error =>
        assert_hooked_operator_is_a_located_error {
        // The reproducer: a constructor.
        constructor: ("[hook(BOOL.and)]", 3),
        // A macro production.
        macro_production: ("[macro, hook(BOOL.and)]", 3),
        // A labelled bracket, declared in the syntax module.
        labelled_bracket: ("[bracket, symbol(paren), hook(BOOL.and)]", 3),
    }

    /// A labelled token production declares a symbol too.
    #[test]
    fn labelled_token_production() {
        let (start_line, message) = super::compile_error(
            indoc::indoc! {r#"
                module MAIN
                  syntax Tok ::= r"[x-z]+" [token, symbol(tok), hook(BOOL.and)]
                endmodule
            "#},
            "MAIN",
        );
        assert_eq!(start_line, 2, "{message}");
    }
}

/// The hooked productions the backend can interpret, and those emission declares no hooked
/// symbol for, still compile and load: a hooked function, an unlabelled token production naming
/// its lexical hook, a hooked subsort, and a constructor whose hook namespace emission does not
/// name.
#[test]
fn hooks_on_functions_and_on_undeclared_or_unadmitted_productions_compile_and_load() {
    assert_compiles_and_loads(
        indoc! {r#"
            module MAIN
              imports BOOL
              syntax Foo ::= "a" | Foo "~" Foo [function, hook(BOOL.and)]
              syntax Tok ::= r"[x-z]+" [token, hook(BOOL.and)]
              syntax Bar ::= Foo [hook(BOOL.or)]
              syntax Foo ::= Foo "^" Foo [hook(PLUGIN.xor)]
            endmodule
        "#},
        "MAIN",
    );
}

/// A hooked symbol `f : S1 ... Sn -> S` denotes a value of `S` whatever computes it, so a
/// collection hook declared where it gives no value of its result sort is rejected at the
/// production, by the rule the backend applies when it loads a definition: a definition that
/// compiles declares no symbol the backend refuses.
fn assert_collection_hook_misfit_is_a_located_error(declaration: &str, hook: &str, reason: &str) {
    let source = format!(
        "module MAIN\n  imports MAP\n  imports LIST\n  imports INT\n  syntax Stmt\n  syntax Op\n  syntax Op ::= Map\n  {declaration}\nendmodule\n"
    );
    let (start_line, message) = compile_error(&source, "MAIN");
    assert_eq!(start_line, 8, "{message}");
    assert!(
        message.contains(&format!("is hooked to {hook}"))
            && message.contains("denotes no value of its result sort")
            && message.contains(reason),
        "{message}"
    );
}

case_tests! {
    a_collection_hook_that_gives_no_value_of_its_result_sort_is_a_located_error =>
        assert_collection_hook_misfit_is_a_located_error {
        // The generative-compile reproducer: one argument more than a map binding has.
        map_element_arity: (
            "syntax Op ::= bar1(K, Stmt, Map) [function, klabel(s2), hook(MAP.element)]",
            "MAP.element",
            "MAP.element takes 2 arguments, the symbol 3",
        ),
        // A map built at a sort that is no map sort.
        map_element_result: (
            "syntax Op ::= bar1(KItem, KItem) [function, symbol(bar1), hook(MAP.element)]",
            "MAP.element",
            "MAP.element gives a map, but the result sort Op is no map sort",
        ),
        // An element-returning hook: a list's element is a `KItem`, which is no `Int`.
        list_get_result: (
            "syntax Int ::= List \"<\" Int \">\" [function, symbol(at), hook(LIST.get)]",
            "LIST.get",
            "an element of argument 1 of LIST.get, of sort KItem, is the result, but KItem is not Int or a subsort of it",
        ),
        // `choice` gives a key of its map, a `KItem`, which is no `Int`; the declaration is
        // refused although nothing applies it.
        map_choice_result: (
            "syntax Int ::= ichoice(Map) [function, symbol(ichoice), hook(MAP.choice)]",
            "MAP.choice",
            "a key of argument 1 of MAP.choice, of sort KItem, is the result, but KItem is not Int or a subsort of it",
        ),
        // `-Map` gives a map, here declared at a sort that is no map sort.
        map_difference_result: (
            "syntax Int ::= Map \"-I\" Map [function, total, symbol(mdi), hook(MAP.difference)]",
            "MAP.difference",
            "MAP.difference gives a map, but the result sort Int is no map sort",
        ),
        // `-Map` compares its first map's bindings with a second map, so an `Int` there is refused.
        map_difference_second_operand: (
            "syntax Map ::= Map \"-I\" Int [function, total, symbol(mdi), hook(MAP.difference)]",
            "MAP.difference",
            "argument 2 of MAP.difference, of sort Int, is no map sort",
        ),
        // `-Set` likewise compares its first set's elements with a second set.
        set_difference_second_operand: (
            "syntax Set ::= Set \"-I\" Map [function, total, symbol(sdi), hook(SET.difference)]",
            "SET.difference",
            "argument 2 of SET.difference, of sort Map, is no set sort",
        ),
        // `removeAll` removes the bindings whose keys are elements of its second argument, which
        // only a set has, so an `Int` there is refused.
        map_remove_all_second_operand: (
            "syntax Map ::= removeAllI(Map, Int) [function, total, symbol(rai), hook(MAP.removeAll)]",
            "MAP.removeAll",
            "argument 2 of MAP.removeAll, of sort Int, is no set sort",
        ),
        // `choice` of a set gives an element of it, a `KItem`, which is no `Int`.
        set_choice_result: (
            "syntax Int ::= schoice(Set) [function, symbol(schoice), hook(SET.choice)]",
            "SET.choice",
            "an element of argument 1 of SET.choice, of sort KItem, is the result, but KItem is not Int or a subsort of it",
        ),
        // The default of a lookup is a possible result, and a `K` is no `KItem`.
        map_lookup_default: (
            "syntax KItem ::= Map \"<\" KItem \",\" K \">\" [function, symbol(at), hook(MAP.lookupOrDefault)]",
            "MAP.lookupOrDefault",
            "argument 3 of MAP.lookupOrDefault, of sort K, is a possible result, but K is not KItem or a subsort of it",
        ),
        // No injection into `K` is emitted, so a `KItem` is no `K`: an element as a `K` result.
        list_get_k_result: (
            "syntax K ::= List \"<\" Int \">\" [function, symbol(at), hook(LIST.get)]",
            "LIST.get",
            "an element of argument 1 of LIST.get, of sort KItem, is the result, but KItem is not K or a subsort of it",
        ),
        map_lookup_k_result: (
            "syntax K ::= Map \"<\" KItem \">\" [function, symbol(at), hook(MAP.lookup)]",
            "MAP.lookup",
            "a value of argument 1 of MAP.lookup, of sort KItem, is the result, but KItem is not K or a subsort of it",
        ),
        map_lookup_default_k_result: (
            "syntax K ::= Map \"<\" KItem \",\" K \">\" [function, symbol(at), hook(MAP.lookupOrDefault)]",
            "MAP.lookupOrDefault",
            "a value of argument 1 of MAP.lookupOrDefault, of sort KItem, is the result, but KItem is not K or a subsort of it",
        ),
        // A list whose element sort is `K` holds no `Foo` nor `KItem`, for the same reason.
        list_element_into_k_elements: (
            "syntax FL ::= mkf(Foo) [function, symbol(mkf), hook(LIST.element)]\n  syntax Foo\n  syntax FL [hook(LIST.List)]\n  syntax FL ::= FL FL [left, function, total, hook(LIST.concat), symbol(_FL_), assoc, unit(.FL), element(fItem)]\n  syntax FL ::= \".FL\" [function, total, hook(LIST.unit), symbol(.FL)]\n  syntax FL ::= fItem(K) [function, total, hook(LIST.element), symbol(fItem)]",
            "LIST.element",
            "argument 1 of LIST.element, of sort Foo, is an element of the result, but Foo is not K or a subsort of it",
        ),
        map_keys_into_k_elements: (
            "syntax FL ::= kl(Map) [function, symbol(kl), hook(MAP.keys_list)]\n  syntax Foo\n  syntax FL [hook(LIST.List)]\n  syntax FL ::= FL FL [left, function, total, hook(LIST.concat), symbol(_FL_), assoc, unit(.FL), element(fItem)]\n  syntax FL ::= \".FL\" [function, total, hook(LIST.unit), symbol(.FL)]\n  syntax FL ::= fItem(K) [function, total, hook(LIST.element), symbol(fItem)]",
            "MAP.keys_list",
            "a key of argument 1 of MAP.keys_list, of sort KItem, is an element of the result, but KItem is not K or a subsort of it",
        ),
        // Membership, size and inclusion read the items of their collection arguments, which only
        // a collection of the hook's kind has, and give a `Bool` or an `Int`.
        list_in_collection_operand: (
            "syntax Bool ::= KItem \"inI\" Int [function, total, symbol(ini), hook(LIST.in)]",
            "LIST.in",
            "argument 2 of LIST.in, of sort Int, is no list sort",
        ),
        list_size_result: (
            "syntax Bool ::= sizeB(List) [function, total, symbol(sizeb), hook(LIST.size)]",
            "LIST.size",
            "LIST.size gives a value of sort Int, but the result sort Bool is not Int or a sort above it",
        ),
        set_in_collection_operand: (
            "syntax Bool ::= KItem \"inL\" List [function, total, symbol(inl), hook(SET.in)]",
            "SET.in",
            "argument 2 of SET.in, of sort List, is no set sort",
        ),
        set_size_collection_operand: (
            "syntax Int ::= sizeS(Map) [function, total, symbol(sizes), hook(SET.size)]",
            "SET.size",
            "argument 1 of SET.size, of sort Map, is no set sort",
        ),
        set_inclusion_second_operand: (
            "syntax Bool ::= Set \"<=I\" Int [function, total, symbol(sinci), hook(SET.inclusion)]",
            "SET.inclusion",
            "argument 2 of SET.inclusion, of sort Int, is no set sort",
        ),
        map_in_keys_collection_operand: (
            "syntax Bool ::= KItem \"inS\" Set [function, total, symbol(ins), hook(MAP.in_keys)]",
            "MAP.in_keys",
            "argument 2 of MAP.in_keys, of sort Set, is no map sort",
        ),
        map_size_result: (
            "syntax Map ::= sizeM(Map) [function, total, symbol(sizem), hook(MAP.size)]",
            "MAP.size",
            "MAP.size gives a value of sort Int, but the result sort Map is not Int or a sort above it",
        ),
        map_inclusion_second_operand: (
            "syntax Bool ::= Map \"<=L\" List [function, total, symbol(mincl), hook(MAP.inclusion)]",
            "MAP.inclusion",
            "argument 2 of MAP.inclusion, of sort List, is no map sort",
        ),
    }
}

/// A collection whose `element` symbol takes a closed instance of a parametric sort such as
/// `MInt{64}` compiles and loads: the instance is one sort, so it is the collection's element (key,
/// value) sort like any other.
fn assert_parametric_collection_element_compiles_and_loads(kind: &str, element: &str) {
    let (unit_hook, concat) = match kind {
        "MAP" => (
            "MAP.unit",
            "syntax C ::= C C [left, function, hook(MAP.concat), symbol(_C_), assoc, comm, unit(.C), element(cItem), index(0)]",
        ),
        "SET" => (
            "SET.unit",
            "syntax C ::= C C [left, function, total, hook(SET.concat), symbol(_C_), assoc, comm, unit(.C), element(cItem)]",
        ),
        _ => (
            "LIST.unit",
            "syntax C ::= C C [left, function, total, hook(LIST.concat), symbol(_C_), assoc, unit(.C), element(cItem)]",
        ),
    };
    let collection = match kind {
        "MAP" => "Map",
        "SET" => "Set",
        _ => "List",
    };
    let source = format!(
        "module MAIN\n  imports MINT\n  imports INT\n  syntax C [hook({kind}.{collection})]\n  {concat}\n  syntax C ::= \".C\" [function, total, hook({unit_hook}), symbol(.C)]\n  syntax C ::= cItem({element}) [function, total, hook({kind}.element), symbol(cItem)]\n  syntax MInt{{64}}\nendmodule\n"
    );
    let artifacts = assert_compiles_and_loads(&source, "MAIN");
    let declaration = artifacts
        .definition_kore
        .lines()
        .find(|line| line.contains("symbol LblcItem{}("))
        .expect("the element symbol is declared");
    assert!(declaration.contains("SortMInt{Sort64{}}"), "{declaration}");
}

case_tests! {
    a_collection_element_of_a_parametric_sort_instance_compiles_and_loads =>
        assert_parametric_collection_element_compiles_and_loads {
        list: ("LIST", "MInt{64}"),
        set: ("SET", "MInt{64}"),
        map_key: ("MAP", "MInt{64}, Int"),
        map_value: ("MAP", "Int, MInt{64}"),
    }

    /// Whether a hook gives a value of its result sort is decided over such a collection as over
    /// any other: an element of a list of `MInt{64}` is no `Int`.
    #[test]
    fn a_hook_misfit_over_it_is_a_located_error() {
        let (start_line, message) = super::compile_error(
            "module MAIN\n  imports MINT\n  imports INT\n  syntax MInt{64}\n  syntax C [hook(LIST.List)]\n  syntax C ::= C C [left, function, total, hook(LIST.concat), symbol(_C_), assoc, unit(.C), element(cItem)]\n  syntax C ::= \".C\" [function, total, hook(LIST.unit), symbol(.C)]\n  syntax C ::= cItem(MInt{64}) [function, total, hook(LIST.element), symbol(cItem)]\n  syntax Int ::= C \"[\" Int \"]\" [function, symbol(at), hook(LIST.get)]\nendmodule\n",
            "MAIN",
        );
        assert_eq!(start_line, 9, "{message}");
        assert!(
            message.contains(
                "an element of argument 1 of LIST.get, of sort MInt{64}, is the result, but MInt{64} is not Int or a subsort of it"
            ),
            "{message}"
        );
    }
}

/// A collection hook declared at sorts under which it gives a value of its result sort compiles
/// and loads: an element of a strict subsort of the result is injected.
#[test]
fn collection_hooks_that_give_a_value_of_their_result_sort_compile_and_load() {
    assert_compiles_and_loads(
        indoc! {r#"
            module MAIN
              imports MAP
              imports LIST
              imports INT
              syntax Op ::= Map
              syntax KItem ::= List "<" Int ">" [function, symbol(at), hook(LIST.get)]
              syntax Map ::= bind(Int, Int) [function, symbol(bind), hook(MAP.element)]
              syntax KItem ::= Map "<" KItem "," Int ">" [function, symbol(lookup), hook(MAP.lookupOrDefault)]
            endmodule
        "#},
        "MAIN",
    );
}

/// Membership, size and inclusion declared on collections of their hook's kind compile and load,
/// whatever the collection's element sort (a list of a user sort, as WASM's `ListInt` of
/// `WrappedInt` is).
#[test]
fn collection_reading_hooks_on_collections_of_their_kind_compile_and_load() {
    assert_compiles_and_loads(
        indoc! {r#"
            module MAIN
              imports MAP
              imports SET
              imports LIST
              imports INT
              imports BOOL
              syntax Wrapped ::= wrap(Int) [symbol(wrap)]
              syntax Ws [hook(LIST.List)]
              syntax Ws ::= Ws Ws [left, function, total, hook(LIST.concat), symbol(_Ws_), assoc, unit(.Ws), element(wItem)]
              syntax Ws ::= ".Ws" [function, total, hook(LIST.unit), symbol(.Ws)]
              syntax Ws ::= wItem(Wrapped) [function, total, hook(LIST.element), symbol(wItem)]
              syntax Bool ::= Wrapped "inWs" Ws [function, total, symbol(uInWs), hook(LIST.in)]
              syntax Int ::= uSizeWs(Ws) [function, total, symbol(uSizeWs), hook(LIST.size)]
              syntax Bool ::= KItem "inSet" Set [function, total, symbol(uInSet), hook(SET.in)]
              syntax Int ::= uSizeSet(Set) [function, total, symbol(uSizeSet), hook(SET.size)]
              syntax Bool ::= Set "<=S" Set [function, total, symbol(uInclSet), hook(SET.inclusion)]
              syntax Bool ::= KItem "inKeys" Map [function, total, symbol(uInKeys), hook(MAP.in_keys)]
              syntax Int ::= uSizeMap(Map) [function, total, symbol(uSizeMap), hook(MAP.size)]
              syntax Bool ::= Map "<=M" Map [function, total, symbol(uInclMap), hook(MAP.inclusion)]
            endmodule
        "#},
        "MAIN",
    );
}

/// B3 of the generated-input experiment: `owise` is itself a priority, so a rule carrying both
/// `owise` and `priority` states its rank twice. A macro rule's rank is read in the frontend by
/// one mark, and equation-owise-beside-priority is ruled for a function's equations, not an
/// anywhere rule's, so on those the pair is rejected at the rule, whatever the priority's value. A function rule with both
/// compiles and loads: its equation carries both marks as written, the point
/// equation-owise-beside-priority the backend reads (`kk:t425-eq-owise-beside-another-priority`).
/// A rewrite rule with both compiles too: the backend reads its axiom's marks as
/// rule-owise-beside-priority (`kk:t112-prio-owise-written-rejected`).
#[test]
fn owise_with_a_priority_is_a_located_error_on_a_macro_or_anywhere_rule() {
    for priority in ["51", "200"] {
        for (declaration, rule, kind) in [
            ("m(Foo) [macro, symbol(m)]", "m(X) => X", ""),
            ("g(Foo) [symbol(g)]", "g(X) => X", "anywhere, "),
        ] {
            let source = format!(
                "module MAIN\n  syntax Foo ::= \"a\" [symbol(a)] | {declaration}\n  rule {rule} [{kind}priority({priority}), owise]\nendmodule\n"
            );
            let (start_line, message) = compile_error(&source, "MAIN");
            assert_eq!(start_line, 3, "{source}: {message}");
            assert!(
                message.contains("owise") && message.contains("priority"),
                "{source}: {message}"
            );
        }
        assert_compiles_and_loads(
            &format!(
                "module MAIN\n  syntax Foo ::= \"a\" [symbol(a)] | \"b\" [symbol(b)] | f(Foo) [function, symbol(f)]\n  rule f(a) => b\n  rule f(X) => X [priority({priority}), owise]\nendmodule\n"
            ),
            "MAIN",
        );
    }
    // A rewrite rule: both marks reach the backend as written.
    assert_compiles_and_loads(
        indoc! {r#"
            module MAIN
              syntax Foo ::= "a" | "b"
              rule a => b [owise, priority(10)]
            endmodule
        "#},
        "MAIN",
    );
}

/// Each of `owise` and `priority` alone gives a rule its one priority, which the backend reads.
#[test]
fn owise_or_a_priority_alone_compiles_and_loads() {
    for attribute in ["priority(51)", "owise"] {
        assert_compiles_and_loads(
            &format!(
                "module MAIN\n  syntax Foo ::= \"a\" [symbol(a)] | \"b\" [symbol(b)] | f(Foo) [function, symbol(f)]\n  rule f(a) => b\n  rule f(X) => X [{attribute}]\nendmodule\n"
            ),
            "MAIN",
        );
    }
}

/// An `owise` macro rule ranks after every explicit priority, so its emitted axiom states its rank
/// by `owise` alone; the other rules state their priority.
#[test]
fn an_owise_macro_axiom_states_no_priority_beside_owise() {
    let artifacts = compile_for_backend(
        "module MAIN\n  syntax Foo ::= \"a\" [symbol(a)] | \"b\" [symbol(b)] | m(Foo) [macro, symbol(m)]\n  rule m(a) => b [priority(250)]\n  rule m(X) => X [owise]\nendmodule\n",
        "MAIN",
    )
    .expect("the macros should compile");
    let axioms = artifacts
        .macros_kore
        .split("axiom{")
        .skip(1)
        .collect::<Vec<_>>();
    assert_eq!(axioms.len(), 2, "{}", artifacts.macros_kore);
    for axiom in axioms {
        if axiom.contains("owise{}()") {
            assert!(!axiom.contains("priority{}"), "{axiom}");
        } else {
            assert!(axiom.contains("priority{}(\"250\")"), "{axiom}");
        }
    }
}

/// Every sort of K items is below `KItem` and `K` in the order the rule grammar admits terms by,
/// so a term of the result sort stands at a `K` argument and an associativity attribute on such a
/// production decides the nesting: the generated-input reproducer, `production` with
/// `attribute`, compiles and loads.
fn assert_associativity_on_a_k_argument_compiles_and_loads(production: &str, attribute: &str) {
    assert_compiles_and_loads(
        &format!(
            "module MAIN\n  imports BYTES\n  syntax Ty ::= Cmd \"|\" Cmd\n      | {production} [symbol(s8), {attribute}]\n  syntax Cmd ::= pair25(Cmd, Bytes)\nendmodule\n"
        ),
        "MAIN",
    );
}

case_tests! {
    associativity_attributes_on_a_k_argument_compile_and_load =>
        assert_associativity_on_a_k_argument_compiles_and_loads {
        left: (r#"Ty "~" K"#, "left"),
        right: (r#"K "~" Ty"#, "right"),
        non_assoc: (r#"Ty "~" K"#, "non-assoc"),
        left_at_a_kitem_argument: (r#"Ty "~" KItem"#, "left"),
    }
}

/// The attribute has an effect: without it `t ~ t ~ t` has both nestings and the rule is
/// ambiguous; with `left` it parses as `(t ~ t) ~ t`.
#[test]
fn a_left_attribute_on_a_k_argument_resolves_the_nesting() {
    let source = |attributes: &str| {
        format!(
            "module MAIN\n  imports BASIC-K\n  syntax Ty ::= \"t\" [symbol(t)]\n      | Ty \"~\" K [symbol(s8){attributes}]\n  rule t ~ t ~ t => t\nendmodule\n"
        )
    };
    let mut resolver = |_: &str, required: &str| {
        k_rust::builtin::embedded(required).ok_or_else(|| format!("unexpected require {required}"))
    };
    let error = outer::load_with_options(
        outer::ResolvedSource::new("backend-admission.k", source("")),
        "MAIN",
        &mut resolver,
        &outer::LoadOptions {
            implicit_sources: vec![k_rust::builtin::embedded("prelude.md").unwrap()],
            ..outer::LoadOptions::default()
        },
    )
    .expect_err("without an associativity attribute the rule is ambiguous");
    assert!(format!("{error:?}").contains("Ambiguous"), "{error:?}");

    let artifacts = assert_compiles_and_loads(&source(", left"), "MAIN");
    let kore = artifacts
        .definition_kore
        .split_whitespace()
        .collect::<String>();
    assert!(kore.contains("Lbls8{}(Lbls8{}(Lblt{}(),"), "{kore}");
}

/// A result sort that is not below the argument sort still makes the attribute ineffective.
#[test]
fn an_associativity_attribute_on_an_unrelated_argument_is_a_located_error() {
    let (start_line, message) = compile_error(
        "module MAIN\n  imports INT\n  syntax Ty ::= \"t\"\n      | Ty \"~\" Int [symbol(s8), left]\nendmodule\n",
        "MAIN",
    );
    assert_eq!(start_line, 4, "{message}");
    assert!(message.contains("Ty <= Int"), "{message}");
}

/// G5 of the generated-input experiment: an associativity attribute is judged in every grammar
/// that contains its production, the rule grammar of its own module and of each module importing
/// it. A subsort an importing module declares makes the nesting the attribute forbids parsable
/// there, so the attribute has an effect and compiles; with `left`, `t ~ t ~ t` parses as
/// `(t ~ t) ~ t`. A module of the definition that imports the production without being imported
/// by the main module parses its own rules in such a grammar too.
///
/// `production` with `attribute`, declared in `DECL`, compiles and loads when the main module
/// imports `DECL` and adds the subsort (with `rule` beside it), and when only another module does.
fn assert_made_effective_by_an_importing_module(production: &str, attribute: &str, rule: &str) {
    let declaring = format!(
        "module DECL\n  syntax Foo\n  syntax Ty ::= \"t\" | {production} [symbol(tilde), {attribute}]\nendmodule\n"
    );
    assert_compiles_and_loads(
        &format!(
            "{declaring}module MAIN\n  imports DECL\n  syntax Foo ::= Ty\n  syntax KItem ::= \"go\"{rule}\nendmodule\n"
        ),
        "MAIN",
    );
    assert_compiles_and_loads(
        &format!(
            "{declaring}module OTHER\n  imports DECL\n  syntax Foo ::= Ty\nendmodule\nmodule MAIN\n  imports DECL\n  syntax Foo ::= \"f\"\nendmodule\n"
        ),
        "MAIN",
    );
}

/// One test per production of [`assert_made_effective_by_an_importing_module`], and one for the
/// nesting the `left` attribute selects.
mod an_associativity_attribute_made_effective_by_an_importing_module_compiles_and_loads {
    use super::{assert_made_effective_by_an_importing_module, compile_for_backend};

    #[test]
    fn left() {
        assert_made_effective_by_an_importing_module(
            r#"Ty "~" Foo"#,
            "left",
            "\n  rule <k> go => t ~ t ~ t ... </k>",
        );
    }

    #[test]
    fn right() {
        assert_made_effective_by_an_importing_module(
            r#"Foo "~" Ty"#,
            "right",
            "\n  rule <k> go => t ~ t ~ t ... </k>",
        );
    }

    #[test]
    fn non_assoc() {
        assert_made_effective_by_an_importing_module(r#"Foo "~" Foo"#, "non-assoc", "");
    }

    #[test]
    fn left_nests_to_the_left() {
        let artifacts = compile_for_backend(
            "module DECL\n  syntax Foo\n  syntax Ty ::= \"t\" [symbol(t)] | Ty \"~\" Foo [symbol(tilde), left]\nendmodule\nmodule MAIN\n  imports DECL\n  syntax Foo ::= Ty\n  syntax KItem ::= \"go\" [symbol(go)]\n  rule <k> go => t ~ t ~ t ... </k>\nendmodule\n",
            "MAIN",
        )
        .expect("the left-associative production compiles");
        let compact = artifacts
            .definition_kore
            .split_whitespace()
            .collect::<String>();
        assert!(
            compact.contains(
                "Lbltilde{}(Lbltilde{}(Lblt{}(),inj{SortTy{},SortFoo{}}(Lblt{}())),inj{SortTy{},SortFoo{}}(Lblt{}()))"
            ),
            "{}",
            artifacts.definition_kore
        );
    }
}

/// The attribute is still an error at its production when no module that sees the production
/// admits the nesting it forbids, here because the importing module places `Ty` below another
/// sort than the argument's.
#[test]
fn an_associativity_attribute_effective_in_no_importing_module_is_a_located_error() {
    let (start_line, message) = compile_error(
        "module DECL\n  syntax Foo\n  syntax Ty ::= \"t\" | Ty \"~\" Foo [symbol(tilde), left]\nendmodule\nmodule MAIN\n  imports DECL\n  syntax Bar ::= Ty\nendmodule\n",
        "MAIN",
    );
    assert_eq!(start_line, 3, "{message}");
    assert!(message.contains("Ty <= Foo"), "{message}");
}

/// A priority ranks rules by a natural number the compiled definition carries and the backend
/// reads, up to 2^53 - 1, the largest the wire carries exactly; any other `priority` or
/// `simplification` value is an error at the sentence whose emitted rules it would rank.
///
/// `rule` is rejected at its line.
fn assert_rule_priority_names_no_rank(rule: &str) {
    let rules = "module MAIN\n  syntax Foo ::= \"a\" [symbol(a)] | \"b\" [symbol(b)] | f(Foo) [function, symbol(f)]\n  rule {rule}\nendmodule\n";
    let (start_line, message) = compile_error(&rules.replace("{rule}", rule), "MAIN");
    assert_eq!(start_line, 3, "{rule}: {message}");
    assert!(message.contains("Invalid value for"), "{rule}: {message}");
}

/// A context and a strict production give their priority to the rules they generate: `sentences`
/// are rejected at line `line`.
fn assert_generated_rule_priority_names_no_rank(sentences: &str, line: u32) {
    let source =
        format!("module MAIN\n  imports INT\n  {sentences}\n  syntax KResult ::= Int\nendmodule\n");
    let (start_line, message) = compile_error(&source, "MAIN");
    assert_eq!(start_line, line, "{sentences}: {message}");
    assert!(message.contains("priority"), "{sentences}: {message}");
}

case_tests! {
    a_priority_that_names_no_rank_is_a_located_error => assert_rule_priority_names_no_rank {
        above_the_wire_bound: ("a => b [priority(9007199254740992)]"),
        past_64_bits: ("a => b [priority(18446744073709551616)]"),
        negative: ("a => b [priority(-1)]"),
        not_a_number: ("a => b [priority(abc)]"),
        not_an_integer: ("a => b [priority(5.0)]"),
        above_the_wire_bound_on_a_function_rule: ("f(X) => X [priority(9007199254740992)]"),
        simplification_above_the_wire_bound: ("f(a) => b [simplification(9007199254740992)]"),
        simplification_not_a_number: ("f(a) => b [simplification(abc)]"),
    }

    #[test]
    fn on_a_context() {
        super::assert_generated_rule_priority_names_no_rank(
            "syntax Foo ::= g(Int) [seqstrict, symbol(g)]\n  context g(HOLE) [priority(9007199254740992)]",
            4,
        );
    }

    #[test]
    fn on_a_strict_production() {
        super::assert_generated_rule_priority_names_no_rank(
            "syntax Foo ::= g(Int) [strict, symbol(g), priority(abc)]",
            3,
        );
    }
}

/// The ranks the backend reads compile and load, and a macro rule's priority, which orders
/// macro expansion during compilation, keeps its integer range: `rule` compiles and loads.
fn assert_readable_priority_compiles_and_loads(rule: &str) {
    assert_compiles_and_loads(
        &format!(
            "module MAIN\n  syntax Foo ::= \"a\" [symbol(a)] | \"b\" [symbol(b)] | f(Foo) [function, symbol(f)] | m(Foo) [macro, symbol(m)]\n  rule {rule}\nendmodule\n"
        ),
        "MAIN",
    );
}

/// One test per rule of [`assert_readable_priority_compiles_and_loads`].
macro_rules! readable_priorities_and_macro_priorities_compile_and_load {
    ($($name:ident: $rule:literal,)*) => {
        mod readable_priorities_and_macro_priorities_compile_and_load {
            $(
                #[test]
                fn $name() {
                    super::assert_readable_priority_compiles_and_loads($rule);
                }
            )*
        }
    };
}

readable_priorities_and_macro_priorities_compile_and_load! {
    lowest_rank: "a => b [priority(0)]",
    rank_past_a_byte: "a => b [priority(300)]",
    highest_rank_the_wire_carries: "a => b [priority(9007199254740991)]",
    leading_zeros_on_a_function_rule: "f(X) => X [priority(007)]",
    // A sign and digits naming a non-negative integer state it: priority-not-a-numeral's
    // policy picks as-integer there (KCore's rel64).
    plus_signed_rank: "a => b [priority(+5)]",
    plus_signed_zero_rank: "a => b [priority(+0)]",
    minus_signed_zero_rank_on_a_function_rule: "f(X) => X [priority(-0)]",
    function_rank_past_a_byte: "f(X) => X [priority(256)]",
    simplification_without_a_rank: "f(a) => b [simplification]",
    simplification_rank: "f(a) => b [simplification(255)]",
    macro_rank_above_owise: "m(X) => X [priority(300)]",
}

/// A macro rule's `+5` or `-0` is priority-not-a-numeral, whose pick `as-integer` would rank it
/// by its digits; macro expansion records no reading, so it does not take the pick: compiling
/// refuses the rule at its line, naming the row, in every reading mode (the readable priorities
/// above stay readable; the same rule with `5` compiles and loads).
#[test]
fn readable_priorities_exclude_a_signed_macro_priority() {
    for rank in ["+5", "+0", "-0"] {
        let source = format!(
            "module MAIN\n  syntax Foo ::= \"a\" [symbol(a)] | \"b\" [symbol(b)] | m(Foo) [macro, symbol(m)]\n  rule m(X) => X [priority({rank})]\nendmodule\n"
        );
        let (start_line, message) = compile_error(&source, "MAIN");
        assert_eq!(start_line, 3, "{rank}: {message}");
        assert!(
            message.contains("Invalid value for priority attribute")
                && message.contains("priority-not-a-numeral"),
            "{rank}: {message}"
        );
    }
    assert_readable_priority_compiles_and_loads("m(X) => X [priority(5)]");
}

/// A macro rule's `-1` states no number: it is priority-not-a-numeral's `unstated`, which the
/// backend refuses, so compiling refuses the rule at its line, naming the row, rather than rank
/// it as the negative integer (`-0` names 0 and is the `as-integer` case above).
#[test]
fn readable_priorities_exclude_a_negative_macro_priority() {
    for rank in ["-1", "-05", "-99999999999999999999"] {
        let source = format!(
            "module MAIN\n  syntax Foo ::= \"a\" [symbol(a)] | \"b\" [symbol(b)] | m(Foo) [macro, symbol(m)]\n  rule m(X) => X [priority({rank})]\nendmodule\n"
        );
        let (start_line, message) = compile_error(&source, "MAIN");
        assert_eq!(start_line, 3, "{rank}: {message}");
        assert!(
            message.contains("Invalid value for priority attribute")
                && message.contains("states no numeral")
                && message.contains("priority-not-a-numeral"),
            "{rank}: {message}"
        );
    }
}

/// G3 of the generated-input experiment: `KSEQ` spells `#EmptyK` twice (`.K` and `.`) and gives
/// `#KSequence` the unit `#EmptyK`. Both labels name the KORE prelude's `dotk` and `kseq`, which
/// every definition has, so a module stating these productions declares no symbol of its own for
/// them: importing `KSEQ`, or a module that imports it, compiles, and a module stating the same
/// productions itself compiles, loads, and its `.K` and `~>` are the prelude's sequence.
fn declares_sequence_symbol(kore: &str) -> bool {
    kore.contains("Lbl'Hash'EmptyK{") || kore.contains("Lbl'Hash'KSequence{")
}

/// A module importing `module` compiles and declares no sequence symbol of its own.
fn assert_importing_declares_no_sequence_symbol(module: &str) {
    let source = format!("module MAIN\n  imports {module}\n  syntax Foo ::= \"a\"\nendmodule\n");
    let artifacts = compile_for_backend(&source, "MAIN")
        .unwrap_or_else(|error| panic!("importing {module} should compile: {error:?}"));
    assert!(
        !declares_sequence_symbol(&artifacts.definition_kore),
        "{module}"
    );
    assert!(
        !declares_sequence_symbol(&artifacts.syntax_definition_kore),
        "{module}"
    );
}

case_tests! {
    k_sequence_productions_declare_no_symbol_of_their_own =>
        assert_importing_declares_no_sequence_symbol {
        importing_kseq: ("KSEQ"),
        importing_kseq_symbolic: ("KSEQ-SYMBOLIC"),
        importing_k: ("K"),
    }

    #[test]
    fn stated_by_the_main_module() {
        let own = "module MAIN\n  syntax K ::= \".K\" [symbol(#EmptyK)] | \".\" [symbol(#EmptyK)]\n  syntax K ::= K \"~>\" K [symbol(#KSequence), left, assoc, unit(#EmptyK)]\n  syntax KItem ::= \"go\" | \"done\"\n  rule <k> go => .K ~> done ... </k>\nendmodule\n";
        let artifacts = super::assert_compiles_and_loads(own, "MAIN");
        assert!(!super::declares_sequence_symbol(&artifacts.definition_kore));
        assert!(!super::declares_sequence_symbol(
            &artifacts.syntax_definition_kore
        ));
    }
}

/// A macro's `?Y` is an existential variable of the macro's text, so each use of the macro
/// introduces its own existential variable, with its sigil: `requires s(X) #And s(X +Int 1)`
/// over `s(N) => {?Y #Equals N +Int 1}` quantifies two distinct `?` variables inside the
/// condition, and neither is left free in the rule.
#[test]
fn each_use_of_a_macro_existential_is_its_own_existential_variable() {
    let definition = compiled_probe(
        &existential_probe(
            "TWICE",
            "  syntax Bool ::= s(Int) [macro]\n  rule s(N) => {?Y #Equals N +Int 1}\n  rule [p]: <k> go(X) => done(X) ... </k> requires s(X) #And s(X +Int 1)\n",
        ),
        "TWICE",
    );
    let pattern = labelled_axiom(&definition, "TWICE.p");
    let mut binders = Vec::new();
    collect_existentials(pattern, &mut binders);
    let existential = binders
        .iter()
        .filter(|name| name.starts_with("Var'Ques"))
        .collect::<std::collections::BTreeSet<_>>();
    assert_eq!(existential.len(), 2, "{binders:?} in {pattern}");
    assert!(
        pattern
            .free_variables()
            .iter()
            .all(|variable| !variable.name.starts_with("Var'Ques")),
        "{pattern}"
    );
}

/// The variable of every `\exists` of `pattern`, in preorder.
fn collect_existentials(pattern: &Pattern, binders: &mut Vec<String>) {
    if let Pattern::Exists { variable, .. } = pattern {
        binders.push(variable.name.clone());
    }
    for child in k_rust::kore::walk::children(pattern) {
        collect_existentials(child, binders);
    }
}

/// The symbols at the root of the left side of `definition`'s axioms tagged `attribute`, read with
/// k-rust-kore's AST.
#[cfg(feature = "z3-inference")]
fn tagged_axiom_roots(
    definition: &k_rust::kore::ast::Definition,
    attribute: k_rust_kore::names::KoreAttribute,
) -> Vec<String> {
    definition
        .modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| {
            let Sentence::Axiom {
                pattern,
                attributes,
                ..
            } = sentence
            else {
                return None;
            };
            let Pattern::Equals { left, .. } = pattern.as_ref() else {
                return None;
            };
            let Pattern::Application { symbol, .. } = left.as_ref() else {
                return None;
            };
            attributes.has(attribute).then(|| symbol.name.clone())
        })
        .collect()
}

/// `idem` states `K K = K`. `_Set_`, hooked to the nilpotent `SET.concat`, carries `idem` in
/// `domains.md`, where `K K` has no value for every nonempty `K`; there the attribute states no
/// axiom (ruling t35, point 5), while the set's `assoc` and unit axioms stay (`_Set_` is a function, so it
/// has no `comm` axiom). An unhooked
/// `idem` production keeps its axiom.
#[cfg(feature = "z3-inference")]
#[test]
fn an_idem_production_hooked_to_a_nilpotent_concatenation_has_no_idem_axiom() {
    use k_rust_kore::names::KoreAttribute;
    let source = r#"
module MAIN
  imports SET
  syntax Exp ::= "e" [symbol(e)] | Exp "++" Exp [assoc, idem, symbol(plusplus)]
endmodule
"#;
    for backend in [CompilationBackend::Rust, CompilationBackend::Llvm] {
        let definition = compiled_kore(source, backend);
        let set = "Lbl'Unds'Set'Unds'";
        assert_eq!(
            tagged_axiom_roots(&definition, KoreAttribute::Idem),
            ["Lblplusplus"],
            "{backend}"
        );
        for attribute in [KoreAttribute::Assoc, KoreAttribute::Unit] {
            assert!(
                tagged_axiom_roots(&definition, attribute)
                    .iter()
                    .any(|root| root == set),
                "{backend}"
            );
        }
    }
}

/// A cell `Set` collection's concatenation is hooked to `SET.concat` and carries `idem`, but its
/// sort is a cell collection's (ruling t405's reader test), where whether two collections with an
/// instance in common have no concatenation or de-duplicate is open (ruling t207, point 5): the
/// erratum's form (ruling t35) leaves it out, and its idempotence axiom is emitted. The library
/// `_Set_` beside it still has none.
#[cfg(feature = "z3-inference")]
#[test]
fn a_cell_set_collection_keeps_its_idem_axiom() {
    use k_rust_kore::names::KoreAttribute;
    let source = r#"
module MAIN
  imports INT
  imports SET
  configuration <T> <k> $PGM:Int </k> <items> <item multiplicity="*" type="Set"> 0 </item> </items> </T>
endmodule
"#;
    for backend in [CompilationBackend::Rust, CompilationBackend::Llvm] {
        let definition = compiled_kore(source, backend);
        assert_eq!(
            tagged_axiom_roots(&definition, KoreAttribute::Idem),
            ["Lbl'Unds'ItemCellSet'Unds'"],
            "{backend}"
        );
    }
}

/// The one-step no-junk sentence `\or{Y}(\exists{Y}(V:C, inj{C, Y}(V:C)), \bottom{Y}())` at the
/// sort `Y` of a `Set` or a `Map` cell collection, `C` its instance sort, is a sentence K's text
/// does not state (kk:t446-cell-collection-nojunk-erratum [ruling.kore] (1), scoped by
/// kk:t405-hook-attribute [ruling.kore] (5)), and `kcompile` leaves it out. The emitted text is
/// one in which that sentence has the erratum's form: each `Y` passes t405 (5)'s test with `C`
/// its instance sort, and the prelude declares `inj` with `sortInjection{}()`. What stays: the
/// subsort sentence `C < Y`, the instance cell's own no-junk, and an optional cell's no-junk,
/// which has the absent cell as a further disjunct and is not this erratum (t446 (4)).
#[cfg(feature = "z3-inference")]
#[test]
fn a_cell_set_or_map_collections_injection_no_junk_is_left_out() {
    use k_rust::kore::errata::{Erratum, matching};
    use k_rust::kore::query::cell_collection_instance_sort;
    use k_rust_kore::names::KoreAttribute;
    let source = r#"
module MAIN
  imports INT
  imports SET
  imports MAP
  configuration <T> <k> $PGM:Int </k> <items> <item multiplicity="*" type="Set"> 0 </item> </items> <accts> <acct multiplicity="*" type="Map"> <id> 0 </id> <bal> 0 </bal> </acct> </accts> <opt multiplicity="?"> 0 </opt> </T>
endmodule
"#;
    // The sorts of the constructor-attributed `\or` axioms, the no-junk sentences.
    let no_junk_sorts = |definition: &k_rust::kore::ast::Definition| {
        definition
            .modules
            .iter()
            .flat_map(|module| &module.sentences)
            .filter_map(|sentence| match sentence {
                Sentence::Axiom {
                    pattern,
                    attributes,
                    ..
                } if attributes.has(KoreAttribute::Constructor) => match pattern.as_ref() {
                    Pattern::Or {
                        sort: k_rust::kore::ast::Sort::Application { name, .. },
                        ..
                    } => Some(name.clone()),
                    _ => None,
                },
                _ => None,
            })
            .collect::<Vec<_>>()
    };
    let subsort_attributed = |definition: &k_rust::kore::ast::Definition, sub: &str, sup: &str| {
        definition
            .modules
            .iter()
            .flat_map(|module| &module.sentences)
            .any(|sentence| match sentence {
                Sentence::Axiom { attributes, .. } => attributes.0.iter().any(|attribute| {
                    matches!(attribute, Pattern::Application { symbol, .. }
                        if symbol.name == "subsort"
                            && matches!(symbol.sort_parameters.as_slice(),
                                [k_rust::kore::ast::Sort::Application { name: s, .. },
                                 k_rust::kore::ast::Sort::Application { name: t, .. }]
                                if s == sub && t == sup))
                }),
                _ => false,
            })
    };
    for backend in [CompilationBackend::Rust, CompilationBackend::Llvm] {
        let definition = compiled_kore(source, backend);
        let no_junk = no_junk_sorts(&definition);
        for (collection, instance) in [
            ("SortItemCellSet", "SortItemCell"),
            ("SortAcctCellMap", "SortAcctCell"),
        ] {
            assert_eq!(
                cell_collection_instance_sort(&definition, collection)
                    .map(ToString::to_string)
                    .as_deref(),
                Some(format!("{instance}{{}}").as_str()),
                "{backend} {collection}"
            );
            let erratum = parse_sentence(&format!(
                r"axiom{{}} \or{{{collection}{{}}}}(\exists{{{collection}{{}}}}(Val:{instance}{{}}, inj{{{instance}{{}}, {collection}{{}}}}(Val:{instance}{{}})), \bottom{{{collection}{{}}}}()) [constructor{{}}()]"
            ))
            .unwrap();
            assert_eq!(
                matching(&definition, &erratum),
                Some(Erratum::T446),
                "{backend} {collection}"
            );
            assert!(
                !no_junk.iter().any(|sort| sort == collection),
                "{backend} {collection}"
            );
            assert!(
                no_junk.iter().any(|sort| sort == instance),
                "{backend} {instance}"
            );
            assert!(
                subsort_attributed(&definition, instance, collection),
                "{backend} {instance} < {collection}"
            );
        }
        assert!(
            no_junk.iter().any(|sort| sort == "SortOptCellOpt"),
            "{backend}"
        );
        assert!(
            definition
                .modules
                .iter()
                .flat_map(|module| &module.sentences)
                .all(|sentence| matching(&definition, sentence).is_none()),
            "{backend}"
        );
    }
}

/// The KORE definition krust compiles from `source` (main module `MAIN`) for `backend`. The
/// compile API it calls is imported under `z3-inference`, as the file's other compile tests are.
#[cfg(feature = "z3-inference")]
fn compiled_kore(source: &str, backend: CompilationBackend) -> k_rust_kore::kore::ast::Definition {
    let mut resolver = |_: &str, required: &str| {
        embedded(required).ok_or_else(|| format!("unexpected require {required}"))
    };
    let loaded = load_with_options(
        ResolvedSource::new("idem-probe.k", source),
        "MAIN",
        &mut resolver,
        &LoadOptions {
            implicit_sources: vec![embedded("prelude.md").unwrap()],
            excluded_module_attributes: vec![backend.excluded_module_attribute().into()],
            ..LoadOptions::default()
        },
    )
    .unwrap();
    let artifacts = compile_loaded_definition(
        &loaded,
        CompileOptions {
            backend,
            ..CompileOptions::default()
        },
    )
    .unwrap();
    parse_definition(&artifacts.definition_kore).unwrap()
}

/// The `kRustAxiomReadings` arguments of the axiom or claim labelled `label` in `definition`, as
/// strings; `None` where it lists none.
fn axiom_readings(definition: &k_rust::kore::ast::Definition, label: &str) -> Option<Vec<String>> {
    let labelled = |arguments: &[Pattern]| arguments == [Pattern::String(label.into())];
    let attributes = definition
        .modules
        .iter()
        .flat_map(|module| &module.sentences)
        .find_map(|sentence| match sentence {
            Sentence::Axiom { attributes, .. } | Sentence::Claim { attributes, .. }
                if attributes.0.iter().any(|attribute| {
                    matches!(attribute, Pattern::Application { symbol, arguments }
                        if symbol.name == "label" && labelled(arguments))
                }) =>
            {
                Some(attributes)
            }
            _ => None,
        })
        .unwrap_or_else(|| panic!("the rule {label} should be emitted"));
    attributes.0.iter().find_map(|attribute| match attribute {
        Pattern::Application { symbol, arguments } if symbol.name == "kRustAxiomReadings" => Some(
            arguments
                .iter()
                .map(|argument| match argument {
                    Pattern::String(text) => text.as_utf8().expect("UTF-8").to_owned(),
                    other => panic!("a reading argument is a string: {other}"),
                })
                .collect(),
        ),
        _ => None,
    })
}

/// hookless-token-beyond-regex (kk:t443-hookless-token-beyond-regex, default element): an
/// axiom holding `#token("t", "S")` at a hookless sort `S`, where no token production of `S`
/// or of a sort below it reads `t` at its full length, rests on `element`, and lists it on its
/// KORE (`kRustAxiomReadings`): a rewrite rule (`beyond`) and a function equation (`feq`).
/// Controls list nothing: a text the regex of `Key` reads (`inside`), one the token production
/// of `Key` over the nonterminal `Up` reads through `Up`'s regex (`nonterminal`), one the
/// literal token production of `Kw` reads (`literal`), and a rule holding no such token
/// (`plain`). A text beyond `Kw`'s literal (`literalBeyond`) meets the point.
#[test]
fn an_axiom_holding_a_hookless_token_beyond_its_productions_lists_element() {
    let source = indoc! {r#"
        module TOK
          syntax Key ::= r"[a-z]+" [token]
          syntax Up ::= r"[A-Z]+" [token]
          syntax Key ::= Up [token]
          syntax Kw ::= "abc" [token]
          syntax Key ::= f() [function]
          syntax Exp ::= go(Key) | kw(Kw) | done(Key) | "stop"
          configuration <k> $PGM:Exp </k>
          rule [beyond]: <k> go(#token("x y", "Key")) => stop </k>
          rule [inside]: <k> go(#token("xy", "Key")) => stop </k>
          rule [nonterminal]: <k> go(#token("XY", "Key")) => stop </k>
          rule [literal]: <k> kw(#token("abc", "Kw")) => stop </k>
          rule [literalBeyond]: <k> kw(#token("abd", "Kw")) => stop </k>
          rule [plain]: <k> done(_) => stop </k>
          rule [feq]: f() => #token("q r", "Key")
        endmodule
    "#};
    let definition = compiled_probe(source, "TOK");
    let element = Some(vec![
        "hookless-token-beyond-regex".to_owned(),
        "element".to_owned(),
    ]);
    for label in ["TOK.beyond", "TOK.literalBeyond", "TOK.feq"] {
        assert_eq!(axiom_readings(&definition, label), element, "{label}");
    }
    for label in ["TOK.inside", "TOK.nonterminal", "TOK.literal", "TOK.plain"] {
        assert_eq!(axiom_readings(&definition, label), None, "{label}");
    }
}

/// An `owise` equation's premise holds copies of its competitors' sides, so the equation rests
/// on what a competitor's token denotes: `gOwise`, beside `gBeyond`'s `#token("x y", "Key")`,
/// lists `element`; `hOwise`, beside a competitor whose token `Key`'s regex reads, lists nothing.
#[test]
fn an_owise_equation_beside_a_competitor_holding_a_token_beyond_lists_element() {
    let source = indoc! {r#"
        module TOK
          syntax Key ::= r"[a-z]+" [token]
          syntax Exp ::= g(Key) [function] | h(Key) [function] | "one" | "two"
          configuration <k> $PGM:Exp </k>
          rule [gBeyond]: g(#token("x y", "Key")) => one
          rule [gOwise]: g(_) => two [owise]
          rule [hInside]: h(#token("ab", "Key")) => one
          rule [hOwise]: h(_) => two [owise]
        endmodule
    "#};
    let definition = compiled_probe(source, "TOK");
    let element = Some(vec![
        "hookless-token-beyond-regex".to_owned(),
        "element".to_owned(),
    ]);
    for label in ["TOK.gBeyond", "TOK.gOwise"] {
        assert_eq!(axiom_readings(&definition, label), element, "{label}");
    }
    for label in ["TOK.hInside", "TOK.hOwise"] {
        assert_eq!(axiom_readings(&definition, label), None, "{label}");
    }
}

/// literal-own-prec-in-rule-view (kk:t435-literal-rule-view, a frontend row, default
/// literal-first): in the rule view K's `#LowerId` at `prec(2)` matches `Kw`'s literal `abc` at
/// `prec(1)`, and the rule parse lexes `abc` as the literal by the row's default, so the rule
/// `lit` states what its K text states only under that reading and lists it on its KORE
/// (`kRustAxiomReadings`), for a run to ask; so does the function equation `feq`, whose right
/// side writes `abc`, and the `owise` equation `gOwise`, whose premise copies `gLit`'s side. The
/// rule `plain`, which writes no such token, and `hOwise`, beside a competitor that writes none,
/// list nothing.
#[test]
fn a_rule_resting_on_a_literal_rows_default_lists_the_reading() {
    let source = indoc! {r#"
        module LIT
          syntax Kw ::= "abc" [token, prec(1)]
          syntax Exp ::= kw(Kw) | "stop" | g(Kw) [function] | h(Exp) [function] | f() [function]
          configuration <k> $PGM:Exp </k>
          rule [lit]: <k> kw(abc) => stop </k>
          rule [plain]: <k> kw(_) => stop </k>
          rule [feq]: f() => kw(abc)
          rule [gLit]: g(abc) => stop
          rule [gOwise]: g(_) => stop [owise]
          rule [hStop]: h(stop) => stop
          rule [hOwise]: h(_) => stop [owise]
        endmodule
    "#};
    let definition = compiled_probe(source, "LIT");
    let listed = Some(vec![
        "literal-own-prec-in-rule-view".to_owned(),
        "literal-first".to_owned(),
    ]);
    for label in ["LIT.lit", "LIT.feq", "LIT.gLit", "LIT.gOwise"] {
        assert_eq!(axiom_readings(&definition, label), listed, "{label}");
    }
    for label in ["LIT.plain", "LIT.hStop", "LIT.hOwise"] {
        assert_eq!(axiom_readings(&definition, label), None, "{label}");
    }
}

/// A sentence a macro expands into rests on the readings the macro rule's parse took: the macro
/// rule `lit() => kw(abc)` lexes `abc` as `Kw`'s literal by literal-own-prec-in-rule-view's
/// default (literal-first), so its right side is `kw(abc)` only under that reading, and a
/// sentence that writes `lit()` is, once expanded, the sentence it is only under that reading
/// too. The rules `viaLit`, `viaOuter` (through the macro `outer() => lit()`, whose own parse
/// takes no reading), `viaAlias` (an `alias` rule writing `kw(abc)`) and the function equation
/// `feq`, none of whose own texts writes `abc`, list the reading on their KORE
/// (`kRustAxiomReadings`). The rule `viaPlain` and the equation `geq`, which write the macro
/// `plain() => stop`, whose parse takes no reading, list nothing, though they come after the
/// others in the module.
#[test]
fn a_rule_a_macro_expands_into_lists_the_macro_rules_readings() {
    let source = indoc! {r#"
        module LITMACRO
          syntax Kw ::= "abc" [token, prec(1)]
          syntax Exp ::= kw(Kw) | "stop" | a() | b() | c() | d()
                       | f() [function] | g() [function]
                       | lit() [macro] | plain() [macro] | outer() [macro] | al() [alias]
          configuration <k> $PGM:Exp </k>
          rule lit() => kw(abc)
          rule plain() => stop
          rule outer() => lit()
          rule al() => kw(abc)
          rule [viaLit]: <k> a() => lit() </k>
          rule [viaOuter]: <k> b() => outer() </k>
          rule [viaAlias]: <k> c() => al() </k>
          rule [feq]: f() => lit()
          rule [viaPlain]: <k> d() => plain() </k>
          rule [geq]: g() => plain()
        endmodule
    "#};
    let definition = compiled_probe(source, "LITMACRO");
    let listed = Some(vec![
        "literal-own-prec-in-rule-view".to_owned(),
        "literal-first".to_owned(),
    ]);
    for label in [
        "LITMACRO.viaLit",
        "LITMACRO.viaOuter",
        "LITMACRO.viaAlias",
        "LITMACRO.feq",
    ] {
        assert_eq!(axiom_readings(&definition, label), listed, "{label}");
    }
    for label in ["LITMACRO.viaPlain", "LITMACRO.geq"] {
        assert_eq!(axiom_readings(&definition, label), None, "{label}");
    }
}

/// A macro's left side is matched, not copied, but a subject whose token no parse in the same
/// view read (`#token("abc", "Kw")`) matches the left side `m(abc)` only under the reading the
/// macro rule's parse took (literal-own-prec-in-rule-view's literal-first, which makes `abc`
/// `Kw`'s token there): the rule `viaTok`, which writes `m(#token("abc", "Kw"))`, lists the
/// macro rule's readings once expanded. The control `noMacro` writes the same token under `n`,
/// which no macro rewrites, and lists nothing.
#[test]
fn a_token_subject_a_macros_left_side_matches_lists_the_macro_rules_readings() {
    let source = indoc! {r#"
        module TOKMACRO
          syntax Kw ::= "abc" [token, prec(1)]
          syntax Exp ::= m(Kw) [macro] | n(Kw) | "stop" | a() | b()
          configuration <k> $PGM:Exp </k>
          rule m(abc) => stop
          rule [viaTok]: <k> a() => m(#token("abc", "Kw")) </k>
          rule [noMacro]: <k> b() => n(#token("abc", "Kw")) </k>
        endmodule
    "#};
    let definition = compiled_probe(source, "TOKMACRO");
    assert_eq!(
        axiom_readings(&definition, "TOKMACRO.viaTok"),
        Some(vec![
            "literal-own-prec-in-rule-view".to_owned(),
            "literal-first".to_owned(),
        ])
    );
    assert_eq!(axiom_readings(&definition, "TOKMACRO.noMacro"), None);
}

/// A claim a macro expands lists the macro rule's readings as a rule does (`kRustClaimReadings`):
/// `cLit` writes `lit()`, whose macro rule reads `abc` literal-first; `cPlain`, through a macro
/// whose parse takes no reading, lists nothing. A definition's checks refuse claims in it, so
/// the module is expanded and emitted directly (`expand_macros`, then `module_to_kore`).
#[test]
fn a_claim_a_macro_expands_into_lists_the_macro_rules_readings() {
    let source = indoc! {r#"
        module CLAIMMACRO
          syntax Kw ::= "abc" [token, prec(1)]
          syntax Exp ::= kw(Kw) | "stop" | a() | b() | lit() | plain()
          syntax GeneratedTopCell ::= "<top>" Exp "</top>" [symbol(top)]
          rule lit() => kw(abc) [macro]
          rule plain() => stop [macro]
          rule [step]: <top> a() => stop </top>
          claim [cLit]: <top> a() => lit() </top>
          claim [cPlain]: <top> b() => plain() </top>
        endmodule
    "#};
    let expanded = k_rust::kompile::expand_macros(&rules(source, "CLAIMMACRO"))
        .expect("the macros should expand");
    let modules = module_to_kore(&expanded, "CLAIMMACRO").expect("KORE modules should emit");
    let definition = k_rust::kore::ast::Definition {
        attributes: k_rust::kore::ast::Attributes(Vec::new()),
        modules: vec![modules.semantics],
    };
    // A claim lists its frontend readings in `kRustClaimReadings`, which its proof takes.
    let claim_readings = |label: &str| {
        definition
            .modules
            .iter()
            .flat_map(|module| &module.sentences)
            .find_map(|sentence| match sentence {
                Sentence::Claim { attributes, .. }
                    if attributes.0.iter().any(|attribute| {
                        matches!(attribute, Pattern::Application { symbol, arguments }
                            if symbol.name == "label"
                                && arguments == &[Pattern::String(label.into())])
                    }) =>
                {
                    Some(attributes)
                }
                _ => None,
            })
            .unwrap_or_else(|| panic!("the claim {label} should be emitted"))
            .0
            .iter()
            .find_map(|attribute| match attribute {
                Pattern::Application { symbol, arguments }
                    if symbol.name == "kRustClaimReadings" =>
                {
                    Some(
                        arguments
                            .iter()
                            .map(|argument| match argument {
                                Pattern::String(text) => text.as_utf8().expect("UTF-8").to_owned(),
                                other => panic!("a reading argument is a string: {other}"),
                            })
                            .collect::<Vec<_>>(),
                    )
                }
                _ => None,
            })
    };
    let lit = claim_readings("CLAIMMACRO.cLit").unwrap_or_default();
    assert!(
        lit.windows(2)
            .any(|pair| pair == ["literal-own-prec-in-rule-view", "literal-first"]),
        "{lit:?}"
    );
    let plain = claim_readings("CLAIMMACRO.cPlain").unwrap_or_default();
    assert!(
        !plain
            .iter()
            .any(|text| text == "literal-own-prec-in-rule-view"),
        "{plain:?}"
    );
}

/// A claim lists the reading as an axiom does, compiled from K source: `cBeyond`, whose sides
/// hold `#token("x y", "Key")`, which `Key`'s regex does not read, lists `element` on its KORE
/// claim (the backend then refuses to prove it, `UnstatedDefinedness::AxiomReading`);
/// `cInside`, whose token the regex reads, lists nothing.
#[test]
fn a_claim_holding_a_token_beyond_lists_element_from_k_source() {
    let source = indoc! {r#"
        module TOK
          syntax Key ::= r"[a-z]+" [token]
          syntax Exp ::= go(Key) | "one"
          syntax GeneratedTopCell ::= "<top>" Exp "</top>" [symbol(top)]
          rule [step]: <top> go(_) => one </top>
          claim [cBeyond]: <top> go(#token("x y", "Key")) => one </top>
          claim [cInside]: <top> go(#token("ab", "Key")) => one </top>
        endmodule
    "#};
    // A definition's checks refuse claims in it, so the resolved module is emitted directly by
    // `module_to_kore`, the emission that lists a rule's or a claim's readings.
    let modules = module_to_kore(&rules(source, "TOK"), "TOK").expect("KORE modules should emit");
    let definition = k_rust::kore::ast::Definition {
        attributes: k_rust::kore::ast::Attributes(Vec::new()),
        modules: vec![modules.semantics],
    };
    assert_eq!(
        axiom_readings(&definition, "TOK.cBeyond"),
        Some(vec![
            "hookless-token-beyond-regex".to_owned(),
            "element".to_owned(),
        ])
    );
    assert_eq!(axiom_readings(&definition, "TOK.cInside"), None);
}

/// The token productions that decide the point are the definition's, not the main module's
/// view alone: a rule of a module that imports its syntax privately, which the main module does
/// not see, holds a lexed token of `Key` and lists nothing (`lexed`), nor does `#token("x",
/// "Id")`, whose regex stands in `Id`'s program-parsing module (`idToken`); `#token("x y",
/// "Id")`, which no production of `Id` reads, lists `element` (`idBeyond`).
#[test]
fn the_token_productions_deciding_beyond_regex_are_the_definitions() {
    let source = indoc! {r#"
        module TOK-SYNTAX
          imports ID-SYNTAX
          syntax Key ::= r"%[a-z]+" [token]
          syntax Exp ::= go(Key) | name(Id) | "stop"
        endmodule
        module TOK-RULES
          imports private TOK-SYNTAX
          rule [lexed]: go(%ab) => stop
          rule [idToken]: name(#token("x", "Id")) => stop
          rule [idBeyond]: name(#token("x y", "Id")) => stop
        endmodule
        module TOK
          imports TOK-RULES
          imports ID
          configuration <k> $PGM:K </k>
        endmodule
    "#};
    let definition = compiled_probe(source, "TOK");
    for label in ["TOK-RULES.lexed", "TOK-RULES.idToken"] {
        assert_eq!(axiom_readings(&definition, label), None, "{label}");
    }
    assert_eq!(
        axiom_readings(&definition, "TOK-RULES.idBeyond"),
        Some(vec![
            "hookless-token-beyond-regex".to_owned(),
            "element".to_owned()
        ])
    );
}
