//! A native sentence's place (`Source`) says where the author wrote it, and nothing else.

use k_rust::{
    definition::{ProductionItem, SOURCE_ATTRIBUTE, Sentence},
    kore::{
        ast::{Attributes, Pattern, Sentence as KoreSentence},
        parser::parse_definition,
    },
};
use krs_ir::{
    ConfigurationRoot, FixedCell, FixedConfiguration, FixedConfigurationVariable,
    FixedInitializerCell, ItemKind, ModuleId, NodeOrigin, OriginFrame, OriginStack,
    RangedOriginKind, SentenceKind, SourceFileId, SourceMapKey, SourceRange, StableItemId,
    TransformationOriginKind,
    testing::{digest, digest_with, item, item_in, package, package_with, smoke_package},
};
use krs_ir_levels::{
    DefinitionIr, DefinitionModule, DefinitionSentence, DefinitionSortRef, DefinitionTerm, LabelId,
    LabelIdentity, ProductionItem as IrProductionItem, ProductionSentence, RuleSentence,
    SubsortSentence, SymbolId, SymbolKind, SyntaxSortSentence,
};

use crate::{
    CompileOptions, adapt_definition, compile_definition,
    test_fixtures::{semantic_id, symbol},
};

/// Builds origins in one source revision whose authored bytes all lie `shift` bytes later than
/// in the revision with shift zero: a whitespace-only edit before every item.
struct Revision {
    file: SourceFileId,
    /// The file of the same path in a composed package, `base-semantics`.
    dependency: SourceFileId,
    /// A file of KRS's framework package, whose sentences are KRS's own.
    framework: SourceFileId,
    shift: u32,
}

impl Revision {
    fn new(shift: u32) -> Self {
        let digest = if shift == 0 {
            digest()
        } else {
            digest_with("fedcba9876543210".repeat(4))
        };
        Self {
            file: SourceFileId::new(smoke_package(), "src/lib.rs", digest.clone()).unwrap(),
            dependency: SourceFileId::new(base_package(), "src/lib.rs", digest.clone()).unwrap(),
            framework: SourceFileId::new(framework_package(), "src/lib.rs", digest).unwrap(),
            shift,
        }
    }

    fn range(&self, start: u32, end: u32) -> SourceRange {
        SourceRange::new(self.file.clone(), start + self.shift, end + self.shift).unwrap()
    }

    /// An origin whose authored frame is `start..end` and whose Definition-IR frame names `id`.
    fn lowered(&self, key: &str, start: u32, end: u32, id: Option<StableItemId>) -> NodeOrigin {
        let mut stack = OriginStack::authored(self.range(start, end));
        stack.push(OriginFrame::Transformation {
            kind: TransformationOriginKind::DefinitionIr,
            item: id,
            label: None,
        });
        NodeOrigin::new(SourceMapKey::new(key).unwrap(), stack)
    }

    /// An origin in the composed package's file whose Definition-IR frame names its sort `name`.
    fn dependency(&self, key: &str, start: u32, name: &str) -> NodeOrigin {
        let range = SourceRange::new(
            self.dependency.clone(),
            start + self.shift,
            start + 4 + self.shift,
        )
        .unwrap();
        let mut stack = OriginStack::authored(range);
        stack.push(OriginFrame::Transformation {
            kind: TransformationOriginKind::DefinitionIr,
            item: Some(item_in(base_package(), "base", name, ItemKind::Sort)),
            label: None,
        });
        NodeOrigin::new(SourceMapKey::new(key).unwrap(), stack)
    }

    /// An origin in the framework package's file whose Definition-IR frame names the framework
    /// sort `name`.
    fn framework(&self, key: &str, start: u32, name: &str) -> NodeOrigin {
        let range = SourceRange::new(
            self.framework.clone(),
            start + self.shift,
            start + 5 + self.shift,
        )
        .unwrap();
        let mut stack = OriginStack::authored(range);
        stack.push(OriginFrame::Transformation {
            kind: TransformationOriginKind::DefinitionIr,
            item: Some(item_in(framework_package(), "krs", name, ItemKind::Sort)),
            label: None,
        });
        NodeOrigin::new(SourceMapKey::new(key).unwrap(), stack)
    }

    /// The configuration's origin: its Definition-IR frame names no item, its attribute's
    /// macro-invocation frame names the configuration struct.
    fn configuration(&self, key: &str) -> NodeOrigin {
        let mut stack = OriginStack::authored(self.range(300, 307));
        stack.push(OriginFrame::Ranged {
            kind: RangedOriginKind::MacroInvocation,
            range: self.range(280, 299),
            item: Some(item("smoke", "Machine", ItemKind::Configuration)),
            label: None,
        });
        stack.push(OriginFrame::Transformation {
            kind: TransformationOriginKind::DefinitionIr,
            item: None,
            label: None,
        });
        NodeOrigin::new(SourceMapKey::new(key).unwrap(), stack)
    }

    /// A `raw_k!` rule whose text literal starts at `start`; its invocation's line moves with
    /// the edit, as the text does.
    fn raw(&self, key: &str, start: u32, line: u32, text: &str) -> DefinitionSentence {
        DefinitionSentence::Raw(krs_ir::RawSentence {
            origin: self.node(key, start, start + u32::try_from(text.len()).unwrap()),
            kind: krs_ir::RawSentenceKind::Rule,
            text: text.to_owned(),
            line: line + self.shift,
            column: 1,
            builtin_sorts: std::collections::BTreeSet::new(),
        })
    }

    /// A node inside a sentence, at `start..end`.
    fn node(&self, key: &str, start: u32, end: u32) -> NodeOrigin {
        NodeOrigin::new(
            SourceMapKey::new(key).unwrap(),
            OriginStack::authored(self.range(start, end)),
        )
    }
}

/// A package the root composes, whose file has the root's path.
fn base_package() -> krs_ir::PackageId {
    package("ORG-EXAMPLE-BASE", "base-semantics")
}

fn framework_package() -> krs_ir::PackageId {
    package_with("KRS-FRAMEWORK", "krs", "0.1.0", "framework")
}

const SYNTAX: &str = "PLACE-SYNTAX";
const MAIN: &str = "PLACE";

/// A definition with one sentence of each placed kind and one derived production, every
/// origin in `revision`.
fn placed_definition(revision: &Revision) -> DefinitionIr {
    placed_definition_with(revision, Vec::new())
}

/// [`placed_definition`] with `extra` sentences at the end of its main module.
#[expect(
    clippy::too_many_lines,
    reason = "Builds one sentence of each kind the place rule distinguishes."
)]
fn placed_definition_with(revision: &Revision, extra: Vec<DefinitionSentence>) -> DefinitionIr {
    let k_item = SymbolId::new("sort.kitem").unwrap();
    let k_result = SymbolId::new("sort.kresult").unwrap();
    let value = SymbolId::new("sort.value").unwrap();
    let foo = SymbolId::new("production.foo").unwrap();
    let bar = SymbolId::new("production.bar").unwrap();
    let sort = |key, id, name, start| {
        DefinitionSentence::SyntaxSort(
            SyntaxSortSentence::new(
                revision.lowered(
                    key,
                    start,
                    start + 5,
                    Some(item("smoke", name, ItemKind::Sort)),
                ),
                symbol(id, name, SymbolKind::Sort),
            )
            .unwrap(),
        )
    };
    let production = |key: &str, id, label, text, name: &str, start| {
        DefinitionSentence::Production(
            ProductionSentence::new(
                revision.lowered(
                    key,
                    start,
                    start + 3,
                    Some(item("smoke", name, ItemKind::Constructor)),
                ),
                symbol(id, label, SymbolKind::Production),
                DefinitionSortRef::declared(value.clone()),
                vec![
                    IrProductionItem::terminal(
                        revision.node(&format!("{key}.item"), start, start + 3),
                        text,
                    )
                    .unwrap(),
                ],
                Vec::new(),
            )
            .unwrap(),
        )
    };
    let syntax = DefinitionModule::new(
        revision.lowered("def.module.syntax", 100, 103, None),
        ModuleId::new(SYNTAX).unwrap(),
        Vec::new(),
        Vec::new(),
        vec![
            production(
                "def.production.bar",
                "production.bar",
                "bar",
                "bar",
                "Bar",
                100,
            ),
            production(
                "def.production.foo",
                "production.foo",
                "foo",
                "foo",
                "Foo",
                110,
            ),
            // A production KRS derives (a `__krs` helper): no item of the author's is it.
            production(
                "def.production.helper",
                "production.helper",
                "krsHelper",
                "helper",
                "__krs_helper_Value",
                120,
            ),
            // The framework's sorts and subsort, KRS's own scaffolding.
            DefinitionSentence::SyntaxSort(
                SyntaxSortSentence::new(
                    revision.framework("def.sort.kitem", 10, "KItem"),
                    symbol("sort.kitem", "KItem", SymbolKind::Sort),
                )
                .unwrap(),
            ),
            DefinitionSentence::SyntaxSort(
                SyntaxSortSentence::new(
                    revision.framework("def.sort.kresult", 20, "KResult"),
                    symbol("sort.kresult", "KResult", SymbolKind::Sort),
                )
                .unwrap(),
            ),
            sort("def.sort.value", "sort.value", "Value", 30),
            // A sort the composed package declares, in its own `src/lib.rs`.
            DefinitionSentence::SyntaxSort(
                SyntaxSortSentence::new(
                    revision.dependency("def.sort.base", 60, "Base"),
                    symbol("sort.base", "Base", SymbolKind::Sort),
                )
                .unwrap(),
            ),
            DefinitionSentence::Subsort(SubsortSentence::new(
                revision.framework("def.subsort.kresult-kitem", 40, "KResult"),
                DefinitionSortRef::declared(k_result.clone()),
                DefinitionSortRef::declared(k_item.clone()),
            )),
            DefinitionSentence::Subsort(SubsortSentence::new(
                revision.lowered(
                    "def.subsort.value-kresult",
                    50,
                    55,
                    Some(item("smoke", "Value", ItemKind::Sort)),
                ),
                DefinitionSortRef::declared(value.clone()),
                DefinitionSortRef::declared(k_result),
            )),
        ],
    );
    let cell = SymbolId::new("cell.k").unwrap();
    let program = semantic_id("program");
    let configuration = DefinitionSentence::Configuration(
        FixedConfiguration::new(
            revision.configuration("def.configuration"),
            semantic_id("configuration.machine"),
            ConfigurationRoot::GeneratedTop,
            vec![
                FixedCell::leaf(
                    revision.node("def.cell.k", 310, 311),
                    cell.clone(),
                    "k",
                    Vec::new(),
                    DefinitionSortRef::k_sequence(),
                )
                .unwrap(),
            ],
            revision.node("def.initializer", 320, 324),
            semantic_id("initializer.machine"),
            vec![
                FixedConfigurationVariable::new(
                    revision.node("def.initializer.program", 330, 333),
                    program.clone(),
                    "PGM",
                    DefinitionSortRef::declared(value.clone()),
                    true,
                )
                .unwrap(),
            ],
            vec![FixedInitializerCell::term(
                revision.node("def.initializer.cell", 340, 341),
                cell,
                DefinitionTerm::k_sequence(
                    revision.node("def.term.init.sequence", 342, 345),
                    DefinitionSortRef::declared(k_item),
                    vec![DefinitionTerm::variable(
                        revision.node("def.term.init.program", 346, 349),
                        DefinitionSortRef::declared(value.clone()),
                        program,
                    )],
                ),
            )],
        )
        .unwrap(),
    );
    let rewrite = DefinitionTerm::rewrite(
        revision.node("def.term.rule.rewrite", 410, 420),
        DefinitionSortRef::declared(value.clone()),
        DefinitionTerm::application(
            revision.node("def.term.rule.foo", 410, 413),
            DefinitionSortRef::declared(value.clone()),
            krs_ir::ApplicationRef::Declared(foo),
            Vec::new(),
        ),
        DefinitionTerm::application(
            revision.node("def.term.rule.bar", 417, 420),
            DefinitionSortRef::declared(value),
            krs_ir::ApplicationRef::Declared(bar),
            Vec::new(),
        ),
    )
    .unwrap();
    let rule = DefinitionSentence::Rule(
        RuleSentence::new(
            revision.lowered(
                "def.rule.foo-to-bar",
                400,
                410,
                Some(item("smoke", "foo_to_bar", ItemKind::Rule)),
            ),
            LabelIdentity::new(LabelId::new("rule.foo-to-bar").unwrap(), "foo-to-bar").unwrap(),
            SentenceKind::Transition,
            Vec::new(),
            rewrite,
        )
        .unwrap(),
    );
    let main = DefinitionModule::new(
        revision.lowered("def.module.main", 100, 103, None),
        ModuleId::new(MAIN).unwrap(),
        vec![ModuleId::new(SYNTAX).unwrap()],
        Vec::new(),
        [
            vec![
                configuration,
                rule,
                revision.raw(
                    "def.raw.foo-bar",
                    500,
                    30,
                    "rule foo => bar [label(raw-foo-bar)]",
                ),
            ],
            extra,
        ]
        .concat(),
    );
    DefinitionIr::new(ModuleId::new(MAIN).unwrap(), vec![main, syntax]).unwrap()
}

fn kore_source(attributes: &Attributes) -> Option<String> {
    attributes.0.iter().find_map(|attribute| match attribute {
        Pattern::Application { symbol, arguments }
            if symbol.name == "org'Stop'kframework'Stop'attributes'Stop'Source" =>
        {
            match arguments.as_slice() {
                [Pattern::String(value)] => Some(value.as_utf8().unwrap().to_owned()),
                _ => None,
            }
        }
        _ => None,
    })
}

/// The `Source` of the KORE sort, symbol or labelled axiom named `name` in the compiled
/// definition `kore`, which must declare it.
fn compiled_source(kore: &str, name: &str) -> Option<String> {
    let definition = parse_definition(kore).unwrap();
    definition
        .modules
        .iter()
        .flat_map(|module| &module.sentences)
        .find_map(|sentence| match sentence {
            KoreSentence::SortDeclaration {
                name: sort,
                attributes,
                ..
            } if sort == name => Some(kore_source(attributes)),
            KoreSentence::SymbolDeclaration {
                symbol, attributes, ..
            } if symbol.name == name => Some(kore_source(attributes)),
            KoreSentence::Axiom { attributes, .. }
                if attributes.0.iter().any(|attribute| {
                    matches!(attribute, Pattern::Application { symbol, arguments }
                        if symbol.name == "label"
                            && matches!(arguments.as_slice(), [Pattern::String(label)]
                                if label.as_utf8().ok() == Some(name)))
                }) =>
            {
                Some(kore_source(attributes))
            }
            _ => None,
        })
        .unwrap_or_else(|| panic!("the compiled definition declares {name}"))
}

#[test]
fn a_sentence_has_a_source_exactly_when_the_author_wrote_it_at_an_item() {
    let definition = placed_definition(&Revision::new(0));
    let adapted = adapt_definition(&definition).unwrap();
    let source = |module: &str, pick: &dyn Fn(&Sentence) -> bool| {
        let module = adapted
            .definition()
            .modules
            .iter()
            .find(|candidate| candidate.name == module)
            .unwrap();
        let sentence = module
            .local_sentences
            .iter()
            .find(|sentence| pick(sentence))
            .expect("the sentence is adapted");
        sentence
            .attributes()
            .get_str(SOURCE_ATTRIBUTE)
            .map(str::to_owned)
    };
    let production = |name: &'static str| move |sentence: &Sentence| matches!(sentence, Sentence::Production { label: Some(label), .. } if label.name == name);
    // A place names the file's package and its package-relative path: the root's file and the
    // composed package's file of the same path are two places.
    let here = Some("smoke-semantics/src/lib.rs".to_owned());
    assert_eq!(source(SYNTAX, &production("bar")), here);
    assert_eq!(
        source(
            SYNTAX,
            &|sentence| matches!(sentence, Sentence::SyntaxSort { sort, .. } if sort.name == "Base")
        ),
        Some("base-semantics/src/lib.rs".to_owned())
    );
    assert_eq!(source(SYNTAX, &production("krsHelper")), None);
    assert_eq!(
        source(
            SYNTAX,
            &|sentence| matches!(sentence, Sentence::SyntaxSort { sort, .. } if sort.name == "Value")
        ),
        here
    );
    let subsort = |child: &'static str| {
        move |sentence: &Sentence| {
            matches!(sentence, Sentence::Production { label: None, items, .. }
                if matches!(items.as_slice(), [ProductionItem::NonTerminal { sort, .. }] if sort.name == child))
        }
    };
    assert_eq!(
        source(SYNTAX, &subsort("Value")),
        here,
        "a subsort the author declared has a place"
    );
    // The framework package's sentences are KRS's own: no place.
    assert_eq!(
        source(
            SYNTAX,
            &|sentence| matches!(sentence, Sentence::SyntaxSort { sort, .. } if sort.name == "KResult")
        ),
        None
    );
    assert_eq!(source(SYNTAX, &subsort("KResult")), None);
    assert_eq!(
        source(MAIN, &|sentence| matches!(
            sentence,
            Sentence::Configuration { .. }
        )),
        here
    );
    assert_eq!(
        source(MAIN, &|sentence| matches!(sentence, Sentence::Rule { .. })),
        here
    );

    // A module's file is named the same way.
    for module in &adapted.definition().modules {
        assert_eq!(
            module.attributes.get_str(SOURCE_ATTRIBUTE),
            Some("smoke-semantics/src/lib.rs"),
            "{}",
            module.name
        );
    }

    // The compiled KORE says the same of each sentence.
    let compiled = compile_definition(&definition, CompileOptions::default()).unwrap();
    let kore = &compiled.definition_kore;
    let here = Some("Source(smoke-semantics/src/lib.rs)".to_owned());
    assert_eq!(compiled_source(kore, "SortValue"), here);
    assert_eq!(
        compiled_source(kore, "SortBase"),
        Some("Source(base-semantics/src/lib.rs)".to_owned())
    );
    assert_eq!(compiled_source(kore, "Lblbar"), here);
    assert_eq!(compiled_source(kore, "foo-to-bar"), here);
    assert_eq!(compiled_source(kore, "LblkrsHelper"), None);
    assert_eq!(compiled_source(kore, "SortKResult"), None);
}

/// The K text's `// KRS` line asks the same predicate as the native `Source`: of the sentences
/// it annotates, it names exactly those with a place, and it spells their file alike.
#[test]
fn the_krs_line_names_the_placed_sentences_and_their_files_alike() {
    let definition = placed_definition(&Revision::new(0));
    let sources = krs_compiler::SentenceSources::new(&definition);
    for module in definition.modules() {
        for sentence in module.sentences() {
            if matches!(
                sentence,
                DefinitionSentence::Rule(_)
                    | DefinitionSentence::Configuration(_)
                    | DefinitionSentence::Production(_)
            ) {
                let source = sources.source(sentence);
                assert_eq!(source.is_some(), sentence.has_place(), "{sentence:?}");
                // and spells its file as the native `Source` does.
                if let Some(source) = source {
                    assert_eq!(
                        Some(format!("{}/{}", source.package(), source.file())),
                        krs_ir_levels::place::authored_range(sentence.origin())
                            .map(|range| krs_ir_levels::place::file_name(&range.file)),
                    );
                }
            }
        }
    }
}

/// Place is not identity: moving every item by whitespace changes the Definition IR's byte
/// ranges and file digest, and not one byte of the compiled native definition.
#[test]
fn a_whitespace_edit_changes_no_byte_of_the_native_definition() {
    let before = compile_definition(
        &placed_definition(&Revision::new(0)),
        CompileOptions::default(),
    )
    .unwrap();
    let after = compile_definition(
        &placed_definition(&Revision::new(7)),
        CompileOptions::default(),
    )
    .unwrap();
    assert_eq!(before.definition_kore, after.definition_kore);
    assert_eq!(before.syntax_definition_kore, after.syntax_definition_kore);
    assert_eq!(before.macros_kore, after.macros_kore);
}

fn main_sentence(
    adapted: &crate::AdaptedDefinition,
    pick: impl Fn(&Sentence) -> bool,
) -> &Sentence {
    adapted
        .definition()
        .modules
        .iter()
        .find(|module| module.name == MAIN)
        .unwrap()
        .local_sentences
        .iter()
        .find(|sentence| pick(sentence))
        .expect("the sentence is adapted")
}

/// A `raw_k!` sentence says where its author wrote it and what the author wrote, nothing else:
/// k-rust's reader parses the text in a wrapper module, whose name and coordinates are no place
/// in the author's file.
#[test]
fn a_raw_sentence_has_its_place_and_its_own_attributes_only() {
    let definition = placed_definition(&Revision::new(0));
    let adapted = adapt_definition(&definition).unwrap();
    let raw = main_sentence(&adapted, |sentence| {
        matches!(sentence, Sentence::Bubble { .. })
    });
    assert_eq!(
        raw.attributes().entries(),
        std::collections::BTreeMap::from([
            ("label".to_owned(), serde_json::json!("raw-foo-bar")),
            (
                SOURCE_ATTRIBUTE.to_owned(),
                serde_json::json!("smoke-semantics/src/lib.rs")
            ),
        ])
    );

    let compiled = compile_definition(&definition, CompileOptions::default()).unwrap();
    let kore = parse_definition(&compiled.definition_kore).unwrap();
    let axiom = kore
        .modules
        .iter()
        .find(|module| module.name == MAIN)
        .unwrap()
        .sentences
        .iter()
        .find_map(|sentence| match sentence {
            KoreSentence::Axiom { attributes, .. }
                if attributes.0.iter().any(|attribute| {
                    matches!(attribute, Pattern::Application { symbol, arguments }
                        if symbol.name == "label"
                            && matches!(arguments.as_slice(), [Pattern::String(label)]
                                if label.as_utf8().unwrap().ends_with("raw-foo-bar")))
                }) =>
            {
                Some(attributes)
            }
            _ => None,
        })
        .expect("the raw rule is compiled");
    let names = axiom
        .0
        .iter()
        .filter_map(|attribute| match attribute {
            Pattern::Application { symbol, .. } => Some(symbol.name.as_str()),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(
        names,
        [
            "UNIQUE'Unds'ID",
            "label",
            "org'Stop'kframework'Stop'attributes'Stop'Source"
        ]
    );
    assert_eq!(
        kore_source(axiom),
        Some("Source(smoke-semantics/src/lib.rs)".to_owned())
    );
}

/// The native loader names a rule whose text it cannot parse only by its attributes, and two
/// `raw_k!` texts of one file share their place; the error still names the text that failed.
#[test]
fn a_parse_error_in_raw_text_names_that_text_though_its_file_holds_another() {
    let revision = Revision::new(0);
    let definition = placed_definition_with(
        &revision,
        vec![revision.raw("def.raw.broken", 600, 40, "rule foo => [label(raw-broken)]")],
    );
    let Err(crate::DefinitionCompileError::Preparation(error)) =
        compile_definition(&definition, CompileOptions::default())
    else {
        panic!("the broken raw text fails the build");
    };
    let diagnostic = error
        .diagnostics()
        .iter()
        .find(|diagnostic| diagnostic.code == krs_diagnostic::codes::native::RAW_K_PARSE)
        .unwrap_or_else(|| panic!("{error}"));
    assert_eq!(
        diagnostic.source_map_key,
        Some(SourceMapKey::new("def.raw.broken").unwrap())
    );
    assert_eq!(
        diagnostic.source.as_deref(),
        Some("src/lib.rs (raw_k! 40:1)")
    );
}
