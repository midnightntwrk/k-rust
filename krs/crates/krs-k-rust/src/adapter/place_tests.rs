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
/// in the revision with shift zero, and every line one later: a whitespace-only edit, a newline
/// and spaces, before every item.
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

    /// The lines the edit inserts before every item.
    const fn lines(&self) -> u32 {
        if self.shift == 0 { 0 } else { 1 }
    }

    /// The authored item of a token at byte `start` of `file`: bytes `start - 4 .. start + 20`,
    /// from line `start / 10` column 5 to the next line's column 2 (the edit's line included).
    fn item(&self, file: &SourceFileId, start: u32) -> OriginFrame {
        OriginFrame::AuthoredItem {
            range: SourceRange::new(
                file.clone(),
                start - 4 + self.shift,
                start + 20 + self.shift,
            )
            .unwrap(),
            start: krs_ir::Position::new(start / 10 + self.lines(), 5).unwrap(),
            end: krs_ir::Position::new(start / 10 + 1 + self.lines(), 2).unwrap(),
        }
    }

    /// An origin whose authored frame is `start..end` and whose Definition-IR frame names `id`.
    fn lowered(&self, key: &str, start: u32, end: u32, id: Option<StableItemId>) -> NodeOrigin {
        let mut stack = OriginStack::authored(self.range(start, end));
        stack.push(self.item(&self.file, start));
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
        stack.push(self.item(&self.dependency, start));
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
        stack.push(self.item(&self.framework, start));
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
        stack.push(self.item(&self.file, 300));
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
        let mut origin =
            OriginStack::authored(self.range(start, start + u32::try_from(text.len()).unwrap()));
        origin.push(self.item(&self.file, start));
        DefinitionSentence::Raw(krs_ir::RawSentence {
            origin: NodeOrigin::new(SourceMapKey::new(key).unwrap(), origin),
            kind: krs_ir::RawSentenceKind::Rule,
            text: text.to_owned(),
            line: line + self.shift,
            column: 1,
            text_start: None,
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
    kore_attribute(
        attributes,
        "org'Stop'kframework'Stop'attributes'Stop'Source",
    )
}

fn kore_location(attributes: &Attributes) -> Option<String> {
    kore_attribute(
        attributes,
        "org'Stop'kframework'Stop'attributes'Stop'Location",
    )
}

fn kore_attribute(attributes: &Attributes, name: &str) -> Option<String> {
    attributes.0.iter().find_map(|attribute| match attribute {
        Pattern::Application { symbol, arguments } if symbol.name == name => {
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
    compiled_attributes(kore, name, kore_source)
}

/// The `Location` of the KORE sentence [`compiled_source`] finds.
fn compiled_location(kore: &str, name: &str) -> Option<String> {
    compiled_attributes(kore, name, kore_location)
}

fn compiled_attributes(
    kore: &str,
    name: &str,
    read: fn(&Attributes) -> Option<String>,
) -> Option<String> {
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
            } if sort == name => Some(read(attributes)),
            KoreSentence::SymbolDeclaration {
                symbol, attributes, ..
            } if symbol.name == name => Some(read(attributes)),
            KoreSentence::Axiom { attributes, .. }
                if attributes.0.iter().any(|attribute| {
                    matches!(attribute, Pattern::Application { symbol, arguments }
                        if symbol.name == "label"
                            && matches!(arguments.as_slice(), [Pattern::String(label)]
                                if label.as_utf8().ok() == Some(name)))
                }) =>
            {
                Some(read(attributes))
            }
            _ => None,
        })
        .unwrap_or_else(|| panic!("the compiled definition declares {name}"))
}

/// A placed sentence's `Source` names its file and its `Location` the span of the item it was
/// written at ([`krs_ir_levels::place::item_span`]); a derived sentence has neither.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "One assertion per sentence kind the place rule distinguishes."
)]
fn a_sentence_has_a_source_exactly_when_the_author_wrote_it_at_an_item() {
    let definition = placed_definition(&Revision::new(0));
    let adapted = adapt_definition(&definition).unwrap();
    let attributes = |module: &str, pick: &dyn Fn(&Sentence) -> bool| {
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
        (
            sentence
                .attributes()
                .get_str(SOURCE_ATTRIBUTE)
                .map(str::to_owned),
            sentence.attributes().location().map(|location| {
                [
                    location.start_line,
                    location.start_column,
                    location.end_line,
                    location.end_column,
                ]
            }),
        )
    };
    let source = |module: &str, pick: &dyn Fn(&Sentence) -> bool| attributes(module, pick).0;
    let location = |module: &str, pick: &dyn Fn(&Sentence) -> bool| attributes(module, pick).1;
    // The item of a token at byte `start` (`Revision::item`).
    let item = |start: u32| Some([start / 10, 5, start / 10 + 1, 2]);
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

    // Each placed sentence's `Location` is its item's span; a derived or framework sentence has
    // none.
    assert_eq!(location(SYNTAX, &production("bar")), item(100));
    assert_eq!(location(SYNTAX, &production("krsHelper")), None);
    assert_eq!(
        location(
            SYNTAX,
            &|sentence| matches!(sentence, Sentence::SyntaxSort { sort, .. } if sort.name == "Value")
        ),
        item(30)
    );
    assert_eq!(
        location(
            SYNTAX,
            &|sentence| matches!(sentence, Sentence::SyntaxSort { sort, .. } if sort.name == "Base")
        ),
        item(60),
        "a composed package's sentence has its span in its own file"
    );
    assert_eq!(location(SYNTAX, &subsort("Value")), item(50));
    assert_eq!(location(SYNTAX, &subsort("KResult")), None);
    assert_eq!(
        location(
            SYNTAX,
            &|sentence| matches!(sentence, Sentence::SyntaxSort { sort, .. } if sort.name == "KResult")
        ),
        None
    );
    assert_eq!(
        location(MAIN, &|sentence| matches!(
            sentence,
            Sentence::Configuration { .. }
        )),
        item(300)
    );
    assert_eq!(
        location(MAIN, &|sentence| matches!(sentence, Sentence::Rule { .. })),
        item(400)
    );

    // A module's file is named the same way; a package's module is no item, so it has no span.
    for module in &adapted.definition().modules {
        assert_eq!(
            module.attributes.get_str(SOURCE_ATTRIBUTE),
            Some("smoke-semantics/src/lib.rs"),
            "{}",
            module.name
        );
        assert_eq!(module.attributes.location(), None, "{}", module.name);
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
    assert_eq!(
        compiled_location(kore, "SortValue"),
        Some("Location(3,5,4,2)".to_owned())
    );
    assert_eq!(
        compiled_location(kore, "Lblbar"),
        Some("Location(10,5,11,2)".to_owned())
    );
    assert_eq!(
        compiled_location(kore, "foo-to-bar"),
        Some("Location(40,5,41,2)".to_owned())
    );
    assert_eq!(compiled_location(kore, "LblkrsHelper"), None);
    assert_eq!(compiled_location(kore, "SortKResult"), None);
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

/// `text` with every `Location` attribute removed and every whitespace character dropped.
fn without_locations(text: &str) -> String {
    const LOCATION: &str = "org'Stop'kframework'Stop'attributes'Stop'Location{}(\"Location(";
    let mut rest = text;
    let mut kept = String::new();
    while let Some(start) = rest.find(LOCATION) {
        kept.push_str(&rest[..start]);
        let after = &rest[start..];
        let end = after.find(")\")").expect("a Location attribute closes") + 3;
        rest = after[end..].trim_start().trim_start_matches(',');
    }
    kept.push_str(rest);
    kept.replace(",]", "]")
        .chars()
        .filter(|character| !character.is_whitespace())
        .collect::<String>()
        .replace(",]", "]")
}

/// Place is not identity: moving every item by whitespace (bytes and lines) moves each placed
/// sentence's `Location` and nothing else of the compiled native definition: every other
/// attribute, every label and every `UNIQUE'Unds'ID` stay as they were.
#[test]
fn a_whitespace_edit_moves_location_and_nothing_else() {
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
    assert_ne!(before.definition_kore, after.definition_kore);
    for (before, after) in [
        (&before.definition_kore, &after.definition_kore),
        (
            &before.syntax_definition_kore,
            &after.syntax_definition_kore,
        ),
        (&before.macros_kore, &after.macros_kore),
    ] {
        assert_eq!(without_locations(before), without_locations(after));
    }
    assert_eq!(
        compiled_location(&before.definition_kore, "foo-to-bar"),
        Some("Location(40,5,41,2)".to_owned())
    );
    assert_eq!(
        compiled_location(&after.definition_kore, "foo-to-bar"),
        Some("Location(41,5,42,2)".to_owned())
    );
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
/// in the author's file. Without the text's position in the file, its span is the invocation's.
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
            // No position in the text is known in the file: the whole invocation's span.
            (
                k_rust::definition::LOCATION_ATTRIBUTE.to_owned(),
                serde_json::json!([50, 5, 51, 2])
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
            "org'Stop'kframework'Stop'attributes'Stop'Location",
            "org'Stop'kframework'Stop'attributes'Stop'Source"
        ]
    );
    assert_eq!(
        kore_source(axiom),
        Some("Source(smoke-semantics/src/lib.rs)".to_owned())
    );
}

/// Where the text's first character in the file is known, a `raw_k!` sentence's `Location` is
/// its K sentence's span there: k-rust's reader locates the sentence in the wrapper module, and
/// the text's lines and columns are the file's, the first line's shifted by the text's start.
#[test]
fn a_raw_sentence_s_location_is_its_text_s_span_in_the_file() {
    let revision = Revision::new(0);
    let with_start = |key: &str, start: u32, line: u32, text: &str, at: (u32, u32)| {
        let DefinitionSentence::Raw(mut raw) = revision.raw(key, start, line, text) else {
            unreachable!()
        };
        raw.text_start = Some(krs_ir::Position::new(at.0, at.1).unwrap());
        DefinitionSentence::Raw(raw)
    };
    let definition = placed_definition_with(
        &revision,
        vec![
            with_start(
                "def.raw.one-line",
                600,
                60,
                "rule foo => bar [label(raw-one)]",
                (60, 14),
            ),
            with_start(
                "def.raw.two-lines",
                700,
                70,
                "rule foo\n    => bar [label(raw-two)]",
                (71, 5),
            ),
        ],
    );
    let adapted = adapt_definition(&definition).unwrap();
    let location = |label: &str| {
        main_sentence(&adapted, |sentence| {
            sentence.attributes().get_str("label") == Some(label)
        })
        .attributes()
        .location()
        .map(|location| {
            [
                location.start_line,
                location.start_column,
                location.end_line,
                location.end_column,
            ]
        })
    };
    // `rule foo => bar [label(raw-one)]` is 32 characters from column 14.
    assert_eq!(location("raw-one"), Some([60, 14, 60, 46]));
    // The second line, `    => bar [label(raw-two)]`, ends after its 27th character.
    assert_eq!(location("raw-two"), Some([71, 5, 72, 28]));
    // Without the text's start, the whole invocation's span.
    assert_eq!(location("raw-foo-bar"), Some([50, 5, 51, 2]));
}

/// k-rust's unused-variable check counts occurrences in the K it reads. A lowered rule whose
/// rest occurs once there (as a rest KRS leaves outside a rewrite it writes inside a cell) gives
/// no warning, since the count is of KRS's lowering, not the author's text; a `raw_k!` rule's
/// variable used once warns, the author's.
#[test]
fn an_unused_variable_is_the_author_s_in_raw_text_only() {
    let revision = Revision::new(0);
    let value = DefinitionSortRef::declared(SymbolId::new("sort.value").unwrap());
    let k_item = DefinitionSortRef::declared(SymbolId::new("sort.kitem").unwrap());
    let application = |key: &str, id: &str| {
        DefinitionTerm::application(
            revision.node(key, 600, 603),
            value.clone(),
            krs_ir::ApplicationRef::Declared(SymbolId::new(id).unwrap()),
            Vec::new(),
        )
    };
    let rest = DefinitionTerm::variable(
        revision.node("def.term.rest.tail", 604, 606),
        value.clone(),
        semantic_id("tail"),
    );
    let lowered = DefinitionSentence::Rule(
        RuleSentence::new(
            revision.lowered(
                "def.rule.drop-rest",
                600,
                610,
                Some(item("smoke", "drop_rest", ItemKind::Rule)),
            ),
            LabelIdentity::new(LabelId::new("rule.drop-rest").unwrap(), "drop-rest").unwrap(),
            SentenceKind::Transition,
            vec![krs_ir_levels::DefinitionVariable::new(
                semantic_id("tail"),
                value.clone(),
            )],
            DefinitionTerm::rewrite(
                revision.node("def.term.rest.rewrite", 600, 610),
                DefinitionSortRef::k_sequence(),
                DefinitionTerm::k_sequence(
                    revision.node("def.term.rest.left", 600, 606),
                    k_item.clone(),
                    vec![application("def.term.rest.foo", "production.foo"), rest],
                ),
                DefinitionTerm::k_sequence(
                    revision.node("def.term.rest.right", 607, 610),
                    k_item,
                    vec![application("def.term.rest.bar", "production.bar")],
                ),
            )
            .unwrap(),
        )
        .unwrap(),
    );
    let raw = revision.raw(
        "def.raw.unused",
        700,
        70,
        "rule foo ~> Rest:K => bar [label(raw-unused)]",
    );
    let definition = placed_definition_with(&revision, vec![lowered, raw]);
    let compiled = compile_definition(&definition, CompileOptions::default()).unwrap();
    let unused = compiled
        .diagnostics
        .iter()
        .filter(|diagnostic| diagnostic.code.as_str() == "UnusedVariable")
        .collect::<Vec<_>>();
    assert_eq!(unused.len(), 1, "{:?}", compiled.diagnostics);
    assert_eq!(
        unused[0].source_map_key,
        Some(SourceMapKey::new("def.raw.unused").unwrap())
    );
    assert!(
        unused[0].message.contains("'Rest'"),
        "{}",
        unused[0].message
    );
    assert_eq!(
        unused[0].code.kind(),
        krs_diagnostic::codes::CodeKind::Author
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
