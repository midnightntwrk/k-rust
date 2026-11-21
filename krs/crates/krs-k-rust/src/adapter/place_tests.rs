//! A native sentence's place (`Source`) says where the author wrote it, and nothing else.

use k_rust::{
    definition::{SOURCE_ATTRIBUTE, Sentence},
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
    testing::{digest, digest_with, item, smoke_package},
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
            file: SourceFileId::new(smoke_package(), "src/lib.rs", digest).unwrap(),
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

    /// A node inside a sentence, at `start..end`.
    fn node(&self, key: &str, start: u32, end: u32) -> NodeOrigin {
        NodeOrigin::new(
            SourceMapKey::new(key).unwrap(),
            OriginStack::authored(self.range(start, end)),
        )
    }
}

const SYNTAX: &str = "PLACE-SYNTAX";
const MAIN: &str = "PLACE";

/// A definition with one sentence of each placed kind and one derived production, every
/// origin in `revision`.
#[expect(
    clippy::too_many_lines,
    reason = "Builds one sentence of each kind the place rule distinguishes."
)]
fn placed_definition(revision: &Revision) -> DefinitionIr {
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
            sort("def.sort.kitem", "sort.kitem", "KItem", 10),
            sort("def.sort.kresult", "sort.kresult", "KResult", 20),
            sort("def.sort.value", "sort.value", "Value", 30),
            DefinitionSentence::Subsort(SubsortSentence::new(
                revision.lowered(
                    "def.subsort.kresult-kitem",
                    40,
                    45,
                    Some(item("smoke", "KResult", ItemKind::Sort)),
                ),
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
        vec![configuration, rule],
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
    let here = Some("src/lib.rs".to_owned());
    assert_eq!(source(SYNTAX, &production("bar")), here);
    assert_eq!(source(SYNTAX, &production("krsHelper")), None);
    assert_eq!(
        source(
            SYNTAX,
            &|sentence| matches!(sentence, Sentence::SyntaxSort { sort, .. } if sort.name == "Value")
        ),
        here
    );
    assert_eq!(
        source(SYNTAX, &|sentence| matches!(
            sentence,
            Sentence::Production { label: None, .. }
        )),
        here,
        "a subsort the author declared has a place"
    );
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

    // The compiled KORE says the same of each sentence.
    let compiled = compile_definition(&definition, CompileOptions::default()).unwrap();
    let kore = &compiled.definition_kore;
    let here = Some("Source(src/lib.rs)".to_owned());
    assert_eq!(compiled_source(kore, "SortValue"), here);
    assert_eq!(compiled_source(kore, "Lblbar"), here);
    assert_eq!(compiled_source(kore, "foo-to-bar"), here);
    assert_eq!(compiled_source(kore, "LblkrsHelper"), None);

    // The K text's `// KRS` line asks the same predicate: of the sentences it annotates, it
    // names exactly those with a place.
    let sources = krs_compiler::SentenceSources::new(&definition);
    for module in definition.modules() {
        for sentence in module.sentences() {
            if matches!(
                sentence,
                DefinitionSentence::Rule(_)
                    | DefinitionSentence::Configuration(_)
                    | DefinitionSentence::Production(_)
            ) {
                assert_eq!(
                    sources.source(sentence).is_some(),
                    sentence.has_place(),
                    "{sentence:?}"
                );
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
