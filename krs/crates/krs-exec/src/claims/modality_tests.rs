//! The modality of a claim with no path attribute, on krs's own route: the claim states its
//! claim type only under a reading of `claim-without-path-attribute` (kk:t230-claim-reading (d),
//! point `claim-modality`, decided `claim-all-path` in `kcore/open-points.toml`), so a proof of it
//! records that reading, and a claim whose text writes `all-path` records none.
//!
//! Only a `raw_k!` claim can be unmarked here: a `#[k::claim]` must name `all_paths` or
//! `one_path` (`krs-syntax`), and the adapter writes that attribute on every structured claim.
//!
//! A claim whose KORE writes no modality alias, which only KORE written outside krs's compile can
//! be, takes no reading: the claim catalog refuses it.

use krs_ir::measure::Timings;
use krs_ir::{
    ApplicationRef, ConfigurationRoot, FixedCell, FixedConfiguration, FixedConfigurationVariable,
    FixedInitializerCell, ModuleId, NodeOrigin, SemanticId, SentenceKind,
};
use krs_ir_levels::{
    DefinitionIr, DefinitionModule, DefinitionSentence, DefinitionSortRef, DefinitionTerm, LabelId,
    LabelIdentity, ProductionItem, ProductionSentence, RuleSentence, SymbolId, SymbolIdentity,
    SymbolKind, SyntaxSortSentence,
};

use crate::{
    CompiledStage, Modality, ProofReport, ProveOptions, ReadingModeArg, Semantics, Verdict,
};

fn node(key: &str) -> NodeOrigin {
    krs_ir::testing::origin(key)
}

fn symbol(id: &str, name: &str, kind: SymbolKind) -> SymbolIdentity {
    SymbolIdentity::new(SymbolId::new(id).unwrap(), name, kind).unwrap()
}

/// A raw claim sentence of the main module.
fn raw_claim(key: &str, text: &str) -> DefinitionSentence {
    DefinitionSentence::Raw(krs_ir::RawSentence {
        origin: node(key),
        kind: krs_ir::RawSentenceKind::Claim,
        text: text.to_owned(),
        line: 1,
        column: 1,
        text_start: None,
        builtin_sorts: std::collections::BTreeSet::new(),
    })
}

/// A definition whose program `foo` steps to `bar`, with two raw claims of that step: `unmarked`,
/// with no path attribute, and `marked`, written `all-path`.
#[expect(
    clippy::too_many_lines,
    reason = "One hand-built definition: sorts, productions, configuration, the rule and claims."
)]
fn definition() -> DefinitionIr {
    let k_item = DefinitionSortRef::declared(SymbolId::new("sort.kitem").unwrap());
    let cmd = DefinitionSortRef::declared(SymbolId::new("sort.cmd").unwrap());
    let foo = SymbolId::new("production.foo").unwrap();
    let bar = SymbolId::new("production.bar").unwrap();
    let sort = |key: &str, id: &str, name: &str| {
        DefinitionSentence::SyntaxSort(
            SyntaxSortSentence::new(node(key), symbol(id, name, SymbolKind::Sort)).unwrap(),
        )
    };
    let constant = |id: &str, name: &str, terminal: &str| {
        DefinitionSentence::Production(
            ProductionSentence::new(
                node(&format!("def.{id}")),
                symbol(id, name, SymbolKind::Production),
                cmd.clone(),
                vec![ProductionItem::terminal(node(&format!("def.{id}.item")), terminal).unwrap()],
                Vec::new(),
            )
            .unwrap(),
        )
    };
    let syntax_id = ModuleId::new("CLAIMED-SYNTAX").unwrap();
    let syntax = DefinitionModule::new(
        node("def.module.syntax"),
        syntax_id.clone(),
        Vec::new(),
        Vec::new(),
        vec![
            sort("def.sort.kitem", "sort.kitem", "KItem"),
            sort("def.sort.cmd", "sort.cmd", "Cmd"),
            constant("production.foo", "Lblfoo", "foo"),
            constant("production.bar", "Lblbar", "bar"),
        ],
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
    let rewrite = DefinitionTerm::rewrite(
        node("def.term.rule.rewrite"),
        k_item,
        DefinitionTerm::application(
            node("def.term.rule.foo"),
            cmd.clone(),
            ApplicationRef::Declared(foo),
            Vec::new(),
        ),
        DefinitionTerm::application(
            node("def.term.rule.bar"),
            cmd,
            ApplicationRef::Declared(bar),
            Vec::new(),
        ),
    )
    .unwrap();
    let rule = DefinitionSentence::Rule(
        RuleSentence::new(
            node("def.rule.foo"),
            LabelIdentity::new(
                LabelId::new("rule.foo").unwrap(),
                "ORG-EXAMPLE-CLAIMED.rules.foo",
            )
            .unwrap(),
            SentenceKind::Transition,
            Vec::new(),
            rewrite,
        )
        .unwrap(),
    );
    let main_id = ModuleId::new("CLAIMED").unwrap();
    let main = DefinitionModule::new(
        node("def.module.main"),
        main_id.clone(),
        vec![syntax_id],
        Vec::new(),
        vec![
            configuration,
            rule,
            raw_claim(
                "def.claim.unmarked",
                "claim [unmarked]: <k> foo => bar </k>",
            ),
            raw_claim(
                "def.claim.marked",
                "claim [marked]: <k> foo => bar </k> [all-path]",
            ),
        ],
    );
    DefinitionIr::new(main_id, vec![main, syntax]).unwrap()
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

/// The proof of the claim labelled `label` in `mode`.
fn proof(semantics: &mut Semantics, label: &str, reading_mode: ReadingModeArg) -> ProofReport {
    let mut reports = semantics
        .prove(&ProveOptions {
            claims: vec![label.to_owned()],
            reading_mode,
            ..ProveOptions::default()
        })
        .unwrap_or_else(|error| panic!("{error}"));
    assert_eq!(reports.len(), 1, "{label}");
    reports.remove(0)
}

/// The registry row of a claim's modality where its text writes none.
const PARAMETER: &str = "claim-without-path-attribute";

/// The readings `report`'s proof took, as `(parameter, reading)`.
fn labelled(report: &ProofReport) -> Vec<(String, String)> {
    report
        .readings
        .iter()
        .map(|reading| (reading.parameter.clone(), reading.reading.clone()))
        .collect()
}

/// `report`'s readings of rows other than [`PARAMETER`] (the counter's, where the configuration
/// has one, which both claims leave unmentioned alike).
fn other_readings(report: &ProofReport) -> Vec<(String, String)> {
    labelled(report)
        .into_iter()
        .filter(|(parameter, _)| parameter != PARAMETER)
        .collect()
}

/// A claim with no path attribute is an all-path claim under the registry's decided reading
/// `claim-all-path` of `claim-without-path-attribute`, and its proof says so: in default mode it
/// is proven and lists that reading, which is decided, so it leaves the result the definition's;
/// in strict mode it stops at the reading's point. The same claim written `all-path` states its
/// own claim type and takes no reading of the row in either mode; the two claims' other readings
/// are the same.
#[test]
fn a_claim_without_a_path_attribute_records_the_decided_all_path_reading() {
    on_a_large_stack(|| {
        let definition = definition();
        let stage = CompiledStage::compile(&definition, &mut Timings::disabled())
            .unwrap_or_else(|error| panic!("{error}"));
        let mut semantics =
            Semantics::from_stage(&definition, stage, None, &mut Timings::disabled())
                .unwrap_or_else(|error| panic!("{error}"));

        let unmarked = proof(&mut semantics, "unmarked", ReadingModeArg::Default);
        let marked = proof(&mut semantics, "marked", ReadingModeArg::Default);
        for report in [&unmarked, &marked] {
            assert_eq!(report.modality, Modality::AllPath);
            assert_eq!(report.verdict, Verdict::Proven, "{report:?}");
            assert_eq!(
                crate::undecided_readings(&report.readings),
                None,
                "{report:?}"
            );
        }
        let all_path = (PARAMETER.to_owned(), "claim-all-path".to_owned());
        assert_eq!(
            labelled(&unmarked)
                .into_iter()
                .filter(|reading| reading.0 == PARAMETER)
                .collect::<Vec<_>>(),
            [all_path],
            "{unmarked:?}"
        );
        assert!(
            crate::decided_readings(&unmarked.readings)
                .contains(&format!("{PARAMETER} = claim-all-path")),
            "{unmarked:?}"
        );
        assert!(
            labelled(&marked)
                .iter()
                .all(|(parameter, _)| parameter != PARAMETER),
            "{marked:?}"
        );
        assert_eq!(other_readings(&unmarked), labelled(&marked));

        let strict = proof(&mut semantics, "unmarked", ReadingModeArg::Strict);
        assert!(
            strict.open_points.iter().any(|point| point == PARAMETER),
            "{strict:?}"
        );
        assert!(
            labelled(&strict)
                .iter()
                .all(|(parameter, _)| parameter != PARAMETER),
            "{strict:?}"
        );
        let strict_marked = proof(&mut semantics, "marked", ReadingModeArg::Strict);
        assert!(
            strict_marked
                .open_points
                .iter()
                .all(|point| point != PARAMETER),
            "{strict_marked:?}"
        );
    });
}

/// A one-sentence KORE definition whose module `CLAIMED` holds the claim `CLAIMED.<label>`,
/// `\top => right`, built directly rather than compiled: krs's compile writes a modality alias
/// on every claim, so only KORE written elsewhere can lack one.
fn kore_claim(label: &str, right: k_rust::kore::ast::Pattern) -> k_rust::kore::ast::Definition {
    use k_rust::kore::ast::{Attributes, Definition, Module, Pattern, Sentence, Sort, Symbol};
    let sort = || Sort::Application {
        name: "SortGeneratedTopCell".to_owned(),
        arguments: Vec::new(),
    };
    let label = Pattern::Application {
        symbol: Symbol {
            name: "label".to_owned(),
            sort_parameters: Vec::new(),
        },
        arguments: vec![Pattern::String(format!("CLAIMED.{label}").into())],
    };
    Definition {
        attributes: Attributes(Vec::new()),
        modules: vec![Module {
            name: "CLAIMED".to_owned(),
            sentences: vec![Sentence::Claim {
                parameters: Vec::new(),
                pattern: Box::new(Pattern::Implies {
                    sort: sort(),
                    left: Box::new(Pattern::Top { sort: sort() }),
                    right: Box::new(right),
                }),
                attributes: Attributes(vec![label]),
            }],
            attributes: Attributes(Vec::new()),
        }],
    }
}

/// The catalog of `definition`, whose main module is `CLAIMED`.
fn catalog_of(
    definition: &k_rust::kore::ast::Definition,
) -> Result<Vec<crate::report::ClaimInfo>, crate::ExecError> {
    super::claims_of(
        definition,
        Some("CLAIMED"),
        &krs_k_rust::SentenceProvenance::default(),
        &mut crate::origin::Origins::new(None),
    )
}

/// A claim whose KORE writes no modality alias states no claim type, and the catalog refuses it,
/// naming the claim and the row `claim-without-path-attribute`, rather than calling it all-path
/// without recording that reading; the same claim under the all-path alias is all-path.
#[test]
fn a_kore_claim_without_a_modality_alias_is_refused() {
    use k_rust::kore::ast::{Pattern, Sort, Symbol};
    let top = || Pattern::Top {
        sort: Sort::Application {
            name: "SortGeneratedTopCell".to_owned(),
            arguments: Vec::new(),
        },
    };
    let error = catalog_of(&kore_claim("unmarked", top())).unwrap_err();
    assert!(
        matches!(&error, crate::ExecError::ClaimWithoutModality { label } if label == "CLAIMED-SPEC.unmarked"),
        "{error:?}"
    );
    let message = error.to_string();
    assert!(message.contains("`CLAIMED-SPEC.unmarked`"), "{message}");
    assert!(message.contains(&format!("`{PARAMETER}`")), "{message}");

    let aliased = Pattern::Application {
        symbol: Symbol {
            name: "weakAlwaysFinally".to_owned(),
            sort_parameters: Vec::new(),
        },
        arguments: vec![top()],
    };
    let claims =
        catalog_of(&kore_claim("marked", aliased)).unwrap_or_else(|error| panic!("{error}"));
    assert_eq!(claims.len(), 1);
    assert_eq!(claims[0].modality, Modality::AllPath);
}
