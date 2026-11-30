//! ```toml algorithm
//! id = "kompile.fresh_constants.resolve"
//! name = "resolution of fresh constants"
//! sites = ["resolve_fresh_constants", "resolve_fresh_constants_pass", "fresh_variables", "transform_term"]
//! variable = "N = traversed terms; F = fresh variables; L = local sentences; P = productions visible in one module"
//! counters = []
//! no_counter = "fresh-constant resolution has no dedicated counter; its sites bump KompileSentenceCopies and KompileProductionIdentityDigests, and the configuration expansion and retargeting it runs bump ProvenanceSetNodesBuilt, KompileResolveCalls and KompileResolveUpdates"
//!
//! [[cost]]
//! mode = "one definition"
//! bound = "O(N + F log F + L) plus one definition.catalog.sort construction for the main module, one definition.configuration.expand run, one kompile.metadata.retarget run, and per module one production catalog and O(P log P) scans of it"
//! ```
//!
//! This transformation pass resolves required views, transforms sentences and terms, records origins, and retargets metadata when needed.
//! Its named `--timings` phase measures total cost; the shared pass scaffolding counts resolutions (`KompileResolveCalls`), copied sentences (`KompileSentenceCopies`), and partial orders built (`KompilePartialOrdersBuilt`), and `KompileSentencesTransformed` is added once per compile in `compile.rs`.
//!
//! Each module scans its visible productions a constant number of times: for its fresh generators, its generated top cell, and, once when the module has a claim, its cell labels (`cell_labels_of`).
//! A claim that mentions a configuration cell and not the counter gets `<generatedCounter> _GenN => ?_GenM </generatedCounter>`.
//! The counter cell exists only when the main module's sort catalog (built once) admits `Int` domain values.
//!
//! Resolve fresh rule variables through per-sort generators and a counter cell.
#![deny(clippy::wildcard_enum_match_arm)]

use std::{collections::BTreeMap, collections::BTreeSet, fmt, sync::Arc};

use serde_json::json;

use crate::definition::AttributeKey;
use crate::names::BuiltinSort;
use crate::{
    definition::{
        Attributes, Definition, LabelHead, ProductionCatalog, ProductionItem, ResolvedDefinition,
        RuleHead, Sentence, expand_configurations_allowing_reserved_cells, production_identity,
    },
    diagnostic::{Diagnostic, DiagnosticCode, Severity},
    kast::{
        FrontendSort, GeneratedCell, InternalLabel, Label, ProductionIdentity, Sort, Term,
        TermMetadata, TermParts, WellKnownModule,
    },
    provenance::GeneratingPass,
};

use super::retarget_production_identities;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ResolveFreshConstantsError {
    pub diagnostics: Vec<Diagnostic>,
}

impl fmt::Display for ResolveFreshConstantsError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "fresh constant resolution produced {} errors",
            self.diagnostics.len()
        )
    }
}

impl std::error::Error for ResolveFreshConstantsError {}

/// Resolve fresh rule variables through per-sort generators and a counter cell.
pub fn resolve_fresh_constants(
    definition: &Definition,
    initial_fresh: usize,
) -> Result<Definition, ResolveFreshConstantsError> {
    super::super::pipeline::run_standalone(
        definition,
        |input, state| {
            state.fresh_config_count = Some(initial_fresh);
            resolve_fresh_constants_pass(input, state)
        },
        Some(GeneratingPass::ResolveFreshConstants),
    )
}

pub(crate) fn resolve_fresh_constants_pass(
    input: &super::super::pipeline::PassInput<'_>,
    state: &mut super::super::pipeline::PipelineState,
) -> Result<Definition, ResolveFreshConstantsError> {
    let initial_fresh = state
        .fresh_config_count
        .expect("`Artifacts::FRESH_CONFIG_COUNT` is provided before this pass runs");
    let resolved = input
        .resolved_raw()
        .map_err(|error| error_from(error.to_string()))?;
    let mut output = input.definition.clone();
    let mut diagnostics = Vec::new();
    let mut replacements = BTreeMap::<ProductionIdentity, ProductionIdentity>::new();
    // The counter cell holds an `Int` (initially the domain value `0`), so the configuration
    // has one only when the main module, whose view is the emitted definition and whose
    // configuration is executed, sees an `Int` with domain values. Without one no rule can
    // draw from a counter (a generator takes an `Int`), and declaring the cell would name an
    // undeclared sort.
    // Domain values come from the token declarations among the visible sentences, so the
    // catalog of those sentences alone decides it, without the imported modules' catalogs.
    let counter_cell =
        crate::definition::SortCatalog::from_visible(resolved.sentences(resolved.main_module_id()))
            .admits_domain_value(&Sort::builtin(BuiltinSort::Int));

    for module in &mut output.modules {
        let module_id = resolved
            .module_id(&module.name)
            .expect("resolved definition contains every source module");
        let productions = resolved.production_catalog(module_id);
        let generators = match productions.fresh_generators() {
            Ok(generators) => generators,
            Err(error) => {
                diagnostics.push(plain_error(error.to_string()));
                continue;
            }
        };
        let visible_generated_top = productions
            .defined_labels()
            .any(|label| label.as_str() == GeneratedCell::Top.label());
        let local_generated_top = productions
            .local_labels()
            .contains(&LabelHead::new(GeneratedCell::Top.label()));

        let cell_labels = std::cell::OnceCell::new();
        // The first sentence of the module whose lowering advances the counter, which the
        // module's `INT` import is for; it locates the error when the definition has no `INT`
        // or no counter cell.
        let mut first_counter_use = None;
        for sentence in &mut module.local_sentences {
            let before_identity = production_identity(sentence);
            match transform_sentence(
                sentence,
                &productions,
                &generators,
                &cell_labels,
                counter_cell,
            ) {
                Ok((transformed, counter)) => {
                    // `None` is the sentence itself (`transform_sentence`): it stays the shared
                    // allocation, and every fact below reads the same value either way.
                    let after_sentence: &Sentence = transformed.as_ref().unwrap_or(sentence);
                    if let (Some(before), Some(after)) =
                        (before_identity, production_identity(after_sentence))
                        && before != after
                    {
                        replacements.insert(before, after);
                    }
                    if counter == CounterUse::Advances && first_counter_use.is_none() {
                        first_counter_use = Some(after_sentence.clone());
                    }
                    if let Some(transformed) = transformed {
                        *sentence = Arc::new(transformed);
                    }
                }
                Err(message) => diagnostics.push(Diagnostic::error(
                    DiagnosticCode::InvalidFreshConstant,
                    message,
                    sentence,
                )),
            }
        }
        // The counter cell is an `Int` advanced with `_+Int_`, which the rule's module declares
        // only when it sees `INT`; the user's rule means the same without that import. Without
        // `INT` that is the report; with it, a definition without the counter cell has nowhere
        // to draw the value from.
        if let Some(first_use) = first_counter_use {
            if !super::import_for_generated(module, resolved, WellKnownModule::Int) {
                diagnostics.push(Diagnostic::error(
                    DiagnosticCode::InvalidFreshConstant,
                    super::missing_module_message(
                        "A fresh variable",
                        "an increment of the fresh counter",
                        WellKnownModule::Int,
                    ),
                    &first_use,
                ));
            } else if !counter_cell {
                diagnostics.push(Diagnostic::error(
                    DiagnosticCode::InvalidFreshConstant,
                    format!(
                        "A fresh variable draws its value from the fresh counter cell, which holds an Int starting at the domain value 0, but the main module {} sees no sort Int with domain values, so the configuration has no counter cell.",
                        input.definition.main_module
                    ),
                    &first_use,
                ));
            }
        }

        let has_cells = productions
            .productions()
            .any(|(_, production)| production.attributes().has(AttributeKey::Cell));
        let counter = counter_cell.then_some(initial_fresh);
        let configuration =
            if module.name == input.definition.main_module && !visible_generated_top && has_cells {
                match generated_top_configuration(resolved, module_id, &productions, counter) {
                    Ok(configuration) => Some(configuration),
                    Err(message) => {
                        diagnostics.push(plain_error(message));
                        None
                    }
                }
            } else if local_generated_top {
                counter.map(counter_configuration)
            } else {
                None
            };
        if let Some(configuration) = configuration {
            if counter_cell {
                // Invariant: `module.local_sentences` contains each helper of `counter_helpers()` before `sentence`; each iteration consumes one of the two helpers and scans `module.local_sentences` once.
                for sentence in counter_helpers() {
                    if !module
                        .local_sentences
                        .iter()
                        .any(|candidate| **candidate == sentence)
                    {
                        module.local_sentences.push(Arc::new(sentence));
                    }
                }
            }
            module.local_sentences.push(Arc::new(configuration));
        }
        for sentence in &mut module.local_sentences {
            let before_identity = production_identity(sentence);
            fix_generated_top_format(sentence);
            if let (Some(before), Some(after)) = (before_identity, production_identity(sentence))
                && before != after
            {
                replacements.insert(before, after);
            }
        }
    }

    if !diagnostics.is_empty() {
        diagnostics.sort();
        diagnostics.dedup();
        return Err(ResolveFreshConstantsError { diagnostics });
    }

    let mut expanded = expand_configurations_allowing_reserved_cells(&output)
        .map_err(|error| error_from(error.to_string()))?;
    for module in &mut expanded.modules {
        for sentence in &mut module.local_sentences {
            let before_identity = production_identity(sentence);
            fix_generated_top_format(sentence);
            if let (Some(before), Some(after)) = (before_identity, production_identity(sentence))
                && before != after
            {
                replacements.insert(before, after);
            }
        }
    }
    retarget_production_identities(&mut expanded, &replacements);
    Ok(expanded)
}

/// Lower `sentence`'s fresh variables; `counter_cell` says whether the configuration has the
/// counter cell, which the generated top production, its initializer and claims then mention.
///
/// `None` stands for the sentence itself: the lowering of a sentence that it leaves identical in
/// every stored part, annotations included, so the caller keeps the shared allocation.
fn transform_sentence(
    sentence: &Sentence,
    productions: &ProductionCatalog<'_>,
    generators: &BTreeMap<Sort, Label>,
    cell_labels: &std::cell::OnceCell<BTreeSet<String>>,
    counter_cell: bool,
) -> Result<(Option<Sentence>, CounterUse), String> {
    let mut counter = CounterUse::None;
    let transformed = transform_sentence_counting(
        sentence,
        productions,
        generators,
        cell_labels,
        counter_cell,
        &mut counter,
    )?;
    Ok((transformed, counter))
}

/// Whether the lowering of a sentence advances the counter cell (`add_fresh_cell`), whose
/// increment is `INT`'s `_+Int_`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum CounterUse {
    None,
    Advances,
}

/// `transform_sentence`, with `None` for the sentence itself.
fn transform_sentence_counting(
    sentence: &Sentence,
    productions: &ProductionCatalog<'_>,
    generators: &BTreeMap<Sort, Label>,
    cell_labels: &std::cell::OnceCell<BTreeSet<String>>,
    counter_cell: bool,
    counter: &mut CounterUse,
) -> Result<Option<Sentence>, String> {
    match sentence {
        Sentence::Rule {
            body,
            requires,
            ensures,
            attributes,
        } => {
            let offsets = fresh_variables([body, requires, ensures]);
            let transformed_body = transform_term(body, &offsets, generators)?;
            let transformed_requires = transform_term(requires, &offsets, generators)?;
            let transformed_ensures = transform_term(ensures, &offsets, generators)?;
            // Without fresh variables `add_fresh_cell` adds nothing, so the rule with its fresh
            // variables lowered is the rule itself exactly when no root changed.
            let with_fresh = if offsets.is_empty()
                && transformed_body.is_none()
                && transformed_requires.is_none()
                && transformed_ensures.is_none()
            {
                None
            } else {
                Some(Sentence::Rule {
                    body: add_fresh_cell(
                        transformed_body.unwrap_or_else(|| body.clone()),
                        offsets.len(),
                    ),
                    requires: transformed_requires.unwrap_or_else(|| requires.clone()),
                    ensures: transformed_ensures.unwrap_or_else(|| ensures.clone()),
                    attributes: attributes.clone(),
                })
            };
            let lowered = with_fresh.as_ref().unwrap_or(sentence);
            if counter_cell
                && lowered.attributes().has(AttributeKey::Initializer)
                && rewrite_left(rule_body(lowered))
                    .as_apply()
                    .is_some_and(|(label, _)| label.name == GeneratedCell::Top.initializer())
            {
                return add_counter_initializer(with_fresh.unwrap_or_else(|| sentence.clone()))
                    .map(Some);
            }
            if rule_defines_function(sentence, productions) {
                // An equation has no counter cell to draw from; the definition checks reject a
                // fresh variable in it (`definition::checks::fresh_variables`).
                Ok(None)
            } else {
                if !offsets.is_empty() {
                    *counter = CounterUse::Advances;
                }
                Ok(with_fresh)
            }
        }
        Sentence::Context {
            body,
            requires,
            attributes,
        } => {
            let offsets = fresh_variables([body, requires]);
            if !offsets.is_empty() {
                *counter = CounterUse::Advances;
            }
            let transformed_body = transform_term(body, &offsets, generators)?;
            let transformed_requires = transform_term(requires, &offsets, generators)?;
            if offsets.is_empty() && transformed_body.is_none() && transformed_requires.is_none() {
                return Ok(None);
            }
            Ok(Some(Sentence::Context {
                body: add_fresh_cell(
                    transformed_body.unwrap_or_else(|| body.clone()),
                    offsets.len(),
                ),
                requires: transformed_requires.unwrap_or_else(|| requires.clone()),
                attributes: attributes.clone(),
            }))
        }
        Sentence::Production { .. } if counter_cell => Ok(add_counter_to_top_production(sentence)),
        Sentence::Claim {
            body,
            requires,
            ensures,
            attributes,
        } => {
            // The counter cell is not part of the configuration a claim's author declares: this
            // pass adds it to give `!` variables their values and advances it in every rule that
            // uses one. A claim over the declared cells therefore says nothing about the counter
            // except that it has some value before and some value after the path, which is
            // `<generatedCounter> _GenN => ?_GenM </generatedCounter>`. Leaving the cell to the
            // configuration's frame would instead claim that no `!` variable is instantiated.
            // Without the counter cell there is no counter to say anything about.
            //
            // That the right side's counter is any value is the reading `counter-any` of
            // `claim-unmentioned-counter` (kk:t230-claim-reading, point unmentioned-counter): the
            // claim's text says nothing of the cell, and the sentence written here states it under
            // that reading only. The mark records it, and the claim's KORE lists it
            // (`module_to_kore::equations`), so its proof rests on it.
            let cell_labels = cell_labels.get_or_init(|| cell_labels_of(productions));
            if counter_cell
                && mentions_label(body, |name| cell_labels.contains(name))
                && !mentions_label(body, |name| name == GeneratedCell::Counter.label())
            {
                let mut names =
                    super::super::fresh_names::FreshNames::for_terms([body, requires, ensures]);
                let before = names.mint("_Gen");
                let after = names.mint("?_Gen");
                let mut attributes = attributes.clone();
                attributes.mark(AttributeKey::ClaimUnmentionedCounter);
                Ok(Some(Sentence::Claim {
                    body: add_claim_counter_cell(body.clone(), before, after),
                    requires: requires.clone(),
                    ensures: ensures.clone(),
                    attributes,
                }))
            } else {
                Ok(None)
            }
        }
        Sentence::Production { .. }
        | Sentence::SyntaxSort { .. }
        | Sentence::SortSynonym { .. }
        | Sentence::SyntaxLexical { .. }
        | Sentence::SyntaxAssociativity { .. }
        | Sentence::SyntaxPriority { .. }
        | Sentence::ContextAlias { .. }
        | Sentence::Configuration { .. }
        | Sentence::Bubble { .. } => Ok(None),
    }
}

/// Labels of the cell productions visible in a module.
fn cell_labels_of(productions: &ProductionCatalog<'_>) -> BTreeSet<String> {
    productions
        .productions()
        .filter_map(|(_, production)| match production {
            Sentence::Production {
                label: Some(label),
                attributes,
                ..
            } if attributes.has(AttributeKey::Cell) => Some(label.name.clone()),
            Sentence::SyntaxSort { .. }
            | Sentence::SortSynonym { .. }
            | Sentence::SyntaxLexical { .. }
            | Sentence::Production { .. }
            | Sentence::SyntaxAssociativity { .. }
            | Sentence::SyntaxPriority { .. }
            | Sentence::ContextAlias { .. }
            | Sentence::Context { .. }
            | Sentence::Rule { .. }
            | Sentence::Claim { .. }
            | Sentence::Configuration { .. }
            | Sentence::Bubble { .. } => None,
        })
        .collect()
}

fn mentions_label(body: &Term, mut matches: impl FnMut(&str) -> bool) -> bool {
    let mut found = false;
    body.visit_preorder(&mut |term| {
        if !found
            && let Term::Apply { label, .. } = term
            && matches(&label.name)
        {
            found = true;
        }
    });
    found
}

/// `#cells(body, <generatedCounter> before => after </generatedCounter>)` with `Int` variables.
fn add_claim_counter_cell(body: Term, before: String, after: String) -> Term {
    let variable = |name: String| Term::Variable {
        name,
        sort: Some(Sort::builtin(BuiltinSort::Int)),
    };
    Term::apply(
        InternalLabel::Cells.as_str(),
        vec![
            body,
            incomplete_cell(
                GeneratedCell::Counter.label(),
                false,
                Term::Rewrite {
                    left: Box::new(variable(before)),
                    right: Box::new(variable(after)),
                },
                false,
            ),
        ],
    )
}

/// The counter offset of each fresh (`!`) variable of a sentence with the term roots `roots`: the
/// `n`-th distinct fresh name to occur, in preorder over the roots in order, has offset `n`.
///
/// Distinct names take distinct offsets below the number of names, which is what the counter
/// needs. The offsets follow where the variables occur, not how they are spelled, so a renaming
/// of a sentence's fresh variables gives the same lowering.
fn fresh_variables<'a>(roots: impl IntoIterator<Item = &'a Term>) -> BTreeMap<String, usize> {
    let mut offsets = BTreeMap::new();
    for root in roots {
        root.visit_preorder(&mut |term| {
            if let Term::Variable { name, .. } = term.unannotated()
                && name.starts_with('!')
                && !offsets.contains_key(name)
            {
                offsets.insert(name.clone(), offsets.len());
            }
        });
    }
    // Under a `choice_sampling` seed (a test-only feature), another association of two or more
    // names with their offsets, which the definition leaves open (class `fresh-association`, which
    // the backend marks on every rule with two or more names): the offsets rotated by the seed
    // modulo their number, a permutation of `0..n`, so the offsets stay distinct and below the
    // advance `n`, every occurrence of a name still reuses its offset, and the counter advance is
    // unchanged.
    #[cfg(feature = "choice-sampling")]
    if offsets.len() >= 2
        && let Some(seed) = k_rust_backend::choice_sampling::current()
    {
        k_rust_backend::choice_sampling::note_taken(
            k_rust_backend::builtin::ChosenClass::FreshAssociation,
        );
        let count = offsets.len();
        let rotation = (seed % count as u64) as usize;
        for offset in offsets.values_mut() {
            *offset = (*offset + rotation) % count;
        }
    }
    offsets
}

/// `term` with each fresh variable of `offsets` drawn from the counter through its sort's
/// generator, every other node rebuilt with its outermost annotation (`with_metadata`); `None`
/// when that is `term` itself.
///
/// A rebuilt node carries only the outermost annotation of the original, and none when that
/// annotation is empty (`with_metadata` drops an empty one). So a node other than a lowered
/// fresh variable rebuilds identically, annotation included, exactly when it has at most one
/// annotation layer, that layer is not empty, and every child rebuilds identically; that node
/// is reported as `None` and its children are not copied.
fn transform_term(
    term: &Term,
    offsets: &BTreeMap<String, usize>,
    generators: &BTreeMap<Sort, Label>,
) -> Result<Option<Term>, String> {
    let metadata = term.metadata();
    let keeps_annotation = match term {
        Term::Annotated {
            term: inner,
            metadata,
        } => !matches!(**inner, Term::Annotated { .. }) && *metadata != TermMetadata::default(),
        Term::InjectedLabel(_)
        | Term::Rewrite { .. }
        | Term::As { .. }
        | Term::Variable { .. }
        | Term::Sequence(_)
        | Term::Apply { .. }
        | Term::Token { .. } => true,
    };
    let rebuild = |node: Term| with_metadata(node, metadata.cloned());
    let child = |transformed: Option<Term>, original: &Term| {
        transformed.unwrap_or_else(|| original.clone())
    };
    match term.unannotated() {
        Term::Variable { name, sort } if offsets.contains_key(name) => {
            let sort = sort
                .clone()
                .or_else(|| metadata.and_then(|metadata| metadata.sort.clone()))
                .ok_or_else(|| "Fresh constant used without a declared sort.".to_owned())?;
            let generator = generators
                .get(&sort)
                .ok_or_else(|| format!("No fresh generator defined for sort {sort}"))?;
            Ok(Some(Term::Apply {
                label: generator.clone(),
                arguments: vec![Term::apply(
                    "_+Int_",
                    vec![
                        fresh_counter(),
                        Term::Token {
                            token: offsets[name].to_string(),
                            sort: Sort::builtin(BuiltinSort::Int),
                        },
                    ],
                )],
            }))
        }
        Term::Apply { label, arguments } => {
            Ok(match transform_terms(arguments, offsets, generators)? {
                None if keeps_annotation => None,
                new_arguments => Some(rebuild(Term::Apply {
                    label: label.clone(),
                    arguments: new_arguments.unwrap_or_else(|| arguments.clone()),
                })),
            })
        }
        Term::Rewrite { left, right } => {
            let new_left = transform_term(left, offsets, generators)?;
            let new_right = transform_term(right, offsets, generators)?;
            if new_left.is_none() && new_right.is_none() && keeps_annotation {
                return Ok(None);
            }
            Ok(Some(rebuild(Term::Rewrite {
                left: Box::new(child(new_left, left)),
                right: Box::new(child(new_right, right)),
            })))
        }
        Term::As { pattern, alias } => {
            let new_pattern = transform_term(pattern, offsets, generators)?;
            let new_alias = transform_term(alias, offsets, generators)?;
            if new_pattern.is_none() && new_alias.is_none() && keeps_annotation {
                return Ok(None);
            }
            Ok(Some(rebuild(Term::As {
                pattern: Box::new(child(new_pattern, pattern)),
                alias: Box::new(child(new_alias, alias)),
            })))
        }
        Term::Sequence(items) => Ok(match transform_terms(items, offsets, generators)? {
            None if keeps_annotation => None,
            new_items => Some(rebuild(Term::Sequence(
                new_items.unwrap_or_else(|| items.clone()),
            ))),
        }),
        leaf @ (Term::InjectedLabel(_) | Term::Variable { .. } | Term::Token { .. }) => {
            Ok((!keeps_annotation).then(|| rebuild(leaf.clone())))
        }
        Term::Annotated { .. } => unreachable!("unannotated strips metadata"),
    }
}

/// [`transform_term`] of each of `terms` in order, `None` when every one is `None`; the items
/// before the first change are copied only once one changes.
fn transform_terms(
    terms: &[Term],
    offsets: &BTreeMap<String, usize>,
    generators: &BTreeMap<Sort, Label>,
) -> Result<Option<Vec<Term>>, String> {
    let mut transformed: Option<Vec<Term>> = None;
    for (index, term) in terms.iter().enumerate() {
        let new = transform_term(term, offsets, generators)?;
        match (&mut transformed, new) {
            (Some(items), new) => items.push(new.unwrap_or_else(|| term.clone())),
            (None, Some(new)) => {
                let mut items = Vec::with_capacity(terms.len());
                items.extend_from_slice(&terms[..index]);
                items.push(new);
                transformed = Some(items);
            }
            (None, None) => {}
        }
    }
    Ok(transformed)
}

fn add_fresh_cell(body: Term, count: usize) -> Term {
    if count == 0 {
        return body;
    }
    Term::apply(
        InternalLabel::Cells.as_str(),
        vec![
            body,
            incomplete_cell(
                GeneratedCell::Counter.label(),
                false,
                Term::Rewrite {
                    left: Box::new(fresh_counter()),
                    right: Box::new(Term::apply(
                        "_+Int_",
                        vec![
                            fresh_counter(),
                            Term::Token {
                                token: count.to_string(),
                                sort: Sort::builtin(BuiltinSort::Int),
                            },
                        ],
                    )),
                },
                false,
            ),
        ],
    )
}

/// Whether `sentence` is a rule of a function: its head ([`RuleHead::of`], root aliases and
/// `#withConfig` looked through) is a function label.
fn rule_defines_function(sentence: &Sentence, productions: &ProductionCatalog<'_>) -> bool {
    RuleHead::of(rule_body(sentence))
        .label()
        .is_some_and(|label| {
            productions
                .function_labels()
                .contains(&LabelHead::from(label))
        })
}

fn add_counter_initializer(sentence: Sentence) -> Result<Sentence, String> {
    let Sentence::Rule {
        body,
        requires,
        ensures,
        attributes,
    } = sentence
    else {
        unreachable!()
    };
    let TermParts::Rewrite { left, right } = body.into_unannotated().into_parts() else {
        return Err("Malformed generated top-cell initializer rule".into());
    };
    let TermParts::Apply {
        label,
        mut arguments,
    } = right.into_unannotated().into_parts()
    else {
        return Err("Malformed generated top-cell initializer result".into());
    };
    let Some(body) = arguments.get_mut(1) else {
        return Err("Malformed generated top-cell initializer result".into());
    };
    let Term::Apply {
        label: cells_label,
        arguments: cells,
    } = body.unannotated()
    else {
        return Err("Malformed generated top-cell initializer contents".into());
    };
    let mut cells = cells.clone();
    cells.push(Term::apply(
        GeneratedCell::Counter.initializer(),
        Vec::new(),
    ));
    *body = Term::Apply {
        label: cells_label.clone(),
        arguments: cells,
    };
    Ok(Sentence::Rule {
        body: Term::Rewrite {
            left,
            right: Box::new(Term::Apply { label, arguments }),
        },
        requires,
        ensures,
        attributes,
    })
}

/// The generated top production with the counter cell's nonterminal before its closing
/// terminal, or `None` when `sentence` is not that production or already has the nonterminal.
fn add_counter_to_top_production(sentence: &Sentence) -> Option<Sentence> {
    let Sentence::Production { label, items, .. } = sentence else {
        unreachable!()
    };
    if !label
        .as_ref()
        .is_some_and(|label| label.name == GeneratedCell::Top.label())
        || items.iter().any(|item| {
            matches!(
                item,
                ProductionItem::NonTerminal { sort, .. }
                    if sort.name == BuiltinSort::GeneratedCounterCell.k_name()
            )
        })
    {
        return None;
    }
    let mut production = sentence.clone();
    let Sentence::Production { items, .. } = &mut production else {
        unreachable!()
    };
    let position = items.len().saturating_sub(1);
    items.insert(
        position,
        ProductionItem::NonTerminal {
            sort: Sort::builtin(BuiltinSort::GeneratedCounterCell),
            name: None,
        },
    );
    Some(production)
}

/// Give the generated top production its `format` ([`generated_top_format`]); every other
/// sentence is left as it is, still shared.
fn fix_generated_top_format(sentence: &mut Arc<Sentence>) {
    let Some(format) = generated_top_format(sentence) else {
        return;
    };
    let Sentence::Production { attributes, .. } = crate::definition::sentence_mut(sentence) else {
        unreachable!("only a production has a generated top format")
    };
    attributes.set(AttributeKey::Format, json!(format));
}

/// The `format` of the generated top production, `None` for any other sentence and for a
/// generated top production without a nonterminal besides the counter cell's.
fn generated_top_format(sentence: &Sentence) -> Option<String> {
    let Sentence::Production {
        label: Some(label),
        items,
        ..
    } = sentence
    else {
        return None;
    };
    if label.name != GeneratedCell::Top.label() {
        return None;
    }
    #[expect(
        clippy::wildcard_enum_match_arm,
        reason = "ProductionItem is syntax; only the listed variants are special here"
    )]
    let positions = items
        .iter()
        .enumerate()
        .filter_map(|(index, item)| match item {
            ProductionItem::NonTerminal { sort, .. }
                if sort.name != BuiltinSort::GeneratedCounterCell.k_name() =>
            {
                Some(index + 1)
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    let last = positions.last().copied()?;
    let format = if positions.len() == 1 {
        format!("%{}", positions[0])
    } else {
        let mut format = String::from("%1%i");
        for position in positions {
            format.push_str(&format!("%n%{position}"));
        }
        format.push_str(&format!("%d%n%{}", last + 2));
        format
    };
    Some(format)
}

/// The configuration `<generatedTop> <root/> <generatedCounter> N </generatedCounter>
/// </generatedTop>` around the module's root cell, with the counter cell only when `counter`
/// gives its initial value.
fn generated_top_configuration(
    definition: &ResolvedDefinition,
    module: crate::definition::ModuleId,
    productions: &ProductionCatalog<'_>,
    counter: Option<usize>,
) -> Result<Sentence, String> {
    let root_sort = root_cell_sort(definition, module, productions)?;
    let root = productions
        .productions_for_sort(&crate::definition::SortHead::from(&root_sort))
        .iter()
        .find_map(|id| match productions.production(*id) {
            Sentence::Production {
                label: Some(label),
                attributes,
                ..
            } if attributes.has(AttributeKey::Cell) => Some((label, attributes)),
            Sentence::SyntaxSort { .. }
            | Sentence::SortSynonym { .. }
            | Sentence::SyntaxLexical { .. }
            | Sentence::Production { .. }
            | Sentence::SyntaxAssociativity { .. }
            | Sentence::SyntaxPriority { .. }
            | Sentence::ContextAlias { .. }
            | Sentence::Context { .. }
            | Sentence::Rule { .. }
            | Sentence::Claim { .. }
            | Sentence::Configuration { .. }
            | Sentence::Bubble { .. } => None,
        })
        .ok_or_else(|| format!("No cell production found for root sort {root_sort}"))?;
    let cell_name = root
        .1
        .string(AttributeKey::CellName)
        .ok_or_else(|| format!("Root cell {} has no cellName attribute", root.0.name))?;
    let name = cell_name_token(GeneratedCell::Top.name());
    let root = Term::apply(
        InternalLabel::ExternalCell.as_str(),
        vec![cell_name_token(cell_name)],
    );
    let contents = match counter {
        Some(initial_fresh) => Term::apply(
            InternalLabel::Cells.as_str(),
            vec![root, counter_config_term(initial_fresh)],
        ),
        None => root,
    };
    Ok(configuration(Term::apply(
        InternalLabel::ConfigCell.as_str(),
        vec![
            name.clone(),
            Term::apply(
                InternalLabel::CellPropertyListTerminator.as_str(),
                Vec::new(),
            ),
            contents,
            name,
        ],
    )))
}

fn root_cell_sort(
    definition: &ResolvedDefinition,
    module: crate::definition::ModuleId,
    productions: &ProductionCatalog<'_>,
) -> Result<Sort, String> {
    let cells = productions
        .productions()
        .filter_map(|(_, production)| match production {
            Sentence::Production {
                sort, attributes, ..
            } if attributes.has(AttributeKey::Cell) => Some(sort.clone()),
            Sentence::SyntaxSort { .. }
            | Sentence::SortSynonym { .. }
            | Sentence::SyntaxLexical { .. }
            | Sentence::Production { .. }
            | Sentence::SyntaxAssociativity { .. }
            | Sentence::SyntaxPriority { .. }
            | Sentence::ContextAlias { .. }
            | Sentence::Context { .. }
            | Sentence::Rule { .. }
            | Sentence::Claim { .. }
            | Sentence::Configuration { .. }
            | Sentence::Bubble { .. } => None,
        })
        .collect::<BTreeSet<_>>();
    let collections = productions
        .productions()
        .filter_map(|(_, production)| match production {
            Sentence::Production {
                sort, attributes, ..
            } if attributes.has(AttributeKey::CellCollection) => Some(sort.clone()),
            Sentence::SyntaxSort { .. }
            | Sentence::SortSynonym { .. }
            | Sentence::SyntaxLexical { .. }
            | Sentence::Production { .. }
            | Sentence::SyntaxAssociativity { .. }
            | Sentence::SyntaxPriority { .. }
            | Sentence::ContextAlias { .. }
            | Sentence::Context { .. }
            | Sentence::Rule { .. }
            | Sentence::Claim { .. }
            | Sentence::Configuration { .. }
            | Sentence::Bubble { .. } => None,
        })
        .collect::<BTreeSet<_>>();
    let subsorts = definition
        .subsorts(module)
        .map_err(|error| error.to_string())?;
    let mut children = BTreeSet::new();
    // Invariant: `children` holds every cell sort that is a direct child, as a cell nonterminal or as a cell directly below a cell-collection nonterminal, of a cell production of `productions` before this one; each iteration consumes one production.
    for (_, production) in productions.productions() {
        let Sentence::Production {
            sort,
            items,
            attributes,
            ..
        } = production
        else {
            continue;
        };
        if !attributes.has(AttributeKey::Cell) || !cells.contains(sort) {
            continue;
        }
        // Invariant: `children` has gained the sort of every earlier nonterminal of `items` that is in `cells`, and each cell of `cells` directly below every earlier nonterminal in `collections`; each iteration consumes one item, and the collection case scans `cells`.
        for item in items {
            let ProductionItem::NonTerminal { sort, .. } = item else {
                continue;
            };
            if cells.contains(sort) {
                children.insert(sort.clone());
            } else if collections.contains(sort) {
                children.extend(
                    cells
                        .iter()
                        .filter(|cell| subsorts.directly_less_than(cell, sort))
                        .cloned(),
                );
            }
        }
    }
    let roots = cells.difference(&children).cloned().collect::<Vec<_>>();
    match roots.as_slice() {
        [root] => Ok(root.clone()),
        [] => Err("No root cell found".into()),
        _ => Err(format!(
            "Too many top cells for module {}: {}",
            definition.module(module).name,
            roots
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(", ")
        )),
    }
}

fn counter_configuration(initial_fresh: usize) -> Sentence {
    configuration(counter_config_term(initial_fresh))
}

fn counter_config_term(initial_fresh: usize) -> Term {
    let name = cell_name_token(GeneratedCell::Counter.name());
    Term::apply(
        InternalLabel::ConfigCell.as_str(),
        vec![
            name.clone(),
            Term::apply(
                InternalLabel::CellPropertyListTerminator.as_str(),
                Vec::new(),
            ),
            Term::Token {
                token: initial_fresh.to_string(),
                sort: Sort::builtin(BuiltinSort::Int),
            },
            name,
        ],
    )
}

fn configuration(body: Term) -> Sentence {
    Sentence::Configuration {
        body,
        ensures: truth(),
        attributes: Attributes::default(),
    }
}

fn counter_helpers() -> [Sentence; 2] {
    let cell = Term::Variable {
        name: "Cell".into(),
        sort: Some(Sort::builtin(BuiltinSort::GeneratedCounterCell)),
    };
    [
        Sentence::Production {
            label: Some(Label::new("getGeneratedCounterCell")),
            parameters: Vec::new(),
            sort: Sort::builtin(BuiltinSort::GeneratedCounterCell),
            items: vec![
                ProductionItem::Terminal("getGeneratedCounterCell".into()),
                ProductionItem::Terminal("(".into()),
                ProductionItem::NonTerminal {
                    sort: Sort::builtin(BuiltinSort::GeneratedTopCell),
                    name: None,
                },
                ProductionItem::Terminal(")".into()),
            ],
            attributes: Attributes::from_pairs([(AttributeKey::Function, json!(""))]),
        },
        Sentence::Rule {
            body: Term::Rewrite {
                left: Box::new(Term::apply(
                    "getGeneratedCounterCell",
                    vec![incomplete_cell(
                        GeneratedCell::Top.label(),
                        true,
                        cell.clone(),
                        true,
                    )],
                )),
                right: Box::new(cell),
            },
            requires: truth(),
            ensures: truth(),
            attributes: Attributes::default(),
        },
    ]
}

fn incomplete_cell(label: &str, open_left: bool, body: Term, open_right: bool) -> Term {
    Term::apply(
        label,
        vec![
            Term::apply(
                if open_left {
                    InternalLabel::Dots
                } else {
                    InternalLabel::NoDots
                }
                .as_str(),
                Vec::new(),
            ),
            body,
            Term::apply(
                if open_right {
                    InternalLabel::Dots
                } else {
                    InternalLabel::NoDots
                }
                .as_str(),
                Vec::new(),
            ),
        ],
    )
}

fn fresh_counter() -> Term {
    Term::Variable {
        name: "#Fresh".into(),
        sort: Some(Sort::builtin(BuiltinSort::Int)),
    }
}

fn cell_name_token(name: &str) -> Term {
    Term::Token {
        token: name.into(),
        sort: Sort::frontend(FrontendSort::CellName),
    }
}

fn truth() -> Term {
    Term::Token {
        token: "true".into(),
        sort: Sort::builtin(BuiltinSort::Bool),
    }
}

fn rule_body(sentence: &Sentence) -> &Term {
    match sentence {
        Sentence::Rule { body, .. } => body,
        Sentence::SyntaxSort { .. }
        | Sentence::SortSynonym { .. }
        | Sentence::SyntaxLexical { .. }
        | Sentence::Production { .. }
        | Sentence::SyntaxAssociativity { .. }
        | Sentence::SyntaxPriority { .. }
        | Sentence::ContextAlias { .. }
        | Sentence::Context { .. }
        | Sentence::Claim { .. }
        | Sentence::Configuration { .. }
        | Sentence::Bubble { .. } => unreachable!(),
    }
}

fn rewrite_left(term: &Term) -> Term {
    let metadata = term.metadata().cloned();
    #[expect(
        clippy::wildcard_enum_match_arm,
        reason = "Term is syntax; only the listed variants are special here"
    )]
    let rebuilt = match term.unannotated() {
        Term::Rewrite { left, .. } => return rewrite_left(left),
        Term::Apply { label, arguments } => Term::Apply {
            label: label.clone(),
            arguments: arguments.iter().map(rewrite_left).collect(),
        },
        Term::Sequence(items) => Term::Sequence(items.iter().map(rewrite_left).collect()),
        Term::As { pattern, alias } => Term::As {
            pattern: Box::new(rewrite_left(pattern)),
            alias: alias.clone(),
        },
        _ => term.unannotated().clone(),
    };
    with_metadata(rebuilt, metadata)
}

trait TermApply {
    fn as_apply(&self) -> Option<(&Label, &[Term])>;
}

impl TermApply for Term {
    #[expect(
        clippy::wildcard_enum_match_arm,
        reason = "Term is syntax; only the listed variants are special here"
    )]
    fn as_apply(&self) -> Option<(&Label, &[Term])> {
        match self.unannotated() {
            Term::Apply { label, arguments } => Some((label, arguments)),
            _ => None,
        }
    }
}

fn with_metadata(term: Term, metadata: Option<crate::kast::TermMetadata>) -> Term {
    match metadata {
        Some(metadata) => term.with_metadata(metadata),
        None => term,
    }
}

fn plain_error(message: impl Into<String>) -> Diagnostic {
    Diagnostic {
        severity: Severity::Error,
        code: DiagnosticCode::InvalidFreshConstant,
        message: message.into(),
        source: None,
        location: None,
        input_addresses: Vec::new(),
    }
}

fn error_from(message: String) -> ResolveFreshConstantsError {
    ResolveFreshConstantsError {
        diagnostics: vec![plain_error(message)],
    }
}

/// The stage on the definition the pipeline gives it ([`crate::kompile::stage_harness`]).
#[cfg(test)]
mod stage_tests {
    use crate::kompile::CompileError;
    use crate::kompile::stage_harness::{labelled, render, rendered_changes, run_to_stage};

    /// `!X:S` denotes a value of `S` no earlier step has produced (K's user manual,
    /// `freshGenerator` attribute). The stage draws it from a counter cell the configuration
    /// gains for the purpose: the `n`-th fresh variable of a rule is the sort's generator
    /// applied to `counter + n`, and the rule advances the counter by the number of values it
    /// draws, so two variables of one step, and the values of two steps, never coincide.
    #[test]
    fn fresh_variables_are_distinct_counter_offsets_and_the_rule_advances_the_counter() {
        let run = run_to_stage(
            r#"
module INT
  syntax Int ::= Int "+Int" Int [function, total, symbol(_+Int_), hook(INT.add)]
endmodule
module MAIN
  syntax K
  syntax Int ::= r"[0-9]+" [token]
  syntax Id ::= r"[a-z]+" [token]
              | freshId(Int) [function, freshGenerator, symbol(freshId)]
  syntax Exp ::= Int | Id | "go" [symbol(go)] | pair(Id, Id) [symbol(pair)]
  configuration <t> <k> go </k> <s> 0 </s> </t>
  rule <k> go => pair(!X:Id, !Y:Id) </k> [label(fresh)]
endmodule
"#,
            "resolve fresh constants",
        );
        assert_eq!(
            render(labelled(run.output(), "MAIN", "fresh")[0]),
            r#"rule #cells(`<k>`(#noDots(.KList),go(.KList)=>pair(freshId(`_+Int_`(#Fresh,#token("0","Int"))),freshId(`_+Int_`(#Fresh,#token("1","Int")))),#noDots(.KList)),`<generatedCounter>`(#noDots(.KList),#Fresh=>`_+Int_`(#Fresh,#token("2","Int")),#noDots(.KList))) requires #token("true","Bool") ensures #token("true","Bool")"#
        );
        // The counter cell starts at 0 and sits beside the user's top cell under a generated top.
        let (added, _) = rendered_changes(&run);
        for generated in [
            "syntax GeneratedCounterCell ::= <generatedCounter>(Int)",
            "syntax GeneratedTopCell ::= <generatedTop>(TCell, GeneratedCounterCell)",
            r#"rule initGeneratedCounterCell(.KList)=>`<generatedCounter>`(#noDots(.KList),#token("0","Int"),#noDots(.KList)) requires #token("true","Bool") ensures #token("true","Bool")"#,
            r#"rule initGeneratedTopCell(.KList)=>`<generatedTop>`(#noDots(.KList),#cells(initTCell(.KList),initGeneratedCounterCell(.KList)),#noDots(.KList)) requires #token("true","Bool") ensures #token("true","Bool")"#,
        ] {
            assert!(
                added.iter().any(|sentence| sentence == generated),
                "{generated}\n{added:#?}"
            );
        }
    }

    /// A rule's fresh variables take their counter offsets in the order they first occur, so a
    /// renaming of them gives the same lowering: `triple(!Y, !X, !Y)` and its renaming
    /// `triple(!X, !Y, !X)` both draw offset 0 for the first and third arguments and 1 for the
    /// second.
    #[test]
    fn fresh_offsets_follow_first_occurrence_so_a_renaming_lowers_alike() {
        let lowered = |source: &str| {
            let run = run_to_stage(source, "resolve fresh constants");
            render(labelled(run.output(), "MAIN", "fresh")[0])
        };
        let offset = |n: usize| format!(r#"freshId(`_+Int_`(#Fresh,#token("{n}","Int")))"#);
        let expected = format!(
            r#"rule #cells(`<k>`(#noDots(.KList),go(.KList)=>triple({},{},{}),#noDots(.KList)),`<generatedCounter>`(#noDots(.KList),#Fresh=>`_+Int_`(#Fresh,#token("2","Int")),#noDots(.KList))) requires #token("true","Bool") ensures #token("true","Bool")"#,
            offset(0),
            offset(1),
            offset(0)
        );
        let renamed = lowered(
            r#"
module INT
  syntax Int ::= Int "+Int" Int [function, total, symbol(_+Int_), hook(INT.add)]
endmodule
module MAIN
  syntax K
  syntax Int ::= r"[0-9]+" [token]
  syntax Id ::= r"[a-z]+" [token]
              | freshId(Int) [function, freshGenerator, symbol(freshId)]
  syntax Exp ::= Int | Id | "go" [symbol(go)] | triple(Id, Id, Id) [symbol(triple)]
  configuration <t> <k> go </k> <s> 0 </s> </t>
  rule <k> go => triple(!Y:Id, !X:Id, !Y:Id) </k> [label(fresh)]
endmodule
"#,
        );
        let original = lowered(
            r#"
module INT
  syntax Int ::= Int "+Int" Int [function, total, symbol(_+Int_), hook(INT.add)]
endmodule
module MAIN
  syntax K
  syntax Int ::= r"[0-9]+" [token]
  syntax Id ::= r"[a-z]+" [token]
              | freshId(Int) [function, freshGenerator, symbol(freshId)]
  syntax Exp ::= Int | Id | "go" [symbol(go)] | triple(Id, Id, Id) [symbol(triple)]
  configuration <t> <k> go </k> <s> 0 </s> </t>
  rule <k> go => triple(!X:Id, !Y:Id, !X:Id) </k> [label(fresh)]
endmodule
"#,
        );
        assert_eq!(renamed, expected);
        assert_eq!(original, expected);
    }

    /// A local function's fresh closure variable reaches this stage as an argument of the
    /// lifted function's application in the enclosing rule (`resolve local functions`), so the
    /// rule that applies the function draws the value, once, at the call.
    #[test]
    fn a_fresh_argument_of_a_lifted_local_function_is_drawn_by_the_calling_rule() {
        let run = run_to_stage(
            r#"
module INT
  syntax Int ::= Int "+Int" Int [function, total, symbol(_+Int_), hook(INT.add)]
endmodule
module MAIN
  syntax K
  syntax Int ::= r"[0-9]+" [token]
              | plus(Int, Int) [function, symbol(plus)]
              | freshInt(Int) [function, freshGenerator, symbol(freshInt)]
  syntax KItem ::= "go" [symbol(go)]
  configuration <k> go </k>
  rule <k> go => #fun(Y => plus(Y, !X:Int))(1) ...</k> [label(go)]
endmodule
"#,
            "resolve fresh constants",
        );
        assert_eq!(
            render(labelled(&run.input, "MAIN", "go")[0]),
            r#"rule `<k>`(#noDots(.KList),go(.KList)=>`#lambda__`(#token("1","Int"),!X),#dots(.KList)) requires #token("true","Bool") ensures #token("true","Bool")"#
        );
        assert_eq!(
            render(labelled(run.output(), "MAIN", "go")[0]),
            r#"rule #cells(`<k>`(#noDots(.KList),go(.KList)=>`#lambda__`(#token("1","Int"),freshInt(`_+Int_`(#Fresh,#token("0","Int")))),#dots(.KList)),`<generatedCounter>`(#noDots(.KList),#Fresh=>`_+Int_`(#Fresh,#token("1","Int")),#noDots(.KList))) requires #token("true","Bool") ensures #token("true","Bool")"#
        );
    }

    /// The counter cell holds an `Int`. When the main module sees no `Int`, nothing can draw
    /// from it (a generator takes an `Int`, the advance is `_+Int_`), and its declaration would
    /// name an undeclared sort: the generated top holds the user's top cell alone.
    #[test]
    fn without_int_the_generated_top_holds_no_counter_cell() {
        let run = run_to_stage(
            r#"
module MAIN
  syntax K
  syntax Foo ::= "a" [symbol(a)] | "b" [symbol(b)]
  configuration <t> <k> .K </k> <mem> a </mem> </t>
  rule <mem> a => b </mem> [label(step)]
endmodule
"#,
            "resolve fresh constants",
        );
        let (added, _) = rendered_changes(&run);
        assert!(
            added
                .iter()
                .any(|sentence| sentence == "syntax GeneratedTopCell ::= <generatedTop>(TCell)"),
            "{added:#?}"
        );
        assert!(
            added.iter().all(|sentence| !sentence.contains("Counter")),
            "{added:#?}"
        );
        assert_eq!(
            render(labelled(run.output(), "MAIN", "step")[0]),
            render(labelled(&run.input, "MAIN", "step")[0])
        );
    }

    /// The counter starts at the domain value `0` of `Int`. When the main module's `Int` has no
    /// domain values (only constructors), the configuration has no counter cell, and a fresh
    /// variable, which has nothing to draw from, is an error at its rule.
    #[test]
    fn a_fresh_variable_without_the_counter_cell_is_rejected_at_the_rule() {
        let run = run_to_stage(
            r#"
module INT
  syntax Int ::= "zero" [symbol(zero)]
               | Int "+Int" Int [function, symbol(_+Int_)]
endmodule
module MAIN
  imports INT
  syntax K
  syntax Id ::= r"[a-z]+" [token]
              | freshId(Int) [function, freshGenerator, symbol(freshId)]
  syntax KItem ::= "go" [symbol(go)]
  configuration <k> go </k>
  rule <k> go => !X:Id </k> [label(go)]
endmodule
"#,
            "resolve fresh constants",
        );
        let CompileError { diagnostics, .. } = run.error();
        let [diagnostic] = diagnostics.as_slice() else {
            panic!("{diagnostics:#?}");
        };
        assert_eq!(
            diagnostic.message,
            "A fresh variable draws its value from the fresh counter cell, which holds an Int starting at the domain value 0, but the main module MAIN sees no sort Int with domain values, so the configuration has no counter cell."
        );
        assert_eq!(
            diagnostic
                .location
                .as_ref()
                .map(|location| location.start_line),
            Some(13)
        );
    }
}
