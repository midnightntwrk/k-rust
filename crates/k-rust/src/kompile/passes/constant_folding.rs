//! ```toml algorithm
//! id = "kompile.constant_folding.evaluate"
//! name = "bottom-up evaluation of constant hooked operations"
//! sites = ["constant_fold", "constant_fold_pass", "Folder::fold", "Folder::try_fold"]
//! variable = "N = visited term nodes; h = term height"
//! counters = []
//! no_counter = "constant folding has no dedicated counter; the shared pass scaffolding bumps KompileResolveCalls, KompileSentenceCopies and KompilePartialOrdersBuilt, and KompileSentencesTransformed is added once per compile"
//!
//! [[cost]]
//! mode = "one definition"
//! bound = "O(N x h) plus hook-specific arithmetic cost"
//! ```
//!
//! This transformation pass resolves required views, transforms sentences and terms, records origins, and retargets metadata when needed.
//! Its named `--timings` phase measures total cost; the shared pass scaffolding counts resolutions (`KompileResolveCalls`), copied sentences (`KompileSentenceCopies`), and partial orders built (`KompilePartialOrdersBuilt`), and `KompileSentencesTransformed` is added once per compile in `compile.rs`.
//!
//! Compile-time evaluation of pure `BOOL`, `INT`, `STRING` and `FLOAT` hooks on literals, through
//! the backend's evaluation entry ([`k_rust_backend::builtin::evaluate_declared`]): the fold
//! writes the value the backend computes for an application outside an execution, at the
//! application's declared sort, and computes nothing itself, in every build. A value the
//! definition leaves open ([`k_rust_backend::builtin::chosen_value`]) is never written. The
//! whole pass runs in a withholding reading scope
//! ([`k_rust_backend::open_point::ReadingScope::withholding`]): the emitted definition must hold
//! in every reading of KCore's parameters, so an evaluation that meets an open point (a negative
//! power, a list operation off its range, a machine-integer literal its width cannot hold)
//! takes no reading and leaves the application unevaluated, and nothing is folded there.
#![deny(clippy::wildcard_enum_match_arm)]

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
};

use num_bigint::BigInt;

use k_rust_backend::{
    builtin::{
        BuiltinResult, DeclarationFacts, HookOutcome, Totality, chosen_value, evaluate_declared,
    },
    evaluation::EvaluationMode,
    term::{DomainKind, Sort as BackendSort, Term as BackendTerm, TermKind},
};

use super::super::declaration_facts::{EmittedDeclarations, backend_sort};
use super::super::label_graph::impure_labels;
use super::super::module_to_kore::encode_kore_sort;
use super::super::term_to_kore::{token_payload, token_text};
use crate::definition::AttributeKey;
use crate::{
    definition::{
        Definition, DefinitionViews, LabelHead, ModuleId, ProductionCatalog, ProductionItem,
        Sentence,
    },
    diagnostic::{Diagnostic, DiagnosticCode, Severity},
    kast::{Label, Sort, Term, TermMetadata},
    kore::{ast::KoreString, string::LiteralEncoding},
    provenance::GeneratingPass,
};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ConstantFoldingError {
    pub diagnostics: Vec<Diagnostic>,
}

impl fmt::Display for ConstantFoldingError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "constant folding produced {} errors",
            self.diagnostics.len()
        )
    }
}

impl std::error::Error for ConstantFoldingError {}

/// Replace constant applications of pure hooks on the right-hand sides and conditions of local
/// rules by the literals of their values, leaving every application the fold does not evaluate.
pub fn constant_fold(definition: &Definition) -> Result<Definition, ConstantFoldingError> {
    super::super::pipeline::run_standalone(
        definition,
        constant_fold_pass,
        Some(GeneratingPass::ConstantFolding),
    )
}

pub(crate) fn constant_fold_pass(
    input: &super::super::pipeline::PassInput<'_>,
    _: &mut super::super::pipeline::PipelineState,
) -> Result<Definition, ConstantFoldingError> {
    // No reading of an open point is folded into the emitted definition (module documentation),
    // whatever scope the compile runs in.
    let _withholding = k_rust_backend::open_point::ReadingScope::withholding();
    let resolved = input.resolved_raw().map_err(|error| ConstantFoldingError {
        diagnostics: vec![Diagnostic {
            severity: Severity::Error,
            code: DiagnosticCode::InvalidConstantFolding,
            message: error.to_string(),
            source: None,
            location: None,
            input_addresses: Vec::new(),
        }],
    })?;
    let views = resolved.views();
    // The emitted definition states the declarations of its main module's sorts, which the
    // backend reads when it evaluates an application of the loaded definition.
    let main = resolved.main_module_id();
    let facts = EmittedDeclarations::new(views.sort_catalog(main), views.production_catalog(main));
    // The labels whose application may perform an effect, over the rules of the main module,
    // which the emitted definition evaluates. A macro's own rules are not yet marked here, so a
    // macro rule is recognised by its head's production.
    let main_productions = views.production_catalog(main);
    let impure = impure_labels(main_productions, &resolved.rule_catalog(main), |rule| {
        !rule.attributes().has(AttributeKey::Simplification)
            && (rule.attributes().has_any(&AttributeKey::MACRO_LIKE)
                || main_productions
                    .attributes_for(&LabelHead::from(&crate::definition::match_rule_label(rule)))
                    .is_some_and(|attributes| attributes.has_any(&AttributeKey::MACRO_LIKE)))
    });
    let mut output = input.definition.clone();
    for module in &mut output.modules {
        let module_id = resolved
            .module_id(&module.name)
            .expect("resolved definition contains every source module");
        let folder = Folder::new(&views, module_id, &facts, &impure);
        for sentence in &mut module.local_sentences {
            // Only rules change. The kind is decided before taking a mutable sentence, which
            // copies a shared one, so every other kind stays shared, and so does a rule the fold
            // leaves as it is.
            match &**sentence {
                Sentence::Rule { .. } => {}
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
                | Sentence::Bubble { .. } => continue,
            }
            let Sentence::Rule {
                body,
                requires,
                ensures,
                ..
            } = &**sentence
            else {
                unreachable!("the kind was decided above");
            };
            let folded = (
                folder.fold(body, Position::Both),
                folder.fold(requires, Position::Right),
                folder.fold(ensures, Position::Right),
            );
            // A rule the fold leaves as it is stays the shared input allocation.
            if let (None, None, None) = folded {
                continue;
            }
            let Sentence::Rule {
                body,
                requires,
                ensures,
                ..
            } = crate::definition::sentence_mut(sentence)
            else {
                unreachable!("copy-on-write keeps the kind decided above");
            };
            for (root, folded) in [(body, folded.0), (requires, folded.1), (ensures, folded.2)] {
                if let Some(folded) = folded {
                    *root = folded;
                }
            }
        }
    }
    Ok(output)
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum Position {
    Both,
    Left,
    Right,
}

struct Folder<'view, 'definition> {
    productions: &'view ProductionCatalog<'definition>,
    facts: &'view EmittedDeclarations<'view, 'definition>,
    /// The labels whose application may perform an effect ([`impure_labels`]).
    impure: &'view BTreeSet<LabelHead>,
}

impl<'view, 'definition> Folder<'view, 'definition> {
    fn new(
        views: &'view DefinitionViews<'definition>,
        module: ModuleId,
        facts: &'view EmittedDeclarations<'view, 'definition>,
        impure: &'view BTreeSet<LabelHead>,
    ) -> Self {
        Self {
            productions: views.production_catalog(module),
            facts,
            impure,
        }
    }

    // Invariant: `fold` rebuilds `term` bottom-up, folding an `Apply` in `Position::Right` only after its `arguments` are folded; each call recurses into the immediate subterms of `term`, so its finite depth bounds the recursion.
    /// `term` folded, or `None` when the folded term is `term` itself.
    ///
    /// Each node is rebuilt from its unannotated form under its outermost annotation (an
    /// application folded to a token takes no annotation). A node whose children, label and
    /// value are kept is the node itself when its annotation is in the form `with_metadata`
    /// builds ([`annotation_is_rebuilt_form`]); only then is `None` returned, and the caller
    /// keeps `term`, its allocation included. The hooks are evaluated at the same nodes, on the
    /// same labels and arguments, in the same order, whether a node is rebuilt or kept.
    fn fold(&self, term: &Term, position: Position) -> Option<Term> {
        let metadata = term.metadata();
        let unannotated = term.unannotated();
        let rebuilt = match unannotated {
            Term::Rewrite { left, right } => {
                let folded = (
                    self.fold(left, Position::Left),
                    self.fold(right, Position::Right),
                );
                match folded {
                    (None, None) => None,
                    (folded_left, folded_right) => Some(Term::Rewrite {
                        left: Box::new(folded_left.unwrap_or_else(|| (**left).clone())),
                        right: Box::new(folded_right.unwrap_or_else(|| (**right).clone())),
                    }),
                }
            }
            Term::As { pattern, alias } => {
                let folded = (self.fold(pattern, position), self.fold(alias, position));
                match folded {
                    (None, None) => None,
                    (folded_pattern, folded_alias) => Some(Term::As {
                        pattern: Box::new(folded_pattern.unwrap_or_else(|| (**pattern).clone())),
                        alias: Box::new(folded_alias.unwrap_or_else(|| (**alias).clone())),
                    }),
                }
            }
            Term::Sequence(items) => self.fold_items(items, position).map(Term::Sequence),
            Term::Apply { label, arguments } => {
                let folded = self.fold_items(arguments, position);
                let folded_arguments = folded.as_deref().unwrap_or(arguments);
                // A conjunction a pass added to a condition is decided once its operands are
                // settled (tokens, here), so the fold evaluates it as the Bool conjunction it is.
                let settled =
                    crate::kompile::ml_constructs::settle_conjunction(label, folded_arguments);
                // An application the fold does not evaluate keeps its meaning as written: the
                // fold only replaces a term by a token that denotes the same value.
                if position == Position::Right
                    && let Some(token) =
                        self.try_fold(settled.as_ref().unwrap_or(label), folded_arguments)
                {
                    return Some(token);
                }
                match (settled, folded) {
                    (None, None) => None,
                    (settled, folded) => Some(Term::Apply {
                        label: settled.unwrap_or_else(|| label.clone()),
                        arguments: folded.unwrap_or_else(|| arguments.clone()),
                    }),
                }
            }
            Term::InjectedLabel(_) | Term::Variable { .. } | Term::Token { .. } => None,
            Term::Annotated { .. } => unreachable!("unannotated strips metadata"),
        };
        match rebuilt {
            Some(rebuilt) => Some(annotate(rebuilt, metadata)),
            None if annotation_is_rebuilt_form(term) => None,
            None => Some(annotate(unannotated.clone(), metadata)),
        }
    }

    /// `items` each folded at `position`, left to right, or `None` when every item is kept.
    fn fold_items(&self, items: &[Term], position: Position) -> Option<Vec<Term>> {
        let mut rebuilt: Option<Vec<Term>> = None;
        for (index, item) in items.iter().enumerate() {
            let folded = self.fold(item, position);
            match (&mut rebuilt, folded) {
                (Some(rebuilt), folded) => rebuilt.push(folded.unwrap_or_else(|| item.clone())),
                (None, Some(folded)) => {
                    let mut items_so_far = Vec::with_capacity(items.len());
                    items_so_far.extend_from_slice(&items[..index]);
                    items_so_far.push(folded);
                    rebuilt = Some(items_so_far);
                }
                (None, None) => {}
            }
        }
        rebuilt
    }

    /// The token an application folds to, `None` when it stays as written: an application of a
    /// pure hook whose value on these literals the backend computes outside an execution, at
    /// exactly the declared result sort, within `MAX_FOLDED_BITS`.
    fn try_fold(&self, label: &Label, arguments: &[Term]) -> Option<Term> {
        let application = self.application(label, arguments)?;
        self.evaluate(&application)
    }

    /// `label` applied to `arguments` as the fold reads it: an application of a pure hook of
    /// the `BOOL`, `INT`, `STRING` or `FLOAT` namespace to tokens, with its declared argument and
    /// result sorts. `None` for any other application.
    fn application<'a>(&'a self, label: &Label, arguments: &'a [Term]) -> Option<Application<'a>> {
        let production = self
            .productions
            .productions_for(&LabelHead::from(label))
            .first()
            .map(|id| self.productions.production(*id))?;
        let Sentence::Production {
            parameters,
            sort,
            items,
            attributes,
            ..
        } = production
        else {
            unreachable!()
        };
        let hook = attributes.string(AttributeKey::Hook)?;
        // Only a `function` production is emitted as a hooked symbol, which the backend evaluates
        // (`interpreted_hook`). An application that may perform an effect (its production is
        // declared `impure`, or a rule evaluation can apply to it reaches one: `impure_labels`)
        // is more than its value: folding would drop the effect. A `macro`
        // or `alias` production means its expansion, which the definition's rules state and
        // macro expansion, after this pass, substitutes; the hook does not compute it.
        if !attributes.has(AttributeKey::Function)
            || attributes.has(AttributeKey::Impure)
            || self.impure.contains(&LabelHead::from(label))
            || AttributeKey::MACRO_LIKE
                .iter()
                .any(|key| attributes.has(*key))
            || !matches!(
                hook.split_once('.').map(|pair| pair.0),
                Some("BOOL" | "INT" | "STRING" | "FLOAT")
            )
        {
            return None;
        }
        #[expect(
            clippy::wildcard_enum_match_arm,
            reason = "Term is syntax; only the listed variants are special here"
        )]
        let tokens = arguments
            .iter()
            .map(|argument| match argument.unannotated() {
                Term::Token { token, sort } => Some((token.as_str(), sort)),
                _ => None,
            })
            .collect::<Option<Vec<_>>>()?;
        // A result sort that mentions a sort parameter is known only through the label's
        // instance; a label without one (as loaded, before sort injection solves it) gives the
        // folded token no sort. A result sort free of parameters is the token's sort whatever
        // the instance.
        if parameters.len() != label.parameters.len()
            && parameters
                .iter()
                .any(|parameter| sort_mentions(sort, parameter))
        {
            return None;
        }
        let substitution = parameters
            .iter()
            .cloned()
            .zip(label.parameters.iter().cloned())
            .collect::<BTreeMap<_, _>>();
        // The sort each argument is declared at, `None` where it mentions a parameter the label
        // gives no instance of.
        let argument_sorts = items
            .iter()
            .filter_map(|item| match item {
                ProductionItem::NonTerminal { sort, .. } => Some(sort),
                ProductionItem::Terminal(_) | ProductionItem::RegexTerminal { .. } => None,
            })
            .map(|declared| {
                let declared = substitute_sort(declared, &substitution);
                (!parameters
                    .iter()
                    .any(|parameter| sort_mentions(&declared, parameter)))
                .then_some(declared)
            })
            .collect::<Vec<_>>();
        if argument_sorts.len() != tokens.len() {
            return None;
        }
        Some(Application {
            hook,
            tokens,
            argument_sorts,
            result_sort: substitute_sort(sort, &substitution),
            // The fold reads the totality from the sentence the emitted definition writes, not
            // from an attribute: what it writes is what the backend evaluates. A labelled
            // `function` production declared `total` or `functional` is classified
            // `ProductionKind::Function { totality: Total }`, its claims are `functional`
            // (`module_to_kore::roles`, `SymbolClaims::defined_by_equations`), and emission
            // writes its one-value sentence `\exists Val. Val = f(K0, ..., Kn)` (form F1,
            // `module_to_kore::axioms::functional_axiom`) into the semantic module of the KORE
            // text krust loads and evaluates. That sentence is in the theory and states exactly
            // one value at every argument (introduction-to-matching-logic.tex:960-964; kk:t296),
            // whatever any attribute is read to state, so the totality is stated, in every
            // reading of kk:t397-functional-attribute-alone: it is no internal side-channel
            // claim (the a8 ruling of 2026-12-01 (3)). The test
            // `a_hooked_functional_function_is_emitted_with_its_one_value_sentence`
            // (tests/all/module_to_kore.rs) checks the sentence is written and read. A production
            // with neither attribute has no such sentence and is not declared total.
            total: Totality::Stated(
                attributes.has(AttributeKey::Total) || attributes.has(AttributeKey::Functional),
            ),
        })
    }

    /// The token of the value the backend's evaluation entry gives `application` outside an
    /// execution, over the declarations the emitted definition states: the same composition, on
    /// the same arguments, as an evaluation of the application in the loaded definition, so the
    /// token stands exactly where that evaluation gives the same value.
    fn evaluate(&self, application: &Application<'_>) -> Option<Term> {
        let arguments = application
            .tokens
            .iter()
            .zip(&application.argument_sorts)
            .map(|((token, sort), declared)| self.argument(token, sort, declared.as_ref()))
            .collect::<Option<Vec<_>>>()?;
        let (result_sort, encoding) = emitted(&application.result_sort);
        let Ok(Ok(BuiltinResult::Value(value))) = evaluate_declared(
            application.hook,
            &arguments,
            &result_sort,
            application.total,
            self.facts,
            EvaluationMode::Proof,
            Some(MAX_FOLDED_BITS),
        ) else {
            return None;
        };
        // A value the definition leaves open (`chosen_value`) is one of several: a token for
        // k-rust's would give the emitted definition fewer models than the source, whatever an
        // evaluation outside an execution withholds, so the application stays as written, and a
        // run computes it.
        if chosen_value(
            application.hook,
            &arguments,
            HookOutcome::Value(&value),
            application.total,
        )
        .is_some()
        {
            return None;
        }
        // A value of a strict subsort of the result sort is an injection, which no token writes.
        let TermKind::DomainValue { sort, value } = value.kind() else {
            return None;
        };
        if *sort != result_sort || exceeds_folded_bits(self.facts.domain_kind(&result_sort), value)?
        {
            return None;
        }
        Some(Term::Token {
            token: token_text(value, self.facts.hook(&application.result_sort), encoding)?,
            sort: application.result_sort.clone(),
        })
    }

    /// The term the emitted definition writes for the token `token` of sort `sort` as an
    /// argument declared at `declared`: the domain value the loaded definition reads from its
    /// literal, injected into `declared` when `sort` is a strict subsort of it. `None` when the
    /// token is no domain value of its sort there, or its sort is not below `declared`. An
    /// argument whose declared sort mentions an uninstantiated parameter is at its own sort.
    fn argument(&self, token: &str, sort: &Sort, declared: Option<&Sort>) -> Option<BackendTerm> {
        let (backend, encoding) = emitted(sort);
        let payload = token_payload(token, self.facts.hook(sort), encoding).ok()?;
        // An argument whose element the literal rules leave open (a machine integer its width
        // cannot hold) is one of several elements, and the fold's value would be one of several
        // values: the application stays as written (`k_rust_backend::literal`). A result is a
        // canonical text, which names one element (a Float's by AM-8, a machine integer's
        // residue within its width), so it needs no such check.
        if let (Some(kind), Ok(text)) = (self.facts.domain_kind(&backend), payload.as_utf8())
            && k_rust_backend::literal::open(kind, text)
        {
            return None;
        }
        let value = BackendTerm::domain_value_in(self.facts, backend, payload)?;
        let Some(declared) = declared
            .map(backend_sort)
            .filter(|declared| *declared != backend)
        else {
            return Some(value);
        };
        self.facts
            .check_subsort(&backend, &declared)
            .then(|| BackendTerm::injection(backend, declared, value))
    }
}

/// An application of a pure hook to tokens, as [`Folder::application`] reads it.
struct Application<'a> {
    hook: &'a str,
    tokens: Vec<(&'a str, &'a Sort)>,
    argument_sorts: Vec<Option<Sort>>,
    result_sort: Sort,
    total: Totality,
}

/// The KORE sort the emitted definition writes for `sort`, as the backend holds it, and the
/// encoding of the payloads of its domain values.
/// `term` under `metadata`, as `with_metadata` places it.
fn annotate(term: Term, metadata: Option<&TermMetadata>) -> Term {
    match metadata {
        Some(metadata) => term.with_metadata(metadata.clone()),
        None => term,
    }
}

/// Whether `annotate(term.unannotated().clone(), term.metadata())` is `term`: `term` has no
/// annotation, or one layer whose metadata is not the default (`with_metadata` drops a default
/// annotation and merges into an existing layer, so it never builds the other shapes).
fn annotation_is_rebuilt_form(term: &Term) -> bool {
    match term {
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
    }
}

fn emitted(sort: &Sort) -> (BackendSort, LiteralEncoding) {
    (
        backend_sort(sort),
        LiteralEncoding::of_domain_value(&encode_kore_sort(sort)),
    )
}

/// The largest value the fold writes into a definition, in bits: an `Int`'s bit length, and eight
/// times the length of any other domain value's payload (a `String`'s UTF-8, a `Float`'s
/// canonical text). A compile must not spend memory unrelated to the size of its input on what it
/// emits, and a folded token is part of the emitted definition, read on every load, so a larger
/// value is left for execution: 2^20 bits is 315,653 decimal digits. The backend's bound on
/// `^Int` and `<<Int` results is never below this one (asserted below), so the fold never writes
/// a value the backend would not compute.
pub(crate) const MAX_FOLDED_BITS: u64 = 1 << 20;

const _: () = assert!(MAX_FOLDED_BITS <= k_rust_backend::builtin::MAX_INT_RESULT_BITS);

/// Whether the domain value `value`, of a sort of kind `kind`, is larger than
/// `MAX_FOLDED_BITS`; `None` for an `Int` payload that is not UTF-8, or that is read as an
/// integer and is no decimal (a value the backend built has its kind's canonical text, so
/// neither occurs). An integer's canonical
/// text has no leading zero, so `d` digits bound its bit length between
/// `floor((d - 1) log2 10) + 1` and `ceil(d log2 10)`; only a length near the bound is read as
/// an integer.
fn exceeds_folded_bits(kind: Option<DomainKind>, value: &KoreString) -> Option<bool> {
    if kind != Some(DomainKind::Int) {
        return Some(8 * value.as_bytes().len() as u64 > MAX_FOLDED_BITS);
    }
    let text = value.as_utf8().ok()?;
    let digits = text.strip_prefix('-').unwrap_or(text).len() as u64;
    // log2 10 is between 3.3219 and 3.3220.
    if digits.saturating_mul(33_220).div_ceil(10_000) <= MAX_FOLDED_BITS {
        return Some(false);
    }
    if digits.saturating_sub(1).saturating_mul(33_219) / 10_000 + 1 > MAX_FOLDED_BITS {
        return Some(true);
    }
    Some(text.parse::<BigInt>().ok()?.bits() > MAX_FOLDED_BITS)
}

fn substitute_sort(sort: &Sort, substitution: &BTreeMap<Sort, Sort>) -> Sort {
    substitution.get(sort).cloned().unwrap_or_else(|| {
        Sort::with_parameters(
            &sort.name,
            sort.parameters
                .iter()
                .map(|parameter| substitute_sort(parameter, substitution))
                .collect(),
        )
    })
}

/// Whether `sort` is `parameter` or has it among its (nested) sort arguments.
fn sort_mentions(sort: &Sort, parameter: &Sort) -> bool {
    sort == parameter
        || sort
            .parameters
            .iter()
            .any(|argument| sort_mentions(argument, parameter))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The bit length of a folded integer is decided from its digits away from the bound and by
    /// reading it near the bound; any other value is measured by its payload's length.
    #[test]
    fn measures_folded_values_by_their_bit_length() {
        let int = |text: String| exceeds_folded_bits(Some(DomainKind::Int), &text.into());
        let power = |exponent: u64| (BigInt::from(1) << exponent).to_string();
        assert_eq!(int("0".into()), Some(false));
        assert_eq!(int(format!("-{}", power(100))), Some(false));
        assert_eq!(int(power(MAX_FOLDED_BITS - 1)), Some(false));
        assert_eq!(int(format!("-{}", power(MAX_FOLDED_BITS - 1))), Some(false));
        assert_eq!(int(power(MAX_FOLDED_BITS)), Some(true));
        assert_eq!(int("9".repeat(400_000)), Some(true));
        let text = |bytes: u64| -> KoreString { "x".repeat(bytes as usize).into() };
        assert_eq!(
            exceeds_folded_bits(Some(DomainKind::String), &text(MAX_FOLDED_BITS / 8)),
            Some(false)
        );
        assert_eq!(
            exceeds_folded_bits(None, &text(MAX_FOLDED_BITS / 8 + 1)),
            Some(true)
        );
    }
}
