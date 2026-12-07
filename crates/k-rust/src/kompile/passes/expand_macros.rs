//! ```toml algorithm
//! id = "kompile.macros.expand"
//! name = "macro expansion by indexed structural matching"
//! sites = ["expand_macros", "expand_macros_pass", "Expander::expand_sentence", "Expander::expand_term", "Expander::expand_known", "Expander::expand_chain", "Expander::expand_arguments", "Expander::instantiate", "Expander::substitute", "Expander::record_rewrite", "Expander::expand_site", "Expander::expand_at", "Expander::try_rules", "Expander::try_rules_once", "Expander::new", "Expander::shape", "Expander::measure", "Expander::settled_parts", "Identities::identify", "Chain::repeats"]
//! variable = "N = sentence term nodes, on the largest intermediate sentence for the typed mode; R = macro rules under the head label; A = macro applications; V = sentences visible in the macro module; Q = macro rules in the module; h = sentence term height; W = macro rewrites made in the sentence, at most MAX_RECURSIVE_REWRITES of them by macro-rec and alias-rec rules; P = nodes of the largest macro rule right side; U = nodes of the largest rewrite result that are copies of bindings not settled (holding an application or token some macro rule has as its head); K = nodes copied, over the sentence, for the occurrences of a variable but its last in the right sides of the rewrites; M = nodes of the sentence that are not settled, having an application or token some macro rule has as its head at or below them; Y = applications recorded for a retry over the sentence: one per failed try of an application whose rule set has a head fixing a sort parameter, and one per macro-headed proper ancestor (at most h) of each retry that rewrites; G = nodes of the largest application recorded for a retry, at most N; T = one SentenceTyper::typing of a sentence (kompile.sort_injections.insert)"
//! counters = ["KompileMacroApplications", "KompileMacroExpansionVisits", "KompileMacroMeasuredNodes", "KompileMacroSubjectWalks"]
//!
//! [[cost]]
//! mode = "one sentence, no macro rule applying a parametric production in its left side or placing a binding in its right side"
//! bound = "O((N + W x (P + U)) x R + K)"
//!
//! [[cost]]
//! mode = "one sentence, some macro rule applying a parametric production in its left side or placing a binding at a parametric argument in its right side (typed in place)"
//! bound = "O(N + (M + W x (P + U)) x (h + R) + (W + 1) x T + K + W x h^2 + Y x (h + R + G))"
//!
//! [[cost]]
//! mode = "Expander construction per module"
//! bound = "O(V + Q log Q) plus the forced module views; with a parametric macro head, plus two SentenceTyper constructions, and one typing of each macro rule of a parametric head when a subject with that head is first tried"
//! ```
//!
//! With a macro rule whose left side applies a production with sort parameters (at its head or below), or whose right side places a binding at a parametric argument, a sentence is expanded in place (`Expander::expand_site`): an application's instance is read from the typing of the sentence as it stands, which is recomputed at most once per rewrite and number of nested placement casts read (`Site::typed`), and every failed application whose rule set has a head fixing a sort parameter, or whose match an instance check refused, is retried after a rewriting round until a round rewrites nothing.
//! A round without a rewrite ends the retries, so there are at most W + 1 rounds and W + 1 typings.
//! One walk finds the settled parts of the sentence (`Expander::settled_parts`), which are kept from the start, as the settled bindings of a rewrite's result are kept: expansion in place rebuilds nothing, and a settled part holds no application or token a rule could rewrite.
//! Every other node is visited from its path, O(h), because the typing reports instances by path; its subject is read in place and moved out of the sentence for a rewrite, and only an application recorded for a retry is copied, since its retry compares it with the term then at its path.
//! A record for a retry holds a copy of the application, and its retry finds the term at its path, compares it with the copy, measures its children anew (`Expander::measure`), since later rewrites may have changed them, and tries its rules: O(h + R + G) per record (Y x (h + R + G)).
//! A retry that rewrites records its macro-headed ancestors, each found from the root, O(h^2) per such retry (W x h^2).
//! These copies and measurements are not bounded by what the rewrites build: telling, without walking it, whether the term at a path is still the one recorded, and what its children's shapes are, would need the shape of every node kept at its path and updated along the path at each replacement, a redesign of the in-place expansion.
//!
//! An application is rewritten at its root in a loop (`Expander::expand_chain`, `Expander::try_rules`) until no rule applies, so a long chain of root rewrites takes no native stack.
//! Without a parametric head, the result of a rewrite is expanded except where it copies a binding that the expansion of the subject's arguments found settled (`Known`): such a copy is kept as it is, so a rewrite visits (`KompileMacroExpansionVisits`) the nodes of the right side and the copies of unsettled bindings, O(P + U).
//! The bindings are moved, with their shapes, out of the rewritten subject into the result (`Expander::instantiate`), and copied only for the other occurrences of a variable used more than once (K).
//! Expansion records each term it builds in a `Shape` computed from its children's (`Expander::shape`): whether it is settled and, when the expander has a `macro-rec` or `alias-rec` rule, its depth and its identity, a number it shares exactly with the equal terms recorded in the same sentence (`Identities::identify`: a node is numbered by its own fields and its children's numbers, and each such key gets one number).
//! A recursive rewrite reads the depths of its subject and of its bindings from the subject's shape, from which the result's depth follows (`instance_depth`), and the repeat check stores and compares subjects by identity (`Chain::repeats`); neither walks nor copies a term (`KompileMacroMeasuredNodes`, `KompileMacroSubjectWalks`).
//! An identity costs one expected-constant hash-table lookup per recorded node, besides hashing the node's own fields and arity, and the table keeps one entry per distinct node recorded in the sentence.
//! Only `macro-rec` and `alias-rec` rules may apply again on a path, so only their rewrites can make expansion diverge; `Expander::record_rewrite` accounts for those alone and reports, at the macro rule, a chain that returns to a subject it already rewrote (`Chain::repeats`, Brent's cycle finding), more than `MAX_RECURSIVE_REWRITES` recursive rewrites in one sentence, and a path whose recursive rewrites have added more depth than `growth_allowance` (the larger of `MIN_RECURSIVE_GROWTH` and the input's depth).
//! The expansion of a sentence or standalone term, and each level of its recursion, runs with a stack red zone in proportion to the deepest term it may hold (`stack_zone`: the input, what recursive rewrites may add, and, once a macro rule is instantiated, that rule's right side, which the instantiation copies in), on a heap-grown segment when the thread's stack runs low (`with_stack`).
//!
//! This transformation pass resolves required views, transforms sentences and terms, records origins, and retargets metadata when needed.
//! Its named `--timings` phase measures total cost; the shared pass scaffolding counts resolutions (`KompileResolveCalls`), copied sentences (`KompileSentenceCopies`), and partial orders built (`KompilePartialOrdersBuilt`), and `KompileSentencesTransformed` is added once per compile in `compile.rs`.
//!
//! Expand compile-time macro and alias rules by structural matching.
#![deny(clippy::wildcard_enum_match_arm)]

use std::{
    cell::{OnceCell, RefCell},
    collections::{BTreeMap, BTreeSet},
    fmt,
    hash::{Hash, Hasher},
    ops::Deref,
    rc::Rc,
    sync::Arc,
};

use k_rust_backend::open_point::ParameterReading;
use k_rust_kore::measure::{self, Counter};
use k_rust_kore::names::DEFAULT_RULE_PRIORITY;
use rustc_hash::{FxHashMap, FxHashSet, FxHasher};

use crate::definition::AttributeKey;
use crate::names::BuiltinSort;
use crate::{
    definition::{
        Attributes, Definition, DefinitionViews, LabelHead, ModuleId, ProductionCatalog,
        ResolvedDefinition, RuleHead, Sentence, SortCatalog, SortHead,
        checks::{self, check_functions_with_internal_labels},
        peel_aliases,
    },
    diagnostic::{Diagnostic, DiagnosticCode, Severity},
    inner::ParsedProgram,
    kast::{GeneratedLabel, Label, NodeHead, Sort, Term, TermParts},
    kompile::{
        SentenceTyper, SentenceTyping, SortInjector,
        declaration_facts::EmittedDeclarations,
        fresh_names::{self, FreshNames, GeneratedVariableIdentity},
        passes::{Placement, PlacementKind},
        token_value::{TokenValue, token_value},
    },
    provenance::GeneratingPass,
};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExpandMacrosError {
    pub diagnostics: Vec<Diagnostic>,
}

impl fmt::Display for ExpandMacrosError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "macro expansion produced {} errors",
            self.diagnostics.len()
        )
    }
}

impl std::error::Error for ExpandMacrosError {}

#[derive(Clone)]
struct MacroRule {
    id: usize,
    /// What the rule is as a sentence, shared by every module that sees the sentence.
    sides: Arc<MacroSides>,
    recursive: bool,
    /// The instance of a parametric head, typed only when a subject with that head is tried;
    /// `None` for a head whose production has no sort parameter.
    head_instance: Option<HeadInstance>,
    /// The instances of the parametric applications of the left side below its head, typed
    /// with the head; `None` when the left side has none.
    inner_instances: Option<InnerInstances>,
}

/// The parts of a macro rule that are functions of its sentence alone, and not of the module
/// that sees it: a copy of the sentence, its two sides, its depth, whether its left side is
/// nonlinear, and its rank. Whether the sentence is a macro rule, whether it is recursive, and
/// its parametric sites read the module's productions, and stay in [`MacroRule`].
struct MacroSides {
    sentence: Sentence,
    left: Term,
    right: Term,
    /// The depth of the rule's sentence: instantiating the rule copies its right side, at most
    /// this deep, into the term being expanded ([`Expander::instantiate`]).
    depth: usize,
    /// Whether a variable occurs more than once in the left side: matching then records where
    /// each binding stands in the subject, to compare a later occurrence with it.
    nonlinear: bool,
    /// The rule's place in expansion order, or the diagnostic of its invalid `priority`.
    rank: Result<MacroRank, Diagnostic>,
    /// The readings of registry rows the parse of the rule's sentence took
    /// (`inner::listed_parse_readings`): its sides are the terms its K text gives under these
    /// readings only, so a sentence its right side is copied into rests on them too
    /// ([`Expander::instantiate`]).
    readings: Vec<ParameterReading>,
}

/// The [`MacroSides`] of the macro rules already built during one expansion of a definition,
/// by the address of the sentence they were built from.
///
/// The memo borrows the sentences for `'definition` (the `PhantomData`), and every key is the
/// address of a sentence borrowed for `'definition`: no keyed sentence is dropped or moved while
/// the memo lives, so one address names one sentence, and the sides stored for it are the sides
/// that sentence gives. A module seeing a rule another module saw reuses them instead of copying
/// and projecting the rule again.
#[derive(Default)]
struct MacroRuleMemo<'definition> {
    sides: FxHashMap<*const Sentence, Arc<MacroSides>>,
    sentences: std::marker::PhantomData<&'definition Sentence>,
}

impl MacroRule {
    /// What the typing of the macro rule says of the instance of its parametric head
    /// ([`HeadTyping`]); `None` for a head whose production has no sort parameter.
    ///
    /// The instance must have been typed ([`Expander::type_heads`]): the expander types the
    /// rules of a head before it tries them on a subject.
    fn head_typing(&self) -> Option<&HeadTyping> {
        self.head_instance.as_ref().map(|head| {
            head.instance
                .get()
                .expect("a head is typed before its rules are tried")
        })
    }

    /// Whether the rule's head is known to fix a sort parameter: only such a rule can start or
    /// stop applying to an application when a later rewrite changes the application's instance.
    fn fixes_a_parameter(&self) -> bool {
        matches!(
            self.head_typing(),
            Some(HeadTyping::Instance(head)) if head.iter().any(Option::is_some)
        )
    }

    /// What the typing of the macro rule says of the instance of each parametric application
    /// of its left side below the head, by its path in the left side as [`Expander::matches`]
    /// walks it; `None` when the left side has no such application or the rule is not typed.
    fn inner_typing(&self) -> Option<&BTreeMap<Vec<u32>, HeadTyping>> {
        self.inner_instances
            .as_ref()
            .and_then(|inner| inner.instances.get())
    }
}

/// What the typing of a macro rule says of the instance of its parametric head.
///
/// A macro rule over a parametric symbol is an equation about the instances its typing allows,
/// so it may rewrite an application only where that application's instance is shown to be one
/// of them. A typing that fails, or that records no instance at the head, shows nothing: that
/// state is kept apart from an instance the typing leaves open, which is an equation about
/// every value of the parameter.
#[derive(Clone, Debug, Eq, PartialEq)]
enum HeadTyping {
    /// One entry per sort parameter of the head's production, `None` where the rule's typing
    /// leaves the parameter open.
    Instance(Vec<Option<Sort>>),
    /// The instance is not known; why, for a diagnostic.
    Unknown(String),
}

/// The instance of a macro rule's parametric head, typed on first use.
///
/// The expander reads the instance only to compare it with a subject's, when it tries the
/// rule; typing the rule is O(N x h) in the rule's nodes and height (the typing view records a
/// path and a subterm at every node), so a rule is typed the first time a subject with its head
/// is tried, and a program or sentence that never applies the head's symbol does not pay for it.
#[derive(Clone)]
struct HeadInstance {
    /// The path of the head in the rule's typing: the left side of the top rewrite, or the
    /// body when the rewrite is nested, then the aliased pattern of each root alias.
    path: Vec<u32>,
    /// The number of sort parameters of the head's production.
    parameters: usize,
    instance: OnceCell<HeadTyping>,
}

/// The parametric applications of a macro rule's left side below its head, whose instances
/// the rule's typing fixes as it fixes the head's ([`HeadInstance`]), typed on first use.
///
/// The left side is a pattern over terms with instances: `pair(vv, Y:Stmt)` is the pair at
/// `Stmt`, another term than the pair at `Value` of `pair(vv, vv)`, so a subject's application
/// matches it only where their instances agree ([`instances_agree`]), as for the head.
#[derive(Clone)]
struct InnerInstances {
    /// Each application: its path in the left side ([`Expander::matches`]), its path in the
    /// rule's typing, and the number of sort parameters of its production.
    sites: Vec<(Vec<u32>, Vec<u32>, usize)>,
    instances: OnceCell<BTreeMap<Vec<u32>, HeadTyping>>,
}

/// Expand the macro and alias rules of each module in the rules, claims and contexts the
/// module declares: an application or token that a rule's left side matches is replaced by the
/// rule's right side, innermost first, until no rule applies, a rule that is not `macro-rec` or
/// `alias-rec` applying at most once on a path.
///
/// ```compile_fail,E0432
/// use k_rust::definition::checks::check_smt_lemmas; // 6e56f086: validated before expansion
/// ```
///
/// ```
/// use k_rust::definition::checks::check_sorts;
/// ```
pub fn expand_macros(definition: &Definition) -> Result<Definition, ExpandMacrosError> {
    // Recording the origins of the expanded sentences compares them with the input
    // recursively, so the whole pass runs with stack for the deepest sentence.
    with_stack(stack_zone(definition_depth(definition)), || {
        super::super::pipeline::run_standalone(
            definition,
            expand_macros_pass,
            Some(GeneratingPass::MacroExpansion),
        )
    })
}

pub(crate) fn expand_macros_pass(
    input: &super::super::pipeline::PassInput<'_>,
    _: &mut super::super::pipeline::PipelineState,
) -> Result<Definition, ExpandMacrosError> {
    let resolved = input.resolved_raw().map_err(|error| ExpandMacrosError {
        diagnostics: vec![plain_error(error.to_string())],
    })?;
    let mut output = input.definition.clone();
    let mut diagnostics = Vec::new();
    let views = resolved.views();
    let mut memo = MacroRuleMemo::default();
    for module in &mut output.modules {
        let module_id = resolved
            .module_id(&module.name)
            .expect("resolved definition contains every source module");
        // A module none of whose sentences is expanded is left as it is: the loop below
        // reads nothing else of it. Its expander would be built only to be dropped, and the
        // only effect of building one is the diagnostic of a failure, which every step that can
        // fail reports in the same order as `Expander::new` ([`Preparation::new`]).
        if !module
            .local_sentences
            .iter()
            .any(|sentence| reports_unexpanded_macros(sentence).is_some())
        {
            let prepared = Preparation::new(&views, module_id, module_id, &mut memo).err();
            // The full construction reports what the preparation reports, and the loop below
            // would expand none of the module's sentences.
            #[cfg(debug_assertions)]
            measure::without_counting(|| {
                let built = Expander::with_memo(&views, module_id, module_id, &mut memo).err();
                debug_assert_eq!(prepared, built, "a skipped module's expander differs");
            });
            if let Some(diagnostic) = prepared {
                diagnostics.push(diagnostic);
            }
            continue;
        }
        let mut expander = match Expander::with_memo(&views, module_id, module_id, &mut memo) {
            Ok(expander) => expander,
            Err(diagnostic) => {
                diagnostics.push(diagnostic);
                continue;
            }
        };
        // The internal labels depend only on the module's catalogs; they are computed once, when
        // the first sentence of the module is expanded.
        let mut internal_labels = None;
        for sentence in &mut module.local_sentences {
            let Some(reports_unexpanded_macros) = reports_unexpanded_macros(sentence) else {
                continue;
            };
            // Copying, expanding, checking and comparing the sentence walk its terms
            // recursively, so they run with stack in proportion to the deepest term the
            // expansion may hold.
            let zone = stack_zone(sentence_depth(sentence));
            with_stack(zone, || {
                match expander.expand_sentence((**sentence).clone()) {
                    Ok(mut expanded) => {
                        // A parameter that occurs more than once copies its argument, and a copy
                        // of a quantifier binds its name again: rename the copies apart.
                        super::rename_copies_apart(&mut expanded);
                        let internal_labels = internal_labels.get_or_insert_with(|| {
                            checks::internal_labels(expander.productions, expander.sorts)
                        });
                        diagnostics.extend(check_functions_with_internal_labels(
                            &[&expanded],
                            expander.productions,
                            internal_labels,
                        ));
                        diagnostics.extend(check_smt_lemmas(&[&expanded], expander.productions));
                        diagnostics.extend(check_macro_existentials(
                            &expanded,
                            &expander.existentials,
                            expander.productions,
                        ));
                        if reports_unexpanded_macros
                            && contains_macro_symbol(&expanded, expander.productions)
                        {
                            diagnostics.push(Diagnostic::error(
                                DiagnosticCode::InvalidMacroExpansion,
                                "Rule contains macro symbol that was not expanded",
                                &expanded,
                            ));
                        }
                        // Expansion rebuilds every term it walks, so most sentences come back
                        // as a copy of their input. A result identical to the input under the
                        // strict comparison resolution reuses by (terms with their metadata,
                        // attributes with their receipts) is the same value: the input
                        // allocation stands for it, and the copy is dropped.
                        if !crate::definition::resolve::sentences_identical(&expanded, sentence) {
                            *sentence = std::sync::Arc::new(expanded);
                        }
                    }
                    Err(diagnostic) => diagnostics.push(located_at(diagnostic, sentence)),
                }
            });
        }
    }
    if diagnostics.is_empty() {
        Ok(output)
    } else {
        diagnostics.sort();
        diagnostics.dedup();
        Err(ExpandMacrosError { diagnostics })
    }
}

/// Whether the pass expands `sentence` and, if it does, whether a macro symbol left after
/// expansion is reported. Rules that are not macro-like, claims and contexts are expanded; a
/// macro-like rule defines an abbreviation and is not expanded itself. A macro symbol left is
/// reported for rules and claims, not for contexts.
fn reports_unexpanded_macros(sentence: &Sentence) -> Option<bool> {
    match sentence {
        Sentence::Rule { attributes, .. } if !attributes.has_any(&AttributeKey::MACRO_LIKE) => {
            Some(true)
        }
        Sentence::Claim { .. } => Some(true),
        Sentence::Context { .. } => Some(false),
        Sentence::SyntaxSort { .. }
        | Sentence::SortSynonym { .. }
        | Sentence::SyntaxLexical { .. }
        | Sentence::Production { .. }
        | Sentence::SyntaxAssociativity { .. }
        | Sentence::SyntaxPriority { .. }
        | Sentence::ContextAlias { .. }
        | Sentence::Rule { .. }
        | Sentence::Configuration { .. }
        | Sentence::Bubble { .. } => None,
    }
}

/// A macro is textual substitution, so a `?` variable a macro brings into a sentence is judged as
/// the same variable written there (`existentials`, the minted names with the name and macro they
/// stand for): one that lands in a left-hand side is refused as an authored `?` there is, and one
/// free in the right side or `ensures` of a function, `anywhere` or `simplification` rule, an
/// equation, which cannot quantify it, is refused at the sentence, naming what the macro writes.
fn check_macro_existentials(
    sentence: &Sentence,
    existentials: &BTreeMap<String, (String, String)>,
    productions: &ProductionCatalog<'_>,
) -> Vec<Diagnostic> {
    let mut diagnostics = Vec::new();
    if existentials.is_empty() {
        return diagnostics;
    }
    let (body, ensures, attributes) = match sentence {
        Sentence::Rule {
            body,
            ensures,
            attributes,
            ..
        } => (body, Some(ensures), Some(attributes)),
        Sentence::Claim { body, .. } => (body, None, None),
        Sentence::SyntaxSort { .. }
        | Sentence::SortSynonym { .. }
        | Sentence::SyntaxLexical { .. }
        | Sentence::Production { .. }
        | Sentence::SyntaxAssociativity { .. }
        | Sentence::SyntaxPriority { .. }
        | Sentence::ContextAlias { .. }
        | Sentence::Context { .. }
        | Sentence::Configuration { .. }
        | Sentence::Bubble { .. } => return diagnostics,
    };
    let written = |name: &str| {
        let (written, macro_label) = &existentials[name];
        format!("{written} of macro {macro_label}")
    };
    let mut in_left = BTreeSet::new();
    left_side_variables(body, false, &mut Vec::new(), &mut in_left);
    for name in in_left
        .iter()
        .filter(|name| existentials.contains_key(*name))
    {
        diagnostics.push(Diagnostic::error(
            DiagnosticCode::InvalidExistentialVariable,
            format!(
                "Existential variable {} found in LHS. Existential variables are only allowed in the RHS.",
                written(name)
            ),
            sentence,
        ));
    }
    let equation = attributes.is_some_and(|attributes| {
        attributes.has(AttributeKey::Anywhere)
            || attributes.has(AttributeKey::Simplification)
            || matches!(body.unannotated(), Term::Rewrite { left, .. }
                if matches!(left.unannotated(), Term::Apply { label, .. }
                    if productions
                        .productions_for(&LabelHead::from(label))
                        .iter()
                        .any(|id| productions.production(*id).attributes().has(AttributeKey::Function))))
    });
    if equation {
        let right = match body.unannotated() {
            Term::Rewrite { right, .. } => Some(right.as_ref()),
            Term::Variable { .. }
            | Term::Apply { .. }
            | Term::As { .. }
            | Term::Sequence(_)
            | Term::InjectedLabel(_)
            | Term::Token { .. }
            | Term::Annotated { .. } => None,
        };
        let mut free = BTreeSet::new();
        for root in right.into_iter().chain(ensures) {
            for occurrence in crate::kast::binding::occurrences(root) {
                if occurrence.role == crate::kast::binding::Role::Free
                    && existentials.contains_key(occurrence.name)
                {
                    free.insert(occurrence.name.to_owned());
                }
            }
        }
        if !free.is_empty() {
            diagnostics.push(Diagnostic::error(
                DiagnosticCode::InvalidExistentialVariable,
                format!(
                    "cannot encode equations with existential variables: {}",
                    free.iter()
                        .map(|name| written(name))
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
                sentence,
            ));
        }
    }
    diagnostics
}

/// The names of the variables of `term` free outside the right side of every rewrite in it, where
/// a rule matches: the left side of a rewrite and every position no rewrite encloses. A variable
/// a quantifier binds (`kast::binding`; `quantified` holds the names bound around `term`) is the
/// quantifier's own, not one the rule matches, so neither it nor its binder is a name here.
fn left_side_variables(
    term: &Term,
    in_right: bool,
    quantified: &mut Vec<String>,
    names: &mut BTreeSet<String>,
) {
    if let Some(quantifier) = crate::kast::binding::quantifier(term) {
        let depth = quantified.len();
        quantified.extend(quantifier.bound().into_iter().map(str::to_owned));
        left_side_variables(quantifier.body, in_right, quantified, names);
        quantified.truncate(depth);
        return;
    }
    match term.unannotated() {
        Term::Variable { name, .. } => {
            if !in_right && !quantified.contains(name) {
                names.insert(name.clone());
            }
        }
        Term::Rewrite { left, right } => {
            left_side_variables(left, in_right, quantified, names);
            left_side_variables(right, true, quantified, names);
        }
        other @ (Term::Apply { .. }
        | Term::As { .. }
        | Term::Sequence(_)
        | Term::InjectedLabel(_)
        | Term::Token { .. }
        | Term::Annotated { .. }) => {
            for child in other.children() {
                left_side_variables(child, in_right, quantified, names);
            }
        }
    }
}

/// Every label applied in the body of an smt-lemma rule has an SMT interpretation (an smt-hook or
/// smtlib attribute); defined only on alias- and macro-free bodies, so it runs on expanded
/// sentences.
fn check_smt_lemmas(
    sentences: &[&Sentence],
    productions: &ProductionCatalog<'_>,
) -> Vec<Diagnostic> {
    let mut diagnostics = Vec::new();
    // Invariant: `diagnostics` holds an error for every label application in the `smt-lemma` rules
    // before `sentence` none of whose productions carries `smt-hook` or `smtlib`; each iteration
    // consumes one entry of `sentences`.
    for sentence in sentences {
        let Sentence::Rule {
            body, attributes, ..
        } = sentence
        else {
            continue;
        };
        if !attributes.has(AttributeKey::SmtLemma) {
            continue;
        }
        body.visit_preorder(&mut |term| {
            let Term::Apply { label, .. } = term else {
                return;
            };
            let ids = productions.productions_for(&LabelHead::from(label));
            if ids.is_empty() {
                return;
            }
            if ids.iter().all(|id| {
                let attributes = productions.production(*id).attributes();
                !attributes.has(AttributeKey::SmtHook) && !attributes.has(AttributeKey::Smtlib)
            }) {
                diagnostics.push(Diagnostic::error(
                    DiagnosticCode::InvalidSmtLemma,
                    "Invalid term in smt-lemma detected. All terms in smt-lemma rules require smt-hook or smtlib labels",
                    sentence,
                ));
            }
        });
    }
    diagnostics
}

/// A program or configuration value after macro expansion in the executable module: every
/// application the module's macro and alias rules match is rewritten. An application that no
/// rule matches remains; the backend's executable-pattern check rejects it at execution.
/// The value carries the position at which expansion types it and injection instantiates it.
///
/// Macro and alias rules are definitional abbreviations that compilation removes from the
/// executable semantics, so a macro application has no meaning there: execution consumes the
/// expansion of a parse, never the parse itself. Only macro expansion produces this value
/// ([`MacroExpansionDefinition::expand_program`], [`expand_macros_in_term`],
/// [`expand_macros_in_term_with_scope`]), so sort injection and KORE conversion of a program
/// cannot receive an unexpanded one:
///
/// ```compile_fail,E0308
/// # use k_rust::{inner::ParsedProgram, kompile::SortInjector};
/// # fn inject(injector: &SortInjector<'_, '_>, program: ParsedProgram) {
/// let _ = injector.inject_at_top(&program); // 99e02f3e: an unexpanded program reaches conversion
/// # }
/// ```
///
/// The expanded term is what injection and conversion read:
///
/// ```
/// # use k_rust::{kompile::{ExpandedProgram, SortInjector}};
/// # fn inject(injector: &SortInjector<'_, '_>, program: ExpandedProgram) {
/// let _ = injector.inject_at_top(program.term());
/// # }
/// ```
///
/// An expansion is not a presentation of the user's text, which shows macro applications as
/// parsed, so a KAST printer does not take this value:
///
/// ```compile_fail,E0308
/// # use k_rust::{kompile::ExpandedProgram, kast::printer::Printer};
/// # fn show(expanded: &ExpandedProgram) -> String {
/// Printer::new().print_term(expanded) // c156f029: an expanded program presented as KAST
/// # }
/// ```
///
/// [`Self::term`] is the accessor every consumer of the expansion uses, so it is not restricted:
/// printing the expanded term compiles, and the site names the stage it prints.
///
/// ```
/// # use k_rust::{kompile::ExpandedProgram, kast::printer::Printer};
/// # fn show(expanded: &ExpandedProgram) -> String {
/// Printer::new().print_term(expanded.term())
/// # }
/// ```
#[derive(Clone, Debug, Eq, PartialEq)]
#[must_use]
pub struct ExpandedProgram {
    term: Term,
    position: Sort,
    readings: Vec<ParameterReading>,
}

impl ExpandedProgram {
    /// The readings of registry rows the value's own parse took (`ParsedProgram::readings`),
    /// then those the parses of the macro rules the expansion instantiated took
    /// (`MacroSides::readings`), each once: the parsed term is the text's term only under the
    /// first, and the expanded value is its expansion only under the second, as a sentence a
    /// macro expands is (`Expander::with_macro_readings`). Whatever takes
    /// the value takes them too (a run's start, `KompiledStart::content_readings`), or refuses
    /// it.
    #[must_use]
    pub fn readings(&self) -> &[ParameterReading] {
        &self.readings
    }

    /// The expanded term, for sort injection and KORE conversion.
    #[must_use]
    pub fn term(&self) -> &Term {
        &self.term
    }

    /// The position at which expansion types the value and injection instantiates it.
    #[must_use]
    pub fn position(&self) -> &Sort {
        &self.position
    }

    /// The expanded term, by value.
    #[must_use]
    pub fn into_term(self) -> Term {
        self.term
    }
}

/// Expand macros in a program or configuration value, a term parsed outside the definition.
///
/// Definition compilation expands sentence bodies, but concrete programs are parsed only after
/// that pipeline has finished. They must use the same propagated macro rules before sort
/// injection and KORE conversion.
pub fn expand_macros_in_term(
    definition: &Definition,
    module: &str,
    program: ParsedProgram,
    position: &Sort,
) -> Result<ExpandedProgram, String> {
    expand_macros_in_term_with_scope(definition, module, module, program, position)
}

/// Expand a standalone program parsed in one module with another module's executable syntax.
///
/// Source-driven execution parses concrete input in a syntax or configuration parser module,
/// while K selects executable macro rules from the main module. Parsed applications are rebased
/// into the executable module before expansion so a macro right-hand side may use a production
/// visible only there. A parser-only lexical token instead keeps its self-describing sort and
/// discards the production index.
pub fn expand_macros_in_term_with_scope(
    definition: &Definition,
    _term_module: &str,
    macro_module: &str,
    program: ParsedProgram,
    position: &Sort,
) -> Result<ExpandedProgram, String> {
    MacroExpansionDefinition::prepare(definition)?.expand_program(macro_module, program, position)
}

/// The definition from which standalone terms, such as a program or a configuration-variable
/// value, are macro-expanded.
///
/// Rule parsing retains semantic-cast wrappers around variables. The compilation pipeline
/// removes those wrappers, gives each root alias of a macro rule its head's sort, marks each
/// rule of a macro-like production with the production's macro kind, and declares every sort
/// but a parser sort below `KItem` before macro matching, so concrete terms build their expander
/// from the same rule shape and subsort order. The prepared value depends on the definition alone and not on the term, so one value
/// serves every term expanded against the same definition.
pub struct MacroExpansionDefinition {
    resolved: ResolvedDefinition,
}

impl MacroExpansionDefinition {
    /// Resolve semantic casts in, and propagate macro kinds onto, every rule that can become a
    /// macro rule, declare every sort but a parser sort below `KItem` in each module, and resolve
    /// the result.
    ///
    /// An expander reads from its definition the productions, sort declarations, and syntax
    /// relations of its module (catalogs, subsorts, overloads, sort injection) and the rules that
    /// `macro_rule` accepts. The `KItem` subsorts are those the pipeline declares before it
    /// expands macros (`subsort_kitem`), so the subsort order a program is expanded under is the
    /// one a rule is expanded under. Cast resolution and propagation change only the terms and
    /// attributes of rules, so they leave the first part unchanged; this function applies them to
    /// a superset of the accepted rules and leaves every other rule as written:
    ///
    /// - `macro_rule` accepts a rule when it carries a macro kind, or when the head of its
    ///   rewrite's left projection has a macro-kind production visible in the expander's module.
    ///   Cast resolution replaces a cast application by its argument and rebuilds every other
    ///   node with its own label (giving a root alias its head's sort changes only a variable's
    ///   sort), and the projection keeps the labels of what it keeps, so that
    ///   head is a label of the unresolved body. A production visible in any module is a
    ///   production of the definition, so `may_become_macro_rule` over the macro-kind labels of
    ///   all productions keeps every rule accepted in any module.
    /// - Propagation adds a macro kind only for a label with a macro-kind production, which the
    ///   same test covers.
    ///
    /// A rule outside that superset is rejected by `macro_rule` with or without the passes. It
    /// can differ from its transformed form only in terms and attributes, so where visible-sentence
    /// deduplication would have merged it with a transformed rule, both are rejected alike; kept
    /// rules therefore appear in the same order, and rule identities are compared only with each
    /// other. The expander thus holds the same macro rules, in the same priority order, as with
    /// the passes applied to the whole definition.
    ///
    /// The transformed rules carry no semantic-cast origin receipts: the passes run here on single
    /// sentences, outside the pipeline that records provenance. Receipts are provenance only;
    /// sentence and term equality ignore them, and matching reads none.
    pub fn prepare(definition: &Definition) -> Result<Self, String> {
        // Resolving casts in a rule copies and rebuilds its terms recursively.
        with_stack(stack_zone(definition_depth(definition)), || {
            Self::prepare_on_stack(definition)
        })
    }

    fn prepare_on_stack(definition: &Definition) -> Result<Self, String> {
        let original =
            ResolvedDefinition::resolve(definition).map_err(|error| error.to_string())?;
        let views = original.views();
        let macro_labels = macro_production_labels(definition);
        let mut prepared = definition.clone();
        for module in &mut prepared.modules {
            let module_id = original
                .module_id(&module.name)
                .expect("resolved definition contains every source module");
            let mut subsorts = None;
            for sentence in &mut module.local_sentences {
                if !may_become_macro_rule(sentence, &macro_labels) {
                    continue;
                }
                let order = match subsorts {
                    Some(order) => order,
                    None => {
                        let order = views
                            .subsorts(module_id)
                            .map_err(|error| error.to_string())?;
                        subsorts = Some(order);
                        order
                    }
                };
                // Same order as the pipeline: propagation reads the cast-free left side, and
                // cast resolution gives a root alias of a macro rule its head's sort.
                let productions = views.production_catalog(module_id);
                let mut rule = super::resolve_compiled_casts_in_sentence(
                    order,
                    productions,
                    Sentence::clone(sentence),
                )
                .map_err(|error| error.to_string())?;
                super::propagate_macro_attribute(&mut rule, productions);
                *sentence = std::sync::Arc::new(rule);
            }
            // Every sort but a parser sort is below `KItem` in the definition the pipeline
            // expands its sentences in, which declares those subsorts before expanding them; a
            // program is expanded under the same order, so a `KItem` variable of a macro rule
            // matches a term of any such sort, as it does in a rule.
            let generated = super::kitem_subsorts(
                views.sort_catalog(module_id),
                original.sentences(module_id).iter().copied(),
                &module.local_sentences,
            );
            module
                .local_sentences
                .extend(generated.into_iter().map(std::sync::Arc::new));
        }
        let resolved = ResolvedDefinition::resolve(&prepared).map_err(|error| error.to_string())?;
        Ok(Self { resolved })
    }

    /// Expand the macros of `macro_module` in one parsed program or configuration value:
    /// [`ProgramExpansion::expand_program`] of a fresh [`Self::expansion`].
    pub fn expand_program(
        &self,
        macro_module: &str,
        program: ParsedProgram,
        position: &Sort,
    ) -> Result<ExpandedProgram, String> {
        self.expansion()
            .expand_program(macro_module, program, position)
    }

    /// A memo of this definition's derived views (catalogs, subsorts, overloads) and per-module
    /// macro-rule preparations that serves several expansions, so values expanded with it share
    /// those views and prepared macro tables instead of rebuilding them once per value.
    pub fn expansion(&self) -> ProgramExpansion<'_> {
        ProgramExpansion {
            views: self.resolved.views(),
            prepared: RefCell::default(),
        }
    }
}

type MacroRuleMap = BTreeMap<LabelHead, Box<[MacroRule]>>;
type TokenMacroMap = BTreeMap<Sort, Box<[MacroRule]>>;

/// A slice of macro rules borrowed from a [`PreparedModuleExpansion`] or shared via `Rc` inside a
/// standalone [`Expander`].
enum RuleSlice<'prep> {
    Borrowed(&'prep [MacroRule]),
    Shared(Rc<[MacroRule]>),
}

impl Deref for RuleSlice<'_> {
    type Target = [MacroRule];

    fn deref(&self) -> &[MacroRule] {
        match self {
            Self::Borrowed(slice) => slice,
            Self::Shared(rules) => rules,
        }
    }
}

/// Macro-rule lookup table inside [`Expander`], either owned (with `Rc` buckets for
/// [`Expander::new`] / [`Expander::with_memo`]) or borrowed from a cached
/// [`PreparedModuleExpansion`] with zero refcount traffic and preserving `Send` on
/// [`ProgramExpansion`].
enum MacroTable<'prep, K: Ord> {
    Owned(BTreeMap<K, Rc<[MacroRule]>>),
    Borrowed(&'prep BTreeMap<K, Box<[MacroRule]>>),
}

impl<'prep, K: Ord> MacroTable<'prep, K> {
    fn get(&self, key: &K) -> Option<RuleSlice<'prep>> {
        match self {
            Self::Owned(map) => map.get(key).map(|rules| RuleSlice::Shared(Rc::clone(rules))),
            Self::Borrowed(map) => map.get(key).map(|rules| RuleSlice::Borrowed(rules)),
        }
    }

    fn contains_key(&self, key: &K) -> bool {
        match self {
            Self::Owned(map) => map.contains_key(key),
            Self::Borrowed(map) => map.contains_key(key),
        }
    }
}

enum TyperRef<'prep, 'definition> {
    Owned(Box<SentenceTyper<'definition>>),
    Borrowed(&'prep SentenceTyper<'definition>),
}

impl<'definition> Deref for TyperRef<'_, 'definition> {
    type Target = SentenceTyper<'definition>;

    fn deref(&self) -> &SentenceTyper<'definition> {
        match self {
            Self::Owned(typer) => typer,
            Self::Borrowed(typer) => typer,
        }
    }
}

/// Module-level macro-expansion tables and typing views that depend only on the immutable
/// [`ResolvedDefinition`] and module id, cached across standalone [`ProgramExpansion::expand_program`]
/// calls while keeping [`ProgramExpansion`] `Send`.
struct PreparedModuleExpansion<'definition> {
    macros: MacroRuleMap,
    token_macros: TokenMacroMap,
    records_shapes: bool,
    typer: Option<SentenceTyper<'definition>>,
    macro_typer: Option<SentenceTyper<'definition>>,
}

/// Expansions of standalone terms against one [`MacroExpansionDefinition`] that share its
/// derived views and prepared per-module macro tables.
///
/// The views and prepared macro tables are functions of the definition's immutable resolution
/// alone, while each expansion gets its own fresh-name allocator and per-term scratch state, so
/// sharing a `ProgramExpansion` returns what a fresh one returns. Like
/// [`crate::kompile::initial_configuration::ConfigurationAssembler`], a `ProgramExpansion` is
/// `Send` but not `Sync` (for single-threaded reuse per worker).
pub struct ProgramExpansion<'m> {
    views: DefinitionViews<'m>,
    prepared: RefCell<BTreeMap<ModuleId, PreparedModuleExpansion<'m>>>,
}

impl<'m> ProgramExpansion<'m> {
    /// Expand the macros of `macro_module` in one parsed program or configuration value.
    ///
    /// Each call uses a fresh expander scratch state and fresh-name allocator while reusing the
    /// module's prepared macro tables and typing views, so the result of one call does not depend
    /// on the programs expanded by earlier calls.
    pub fn expand_program(
        &self,
        macro_module: &str,
        program: ParsedProgram,
        position: &Sort,
    ) -> Result<ExpandedProgram, String> {
        let definition = self.views.definition();
        let module_id = definition
            .module_id(macro_module)
            .ok_or_else(|| format!("unknown module {macro_module}"))?;
        {
            let mut cache = self.prepared.borrow_mut();
            if let std::collections::btree_map::Entry::Vacant(entry) = cache.entry(module_id) {
                let prepared = PreparedModuleExpansion::new(&self.views, module_id, module_id)
                    .map_err(|diagnostic| diagnostic.message)?;
                entry.insert(prepared);
            }
        }
        let cache = self.prepared.borrow();
        let prepared = &cache[&module_id];
        if let Some(typer) = &prepared.typer {
            typer.reset_sort_parameters();
        }
        if let Some(typer) = &prepared.macro_typer {
            typer.reset_sort_parameters();
        }
        let (term, mut readings) = program.into_parts();
        let mut expanded =
            expand_macros_in_terms_with_prepared(&self.views, module_id, prepared, vec![(
                term,
                position.clone(),
            )])
            .map_err(|diagnostic| diagnostic.message)?;
        for reading in expanded.readings {
            if !readings.contains(&reading) {
                readings.push(reading);
            }
        }
        Ok(ExpandedProgram {
            term: expanded
                .terms
                .pop()
                .expect("one input term produces one expanded term"),
            position: position.clone(),
            readings,
        })
    }
}

impl<'definition> PreparedModuleExpansion<'definition> {
    fn new(
        views: &DefinitionViews<'definition>,
        term_module: ModuleId,
        macro_module: ModuleId,
    ) -> Result<Self, Diagnostic> {
        let mut memo = MacroRuleMemo::default();
        let Preparation {
            rules: mut all,
            parametric,
            macro_typer,
            ..
        } = Preparation::new(views, term_module, macro_module, &mut memo)?;
        let definition = views.definition();
        let typer = if parametric {
            SentenceTyper::for_macro_expansion(definition, &definition.module(term_module).name)
                .ok()
        } else {
            None
        };
        let (macros, token_macros, records_shapes) = index_macro_rules(&mut all);
        Ok(Self {
            macros: macros
                .into_iter()
                .map(|(head, rules)| (head, rules.into_boxed_slice()))
                .collect(),
            token_macros: token_macros
                .into_iter()
                .map(|(sort, rules)| (sort, rules.into_boxed_slice()))
                .collect(),
            records_shapes,
            typer,
            macro_typer,
        })
    }
}

type IndexedMacroRules = (
    BTreeMap<LabelHead, Vec<MacroRule>>,
    BTreeMap<Sort, Vec<MacroRule>>,
    bool,
);

#[expect(
    clippy::wildcard_enum_match_arm,
    reason = "Term is syntax; only the listed variants are special here"
)]
fn index_macro_rules(all: &mut Vec<(MacroRule, MacroRank)>) -> IndexedMacroRules {
    all.sort_by_key(|(_, priority)| *priority);
    let mut macros = BTreeMap::<LabelHead, Vec<MacroRule>>::new();
    let mut token_macros = BTreeMap::<Sort, Vec<MacroRule>>::new();
    // Invariant: `macros` and `token_macros` hold, in ascending priority order, every rule of `all` before `rule` whose left side is an application, a token, or a sorted variable; each iteration consumes one entry of `all`.
    for (rule, _) in all.drain(..) {
        // A root alias names the subject and constrains nothing: the rule is keyed by the
        // pattern it aliases.
        let root = peel_aliases(&rule.sides.left);
        match root.unannotated() {
            Term::Apply { label, .. } => {
                macros.entry(LabelHead::from(label)).or_default().push(rule)
            }
            Term::Token { sort, .. } => token_macros.entry(sort.clone()).or_default().push(rule),
            Term::Variable { sort, .. } => {
                let sort = sort
                    .clone()
                    .or_else(|| root.metadata().and_then(|metadata| metadata.sort.clone()));
                if let Some(sort) = sort {
                    token_macros.entry(sort).or_default().push(rule);
                }
            }
            _ => {}
        }
    }
    let records_shapes = macros
        .values()
        .chain(token_macros.values())
        .flatten()
        .any(|rule| rule.recursive);
    (macros, token_macros, records_shapes)
}

/// The label names of every production with a macro kind, in any module of `definition`.
///
/// An unlabeled production contributes the empty name, as in `ProductionCatalog::macro_labels`.
fn macro_production_labels(definition: &Definition) -> BTreeSet<&str> {
    definition
        .modules
        .iter()
        .flat_map(|module| &module.local_sentences)
        .filter_map(|sentence| match &**sentence {
            Sentence::Production {
                label, attributes, ..
            } if attributes.has_any(&AttributeKey::MACRO_LIKE) => {
                Some(label.as_ref().map_or("", |label| label.name.as_str()))
            }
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

/// Whether a rule carries a macro kind or applies a label with a macro-kind production anywhere
/// in its body; `MacroExpansionDefinition::prepare` shows every rule `macro_rule` can accept
/// after cast resolution and propagation passes this test.
fn may_become_macro_rule(sentence: &Sentence, macro_labels: &BTreeSet<&str>) -> bool {
    let Sentence::Rule {
        body, attributes, ..
    } = sentence
    else {
        return false;
    };
    if attributes.has_any(&AttributeKey::MACRO_LIKE) {
        return true;
    }
    let mut applies_macro_label = false;
    body.visit_preorder(&mut |term| {
        if let Term::Apply { label, .. } = term {
            applies_macro_label |= macro_labels.contains(label.name.as_str());
        }
    });
    applies_macro_label
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ExpandedMacroTerms {
    pub terms: Vec<Term>,
    pub generated_variables: BTreeSet<GeneratedVariableIdentity>,
    /// The readings of the macro rules instantiated in any of the terms, each once
    /// ([`ExpandedProgram::readings`]).
    pub readings: Vec<ParameterReading>,
}

/// Expand several standalone roots through one macro expander and fresh-name allocator.
pub(crate) fn expand_macros_in_terms_from_resolved(
    definition: &ResolvedDefinition,
    module: &str,
    terms: Vec<(Term, Sort)>,
) -> Result<ExpandedMacroTerms, String> {
    let views = definition.views();
    expand_macros_in_terms_from_views_with_scope(&views, module, module, terms)
        .map_err(|diagnostic| diagnostic.message)
}

fn expand_macros_in_terms_from_views_with_scope(
    views: &DefinitionViews<'_>,
    term_module: &str,
    macro_module: &str,
    terms: Vec<(Term, Sort)>,
) -> Result<ExpandedMacroTerms, Diagnostic> {
    let definition = views.definition();
    let term_module = definition
        .module_id(term_module)
        .ok_or_else(|| plain_error(format!("unknown module {term_module}")))?;
    let macro_module = definition
        .module_id(macro_module)
        .ok_or_else(|| plain_error(format!("unknown module {macro_module}")))?;
    let expander = Expander::new(views, term_module, macro_module)?;
    expand_macros_with_expander(expander, terms)
}

fn expand_macros_in_terms_with_prepared<'definition>(
    views: &DefinitionViews<'definition>,
    term_module: ModuleId,
    prepared: &PreparedModuleExpansion<'definition>,
    terms: Vec<(Term, Sort)>,
) -> Result<ExpandedMacroTerms, Diagnostic> {
    let expander = Expander::from_prepared(views, term_module, prepared)?;
    expand_macros_with_expander(expander, terms)
}

fn expand_macros_with_expander(
    mut expander: Expander<'_, '_, '_>,
    terms: Vec<(Term, Sort)>,
) -> Result<ExpandedMacroTerms, Diagnostic> {
    // Every term is walked recursively before and during its expansion, so the work runs with
    // stack in proportion to the deepest term the expansion may hold.
    let zone = stack_zone(
        terms
            .iter()
            .map(|(term, _)| term_depth(term))
            .max()
            .unwrap_or(0),
    );
    // Each term begins its expansion afresh (`Expander::begin` clears the readings), so the
    // readings of each are gathered once it is expanded: the terms are expanded together for
    // one use (a search pattern's body and condition), which rests on all of them.
    let mut readings = Vec::new();
    let terms = with_stack(zone, || {
        expander.fresh = FreshNames::for_terms(terms.iter().map(|(term, _)| term));
        terms
            .into_iter()
            .map(|(mut term, position)| {
                erase_parser_instances(&mut term, expander.productions);
                let expanded = expander.expand_standalone(term, &position)?;
                for reading in &expander.readings {
                    if !readings.contains(reading) {
                        readings.push(*reading);
                    }
                }
                Ok(expanded)
            })
            .collect::<Result<Vec<_>, _>>()
    })?;
    Ok(ExpandedMacroTerms {
        terms,
        generated_variables: expander.generated,
        readings,
    })
}

struct Expander<'prep, 'view, 'definition> {
    productions: &'view ProductionCatalog<'definition>,
    sorts: &'view SortCatalog<'definition>,
    injector: SortInjector<'view, 'definition>,
    subsorts: &'view crate::definition::PartialOrder<Sort>,
    overloads: &'view crate::definition::OverloadOrder<'definition>,
    /// The declarations of the term module's sorts as the emitted definition states them, from
    /// which a token's value follows ([`Self::same_token`]).
    facts: EmittedDeclarations<'view, 'definition>,
    /// The value of each token compared so far, by sort and text ([`Self::token_value`]).
    token_values: RefCell<FxHashMap<Sort, TokenValues>>,
    /// Macro rules by the head of their left side. A loaded rule's head carries no sort
    /// parameter, so it stands for every instance of its production; the variable sorts of its
    /// arguments decide whether it applies to a given subject.
    macros: MacroTable<'prep, LabelHead>,
    token_macros: MacroTable<'prep, Sort>,
    /// Whether some macro rule is `macro-rec` or `alias-rec`: only then does a rewrite read the
    /// depths and identities of terms, and only then are they recorded in their [`Shape`]s.
    records_shapes: bool,
    /// The identities of the terms recorded in the current sentence or standalone term.
    identities: Identities,
    /// The typing view of the term module, present when some macro rule has a parametric head:
    /// then an application's instance is read from the typing of the sentence it stands in.
    typer: Option<TyperRef<'prep, 'definition>>,
    /// The typing view of the macro module, which types the macro rules of a parametric head
    /// ([`Self::type_heads`]); present when some macro rule has a parametric head.
    macro_typer: Option<TyperRef<'prep, 'definition>>,
    fresh: FreshNames,
    generated: BTreeSet<GeneratedVariableIdentity>,
    /// The `?` variables minted in the current sentence for a macro's `?` variable, each with the
    /// name its macro writes and the label of that macro, so a refusal can name what was written.
    existentials: BTreeMap<String, (String, String)>,
    /// The label of the macro rule being instantiated.
    macro_label: String,
    /// The sort the macro rule being instantiated gives each variable of its left side that
    /// carries one ([`Self::placed`]).
    binder_sorts: BTreeMap<String, Sort>,
    /// Whether the sentence or standalone term being expanded holds a binding placed at its
    /// variable's sort by a cast ([`Self::placed`]), which [`Self::released`] writes as the
    /// placement it stands for once expansion ends.
    placed_bindings: bool,
    /// Rewrites by `macro-rec` and `alias-rec` rules made since the sentence or standalone
    /// term began expanding.
    recursive_rewrites: usize,
    /// The readings of registry rows the parses of the macro rules instantiated since the
    /// sentence or standalone term began expanding took, in order, each once
    /// ([`MacroSides::readings`]); [`Self::expand_sentence`] adds them to the sentence's own.
    readings: Vec<ParameterReading>,
    /// The depth recursive rewrites may add along one path of the term being expanded: the
    /// larger of [`MIN_RECURSIVE_GROWTH`] and the depth of the term before expansion.
    growth_allowance: usize,
    /// The stack red zone of the expansion recursion, sized for the deepest term the expansion
    /// may hold ([`stack_zone`]): the input's depth, raised to a macro rule's depth when the
    /// rule is instantiated ([`Self::instantiate`]).
    red_zone: usize,
}

/// What building an expander ([`Expander::with_memo`]) computes up to and including its last
/// step that can fail.
///
/// Every step that can fail is here, in the order an expander takes them: the subsorts of the
/// term module (which its sort injector reads first, failing with their cycle), its overloads,
/// the rank of each macro rule in the order the macro module sees them, and, with a parametric
/// macro rule, the typing view of the macro module. What the expander adds afterwards (the sort
/// catalog, the sort injector, the typing view of the term module, the rules by head) cannot
/// fail, so a preparation reports exactly the diagnostic an expander's construction reports.
struct Preparation<'view, 'definition> {
    productions: &'view ProductionCatalog<'definition>,
    subsorts: &'view crate::definition::PartialOrder<Sort>,
    overloads: &'view crate::definition::OverloadOrder<'definition>,
    /// The macro rules of the macro module, in the order it sees them, each with its rank.
    rules: Vec<(MacroRule, MacroRank)>,
    /// Whether some macro rule's left side applies a parametric production, at its head or
    /// below (matching compares the instances), or its right side places a binding at a
    /// parametric argument ([`Expander::placed`]): the placement casts then written are
    /// compared by the instances they leave. Instances are then read from typings.
    parametric: bool,
    /// The typing view of the macro module, present when `parametric`.
    macro_typer: Option<SentenceTyper<'definition>>,
}

impl<'view, 'definition> Preparation<'view, 'definition> {
    fn new(
        views: &'view DefinitionViews<'definition>,
        term_module: ModuleId,
        macro_module: ModuleId,
        memo: &mut MacroRuleMemo<'definition>,
    ) -> Result<Self, Diagnostic> {
        let definition = views.definition();
        let productions = views.production_catalog(term_module);
        // `SortInjector::with_views` reads the subsorts before anything else and fails exactly
        // when they are cyclic, with this error.
        let subsorts = views.subsorts(term_module).map_err(|cycle| {
            plain_error(
                crate::kompile::SortInjectionError::CircularSubsort(cycle.path.clone()).to_string(),
            )
        })?;
        let overloads = views
            .overloads(term_module)
            .map_err(|error| plain_error(error.to_string()))?;
        let macro_heads = productions
            .macro_labels()
            .iter()
            .map(LabelHead::as_str)
            .collect::<FxHashSet<_>>();
        let selected = definition
            .sentences(macro_module)
            .into_iter()
            .enumerate()
            .filter(|(_, sentence)| {
                let may = may_be_macro_rule(sentence, &macro_heads);
                debug_assert!(
                    may || measure::without_counting(|| {
                        macro_rule_recursion(sentence, productions).is_none()
                    }),
                    "may_be_macro_rule rejected a macro rule"
                );
                may
            })
            .filter_map(|(id, sentence)| {
                macro_rule_recursion(sentence, productions)
                    .map(|recursive| (id, sentence, recursive))
            })
            .collect::<Vec<_>>();
        // Building the sides of a macro rule copies its sentence and projects its body, each a
        // recursion as deep as the rule, so the rules not built yet are built with stack for
        // the deepest of them, measured without recursion. A parametric head is typed later,
        // when it is first tried.
        // A memoized rule's sides are the sides its sentence gives now.
        #[cfg(debug_assertions)]
        measure::without_counting(|| {
            for (_, sentence, _) in &selected {
                if let Some(sides) = memo.sides.get(&std::ptr::from_ref(*sentence)) {
                    let depth = sentence_depth(sentence);
                    let fresh = with_stack(walk_zone(depth), || macro_sides(sentence, depth));
                    debug_assert!(
                        crate::definition::resolve::sentences_identical(
                            &sides.sentence,
                            &fresh.sentence
                        ) && sides.left == fresh.left
                            && sides.right == fresh.right
                            && sides.depth == fresh.depth
                            && sides.nonlinear == fresh.nonlinear
                            && sides.rank == fresh.rank,
                        "a memoized macro rule differs from its sentence's sides"
                    );
                }
            }
        });
        let missing = selected
            .iter()
            .map(|(_, sentence, _)| *sentence)
            .filter(|sentence| !memo.sides.contains_key(&std::ptr::from_ref(*sentence)))
            .map(|sentence| (sentence, sentence_depth(sentence)))
            .collect::<Vec<_>>();
        let missing_depth = missing.iter().map(|(_, depth)| *depth).max().unwrap_or(0);
        with_stack(walk_zone(missing_depth), || {
            for (sentence, depth) in missing {
                memo.sides
                    .entry(std::ptr::from_ref(sentence))
                    .or_insert_with(|| Arc::new(macro_sides(sentence, depth)));
            }
        });
        let mut rules = selected
            .into_iter()
            .map(|(id, sentence, recursive)| MacroRule {
                id,
                sides: Arc::clone(&memo.sides[&std::ptr::from_ref(sentence)]),
                recursive,
                head_instance: None,
                inner_instances: None,
            })
            .collect::<Vec<_>>();
        let ranks = rules
            .iter()
            .map(|rule| rule.sides.rank.clone())
            .collect::<Result<Vec<_>, _>>()?;
        let parametric = rules.iter().any(|rule| {
            applies_parametric(productions, &rule.sides.left)
                || places_bindings(productions, &rule.sides.right)
        });
        let mut macro_typer = None;
        if parametric {
            // Without a typing view of the macro module no instance of a macro rule can be
            // known, and a rule whose instance is not known is not shown to apply to any
            // application. The view fails only on a subsort cycle, an error of the definition.
            let module = &definition.module(macro_module).name;
            macro_typer = Some(
                SentenceTyper::for_macro_expansion(definition, module).map_err(|error| {
                    plain_error(format!(
                        "Cannot type the parametric macro rules of module {module}: {error}"
                    ))
                })?,
            );
            for rule in &mut rules {
                rule.head_instance =
                    parametric_head(productions, rule).map(|(path, parameters)| HeadInstance {
                        path,
                        parameters,
                        instance: OnceCell::new(),
                    });
                let sites = inner_parametric_sites(productions, rule);
                rule.inner_instances = (!sites.is_empty()).then(|| InnerInstances {
                    sites,
                    instances: OnceCell::new(),
                });
            }
        }
        Ok(Self {
            productions,
            subsorts,
            overloads,
            rules: rules.into_iter().zip(ranks).collect(),
            parametric,
            macro_typer,
        })
    }
}

impl<'prep, 'view, 'definition> Expander<'prep, 'view, 'definition> {
    fn new(
        views: &'view DefinitionViews<'definition>,
        term_module: ModuleId,
        macro_module: ModuleId,
    ) -> Result<Self, Diagnostic> {
        Self::with_memo(
            views,
            term_module,
            macro_module,
            &mut MacroRuleMemo::default(),
        )
    }

    /// [`Self::new`], reusing a cached [`PreparedModuleExpansion`] for `term_module`.
    fn from_prepared(
        views: &'view DefinitionViews<'definition>,
        term_module: ModuleId,
        prepared: &'prep PreparedModuleExpansion<'definition>,
    ) -> Result<Self, Diagnostic> {
        let productions = views.production_catalog(term_module);
        let sorts = views.sort_catalog(term_module);
        let subsorts = views.subsorts(term_module).map_err(|cycle| {
            plain_error(
                crate::kompile::SortInjectionError::CircularSubsort(cycle.path.clone()).to_string(),
            )
        })?;
        let overloads = views
            .overloads(term_module)
            .map_err(|error| plain_error(error.to_string()))?;
        let injector = SortInjector::with_views(views, term_module)
            .map_err(|error| plain_error(error.to_string()))?;
        Ok(Self {
            productions,
            sorts,
            injector,
            subsorts,
            overloads,
            facts: EmittedDeclarations::new(sorts, productions),
            token_values: RefCell::default(),
            macros: MacroTable::Borrowed(&prepared.macros),
            token_macros: MacroTable::Borrowed(&prepared.token_macros),
            records_shapes: prepared.records_shapes,
            identities: Identities::default(),
            typer: prepared.typer.as_ref().map(TyperRef::Borrowed),
            macro_typer: prepared.macro_typer.as_ref().map(TyperRef::Borrowed),
            fresh: FreshNames::default(),
            generated: BTreeSet::new(),
            existentials: BTreeMap::new(),
            macro_label: String::new(),
            binder_sorts: BTreeMap::new(),
            placed_bindings: false,
            recursive_rewrites: 0,
            readings: Vec::new(),
            growth_allowance: MIN_RECURSIVE_GROWTH,
            red_zone: stack_zone(0),
        })
    }

    /// [`Self::new`], with the sides of the macro rules `memo` holds reused and those of the
    /// others added to it.
    fn with_memo(
        views: &'view DefinitionViews<'definition>,
        term_module: ModuleId,
        macro_module: ModuleId,
        memo: &mut MacroRuleMemo<'definition>,
    ) -> Result<Self, Diagnostic> {
        let Preparation {
            productions,
            subsorts,
            overloads,
            rules: mut all,
            parametric,
            macro_typer,
        } = Preparation::new(views, term_module, macro_module, memo)?;
        let definition = views.definition();
        let sorts = views.sort_catalog(term_module);
        // The injector fails only when the subsorts of the term module do, which the
        // preparation found.
        let injector = SortInjector::with_views(views, term_module)
            .map_err(|error| plain_error(error.to_string()))?;
        // A subject the term module's view cannot type has an unknown instance
        // ([`Expander::subject_instance`]), which agrees only with a head that fixes no
        // parameter, so this view may be absent.
        let typer = if parametric {
            SentenceTyper::for_macro_expansion(definition, &definition.module(term_module).name)
                .ok()
                .map(|typer| TyperRef::Owned(Box::new(typer)))
        } else {
            None
        };
        let (macros, token_macros, records_shapes) = index_macro_rules(&mut all);
        Ok(Self {
            productions,
            sorts,
            injector,
            subsorts,
            overloads,
            facts: EmittedDeclarations::new(sorts, productions),
            token_values: RefCell::default(),
            macros: MacroTable::Owned(
                macros
                    .into_iter()
                    .map(|(head, rules)| (head, Rc::from(rules)))
                    .collect(),
            ),
            token_macros: MacroTable::Owned(
                token_macros
                    .into_iter()
                    .map(|(sort, rules)| (sort, Rc::from(rules)))
                    .collect(),
            ),
            records_shapes,
            identities: Identities::default(),
            typer,
            macro_typer: macro_typer.map(|typer| TyperRef::Owned(Box::new(typer))),
            fresh: FreshNames::default(),
            generated: BTreeSet::new(),
            existentials: BTreeMap::new(),
            macro_label: String::new(),
            binder_sorts: BTreeMap::new(),
            placed_bindings: false,
            recursive_rewrites: 0,
            readings: Vec::new(),
            growth_allowance: MIN_RECURSIVE_GROWTH,
            red_zone: stack_zone(0),
        })
    }

    fn expand_sentence(&mut self, sentence: Sentence) -> Result<Sentence, Diagnostic> {
        self.fresh = FreshNames::for_sentence(&sentence);
        self.generated.clear();
        self.existentials.clear();
        self.begin(sentence_depth(&sentence));
        if self.typer.is_some() {
            let fields: &[u32] = match &sentence {
                Sentence::Rule { .. } | Sentence::Claim { .. } => &[0, 1, 2],
                Sentence::Context { .. } => &[0, 1],
                Sentence::SyntaxSort { .. }
                | Sentence::SortSynonym { .. }
                | Sentence::SyntaxLexical { .. }
                | Sentence::Production { .. }
                | Sentence::SyntaxAssociativity { .. }
                | Sentence::SyntaxPriority { .. }
                | Sentence::ContextAlias { .. }
                | Sentence::Configuration { .. }
                | Sentence::Bubble { .. } => return Ok(sentence),
            };
            let mut site = Site::new(sentence);
            self.expand_site(&mut site, fields)?;
            return Ok(self.with_macro_readings(self.released_sentence(site.sentence)));
        }
        let expanded = match sentence {
            Sentence::Rule {
                body,
                requires,
                ensures,
                attributes,
            } => Ok(Sentence::Rule {
                body: self.expand_term(body, &BTreeSet::new(), 0)?,
                requires: self.expand_term(requires, &BTreeSet::new(), 0)?,
                ensures: self.expand_term(ensures, &BTreeSet::new(), 0)?,
                attributes,
            }),
            Sentence::Claim {
                body,
                requires,
                ensures,
                attributes,
            } => Ok(Sentence::Claim {
                body: self.expand_term(body, &BTreeSet::new(), 0)?,
                requires: self.expand_term(requires, &BTreeSet::new(), 0)?,
                ensures: self.expand_term(ensures, &BTreeSet::new(), 0)?,
                attributes,
            }),
            Sentence::Context {
                body,
                requires,
                attributes,
            } => Ok(Sentence::Context {
                body: self.expand_term(body, &BTreeSet::new(), 0)?,
                requires: self.expand_term(requires, &BTreeSet::new(), 0)?,
                attributes,
            }),
            sentence @ Sentence::SyntaxSort { .. }
            | sentence @ Sentence::SortSynonym { .. }
            | sentence @ Sentence::SyntaxLexical { .. }
            | sentence @ Sentence::Production { .. }
            | sentence @ Sentence::SyntaxAssociativity { .. }
            | sentence @ Sentence::SyntaxPriority { .. }
            | sentence @ Sentence::ContextAlias { .. }
            | sentence @ Sentence::Configuration { .. }
            | sentence @ Sentence::Bubble { .. } => Ok(sentence),
        }?;
        Ok(self.with_macro_readings(self.released_sentence(expanded)))
    }

    /// `sentence`, the expansion of a sentence, with the readings of the macro rules its
    /// expansion instantiated ([`Self::readings`]) added to the readings its own parse took
    /// (`inner::record_parse_readings`).
    ///
    /// The expanded sentence is the sentence its K text states with each macro application
    /// replaced by the macro rule's right side. That side is the term the macro rule's K text
    /// gives under the readings its parse took; under another reading of such a row the lexer
    /// may give another token there, and the expansion another sentence. So the expanded
    /// sentence states what it states under the macro rules' readings as under its own, and its
    /// emission lists both (`kRustAxiomReadings`, `kRustClaimReadings`, an initializer's
    /// readings). Each nested or recursive rewrite instantiates its rule, so a macro reached
    /// through another adds its readings too.
    fn with_macro_readings(&self, mut sentence: Sentence) -> Sentence {
        crate::inner::record_parse_readings(sentence.attributes_mut(), &self.readings);
        sentence
    }

    /// `sentence` with the placed bindings of its expansion released ([`Self::released`]).
    fn released_sentence(&self, sentence: Sentence) -> Sentence {
        if !self.placed_bindings {
            return sentence;
        }
        match sentence {
            Sentence::Rule {
                body,
                requires,
                ensures,
                attributes,
            } => Sentence::Rule {
                body: self.released(body),
                requires: self.released(requires),
                ensures: self.released(ensures),
                attributes,
            },
            Sentence::Claim {
                body,
                requires,
                ensures,
                attributes,
            } => Sentence::Claim {
                body: self.released(body),
                requires: self.released(requires),
                ensures: self.released(ensures),
                attributes,
            },
            Sentence::Context {
                body,
                requires,
                attributes,
            } => Sentence::Context {
                body: self.released(body),
                requires: self.released(requires),
                attributes,
            },
            sentence @ (Sentence::SyntaxSort { .. }
            | Sentence::SortSynonym { .. }
            | Sentence::SyntaxLexical { .. }
            | Sentence::Production { .. }
            | Sentence::SyntaxAssociativity { .. }
            | Sentence::SyntaxPriority { .. }
            | Sentence::ContextAlias { .. }
            | Sentence::Configuration { .. }
            | Sentence::Bubble { .. }) => sentence,
        }
    }

    /// Expand the macros of `term`, innermost first, under the rules `applied` above it;
    /// recursive rewrites enclosing it have added `grown` levels of depth on its path.
    fn expand_term(
        &mut self,
        term: Term,
        applied: &BTreeSet<usize>,
        grown: usize,
    ) -> Result<Term, Diagnostic> {
        self.expand_known(term, Known::Unknown, applied, grown)
            .map(|(term, _)| term)
    }

    /// [`Self::expand_term`] for a term of which `known` tells which parts are settled
    /// expansion results, which are kept as they are; with the [`Shape`] of the result.
    fn expand_known(
        &mut self,
        term: Term,
        known: Known,
        applied: &BTreeSet<usize>,
        grown: usize,
    ) -> Result<(Term, Shape), Diagnostic> {
        if let Known::Settled(shape) = known {
            return Ok((term, shape));
        }
        with_stack(self.red_zone, || {
            self.expand_chain(term, known, applied, grown)
        })
    }

    /// Expand the arguments of `term`, then rewrite it at its root until no rule applies,
    /// expanding the arguments of each result before trying the rules again; with the
    /// [`Shape`] of the result.
    ///
    /// The root rewrites form a [`Chain`] and are made in a loop, so a long chain takes no
    /// native stack; only a rewrite inside an argument of a result nests. The parts of a
    /// result that a rule's variables bound to settled subterms of its subject are kept as
    /// they are ([`Known`]), so a recursive rule that carries a large settled argument along
    /// expands only what its right side builds around it, and reads the depths of what it
    /// carries from their shapes.
    fn expand_chain(
        &mut self,
        term: Term,
        known: Known,
        applied: &BTreeSet<usize>,
        grown: usize,
    ) -> Result<(Term, Shape), Diagnostic> {
        let mut chain = Chain::default();
        let mut grown = grown;
        let mut term = term;
        let mut known = known;
        let mut chain_applied = None::<BTreeSet<usize>>;
        // Invariant: `term` is the result of the chain's last rewrite (the original term before any), `known` tells which of its parts are settled, and `chain_applied` holds the rules applied above it (`applied` before any rewrite); each iteration returns or makes one rewrite, and `record_rewrite` bounds the rewrites of the sentence.
        loop {
            if let Known::Settled(shape) = known {
                return Ok((term, shape));
            }
            let applied = chain_applied.as_ref().unwrap_or(applied);
            let Expanded {
                term: subject,
                rules,
                children,
            } = self.expand_arguments(term, known, applied, grown)?;
            let Some(rules) = rules else {
                let shape = self.shape(&subject, children, false);
                return Ok((subject, shape));
            };
            let Some(index) =
                self.select_rule(&subject, &rules, applied, None, None, &mut false)?
            else {
                let shape = self.shape(&subject, children, true);
                return Ok((subject, shape));
            };
            let rule = &rules[index];
            let settled = children
                .iter()
                .map(|child| child.settled)
                .collect::<Vec<_>>();
            let shape = self.shape(&subject, children, true);
            self.record_rewrite(
                &mut chain,
                rule,
                &subject,
                &shape,
                applied.len(),
                &mut grown,
            )?;
            let (result, result_known) = self.instantiate(rule, subject, shape, &settled);
            let mut next_applied = applied.clone();
            next_applied.insert(rule.id);
            chain_applied = Some(next_applied);
            term = result;
            known = result_known;
        }
    }

    /// `term` with its children expanded under `applied` and `grown`, the parts `known` marks
    /// settled kept as they are; with the macro rules of its head when it is an application
    /// or a token that some rule may rewrite, and the [`Shape`] of each child.
    fn expand_arguments(
        &mut self,
        term: Term,
        known: Known,
        applied: &BTreeSet<usize>,
        grown: usize,
    ) -> Result<Expanded<'prep>, Diagnostic> {
        measure::bump(Counter::KompileMacroExpansionVisits);
        let below = grown;
        let metadata = term.metadata().cloned();
        let mut children = match known {
            Known::Children(children) => children.into_iter(),
            Known::Unknown | Known::Settled(_) => Vec::new().into_iter(),
        };
        let mut next = move || children.next().unwrap_or(Known::Unknown);
        let mut shapes = Vec::new();
        let mut expand = |expander: &mut Self, child: Term| {
            let (child, shape) = expander.expand_known(child, next(), applied, below)?;
            shapes.push(shape);
            Ok::<_, Diagnostic>(child)
        };
        let (term, rules) = match term.into_unannotated().into_parts() {
            TermParts::Apply { label, arguments } => {
                let arguments = arguments
                    .into_iter()
                    .map(|argument| expand(self, argument))
                    .collect::<Result<Vec<_>, _>>()?;
                let rules = self.macros.get(&LabelHead::from(&label));
                (Term::Apply { label, arguments }, rules)
            }
            TermParts::Token { token, sort } => {
                let rules = self.token_macros.get(&sort);
                (Term::Token { token, sort }, rules)
            }
            TermParts::Rewrite { left, right } => (
                Term::Rewrite {
                    left: Box::new(expand(self, *left)?),
                    right: Box::new(expand(self, *right)?),
                },
                None,
            ),
            TermParts::As { pattern, alias } => (
                Term::As {
                    pattern: Box::new(expand(self, *pattern)?),
                    alias: Box::new(expand(self, *alias)?),
                },
                None,
            ),
            TermParts::Sequence(items) => (
                Term::Sequence(
                    items
                        .into_iter()
                        .map(|item| expand(self, item))
                        .collect::<Result<_, _>>()?,
                ),
                None,
            ),
            leaf @ (TermParts::InjectedLabel(_) | TermParts::Variable { .. }) => {
                (Term::from(leaf), None)
            }
            TermParts::Annotated { .. } => unreachable!("into_unannotated strips metadata"),
        };
        Ok(Expanded {
            term: with_metadata(term, metadata),
            rules,
            children: shapes,
        })
    }

    /// Account for the rewrite of `subject`, of shape `shape`, selected under `applied` earlier
    /// rules, by `rule` as the next step of `chain`, on a path where recursive rewrites have
    /// added `grown` levels of depth so far.
    ///
    /// A rule that is not `macro-rec` or `alias-rec` applies at most once on a path, so only
    /// rewrites by the recursive ones can make expansion diverge, and only they are accounted
    /// for: a chain that repeats a subject, the recursive rewrite that exceeds the sentence's
    /// budget of [`MAX_RECURSIVE_REWRITES`], and a path whose recursive rewrites have added more
    /// depth than the growth allowance are reported at the rule.
    ///
    /// Expansion is deterministic: the subject with its arguments expanded and the rules already
    /// applied above it decide the rule selected and its result, up to the names of variables
    /// the result introduces. A chain whose subject recurs under as many applied rules (which
    /// only grow along a chain, so under the same ones) therefore repeats forever. Any other
    /// infinite expansion makes infinitely many recursive rewrites, so the budget ends it.
    /// A divergence that deepens the term, by nesting rewrites inside results (`t => s(t)`) or
    /// by growing the subject at the root (`f(X) => f(s(X))`), adds depth at every step along
    /// one path; replacing a subterm of depth d by one of depth d' deepens the term by at most
    /// d' - d, so the sum of those increases along a path bounds the depth the recursive rules
    /// have added there, and the allowance ends such a divergence within as many steps, long
    /// before the budget and before the term outgrows the stack its walks are given.
    fn record_rewrite(
        &mut self,
        chain: &mut Chain,
        rule: &MacroRule,
        subject: &Term,
        shape: &Shape,
        applied: usize,
        grown: &mut usize,
    ) -> Result<(), Diagnostic> {
        if !rule.recursive {
            return Ok(());
        }
        // The subject is the left side and the result the right side with each variable
        // replaced by its binding, so both depths follow from the depths of the bindings, which
        // the shape of the subject records at the positions of the left side's variables.
        let mut bindings = BTreeMap::new();
        binding_shapes(&rule.sides.left, subject, shape, &mut bindings);
        let depths = bindings
            .into_iter()
            .map(|(name, binding)| (name, binding.depth))
            .collect::<BTreeMap<_, _>>();
        let subject_depth = shape.depth;
        // A placement cast the left side reads through is a node of the subject the left side
        // does not count.
        debug_assert!(instance_depth(&rule.sides.left, &depths) <= subject_depth);
        let result_depth = instance_depth(&rule.sides.right, &depths);
        let diverges = |message: String| {
            Err(Diagnostic::error(
                DiagnosticCode::InvalidMacroExpansion,
                message,
                &rule.sides.sentence,
            ))
        };
        if chain.repeats(applied, shape.identity) {
            return diverges(format!(
                "Macro expansion does not terminate: expanding {} with this macro rule leads back to {}, so the expansion repeats forever.",
                shown(subject),
                shown(subject)
            ));
        }
        self.recursive_rewrites += 1;
        if self.recursive_rewrites > MAX_RECURSIVE_REWRITES {
            return diverges(format!(
                "Macro expansion does not terminate within {MAX_RECURSIVE_REWRITES} rewrites by macro-rec rules in one sentence; this macro rule made the last one, of {}. The macro-rec rules applied keep producing applications they rewrite again.",
                shown(subject)
            ));
        }
        *grown += result_depth.saturating_sub(subject_depth);
        if *grown > self.growth_allowance {
            return diverges(format!(
                "Macro expansion does not terminate: the macro-rec rules applied have made one path of the term more than {} levels deeper (the larger of {MIN_RECURSIVE_GROWTH} and the depth of the term before expansion); this macro rule made the last such rewrite, of {}. The macro-rec rules applied keep producing applications they rewrite again.",
                self.growth_allowance,
                shown(subject)
            ));
        }
        Ok(())
    }

    /// Start the expansion of one sentence or standalone term, whose terms are at most
    /// `input_depth` deep, with its full budget.
    fn begin(&mut self, input_depth: usize) {
        self.identities.clear();
        self.placed_bindings = false;
        self.recursive_rewrites = 0;
        self.readings.clear();
        self.growth_allowance = growth_allowance(input_depth);
        self.red_zone = stack_zone(input_depth);
    }

    /// The index in `rules` of the first rule that applies to `subject` (its head instance
    /// agreeing with `instance`, its left side matching, and it recursive or absent from
    /// `applied`).
    ///
    /// A rule whose head instance cannot be compared with `instance` ([`Agreement::Undecided`])
    /// is passed over when it would not apply anyway, and is reported when it would: choosing
    /// it or passing it over would then each assert something about its instance that nothing
    /// shows. The instances of the subject's applications below its head are read from the
    /// typing of `at`, the site and path of the subject, when it stands in one
    /// ([`Self::instance_checks_hold`]); a rule whose left side matches but whose instance checks
    /// fail is passed over and sets `refused`, since a later rewrite of the site may change the
    /// instances it read.
    fn select_rule(
        &self,
        subject: &Term,
        rules: &[MacroRule],
        applied: &BTreeSet<usize>,
        instance: Option<&Instance>,
        at: Option<(&Site, &[u32])>,
        refused: &mut bool,
    ) -> Result<Option<usize>, Diagnostic> {
        // Invariant: no rule of `rules` before `rule` both matched `subject` and was recursive or absent from `applied`; each iteration consumes one element of the finite slice `rules`, and the first applicable rule is returned.
        for (index, rule) in rules.iter().enumerate() {
            let Sentence::Rule { requires, .. } = &rule.sides.sentence else {
                unreachable!()
            };
            if requires != &truth() {
                return Err(Diagnostic::error(
                    DiagnosticCode::InvalidMacroExpansion,
                    "Cannot compute macros with side conditions.",
                    &rule.sides.sentence,
                ));
            }
            let agreement = instance.map_or(Agreement::Agrees, |instance| {
                instances_agree(rule.head_typing(), instance)
            });
            if agreement == Agreement::Disagrees {
                continue;
            }
            let mut matching = Matching::new(rule);
            let matched = self.matches(&mut matching, &rule.sides.left, subject)?;
            if matched && (rule.recursive || !applied.contains(&rule.id)) {
                match self.instance_checks_hold(&matching.checks, at) {
                    Ok(true) => {}
                    Ok(false) => {
                        *refused = true;
                        continue;
                    }
                    Err(reason) => return Err(undecided_inner_instance(rule, subject, &reason)),
                }
                if let Some(instance) = instance
                    && agreement == Agreement::Undecided
                {
                    return Err(undecided_instance(rule, subject, instance));
                }
                measure::bump(Counter::KompileMacroApplications);
                return Ok(Some(index));
            }
        }
        Ok(None)
    }

    /// The right side of `rule`, which matched `subject` of shape `shape`, with its variables
    /// replaced ([`Self::substitute`]); with what is known of it, given whether each argument of
    /// `subject` is settled (`settled`, empty when nothing is known).
    ///
    /// The bindings and their shapes are moved out of `subject` and `shape`, which the rewrite
    /// replaces, rather than copied: each is moved into its last occurrence in the result and
    /// copied into the others, so the result is the one copies alone would give.
    ///
    /// The result holds a copy of the rule's right side, as deep as the rule, so the red zone
    /// is raised for the rest of this expansion to cover a rule that deep as well
    /// (`stack_zone(max(input, rule))` is at least `STACK_PER_LEVEL * (input + growth + rule)`,
    /// a walk over the input, the depth recursive rewrites may add, and the instantiated side,
    /// the factor of two of `stack_zone` aside), and the copy and the substitution run on it.
    /// An expansion that instantiates no deep rule keeps the zone of its input.
    fn instantiate(
        &mut self,
        rule: &MacroRule,
        subject: Term,
        shape: Shape,
        settled: &[bool],
    ) -> (Term, Known) {
        self.red_zone = self.red_zone.max(stack_zone(rule.sides.depth));
        // The right side copied in is the macro rule's under the readings its parse took, so
        // the sentence expanded rests on them ([`Self::with_macro_readings`]).
        for reading in &rule.sides.readings {
            if !self.readings.contains(reading) {
                self.readings.push(*reading);
            }
        }
        let mut bindings = BTreeMap::new();
        take_bindings(&rule.sides.left, subject, shape, &mut bindings);
        let mut bindings = bindings
            .into_iter()
            .map(|(name, (binding, shape))| (name, (binding, shape, 0)))
            .collect::<BTreeMap<_, _>>();
        rule.sides.right.visit_preorder(&mut |term| {
            if let Term::Variable { name, .. } = term
                && let Some((_, _, uses)) = bindings.get_mut(name.as_str())
            {
                *uses += 1;
            }
        });
        let settled = settled_variables(&rule.sides.left, settled);
        if let Term::Apply { label, .. } = rule.sides.left.unannotated() {
            self.macro_label.clone_from(&label.name);
        }
        self.binder_sorts.clear();
        let mut pending = vec![&rule.sides.left];
        // Invariant: `binder_sorts` holds the first sort written, in preorder, for each variable of the left side's subterms visited so far, and `pending` holds the subterms not yet visited; each iteration visits one node of the left side.
        while let Some(term) = pending.pop() {
            if let Term::Variable { name, sort } = term.unannotated()
                && let Some(sort) = sort
                    .as_ref()
                    .or_else(|| term.metadata().and_then(|metadata| metadata.sort.as_ref()))
            {
                self.binder_sorts
                    .entry(name.clone())
                    .or_insert_with(|| sort.clone());
            }
            pending.extend(children_of(term).into_iter().rev());
        }
        with_stack(self.red_zone, || {
            self.substitute(
                rule.sides.right.clone(),
                &mut bindings,
                &settled,
                &mut BTreeMap::new(),
            )
        })
    }

    /// Expand a term parsed outside the definition. With a parametric macro head it is expanded
    /// at its position, so selection reads the instance injection emits there.
    fn expand_standalone(&mut self, term: Term, position: &Sort) -> Result<Term, Diagnostic> {
        self.begin(term_depth(&term));
        if self.typer.is_none() {
            let expanded = self.expand_term(term, &BTreeSet::new(), 0)?;
            return Ok(self.released(expanded));
        }
        let mut site = Site::ground(term, position);
        self.expand_site(&mut site, &[0])?;
        let Sentence::Rule { body, .. } = site.sentence else {
            unreachable!("the site holds the rule it was built from")
        };
        // The typing of a value holding a placement cast reads the cast's operand at its own
        // sort ([`Site::typed`]), so the agreement is checked of a value without one.
        #[cfg(any(debug_assertions, feature = "kompile-invariant-checks"))]
        if !contains_placement(&body) {
            measure::without_counting(|| {
                crate::kompile::invariants::ground::assert_ground_instances(
                    self.productions,
                    self.typer
                        .as_ref()
                        .expect("ground sites have a typing view"),
                    &self.injector,
                    &body,
                    position,
                );
            });
        }
        Ok(self.released(body))
    }

    /// Expand the macros of the term at `path` of `site`, innermost first, in place.
    ///
    /// This is [`Self::expand_term`] for a definition with a parametric macro head. A macro
    /// rule is an axiom about one instance of its head's symbol, and a loaded application
    /// carries no instance, so the instance of an application is read from the typing of the
    /// sentence as it stands when the application's rules are tried: after its arguments have
    /// been expanded, and after every earlier rewrite of the sentence.
    ///
    /// The parts `known` marks settled are kept as they are: expansion in place does not
    /// rebuild nodes, and a settled term holds no application or token any rule has as its
    /// head, so expanding it would try no rule and record nothing. Returns the [`Shape`] of the
    /// expanded term.
    fn expand_at(
        &mut self,
        site: &mut Site,
        path: &[u32],
        known: Known,
        applied: &BTreeSet<usize>,
        grown: usize,
    ) -> Result<Shape, Diagnostic> {
        if let Known::Settled(shape) = known {
            return Ok(shape);
        }
        measure::bump(Counter::KompileMacroExpansionVisits);
        with_stack(self.red_zone, || {
            let children = self.expand_children(site, path, known, applied, grown)?;
            self.try_rules(site, path, children, applied, grown)
        })
    }

    /// Expand the macros of every child of the term at `path` of `site`, of which `known`
    /// tells which parts are settled; with the shape of each child.
    fn expand_children(
        &mut self,
        site: &mut Site,
        path: &[u32],
        known: Known,
        applied: &BTreeSet<usize>,
        grown: usize,
    ) -> Result<Vec<Shape>, Diagnostic> {
        let count = children_of(site.term(path)).len();
        let mut known = match known {
            Known::Children(children) => children.into_iter(),
            Known::Unknown | Known::Settled(_) => Vec::new().into_iter(),
        };
        let mut shapes = Vec::with_capacity(count);
        for index in 0..count {
            let mut child = path.to_vec();
            child.push(u32::try_from(index).expect("a term has fewer than 2^32 children"));
            let known = known.next().unwrap_or(Known::Unknown);
            shapes.push(self.expand_at(site, &child, known, applied, grown)?);
        }
        Ok(shapes)
    }

    /// Expand the given fields of `site`, then retry every failed application whose rule set has a head fixing a sort parameter after a rewriting round until no retry rewrites anything: a rewrite elsewhere can change even a known instance.
    /// An application still unknown at the fixpoint is left as it is, and compilation reports the ill-sorted sentence at injection.
    fn expand_site(&mut self, site: &mut Site, fields: &[u32]) -> Result<(), Diagnostic> {
        for field in fields {
            // In place, a settled part is kept from the start, so expansion walks only the
            // nodes above a macro application or token from their paths.
            let known = self.settled_parts(site.term(&[*field]));
            self.expand_at(site, &[*field], known, &BTreeSet::new(), 0)?;
        }
        if site.rewrites == 0 {
            return Ok(());
        }
        // Invariant: `site.tried` holds every failed application whose rule set has a parametric head fixing a parameter, with its path, own applied rule set, and term, plus the macro-headed ancestors of an application rewritten in the previous round with their own applied rule sets; every such application still present is retried after a rewriting round, and a round without a rewrite ends the loop.
        while !site.tried.is_empty() {
            let rewrites = site.rewrites;
            for (path, (applied, grown), subject) in std::mem::take(&mut site.tried) {
                // A tried application inside a subtree a later rewrite replaced is gone.
                if site.get(&path) != Some(&subject) {
                    continue;
                }
                let before = site.rewrites;
                // Later rewrites may have changed the application's arguments since they were
                // expanded, so their shapes are measured anew.
                let children = children_of(site.term(&path))
                    .into_iter()
                    .map(|child| self.measure(child))
                    .collect();
                self.try_rules(site, &path, children, &applied, grown)?;
                if site.rewrites != before {
                    // Its enclosing applications were tried before it was expanded.
                    for length in (1..path.len()).rev() {
                        let ancestor = path[..length].to_vec();
                        if let Some(term) = site.get(&ancestor)
                            && let Term::Apply { label, .. } = term.unannotated()
                            && self.macros.contains_key(&LabelHead::from(label))
                        {
                            measure::bump(Counter::KompileMacroSubjectWalks);
                            let term = term.clone();
                            // Every macro-headed application is recorded when its rules are tried, and a
                            // replacement below an ancestor keeps the ancestor's record.
                            let ancestor_context = site
                                .applied
                                .get(&ancestor)
                                .cloned()
                                .expect("a surviving macro-headed application was tried after its last replacement");
                            site.tried.push((ancestor, ancestor_context, term));
                        }
                    }
                }
            }
            if site.rewrites == rewrites {
                break;
            }
        }
        Ok(())
    }

    /// Try the macro rules of the application or token at `path`, whose children are already
    /// expanded at the current typing of the site and have the shapes `children`, and rewrite it
    /// until no rule applies, expanding the children of each result first, except the bindings
    /// found settled ([`Known`]); with the shape of the final term. The chain of root rewrites
    /// is the one [`Self::expand_chain`] makes, in a loop.
    fn try_rules(
        &mut self,
        site: &mut Site,
        path: &[u32],
        children: Vec<Shape>,
        applied: &BTreeSet<usize>,
        grown: usize,
    ) -> Result<Shape, Diagnostic> {
        let mut chain = Chain::default();
        let mut grown = grown;
        let mut chain_applied = None::<BTreeSet<usize>>;
        let mut children = children;
        // Invariant: the term at `path` is the result of the chain's last rewrite (the original application before any) with its children expanded and of the shapes `children`, and `chain_applied` holds the rules applied above it (`applied` before any rewrite); each iteration returns or makes one rewrite, and `record_rewrite` bounds the rewrites of the sentence.
        loop {
            let applied = chain_applied.as_ref().unwrap_or(applied);
            match self.try_rules_once(site, path, children, applied, &mut grown, &mut chain)? {
                Tried::Kept(shape) | Tried::Rewritten(_, Known::Settled(shape)) => {
                    return Ok(shape);
                }
                Tried::Rewritten(next_applied, known) => {
                    children = self.expand_children(site, path, known, &next_applied, grown)?;
                    chain_applied = Some(next_applied);
                }
            }
        }
    }

    /// Rewrite the application or token at `path`, whose children have the shapes `children`,
    /// once, returning the rules applied above its result and what is known of the result; or
    /// keep it, recording it for a retry when its rules may apply at another typing, and return
    /// its shape.
    ///
    /// The subject is read in place and moved out of the site for the rewrite, not copied;
    /// only an application recorded for a retry is copied (`KompileMacroSubjectWalks`), since
    /// the retry compares it with the term then at its path.
    fn try_rules_once(
        &mut self,
        site: &mut Site,
        path: &[u32],
        children: Vec<Shape>,
        applied: &BTreeSet<usize>,
        grown: &mut usize,
        chain: &mut Chain,
    ) -> Result<Tried, Diagnostic> {
        #[expect(
            clippy::wildcard_enum_match_arm,
            reason = "Term is syntax; only the listed variants are special here"
        )]
        let (rules, application) = match site.term(path).unannotated() {
            Term::Apply { label, .. } => (self.macros.get(&LabelHead::from(label)), true),
            Term::Token { sort, .. } => (self.token_macros.get(sort), false),
            _ => (None, false),
        };
        let Some(rules) = rules else {
            return Ok(Tried::Kept(self.shape(site.term(path), children, false)));
        };
        let mut instance = None;
        if application {
            self.type_heads(&rules);
            if rules.iter().any(|rule| rule.head_instance.is_some()) {
                instance = Some(self.subject_instance(site, path));
            }
            site.applied
                .insert(path.to_vec(), (applied.clone(), *grown));
        }
        let subject = site.term(path);
        let at = self.typer.is_some().then_some((&*site, path));
        let mut refused = false;
        let Some(index) = self.select_rule(
            subject,
            &rules,
            applied,
            instance.as_ref(),
            at,
            &mut refused,
        )?
        else {
            let shape = self.shape(subject, children, true);
            if refused || (instance.is_some() && rules.iter().any(MacroRule::fixes_a_parameter)) {
                measure::bump(Counter::KompileMacroSubjectWalks);
                let subject = subject.clone();
                site.tried
                    .push((path.to_vec(), (applied.clone(), *grown), subject));
            }
            return Ok(Tried::Kept(shape));
        };
        let rule = &rules[index];
        let settled = children
            .iter()
            .map(|child| child.settled)
            .collect::<Vec<_>>();
        let shape = self.shape(subject, children, true);
        self.record_rewrite(chain, rule, subject, &shape, applied.len(), grown)?;
        let subject = site.take(path);
        let (result, known) = self.instantiate(rule, subject, shape, &settled);
        site.replace(path, result);
        let mut next_applied = applied.clone();
        next_applied.insert(rule.id);
        Ok(Tried::Rewritten(next_applied, known))
    }

    /// Type the parametric heads of `rules`, the macro rules of one head, that are not typed
    /// yet: the first time a subject with that head is tried. Typing walks the rule
    /// recursively, so it runs with stack for the rule's depth.
    fn type_heads(&self, rules: &[MacroRule]) {
        let Some(typer) = &self.macro_typer else {
            return;
        };
        for rule in rules {
            let head = rule
                .head_instance
                .as_ref()
                .filter(|head| head.instance.get().is_none());
            let inner = rule
                .inner_instances
                .as_ref()
                .filter(|inner| inner.instances.get().is_none());
            if head.is_none() && inner.is_none() {
                continue;
            }
            // One typing of the rule gives the instance of its head and of every parametric
            // application below it.
            let typing = with_stack(walk_zone(rule.sides.depth), || {
                typer.typing(&rule.sides.sentence)
            });
            if let Some(head) = head {
                head.instance.get_or_init(|| head_instance(&typing, head));
            }
            if let Some(inner) = inner {
                inner
                    .instances
                    .get_or_init(|| inner_instances(&typing, inner));
            }
        }
    }

    /// The instance of the application at `path` in the current typing of its site.
    fn subject_instance(&self, site: &Site, path: &[u32]) -> Instance {
        let Some(typer) = self.typer.as_ref() else {
            return Instance::Unknown;
        };
        site.instance(typer, path)
    }

    #[expect(
        clippy::wildcard_enum_match_arm,
        reason = "Term is syntax; only the listed variants are special here"
    )]
    /// Whether `pattern` matches `subject`, extending the bindings of `matching` with the
    /// subterm of `subject` each of its variables stands for, and recording in it the instance
    /// checks the match depends on ([`InstanceCheck`]), which the caller decides.
    ///
    /// A parametric application of the pattern stands at the instance the rule's typing gives
    /// it, and a subject's at the instance the typing of its site gives it, so the two are one
    /// term only where their instances agree: the match records that check
    /// ([`InstanceCheck::Pattern`]) and compares their arguments. An argument of the subject
    /// that a placement cast stands for (`#SemanticCastToS(t)`, [`Self::placed`]) is the
    /// operand `t` injected at the application's instance, as the pattern's argument is
    /// injected at that same instance, so the pattern's argument is matched against `t`: a
    /// constructor or token against what was placed, and a variable of any sort that `t`'s
    /// sort is below.
    fn matches<'pattern, 'subject>(
        &self,
        matching: &mut Matching<'pattern, 'subject>,
        pattern: &'pattern Term,
        subject: &'subject Term,
    ) -> Result<bool, Diagnostic> {
        let metadata_sort = pattern
            .metadata()
            .and_then(|metadata| metadata.sort.as_ref());
        match pattern.unannotated() {
            Term::Variable { name, sort } => {
                if let Some(existing) = matching.bindings.get(name.as_str()) {
                    let Matching {
                        paths,
                        subject_path,
                        checks,
                        ..
                    } = matching;
                    let existing_path = paths
                        .get(name.as_str())
                        .expect("a repeated variable's binding records its path");
                    return Ok(self.same_term(
                        existing,
                        existing_path,
                        subject,
                        subject_path,
                        checks,
                    ));
                }
                if let Some(pattern_sort) = sort.as_ref().or(metadata_sort) {
                    let subject_sort = self
                        .injector
                        .term_sort(subject, None)
                        .map_err(|error| plain_error(error.to_string()))?;
                    if !self.subsorts.less_than_eq(&subject_sort, pattern_sort) {
                        return Ok(false);
                    }
                }
                // An anonymous variable is a variable of its own at each occurrence, so it binds
                // nothing a later occurrence is compared with; a definition's anonymous
                // variables are named before its rules are expanded, a program's macro rules
                // keep them as written.
                if crate::kast::binding::is_unresolved_anonymous(name) {
                    return Ok(true);
                }
                matching.bindings.insert(name, subject);
                if matching.nonlinear {
                    matching.paths.insert(name, matching.subject_path.clone());
                }
                Ok(true)
            }
            Term::Apply {
                label: pattern_label,
                arguments: pattern_arguments,
            } => {
                let Term::Apply {
                    label: subject_label,
                    arguments: subject_arguments,
                } = subject.unannotated()
                else {
                    return Ok(false);
                };
                if pattern_label.name != subject_label.name
                    && !self.pattern_overloads_subject(pattern_label, subject_label)
                {
                    return Ok(false);
                }
                if pattern_arguments.len() != subject_arguments.len() {
                    return Ok(false);
                }
                if let Some(typing) = matching
                    .inner
                    .and_then(|inner| inner.get(&matching.pattern_path))
                {
                    matching.checks.push(InstanceCheck::Pattern(
                        typing,
                        matching.subject_path.clone(),
                    ));
                }
                let (pattern_depth, subject_depth) =
                    (matching.pattern_path.len(), matching.subject_path.len());
                for (index, (pattern, subject)) in
                    pattern_arguments.iter().zip(subject_arguments).enumerate()
                {
                    let index = u32::try_from(index).expect("a term has fewer than 2^32 children");
                    matching.pattern_path.push(index);
                    matching.subject_path.push(index);
                    let subject = unplaced(subject, &mut matching.subject_path);
                    let matched = self.matches(matching, pattern, subject)?;
                    matching.pattern_path.truncate(pattern_depth);
                    matching.subject_path.truncate(subject_depth);
                    if !matched {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Term::Token { token, sort } => Ok(matches!(
                subject.unannotated(),
                Term::Token { token: written, sort: written_sort }
                    if written_sort == sort && self.same_token(sort, token, written)
            )),
            // `P #as V` matches exactly what `P` matches and binds `V` to the whole subject.
            Term::As {
                pattern: aliased,
                alias,
            } => {
                let depth = matching.pattern_path.len();
                matching.pattern_path.push(0);
                let matched = self.matches(matching, aliased, subject)?;
                matching.pattern_path.truncate(depth);
                if !matched {
                    return Ok(false);
                }
                matching.pattern_path.push(1);
                let matched = self.matches(matching, alias, subject)?;
                matching.pattern_path.truncate(depth);
                Ok(matched)
            }
            _ if matches!(
                subject.unannotated(),
                Term::Variable { .. } | Term::Token { .. }
            ) =>
            {
                Ok(false)
            }
            _ => Err(plain_error(
                "Cannot compute macros with terms that are not KApply, KToken, or KVariable.",
            )),
        }
    }

    /// Whether `left` and `right`, the subterms of a subject at the paths `left_at` and
    /// `right_at` that two occurrences of one variable matched, are one term: the same nodes,
    /// each pair of tokens denoting one value ([`Self::same_token`]), and placement casts
    /// ([`Self::placed`]) read as what they denote. Compared without recursion.
    ///
    /// A placement cast is its operand injected at the instance of the parametric application
    /// it is an argument of, so where the two terms place an argument differently (a cast on
    /// one side only, or casts to two sorts) the operands are compared, and the term is one
    /// only if the two applications have one instance: that is recorded in `checks`
    /// ([`InstanceCheck::Same`]) for the caller to decide from the typing. Where both place it
    /// alike, the casts are compared as nodes.
    fn same_term(
        &self,
        left: &Term,
        left_at: &[u32],
        right: &Term,
        right_at: &[u32],
        checks: &mut Vec<InstanceCheck<'_>>,
    ) -> bool {
        // The nodes below each root, as a tree of steps from the root (node 0), so that a path
        // is spelled only for a check.
        let mut steps: [Vec<(usize, u32)>; 2] = [vec![(0, 0)], vec![(0, 0)]];
        let path = |steps: &[(usize, u32)], root: &[u32], node: usize| {
            let mut reversed = Vec::new();
            let mut node = node;
            while node != 0 {
                let (parent, step) = steps[node];
                reversed.push(step);
                node = parent;
            }
            let mut path = root.to_vec();
            path.extend(reversed.into_iter().rev());
            path
        };
        let mut pending = vec![(left, 0, right, 0)];
        // Invariant: every pair of corresponding subterms of `left` and `right` compared so far is the same node, placement casts read as above, and `pending` holds the corresponding pairs not yet compared with their nodes in `steps`; each iteration compares one pair and pushes its children, so the walk visits each node of `left` at most once.
        while let Some((left, left_node, right, right_node)) = pending.pop() {
            let same = match (left.unannotated(), right.unannotated()) {
                (
                    Term::Token { token, sort },
                    Term::Token {
                        token: other,
                        sort: other_sort,
                    },
                ) => sort == other_sort && self.same_token(sort, token, other),
                (left, right) => NodeHead::of(left) == NodeHead::of(right),
            };
            let parametric = matches!(
                left.unannotated(),
                Term::Apply { label, .. } if production_parameters(self.productions, label).is_some()
            );
            let (left_children, right_children) = (children_of(left), children_of(right));
            if !same || left_children.len() != right_children.len() {
                return false;
            }
            let mut placed_differently = false;
            for (index, (left, right)) in left_children.into_iter().zip(right_children).enumerate()
            {
                let index = u32::try_from(index).expect("a term has fewer than 2^32 children");
                let mut nodes = [left_node, right_node];
                let mut sides = [left, right];
                for (side, node) in nodes.iter_mut().enumerate() {
                    steps[side].push((*node, index));
                    *node = steps[side].len() - 1;
                }
                if placement_label(sides[0]) != placement_label(sides[1]) {
                    placed_differently = true;
                    for (side, node) in nodes.iter_mut().enumerate() {
                        while let Some(operand) = placement_operand(sides[side]) {
                            sides[side] = operand;
                            steps[side].push((*node, 0));
                            *node = steps[side].len() - 1;
                        }
                    }
                }
                pending.push((sides[0], nodes[0], sides[1], nodes[1]));
            }
            if placed_differently && parametric {
                checks.push(InstanceCheck::Same(
                    path(&steps[0], left_at, left_node),
                    path(&steps[1], right_at, right_node),
                ));
            }
        }
        true
    }

    /// Whether the instance checks a match recorded hold ([`InstanceCheck`]), each subject path
    /// read below `at`, the site and path of the subject: `Ok(false)` when one does not (the
    /// instances differ, or the subject's are not known yet), else `Err` with the reason when a
    /// pattern's instance is not known, so that nothing decides whether the rule is about the
    /// subject's instances.
    fn instance_checks_hold(
        &self,
        checks: &[InstanceCheck<'_>],
        at: Option<(&Site, &[u32])>,
    ) -> Result<bool, String> {
        let instance = |relative: &[u32]| match (self.typer.as_ref(), at) {
            (Some(typer), Some((site, root))) => {
                let mut path = root.to_vec();
                path.extend_from_slice(relative);
                site.instance(typer, &path)
            }
            _ => Instance::Unknown,
        };
        let mut undecided = None;
        for check in checks {
            let agreement = match check {
                InstanceCheck::Pattern(pattern, subject) => {
                    instances_agree(Some(pattern), &instance(subject))
                }
                InstanceCheck::Same(left, right) => match (instance(left), instance(right)) {
                    (Instance::Known(left), right @ Instance::Known(_)) => {
                        match instances_agree(Some(&HeadTyping::Instance(left)), &right) {
                            Agreement::Agrees => Agreement::Agrees,
                            Agreement::Disagrees | Agreement::Undecided => Agreement::Disagrees,
                        }
                    }
                    _ => Agreement::Disagrees,
                },
            };
            match agreement {
                Agreement::Agrees => {}
                Agreement::Disagrees => return Ok(false),
                Agreement::Undecided => {
                    if undecided.is_none() {
                        undecided = Some(match check {
                            InstanceCheck::Pattern(HeadTyping::Unknown(reason), _) => {
                                reason.clone()
                            }
                            InstanceCheck::Pattern(HeadTyping::Instance(pattern), subject) => {
                                format!(
                                    "the instance {} of an application of its left side has another number of sort parameters than the subject's at path {subject:?}",
                                    shown_instance(pattern)
                                )
                            }
                            InstanceCheck::Same(..) => {
                                unreachable!("a comparison of two subject instances is decided")
                            }
                        });
                    }
                }
            }
        }
        undecided.map_or(Ok(true), Err)
    }

    /// Whether the tokens `left` and `right` of `sort` denote one value of it: equal texts, or
    /// the same value in the emitted definition ([`token_value`]), each read once per token
    /// ([`Self::token_value`]).
    fn same_token(&self, sort: &Sort, left: &str, right: &str) -> bool {
        left == right
            || matches!(
                (self.token_value(sort, left), self.token_value(sort, right)),
                (Some(left), Some(right)) if left == right
            )
    }

    /// The value the token `text` of `sort` denotes in the definition emitted from the term
    /// module ([`token_value`]), read the first time the token is compared and kept: reading a
    /// float of a format other than binary32 and binary64 is big-integer work.
    fn token_value(&self, sort: &Sort, text: &str) -> Option<TokenValue> {
        if let Some(value) = self
            .token_values
            .borrow()
            .get(sort)
            .and_then(|values| values.get(text))
        {
            return value.clone();
        }
        let value = token_value(
            sort,
            self.facts.hook(sort),
            self.sorts.head_admits_domain_values(&SortHead::from(sort)),
            text,
        );
        self.token_values
            .borrow_mut()
            .entry(sort.clone())
            .or_default()
            .insert(text.into(), value.clone());
        value
    }

    fn pattern_overloads_subject(&self, pattern: &Label, subject: &Label) -> bool {
        let Some(pattern) = self
            .productions
            .productions_for(&LabelHead::from(pattern))
            .first()
        else {
            return false;
        };
        let Some(subject) = self
            .productions
            .productions_for(&LabelHead::from(subject))
            .first()
        else {
            return false;
        };
        self.overloads.order().greater_than(pattern, subject)
    }

    /// The shape of `node`, whose children have the shapes `children`, given whether its head
    /// has macro rules (`has_rules`); see [`Shape`] for what is recorded.
    fn shape(&mut self, node: &Term, children: Vec<Shape>, has_rules: bool) -> Shape {
        let settled = !has_rules && children.iter().all(|child| child.settled);
        if !self.records_shapes {
            return Shape {
                settled,
                ..Shape::default()
            };
        }
        let depth = 1 + children.iter().map(|child| child.depth).max().unwrap_or(0);
        Shape {
            settled,
            depth,
            identity: self.identities.identify(node, &children),
            children,
        }
    }

    /// Whether the head of `node` has macro rules: it is an application or a token some rule
    /// may rewrite.
    #[expect(
        clippy::wildcard_enum_match_arm,
        reason = "Term is syntax; only applications and tokens have macro rules"
    )]
    fn has_rules(&self, node: &Term) -> bool {
        match node.unannotated() {
            Term::Apply { label, .. } => self.macros.contains_key(&LabelHead::from(label)),
            Term::Token { sort, .. } => self.token_macros.contains_key(sort),
            _ => false,
        }
    }

    /// The shape of `term`, measured by one walk of it, without recursion
    /// (`KompileMacroMeasuredNodes`): for a term no expansion has just built.
    fn measure(&mut self, term: &Term) -> Shape {
        // The nodes in preorder with their numbers of children.
        let mut order = Vec::new();
        let mut pending = vec![term];
        // Invariant: `order` lists in preorder the nodes visited so far, and `pending` holds the unvisited children of visited nodes, the next in preorder on top; each iteration visits one node of `term`.
        while let Some(node) = pending.pop() {
            let children = children_of(node);
            order.push((node, children.len()));
            pending.extend(children.into_iter().rev());
        }
        measure::add(Counter::KompileMacroMeasuredNodes, order.len() as u64);
        let mut shapes = Vec::<Shape>::new();
        // Invariant: `shapes` holds, in reverse preorder, the shapes of the subterms whose roots are the nodes of `order` already consumed and whose parents are not; each iteration consumes the last node of `order` and replaces its children's shapes, on top of `shapes` with the first child topmost, by its own.
        for (node, count) in order.into_iter().rev() {
            let children = (0..count)
                .map(|_| {
                    shapes
                        .pop()
                        .expect("each child's shape precedes its parent's")
                })
                .collect();
            let shape = self.shape(node, children, self.has_rules(node));
            shapes.push(shape);
        }
        shapes.pop().expect("a term has a root")
    }

    /// What one walk of `term`, without recursion (`KompileMacroMeasuredNodes`), finds settled
    /// in it: each maximal settled subterm with its shape, and the children of the others.
    fn settled_parts(&mut self, term: &Term) -> Known {
        // The nodes in preorder with their numbers of children.
        let mut order = Vec::new();
        let mut pending = vec![term];
        // Invariant: `order` lists in preorder the nodes visited so far, and `pending` holds the unvisited children of visited nodes, the next in preorder on top; each iteration visits one node of `term`.
        while let Some(node) = pending.pop() {
            let children = children_of(node);
            order.push((node, children.len()));
            pending.extend(children.into_iter().rev());
        }
        measure::add(Counter::KompileMacroMeasuredNodes, order.len() as u64);
        let mut parts = Vec::<Known>::new();
        // Invariant: `parts` holds, in reverse preorder, what is known of the subterms whose roots are the nodes of `order` already consumed and whose parents are not; each iteration consumes the last node of `order` and replaces its children's parts, on top of `parts` with the first child topmost, by its own.
        for (node, count) in order.into_iter().rev() {
            let children = (0..count)
                .map(|_| {
                    parts
                        .pop()
                        .expect("each child's part precedes its parent's")
                })
                .collect::<Vec<_>>();
            let settled = !self.has_rules(node)
                && children
                    .iter()
                    .all(|child| matches!(child, Known::Settled(_)));
            let part = if settled {
                let shapes = children
                    .into_iter()
                    .map(|child| match child {
                        Known::Settled(shape) => shape,
                        Known::Unknown | Known::Children(_) => {
                            unreachable!("every child of a settled term is settled")
                        }
                    })
                    .collect();
                Known::Settled(self.shape(node, shapes, false))
            } else {
                Known::Children(children)
            };
            parts.push(part);
        }
        parts.pop().expect("a term has a root")
    }

    /// The sort the macro rule being instantiated gives `argument` when it is a variable the
    /// match bound: the sort written at this occurrence, or else at its left side.
    fn binder_sort(
        &self,
        argument: &Term,
        bindings: &BTreeMap<&str, (Term, Shape, usize)>,
    ) -> Option<Sort> {
        let Term::Variable { name, sort } = argument.unannotated() else {
            return None;
        };
        if !bindings.contains_key(name.as_str()) {
            return None;
        }
        sort.as_ref()
            .or_else(|| {
                argument
                    .metadata()
                    .and_then(|metadata| metadata.sort.as_ref())
            })
            .or_else(|| self.binder_sorts.get(name))
            .cloned()
    }

    /// `binding`, which replaces a variable of sort `sort` at an argument of a parametric
    /// application in a macro rule's right side, placed at `sort`: cast to it when its own sort
    /// is strictly below it; with what is known of it.
    ///
    /// The macro rule's typing fixes the instance of the application from the variable's sort.
    /// A term placed at a parametric argument takes the instance from its own sort, which is
    /// the variable's only when nothing narrower is bound: `wrap(X:Stmt)` bound to a `Value`
    /// would be `wrap` at `Value`, another term than the rule states. The cast places the
    /// binding at the variable's sort, so the result is the application at the instance the
    /// rule's typing gives it, with the binding injected into the variable's sort; where the
    /// sorts are equal the binding already is.
    ///
    /// The cast is how the term states its sort while expansion goes on. The instances of the
    /// site are read from a typing in which the cast stands for a value of its sort
    /// ([`Site::typed`]), so the application keeps the instance the placement gives it, and a
    /// later macro rule's left side matches the cast as the operand it places, at the
    /// application's instance ([`Self::matches`]). When expansion ends, each such cast is
    /// written as that placement ([`Self::released`]).
    fn placed(&mut self, binding: Term, known: Known, sort: &Sort) -> (Term, Known) {
        let placement = self
            .injector
            .term_sort(&binding, None)
            .ok()
            .and_then(|found| Placement::between(&found, sort, self.subsorts));
        if placement.is_none_or(|placement| matches!(placement.kind(), PlacementKind::Identity)) {
            return (binding, known);
        }
        self.placed_bindings = true;
        (
            Term::Apply {
                label: Label::semantic_cast(sort),
                arguments: vec![binding],
            },
            Known::Children(vec![known]),
        )
    }

    /// `term` with each cast `#SemanticCastToS(t)` whose operand's sort is strictly below `S`
    /// written as the placement of `t` at `S` (`inj{sort(t), S}(t)`, or the one-item sequence of
    /// a `KItem` at `K`): the term the cast denotes, which the emitted definition writes; every
    /// other node as it is. Only an expansion that placed a binding ([`Self::placed`]) holds such
    /// a cast it wrote.
    fn released(&self, term: Term) -> Term {
        if !self.placed_bindings {
            return term;
        }
        with_stack(self.red_zone, || self.release(term))
    }

    fn release(&self, term: Term) -> Term {
        let metadata = term.metadata().cloned();
        let rebuilt = match term.into_unannotated().into_parts() {
            TermParts::Apply { label, arguments } => {
                let mut arguments = arguments
                    .into_iter()
                    .map(|argument| self.release(argument))
                    .collect::<Vec<_>>();
                if let Some(sort) = label.semantic_cast_sort()
                    && let [operand] = arguments.as_slice()
                    && let Some(placement) = self
                        .injector
                        .term_sort(operand, None)
                        .ok()
                        .and_then(|found| Placement::between(&found, &sort, self.subsorts))
                    && !matches!(placement.kind(), PlacementKind::Identity)
                {
                    let operand = arguments.pop().expect("a cast has one operand");
                    return with_metadata(placement.apply(operand), metadata);
                }
                Term::Apply { label, arguments }
            }
            TermParts::Rewrite { left, right } => Term::Rewrite {
                left: Box::new(self.release(*left)),
                right: Box::new(self.release(*right)),
            },
            TermParts::As { pattern, alias } => Term::As {
                pattern: Box::new(self.release(*pattern)),
                alias: Box::new(self.release(*alias)),
            },
            TermParts::Sequence(items) => {
                Term::Sequence(items.into_iter().map(|item| self.release(item)).collect())
            }
            leaf @ (TermParts::InjectedLabel(_)
            | TermParts::Variable { .. }
            | TermParts::Token { .. }) => Term::from(leaf),
            TermParts::Annotated { .. } => unreachable!("into_unannotated strips metadata"),
        };
        with_metadata(rebuilt, metadata)
    }

    /// `term`, a rule's right side, with each variable bound by the match replaced by its
    /// binding and each other variable but `#Configuration` by a fresh one, the same fresh
    /// variable for every occurrence of a name; with what is known of the result: a binding
    /// in `settled` is settled, with its shape.
    ///
    /// Each binding comes with its shape and the number of its occurrences not yet replaced;
    /// the last one takes the binding itself, and the others a copy.
    fn substitute(
        &mut self,
        term: Term,
        bindings: &mut BTreeMap<&str, (Term, Shape, usize)>,
        settled: &BTreeSet<&str>,
        fresh: &mut BTreeMap<String, Term>,
    ) -> (Term, Known) {
        let metadata = term.metadata().cloned();
        let (rebuilt, known) = match term.into_unannotated().into_parts() {
            TermParts::Variable { name, sort } => {
                let last = bindings.get_mut(name.as_str()).map(|(_, _, uses)| {
                    *uses -= 1;
                    *uses == 0
                });
                if let Some(last) = last {
                    let (binding, shape) = if last {
                        let (binding, shape, _) = bindings
                            .remove(name.as_str())
                            .expect("a bound variable has a binding");
                        (binding, shape)
                    } else {
                        let (binding, shape, _) = &bindings[name.as_str()];
                        (binding.clone(), shape.clone())
                    };
                    let known = if settled.contains(name.as_str()) {
                        // A variable bound inside a settled argument of the subject is bound to
                        // a settled term, whether or not its shape is recorded.
                        Known::Settled(Shape {
                            settled: true,
                            ..shape
                        })
                    } else {
                        Known::Unknown
                    };
                    return (binding, known);
                }
                if let Some(variable) = fresh.get(&name) {
                    return (variable.clone(), Known::Unknown);
                }
                if name == "#Configuration" {
                    (Term::Variable { name, sort }, Known::Unknown)
                } else {
                    // A macro is textual substitution, so a variable of the macro's right side that no
                    // parameter receives is, at each use, a new variable of the using sentence
                    // with the same role: its sigil is kept, and a `?` variable stays existential.
                    let identity = self.fresh.mint_generated(fresh_names::sigil(&name));
                    let variable = Term::Variable {
                        name: identity.name.clone(),
                        sort,
                    };
                    if name.starts_with('?') {
                        self.existentials.insert(
                            identity.name.clone(),
                            (name.clone(), self.macro_label.clone()),
                        );
                    }
                    self.generated.insert(identity);
                    fresh.insert(name, variable.clone());
                    (variable, Known::Unknown)
                }
            }
            TermParts::Apply { label, arguments } => {
                // The arguments at which the production's sort parameters occur: there the
                // instance of the application follows from the argument's sort.
                let parametric = production_parameters(self.productions, &label).map(
                    |(parameters, _, sorts)| {
                        sorts
                            .iter()
                            .map(|sort| mentions_parameter(sort, parameters))
                            .collect::<Vec<_>>()
                    },
                );
                let (arguments, known) = arguments
                    .into_iter()
                    .enumerate()
                    .map(|(index, argument)| {
                        let binder = parametric
                            .as_ref()
                            .is_some_and(|parametric| parametric.get(index) == Some(&true))
                            .then(|| self.binder_sort(&argument, bindings))
                            .flatten();
                        let (argument, known) = self.substitute(argument, bindings, settled, fresh);
                        match binder {
                            Some(sort) => self.placed(argument, known, &sort),
                            None => (argument, known),
                        }
                    })
                    .unzip();
                (Term::Apply { label, arguments }, Known::Children(known))
            }
            TermParts::Rewrite { left, right } => {
                let (left, left_known) = self.substitute(*left, bindings, settled, fresh);
                let (right, right_known) = self.substitute(*right, bindings, settled, fresh);
                (
                    Term::Rewrite {
                        left: Box::new(left),
                        right: Box::new(right),
                    },
                    Known::Children(vec![left_known, right_known]),
                )
            }
            TermParts::As { pattern, alias } => {
                let (pattern, pattern_known) = self.substitute(*pattern, bindings, settled, fresh);
                let (alias, alias_known) = self.substitute(*alias, bindings, settled, fresh);
                (
                    Term::As {
                        pattern: Box::new(pattern),
                        alias: Box::new(alias),
                    },
                    Known::Children(vec![pattern_known, alias_known]),
                )
            }
            TermParts::Sequence(items) => {
                let (items, known) = items
                    .into_iter()
                    .map(|item| self.substitute(item, bindings, settled, fresh))
                    .unzip();
                (Term::Sequence(items), Known::Children(known))
            }
            leaf @ (TermParts::InjectedLabel(_) | TermParts::Token { .. }) => {
                (Term::from(leaf), Known::Unknown)
            }
            TermParts::Annotated { .. } => unreachable!("into_unannotated strips metadata"),
        };
        let rebuilt = match metadata {
            Some(metadata) => rebuilt.with_metadata(metadata),
            None => rebuilt,
        };
        (rebuilt, known)
    }
}

/// Whether `sort` is one of `parameters` or has one among its arguments.
fn mentions_parameter(sort: &Sort, parameters: &[Sort]) -> bool {
    parameters.contains(sort)
        || sort
            .parameters
            .iter()
            .any(|argument| mentions_parameter(argument, parameters))
}

/// The value of each token of one sort compared so far, by its text ([`token_value`]).
type TokenValues = FxHashMap<Box<str>, Option<TokenValue>>;

/// The subterm of a matched subject each variable of a rule's left side stands for.
type Bindings<'pattern, 'subject> = BTreeMap<&'pattern str, &'subject Term>;

/// The state of matching one macro rule's left side against a subject ([`Expander::matches`]).
struct Matching<'pattern, 'subject> {
    bindings: Bindings<'pattern, 'subject>,
    /// The path below the subject's root of each binding, kept when the left side is
    /// nonlinear, so that a later occurrence of the variable is compared with it.
    paths: BTreeMap<&'pattern str, Vec<u32>>,
    nonlinear: bool,
    /// What the rule's typing says of the instance of each parametric application of its left
    /// side below the head, by its left-side path ([`MacroRule::inner_typing`]).
    inner: Option<&'pattern BTreeMap<Vec<u32>, HeadTyping>>,
    /// The path in the left side of the pattern being matched.
    pattern_path: Vec<u32>,
    /// The path below the subject's root of the subterm being matched.
    subject_path: Vec<u32>,
    /// The instance checks the match depends on.
    checks: Vec<InstanceCheck<'pattern>>,
}

impl<'pattern> Matching<'pattern, '_> {
    fn new(rule: &'pattern MacroRule) -> Self {
        Self {
            bindings: BTreeMap::new(),
            paths: BTreeMap::new(),
            nonlinear: rule.sides.nonlinear,
            inner: rule.inner_typing(),
            pattern_path: Vec::new(),
            subject_path: Vec::new(),
            checks: Vec::new(),
        }
    }
}

/// A condition on instances that a structural match of a left side depends on, decided from
/// the typing of the subject's site ([`Expander::instance_checks_hold`]); subject paths are
/// below the subject's root.
enum InstanceCheck<'pattern> {
    /// The subject's application at the path stands where the left side has a parametric
    /// application whose instance the rule's typing gives: the two instances must agree
    /// ([`instances_agree`]).
    Pattern(&'pattern HeadTyping, Vec<u32>),
    /// The subject's applications at the two paths stand in two occurrences of one variable
    /// and place an argument differently ([`Expander::same_term`]): they must have one
    /// instance.
    Same(Vec<u32>, Vec<u32>),
}

/// The operand of `term` when it is a placement cast `#SemanticCastToS(t)`, which stands for
/// `t` injected at `S` ([`Expander::placed`]).
fn placement_operand(term: &Term) -> Option<&Term> {
    match term.unannotated() {
        Term::Apply { label, arguments } if is_placement(label) => match arguments.as_slice() {
            [operand] => Some(operand),
            _ => None,
        },
        Term::Apply { .. }
        | Term::InjectedLabel(_)
        | Term::Variable { .. }
        | Term::Token { .. }
        | Term::Rewrite { .. }
        | Term::As { .. }
        | Term::Sequence(_)
        | Term::Annotated { .. } => None,
    }
}

/// The label of `term` when it is a placement cast ([`placement_operand`]).
fn placement_label(term: &Term) -> Option<&Label> {
    match term.unannotated() {
        Term::Apply { label, .. } if placement_operand(term).is_some() => Some(label),
        Term::Apply { .. }
        | Term::InjectedLabel(_)
        | Term::Variable { .. }
        | Term::Token { .. }
        | Term::Rewrite { .. }
        | Term::As { .. }
        | Term::Sequence(_)
        | Term::Annotated { .. } => None,
    }
}

/// Whether `term` holds a placement cast ([`placement_operand`]).
fn contains_placement(term: &Term) -> bool {
    let mut pending = vec![term];
    // Invariant: no node visited so far is a placement cast, and `pending` holds the unvisited children of the visited nodes.
    while let Some(term) = pending.pop() {
        if placement_operand(term).is_some() {
            return true;
        }
        pending.extend(children_of(term));
    }
    false
}

/// `term`, standing inside `enclosing` placement casts, with each placement cast that stands
/// inside more than `keep` of them, itself counted, replaced by a variable of the cast's sort
/// (`#Placed1`, `#Placed2`, ... by `next`, a name no variable of a sentence has): the view
/// [`Site::typed`] types.
fn placement_view(term: &Term, keep: usize, enclosing: usize, next: &mut usize) -> Term {
    let metadata = term.metadata().cloned();
    let inside = enclosing + usize::from(placement_operand(term).is_some());
    if inside > enclosing
        && inside > keep
        && let Term::Apply { label, .. } = term.unannotated()
    {
        *next += 1;
        return Term::Variable {
            name: format!("#Placed{next}"),
            sort: label.semantic_cast_sort(),
        };
    }
    let rebuilt = match term.unannotated() {
        Term::Apply { label, arguments } => Term::Apply {
            label: label.clone(),
            arguments: arguments
                .iter()
                .map(|argument| placement_view(argument, keep, inside, next))
                .collect(),
        },
        Term::Rewrite { left, right } => Term::Rewrite {
            left: Box::new(placement_view(left, keep, inside, next)),
            right: Box::new(placement_view(right, keep, inside, next)),
        },
        Term::As { pattern, alias } => Term::As {
            pattern: Box::new(placement_view(pattern, keep, inside, next)),
            alias: Box::new(placement_view(alias, keep, inside, next)),
        },
        Term::Sequence(items) => Term::Sequence(
            items
                .iter()
                .map(|item| placement_view(item, keep, inside, next))
                .collect(),
        ),
        leaf @ (Term::InjectedLabel(_) | Term::Variable { .. } | Term::Token { .. }) => {
            leaf.clone()
        }
        Term::Annotated { .. } => unreachable!("unannotated strips metadata"),
    };
    with_metadata(rebuilt, metadata)
}

fn is_placement(label: &Label) -> bool {
    matches!(label.generated(), Some(GeneratedLabel::SemanticCast { .. }))
}

/// `term` with the placement casts at its root read through, each step into an operand
/// appended to `path`.
fn unplaced<'term>(term: &'term Term, path: &mut Vec<u32>) -> &'term Term {
    let mut term = term;
    while let Some(operand) = placement_operand(term) {
        path.push(0);
        term = operand;
    }
    term
}

/// `term`, an argument a left side's application matched, with the placement casts at its
/// root read through as [`Expander::matches`] reads them, and its shape `shape` likewise.
fn unplaced_owned(term: Term, shape: Shape) -> (Term, Shape) {
    let (mut term, mut shape) = (term, shape);
    while placement_operand(&term).is_some() {
        let TermParts::Apply { mut arguments, .. } = term.into_unannotated().into_parts() else {
            unreachable!("a placement cast is an application")
        };
        term = arguments.pop().expect("a placement cast has one operand");
        shape = shape.children.into_iter().next().unwrap_or_default();
    }
    (term, shape)
}

/// What expansion knows of a term before expanding it.
///
/// A term is settled when no subterm of it is an application or a token that some macro
/// rule of the expander has as its head: expanding it tries no rule anywhere, so it makes
/// no rewrite, mints no variable and reports nothing, whatever the rules applied above it.
/// Expansion still rebuilds every node, keeping the outermost metadata of each node on one
/// annotation layer; a result of expansion is already in that form, so expanding it again
/// gives it back unchanged. A settled result of expansion is therefore kept as it is.
///
/// The arguments of a subject are expanded before its rules are tried, so a variable of the
/// rule that matched an argument the expansion found settled is bound to a subterm of a
/// settled result, which is itself one; its copies in the rule's result are settled too
/// ([`Expander::substitute`]). Nothing else is known of the result: the right side's own
/// nodes and the other bindings are expanded as before.
enum Known {
    /// Nothing is known: the term is expanded in full.
    Unknown,
    /// The term is a settled result of expansion, of the given shape, and is kept as it is.
    Settled(Shape),
    /// The children of the term, in the order expansion visits them, are known as listed.
    Children(Vec<Known>),
}

/// What expansion records of a term it has expanded, so that a rewrite need not walk it again.
///
/// Expansion builds a term bottom-up and computes each node's shape from its children's
/// shapes, so a shape costs O(1) per node of what expansion builds, and a binding of a rule
/// moves with its shape into the result ([`Expander::instantiate`]).
/// The depth and the identity are recorded only when the expander has a `macro-rec` or
/// `alias-rec` rule ([`Expander::records_shapes`]), the only rules whose rewrites read them;
/// otherwise they are zero and a shape keeps no children.
#[derive(Clone, Debug, Default)]
struct Shape {
    /// Whether the term is settled ([`Known`]).
    settled: bool,
    /// The depth [`term_depth`] measures.
    depth: usize,
    /// The number [`Identities`] gives the term, which it shares exactly with the terms equal
    /// to it among those the expansion records; 0 when not recorded.
    identity: u32,
    /// The shapes of the term's children, in the order expansion visits them.
    children: Vec<Shape>,
}

/// A term whose children have been expanded: the macro rules of its head when it has some,
/// and the [`Shape`] of each child, in the order expansion visits them.
struct Expanded<'prep> {
    term: Term,
    rules: Option<RuleSlice<'prep>>,
    children: Vec<Shape>,
}

/// The outcome of trying the rules of an application or token in place once
/// ([`Expander::try_rules_once`]).
enum Tried {
    /// It was rewritten; the rules applied above the result, and what is known of the result.
    Rewritten(BTreeSet<usize>, Known),
    /// No rule applied; its shape.
    Kept(Shape),
}

/// Move into `bindings` the subterm of `subject` that each variable of `pattern` stands for,
/// `pattern` being a left side that matched `subject`, with its shape from `shape`, the shape
/// of `subject`: the subterm at the variable's first occurrence, the one matching bound it
/// to. A position the shape does not record gets the default shape.
#[expect(
    clippy::wildcard_enum_match_arm,
    reason = "a left side that matched is made of applications, tokens, variables and aliases"
)]
fn take_bindings<'pattern>(
    pattern: &'pattern Term,
    subject: Term,
    shape: Shape,
    bindings: &mut BTreeMap<&'pattern str, (Term, Shape)>,
) {
    match pattern.unannotated() {
        Term::Variable { name, .. } => {
            bindings.entry(name.as_str()).or_insert((subject, shape));
        }
        // The alias stands for the whole subject the aliased pattern matched.
        Term::As {
            pattern: aliased,
            alias,
        } => {
            take_bindings(alias, subject.clone(), shape.clone(), bindings);
            take_bindings(aliased, subject, shape, bindings);
        }
        Term::Apply {
            arguments: patterns,
            ..
        } => {
            let TermParts::Apply { arguments, .. } = subject.into_unannotated().into_parts() else {
                unreachable!("an application pattern matches only applications")
            };
            let mut shapes = shape.children.into_iter();
            for (pattern, argument) in patterns.iter().zip(arguments) {
                let (argument, shape) = unplaced_owned(argument, shapes.next().unwrap_or_default());
                take_bindings(pattern, argument, shape, bindings);
            }
        }
        _ => {}
    }
}

/// The shape, within `shape`, the shape of `subject`, which `pattern` matched, of the subterm
/// each variable of `pattern` stands for: the one at the variable's first occurrence, as in
/// [`take_bindings`], placement casts read through alike. `shape` records every position of
/// the subject.
#[expect(
    clippy::wildcard_enum_match_arm,
    reason = "a left side that matched is made of applications, tokens, variables and aliases"
)]
fn binding_shapes<'pattern, 'shape>(
    pattern: &'pattern Term,
    subject: &Term,
    shape: &'shape Shape,
    bindings: &mut BTreeMap<&'pattern str, &'shape Shape>,
) {
    match pattern.unannotated() {
        Term::Variable { name, .. } => {
            bindings.entry(name.as_str()).or_insert(shape);
        }
        Term::As { pattern, alias } => {
            binding_shapes(alias, subject, shape, bindings);
            binding_shapes(pattern, subject, shape, bindings);
        }
        Term::Apply { arguments, .. } => {
            debug_assert_eq!(arguments.len(), shape.children.len());
            let subjects = children_of(subject);
            for ((pattern, subject), shape) in arguments.iter().zip(subjects).zip(&shape.children) {
                let (mut subject, mut shape) = (subject, shape);
                while let Some(operand) = placement_operand(subject) {
                    subject = operand;
                    shape = shape
                        .children
                        .first()
                        .expect("a recorded shape keeps its children");
                }
                binding_shapes(pattern, subject, shape, bindings);
            }
        }
        _ => {}
    }
}

/// One number per distinct term recorded in the expansion of one sentence or standalone term
/// ([`Shape::identity`]), so that two recorded terms are equal under [`Term::eq`] exactly when
/// their numbers are equal: a node is numbered by its head ([`NodeHead`]) and its children's
/// numbers, and each such key is given one number.
///
/// [`Term::eq`] holds exactly when the heads are equal and the children pairwise equal. By
/// induction on terms, equal terms therefore have equal heads and pairwise equal children, so
/// equal keys and one number; and two terms with one number have one key, so equal heads and
/// children with equal numbers, which are equal terms. Heads are numbered the same way, so a
/// key holds no copy of a label; a lookup costs the hash of the node's own fields and of its
/// children's numbers, and a new number one entry.
#[derive(Default)]
struct Identities {
    /// The first head number, in `heads`, of each head hash.
    head_chains: FxHashMap<u64, u32>,
    /// The head numbered i at index i - 1, with the next head number of the same hash (0:
    /// none).
    heads: Vec<(NodeHead<'static>, u32)>,
    /// The first identity, in `keys`, of each key hash.
    key_chains: FxHashMap<u64, u32>,
    /// The key of identity i at index i - 1 (0 stands for no recorded identity): the head
    /// number and the children's identities, with the next identity of the same key hash
    /// (0: none).
    keys: Vec<(u32, Box<[u32]>, u32)>,
}

impl Identities {
    fn clear(&mut self) {
        self.head_chains.clear();
        self.heads.clear();
        self.key_chains.clear();
        self.keys.clear();
    }

    /// The number of the head of `node`.
    fn head(&mut self, node: &Term) -> u32 {
        let view = NodeHead::of(node);
        let mut hasher = FxHasher::default();
        view.hash(&mut hasher);
        let hash = hasher.finish();
        let first = self.head_chains.get(&hash).copied().unwrap_or(0);
        let mut next = first;
        // Invariant: `next`, when not 0, is the number of a head of hash `hash` none of whose predecessors in the chain is the head of `node`; each iteration moves one step along the chain, whose links point to earlier numbers.
        while next != 0 {
            let (head, after) = &self.heads[next as usize - 1];
            if *head == view {
                return next;
            }
            next = *after;
        }
        self.heads.push((view.into_owned(), first));
        let number = u32::try_from(self.heads.len()).expect("fewer than 2^32 distinct heads");
        self.head_chains.insert(hash, number);
        number
    }

    /// The identity of `node`, whose children have the shapes `children`.
    fn identify(&mut self, node: &Term, children: &[Shape]) -> u32 {
        let head = self.head(node);
        let mut hasher = FxHasher::default();
        head.hash(&mut hasher);
        children.len().hash(&mut hasher);
        for child in children {
            debug_assert_ne!(child.identity, 0, "every recorded child has an identity");
            child.identity.hash(&mut hasher);
        }
        let hash = hasher.finish();
        let first = self.key_chains.get(&hash).copied().unwrap_or(0);
        let mut next = first;
        // Invariant: `next`, when not 0, is an identity whose key hash is `hash` and none of whose predecessors in the chain has the key of `node`; each iteration moves one step along the chain, whose links point to earlier identities.
        while next != 0 {
            let (key_head, key_children, after) = &self.keys[next as usize - 1];
            if *key_head == head
                && key_children.len() == children.len()
                && key_children
                    .iter()
                    .zip(children)
                    .all(|(identity, child)| *identity == child.identity)
            {
                return next;
            }
            next = *after;
        }
        self.keys.push((
            head,
            children.iter().map(|child| child.identity).collect(),
            first,
        ));
        let identity =
            u32::try_from(self.keys.len()).expect("fewer than 2^32 distinct recorded terms");
        self.key_chains.insert(hash, identity);
        identity
    }
}

/// The children of `term` in the order expansion visits them.
#[expect(
    clippy::wildcard_enum_match_arm,
    reason = "Term is syntax; only the listed variants have children"
)]
fn children_of(term: &Term) -> Vec<&Term> {
    match term.unannotated() {
        Term::Apply { arguments, .. } => arguments.iter().collect(),
        Term::Sequence(items) => items.iter().collect(),
        Term::Rewrite { left, right } => vec![left, right],
        Term::As { pattern, alias } => vec![pattern, alias],
        _ => Vec::new(),
    }
}

/// The depth [`term_depth`] gives `pattern` with each variable named in `depths` replaced by
/// a term of that depth; the depth of a left side or right side instantiated by a match,
/// measured without recursion.
#[expect(
    clippy::wildcard_enum_match_arm,
    reason = "Term is syntax; only the listed variants have children"
)]
fn instance_depth(pattern: &Term, depths: &BTreeMap<&str, usize>) -> usize {
    let mut deepest = 0;
    let mut pending = vec![(pattern, 1)];
    // Invariant: `deepest` is the greatest depth of a node of the instance visited so far, a bound variable counting for its binding's deepest node, and `pending` holds every unvisited child of a visited term with its depth; each iteration visits one term of `pattern`.
    while let Some((term, depth)) = pending.pop() {
        match term.unannotated() {
            Term::Variable { name, .. } => match depths.get(name.as_str()) {
                Some(binding) => deepest = deepest.max(depth - 1 + binding),
                None => deepest = deepest.max(depth),
            },
            Term::Apply { arguments, .. } => {
                deepest = deepest.max(depth);
                pending.extend(arguments.iter().map(|argument| (argument, depth + 1)));
            }
            Term::Sequence(items) => {
                deepest = deepest.max(depth);
                pending.extend(items.iter().map(|item| (item, depth + 1)));
            }
            Term::Rewrite { left, right } => {
                deepest = deepest.max(depth);
                pending.extend([(&**left, depth + 1), (&**right, depth + 1)]);
            }
            // An alias is not a node of the instance: its pattern and its variable both stand
            // for the term at its position.
            Term::As { pattern, alias } => {
                pending.extend([(&**pattern, depth), (&**alias, depth)]);
            }
            _ => deepest = deepest.max(depth),
        }
    }
    deepest
}

/// The variables of `pattern`, the left side of a rule, that occur in an argument `settled`
/// marks settled: after a match, each is bound to a subterm of a settled argument.
fn settled_variables<'pattern>(
    pattern: &'pattern Term,
    settled: &[bool],
) -> BTreeSet<&'pattern str> {
    fn collect<'pattern>(term: &'pattern Term, names: &mut BTreeSet<&'pattern str>) {
        #[expect(
            clippy::wildcard_enum_match_arm,
            reason = "Term is syntax; only variables and their containers are visited"
        )]
        match term.unannotated() {
            Term::Variable { name, .. } => {
                names.insert(name.as_str());
            }
            Term::Apply { arguments, .. } | Term::Sequence(arguments) => {
                for argument in arguments {
                    collect(argument, names);
                }
            }
            Term::Rewrite { left, right } => {
                collect(left, names);
                collect(right, names);
            }
            Term::As { pattern, alias } => {
                collect(pattern, names);
                collect(alias, names);
            }
            _ => {}
        }
    }
    let mut names = BTreeSet::new();
    // A root alias stands for the whole subject, which is not settled; the arguments of the
    // aliased application are those `settled` describes.
    if let Term::Apply { arguments, .. } = peel_aliases(pattern).unannotated() {
        for (argument, settled) in arguments.iter().zip(settled) {
            if *settled {
                collect(argument, &mut names);
            }
        }
    }
    names
}

/// The context an application is expanded in: the rules applied above it, and the depth
/// recursive rewrites have added on its path.
type Context = (BTreeSet<usize>, usize);

/// A sentence being expanded in place, with its typing cached until a rewrite changes it.
struct Site {
    sentence: Sentence,
    position: Option<Sort>,
    /// The typings of the sentence as it stands ([`Self::typed`]), by the number of placement
    /// casts kept, each computed when an instance is first read there and dropped at each
    /// rewrite; `None` inside when the sentence does not type.
    typings: RefCell<BTreeMap<usize, Option<SentenceTyping>>>,
    /// Whether the sentence holds a placement cast, read when it is first typed and dropped
    /// at each rewrite.
    holds_placement: OnceCell<bool>,
    /// The number of rewrites made in the sentence so far.
    rewrites: usize,
    /// Applications whose rule set has a head fixing a sort parameter and to which no rule applied,
    /// plus macro-headed ancestors of an application rewritten by a retry, each with the rules
    /// already applied above it and the term it was.
    tried: Vec<(Vec<u32>, Context, Term)>,
    /// The context in which each surviving macro-headed application was last tried.
    applied: BTreeMap<Vec<u32>, Context>,
}

impl Site {
    fn new(sentence: Sentence) -> Self {
        Self {
            sentence,
            position: None,
            typings: RefCell::default(),
            holds_placement: OnceCell::new(),
            rewrites: 0,
            tried: Vec::new(),
            applied: BTreeMap::new(),
        }
    }

    fn ground(term: Term, position: &Sort) -> Self {
        let mut site = Self::new(Sentence::Rule {
            body: term,
            requires: truth(),
            ensures: truth(),
            attributes: Attributes::default(),
        });
        site.position = Some(position.clone());
        site
    }

    /// The term at `path`, if the sentence has one there.
    #[expect(
        clippy::wildcard_enum_match_arm,
        reason = "Term is syntax; only the listed variants are special here"
    )]
    fn get(&self, path: &[u32]) -> Option<&Term> {
        let mut term = *self.fields().get(*path.first()? as usize)?;
        for step in &path[1..] {
            let index = *step as usize;
            term = match term.unannotated() {
                Term::Apply { arguments, .. } => arguments.get(index)?,
                Term::Sequence(items) => items.get(index)?,
                Term::Rewrite { left, right } => [left, right].get(index)?,
                Term::As { pattern, alias } => [pattern, alias].get(index)?,
                _ => return None,
            };
        }
        Some(term)
    }

    fn fields(&self) -> [&Term; 3] {
        match &self.sentence {
            Sentence::Rule {
                body,
                requires,
                ensures,
                ..
            }
            | Sentence::Claim {
                body,
                requires,
                ensures,
                ..
            } => [body, requires, ensures],
            Sentence::Context { body, requires, .. } => [body, requires, requires],
            Sentence::SyntaxSort { .. }
            | Sentence::SortSynonym { .. }
            | Sentence::SyntaxLexical { .. }
            | Sentence::Production { .. }
            | Sentence::SyntaxAssociativity { .. }
            | Sentence::SyntaxPriority { .. }
            | Sentence::ContextAlias { .. }
            | Sentence::Configuration { .. }
            | Sentence::Bubble { .. } => unreachable!("a site holds a rule, claim or context"),
        }
    }

    /// The term at `path` (the field, then children as the typing view numbers them).
    fn term(&self, path: &[u32]) -> &Term {
        let mut term = self.fields()[path[0] as usize];
        for step in &path[1..] {
            term = child(term, *step as usize);
        }
        term
    }

    /// The term at `path`, moved out of the sentence; [`Self::replace`] puts its replacement
    /// there.
    fn take(&mut self, path: &[u32]) -> Term {
        std::mem::replace(self.term_mut(path), Term::Sequence(Vec::new()))
    }

    fn replace(&mut self, path: &[u32], replacement: Term) {
        // Ancestors survive with their own contexts; replaced applications are tried anew. The
        // paths that start with `path` are the ones from `path` on, in order, up to the first
        // that does not.
        let replaced = self
            .applied
            .range(path.to_vec()..)
            .take_while(|(tried_path, _)| tried_path.starts_with(path))
            .map(|(tried_path, _)| tried_path.clone())
            .collect::<Vec<_>>();
        for tried_path in replaced {
            self.applied.remove(&tried_path);
        }
        *self.term_mut(path) = replacement;
        self.typings = RefCell::default();
        self.holds_placement = OnceCell::new();
        self.rewrites += 1;
    }

    /// The term at `path`, mutably.
    fn term_mut(&mut self, path: &[u32]) -> &mut Term {
        let field = match &mut self.sentence {
            Sentence::Rule {
                body,
                requires,
                ensures,
                ..
            }
            | Sentence::Claim {
                body,
                requires,
                ensures,
                ..
            } => [body, requires, ensures].into_iter().nth(path[0] as usize),
            Sentence::Context { body, requires, .. } => {
                [body, requires].into_iter().nth(path[0] as usize)
            }
            Sentence::SyntaxSort { .. }
            | Sentence::SortSynonym { .. }
            | Sentence::SyntaxLexical { .. }
            | Sentence::Production { .. }
            | Sentence::SyntaxAssociativity { .. }
            | Sentence::SyntaxPriority { .. }
            | Sentence::ContextAlias { .. }
            | Sentence::Configuration { .. }
            | Sentence::Bubble { .. } => None,
        };
        let mut term = field.expect("a site path starts at one of its sentence's fields");
        for step in &path[1..] {
            term = child_mut(term, *step as usize);
        }
        term
    }

    /// The typing of the sentence as it stands, in which an application inside `keep`
    /// placement casts reads the instance its emitted term has; `None` when it does not type.
    /// A ground value is typed at its stored position, and a sentence uses its own typing.
    ///
    /// The typing resolves a semantic cast of a term to its operand, typed at its own sort, so
    /// it reads `id(#SemanticCastToStmt(vv))` as `id` at `Value`, where the term denotes `id` at
    /// `Stmt` over the injection of `vv` ([`Expander::released`]). The application stands for
    /// what it denotes when each placement cast around or beside it, but those enclosing it, is
    /// replaced by a variable of the cast's sort, which the typing gives that sort: so the
    /// application's own instance and every instance above it follow from the sort the cast
    /// places its operand at, and the enclosing casts' operands, which hold it, are typed in
    /// place as the emitted injection types them.
    fn typed(&self, typer: &SentenceTyper<'_>, keep: usize) -> Option<SentenceTyping> {
        let holds_placement = *self
            .holds_placement
            .get_or_init(|| self.fields().into_iter().any(contains_placement));
        fn viewed<'term>(
            term: &'term Term,
            holds_placement: bool,
            keep: usize,
            next: &mut usize,
        ) -> std::borrow::Cow<'term, Term> {
            if holds_placement {
                std::borrow::Cow::Owned(placement_view(term, keep, 0, next))
            } else {
                std::borrow::Cow::Borrowed(term)
            }
        }
        let mut next = 0;
        let mut view = |term| viewed(term, holds_placement, keep, &mut next);
        let typed = if let Some(position) = &self.position {
            typer.ground_typing(&view(self.fields()[0]), position)
        } else {
            match &self.sentence {
                Sentence::Context {
                    body,
                    requires,
                    attributes,
                } => typer.typing(&Sentence::Rule {
                    body: view(body).into_owned(),
                    requires: view(requires).into_owned(),
                    ensures: truth(),
                    attributes: attributes.clone(),
                }),
                Sentence::Rule {
                    body,
                    requires,
                    ensures,
                    attributes,
                } if holds_placement => typer.typing(&Sentence::Rule {
                    body: view(body).into_owned(),
                    requires: view(requires).into_owned(),
                    ensures: view(ensures).into_owned(),
                    attributes: attributes.clone(),
                }),
                Sentence::Claim {
                    body,
                    requires,
                    ensures,
                    attributes,
                } if holds_placement => typer.typing(&Sentence::Claim {
                    body: view(body).into_owned(),
                    requires: view(requires).into_owned(),
                    ensures: view(ensures).into_owned(),
                    attributes: attributes.clone(),
                }),
                sentence @ Sentence::SyntaxSort { .. }
                | sentence @ Sentence::SortSynonym { .. }
                | sentence @ Sentence::SyntaxLexical { .. }
                | sentence @ Sentence::Production { .. }
                | sentence @ Sentence::SyntaxAssociativity { .. }
                | sentence @ Sentence::SyntaxPriority { .. }
                | sentence @ Sentence::ContextAlias { .. }
                | sentence @ Sentence::Rule { .. }
                | sentence @ Sentence::Claim { .. }
                | sentence @ Sentence::Configuration { .. }
                | sentence @ Sentence::Bubble { .. } => typer.typing(sentence),
            }
        };
        typed.ok()
    }

    /// The instance of the application at `path` as the sentence stands: the instance its
    /// emitted term gives it ([`Self::typed`]), cached until a rewrite changes the sentence;
    /// unknown when the sentence does not type or records no instance there.
    fn instance(&self, typer: &SentenceTyper<'_>, path: &[u32]) -> Instance {
        let keep = self.casts_above(path);
        let mut typings = self.typings.borrow_mut();
        let typing = typings
            .entry(keep)
            .or_insert_with(|| self.typed(typer, keep));
        match typing
            .as_ref()
            .and_then(|typing| typing.instances.get(path))
        {
            Some(instance) => Instance::Known(instance.clone()),
            None => Instance::Unknown,
        }
    }

    /// The number of placement casts strictly above the node at `path`.
    fn casts_above(&self, path: &[u32]) -> usize {
        let mut term = self.fields()[path[0] as usize];
        let mut casts = 0;
        for step in &path[1..] {
            casts += usize::from(placement_operand(term).is_some());
            term = child(term, *step as usize);
        }
        casts
    }
}

/// Parser instances belong to parsing; production instances are inferred anew at the value's
/// position. Internal labels retain the parameters that give their syntax its meaning.
fn erase_parser_instances(term: &mut Term, productions: &ProductionCatalog<'_>) {
    match term {
        Term::Annotated { term, .. } => erase_parser_instances(term, productions),
        Term::Apply { label, arguments } => {
            if production_parameters(productions, label).is_some() {
                label.parameters.clear();
            }
            for argument in arguments {
                erase_parser_instances(argument, productions);
            }
        }
        Term::InjectedLabel(label) => {
            if production_parameters(productions, label).is_some() {
                label.parameters.clear();
            }
        }
        Term::Rewrite { left, right } => {
            erase_parser_instances(left, productions);
            erase_parser_instances(right, productions);
        }
        Term::As { pattern, alias } => {
            erase_parser_instances(pattern, productions);
            erase_parser_instances(alias, productions);
        }
        Term::Sequence(items) => {
            for item in items {
                erase_parser_instances(item, productions);
            }
        }
        Term::Variable { .. } | Term::Token { .. } => {}
    }
}

#[expect(
    clippy::wildcard_enum_match_arm,
    reason = "Term is syntax; only the listed variants are special here"
)]
fn child(term: &Term, index: usize) -> &Term {
    match term.unannotated() {
        Term::Apply { arguments, .. } => &arguments[index],
        Term::Sequence(items) => &items[index],
        Term::Rewrite { left, right } => [left, right][index],
        Term::As { pattern, alias } => [pattern, alias][index],
        _ => unreachable!("a site path steps only into children"),
    }
}

#[expect(
    clippy::wildcard_enum_match_arm,
    reason = "Term is syntax; only the listed variants are special here"
)]
fn child_mut(term: &mut Term, index: usize) -> &mut Term {
    let mut term = term;
    while let Term::Annotated { term: inner, .. } = term {
        term = inner;
    }
    match term {
        Term::Apply { arguments, .. } => &mut arguments[index],
        Term::Sequence(items) => &mut items[index],
        Term::Rewrite { left, right } => [left, right].into_iter().nth(index).unwrap(),
        Term::As { pattern, alias } => [pattern, alias].into_iter().nth(index).unwrap(),
        _ => unreachable!("a site path steps only into children"),
    }
}

/// The formal sort parameters, result sort and argument sorts of `label`'s production, when it
/// has sort parameters.
fn production_parameters<'a>(
    productions: &'a ProductionCatalog<'_>,
    label: &Label,
) -> Option<(&'a [Sort], &'a Sort, Vec<&'a Sort>)> {
    let id = productions
        .productions_for(&LabelHead::from(label))
        .first()?;
    let Sentence::Production {
        parameters,
        sort,
        items,
        ..
    } = productions.production(*id)
    else {
        return None;
    };
    (!parameters.is_empty()).then(|| {
        #[expect(
            clippy::wildcard_enum_match_arm,
            reason = "ProductionItem is syntax; only the listed variants are special here"
        )]
        let arguments = items
            .iter()
            .filter_map(|item| match item {
                crate::definition::ProductionItem::NonTerminal { sort, .. } => Some(sort),
                _ => None,
            })
            .collect();
        (parameters.as_slice(), sort, arguments)
    })
}

/// The instance of an application a macro rule is tried on.
enum Instance {
    /// One entry per sort parameter, `None` where the typing leaves it open.
    Known(Vec<Option<Sort>>),
    /// The sentence does not type, so the instance is not known yet.
    Unknown,
}

/// Whether a macro rule's head instance shows the rule to be an equation about an
/// application's instance ([`instances_agree`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Agreement {
    /// The rule is an equation about the application's instance.
    Agrees,
    /// The rule is not shown to be one: the instances differ on a parameter both fix, or the
    /// application's instance is not known yet and the head fixes a parameter (a retry after a
    /// later rewrite may learn it).
    Disagrees,
    /// The head's instance is not known, or has another number of parameters than the
    /// application's, so nothing decides whether the rule is about the application's instance.
    Undecided,
}

/// A macro rule is an axiom about one instance of its head's symbol, so it applies to an
/// application only where their instances agree on every parameter both fix; an open
/// parameter agrees with every value. An unknown application instance agrees only with a head
/// that fixes no parameter. A head whose instance is not known agrees with no instance and
/// disagrees with none: whether its rule applies is [`Agreement::Undecided`], never read as
/// the open head that agrees with all of them. Two instances of one label always have one
/// length, so differing lengths are an inconsistency of the typings, undecided as well.
fn instances_agree(head: Option<&HeadTyping>, subject: &Instance) -> Agreement {
    let head = match head {
        None => return Agreement::Agrees,
        Some(HeadTyping::Unknown(_)) => return Agreement::Undecided,
        Some(HeadTyping::Instance(head)) => head,
    };
    let agrees = match subject {
        Instance::Known(subject) if subject.len() != head.len() => {
            return Agreement::Undecided;
        }
        Instance::Known(subject) => head.iter().zip(subject).all(|pair| match pair {
            (Some(head), Some(subject)) => head == subject,
            _ => true,
        }),
        Instance::Unknown => head.iter().all(Option::is_none),
    };
    if agrees {
        Agreement::Agrees
    } else {
        Agreement::Disagrees
    }
}

/// The error for a macro rule whose left side matches `subject`, at `instance`, but whose head
/// instance cannot be compared with `instance` ([`Agreement::Undecided`]).
fn undecided_instance(rule: &MacroRule, subject: &Term, instance: &Instance) -> Diagnostic {
    let reason = match rule.head_typing() {
        Some(HeadTyping::Unknown(reason)) => reason.clone(),
        Some(HeadTyping::Instance(head)) => format!(
            "its head's instance {} has another number of sort parameters than the application's",
            shown_instance(head)
        ),
        None => "its head has no sort parameter".to_owned(),
    };
    let instance = match instance {
        Instance::Known(instance) => format!("at instance {}", shown_instance(instance)),
        Instance::Unknown => "at an instance not known yet".to_owned(),
    };
    Diagnostic::error(
        DiagnosticCode::InvalidMacroExpansion,
        format!(
            "Cannot decide whether this macro rule applies to {} {instance}: its left side matches, but the instance of its parametric head is not known ({reason}), so the rule is not shown to be an equation about that instance.",
            shown(subject)
        ),
        &rule.sides.sentence,
    )
}

/// The error for a macro rule whose left side matches `subject` but the instance of one of its
/// parametric applications below the head is not known (`reason`), so the rule is not shown to
/// be an equation about the subject's instances.
fn undecided_inner_instance(rule: &MacroRule, subject: &Term, reason: &str) -> Diagnostic {
    Diagnostic::error(
        DiagnosticCode::InvalidMacroExpansion,
        format!(
            "Cannot decide whether this macro rule applies to {}: its left side matches, but the instance of a parametric application in it is not known ({reason}), so the rule is not shown to be an equation about the instances of the subject's applications.",
            shown(subject)
        ),
        &rule.sides.sentence,
    )
}

/// A label instance as K text, `_` for a parameter left open: `{Int, _}`.
fn shown_instance(instance: &[Option<Sort>]) -> String {
    let parameters = instance
        .iter()
        .map(|sort| {
            sort.as_ref()
                .map_or_else(|| "_".to_owned(), Sort::to_string)
        })
        .collect::<Vec<_>>();
    format!("{{{}}}", parameters.join(", "))
}

/// Whether `rule`'s head is parametric, decided from the production alone: when it is, the
/// path of the head in the rule's typing (the left side of the rule's top rewrite, or its body
/// when the rewrite is nested) and the number of sort parameters of its production.
fn parametric_head(
    productions: &ProductionCatalog<'_>,
    rule: &MacroRule,
) -> Option<(Vec<u32>, usize)> {
    let Term::Apply { label, .. } = peel_aliases(&rule.sides.left).unannotated() else {
        return None;
    };
    let (parameters, ..) = production_parameters(productions, label)?;
    let Sentence::Rule { body, .. } = &rule.sides.sentence else {
        return None;
    };
    // The body field, then the rewrite's left side, then the pattern (child 0) of each root
    // alias down to the head.
    let mut path = vec![0];
    let mut left = body.unannotated();
    if let Term::Rewrite { left: written, .. } = left {
        path.push(0);
        left = written.unannotated();
    }
    while let Term::As { pattern, .. } = left {
        path.push(0);
        left = pattern.unannotated();
    }
    Some((path, parameters.len()))
}

/// The instance of `rule`'s parametric head `head`, from the typing of the macro rule itself.
///
/// A typing that fails, or that records no instance of the head's production at the head
/// (a successful typing records one at every application of a parametric production, unless
/// the two sides of a nested rewrite type it differently), leaves the instance unknown: it is
/// not evidence that the rule leaves any parameter open.
fn head_instance(
    typing: &Result<SentenceTyping, impl fmt::Display>,
    head: &HeadInstance,
) -> HeadTyping {
    let typing = match typing {
        Ok(typing) => typing,
        Err(error) => return HeadTyping::Unknown(format!("the rule does not type: {error}")),
    };
    match typing.instances.get(head.path.as_slice()) {
        Some(instance) if instance.len() == head.parameters => {
            HeadTyping::Instance(instance.clone())
        }
        Some(instance) => HeadTyping::Unknown(format!(
            "the rule's typing gives its head the instance {}, where its production has {} sort parameters",
            shown_instance(instance),
            head.parameters
        )),
        None => HeadTyping::Unknown("the rule's typing records no instance at its head".to_owned()),
    }
}

/// The instance the typing of a macro rule gives each parametric application of its left side
/// below the head (`inner`), by its path in the left side; unknown where the rule does not
/// type or its typing records no instance of the application's production there, as for the
/// head ([`head_instance`]).
fn inner_instances(
    typing: &Result<SentenceTyping, impl fmt::Display>,
    inner: &InnerInstances,
) -> BTreeMap<Vec<u32>, HeadTyping> {
    inner
        .sites
        .iter()
        .map(|(left, path, parameters)| {
            let typed = match typing {
                Err(error) => HeadTyping::Unknown(format!("the rule does not type: {error}")),
                Ok(typing) => match typing.instances.get(path.as_slice()) {
                    Some(instance) if instance.len() == *parameters => {
                        HeadTyping::Instance(instance.clone())
                    }
                    Some(instance) => HeadTyping::Unknown(format!(
                        "the rule's typing gives an application of its left side the instance {}, where its production has {parameters} sort parameters",
                        shown_instance(instance)
                    )),
                    None => HeadTyping::Unknown(
                        "the rule's typing records no instance at an application of its left side"
                            .to_owned(),
                    ),
                },
            };
            (left.clone(), typed)
        })
        .collect()
}

/// The parametric applications of `rule`'s left side below its head: each with its path in the
/// left side as [`Expander::matches`] walks it (an application's arguments, an alias's pattern
/// 0 and variable 1), its path in the rule's typing (the body field, the left side of each
/// rewrite on the way), and the number of sort parameters of its production. The head, the
/// application under the root aliases, is typed as [`HeadInstance`].
#[expect(
    clippy::wildcard_enum_match_arm,
    reason = "Term is syntax; only the listed variants have children in a left side"
)]
fn inner_parametric_sites(
    productions: &ProductionCatalog<'_>,
    rule: &MacroRule,
) -> Vec<(Vec<u32>, Vec<u32>, usize)> {
    let Sentence::Rule { body, .. } = &rule.sides.sentence else {
        return Vec::new();
    };
    let mut head = Vec::new();
    let mut root = rule.sides.left.unannotated();
    while let Term::As { pattern, .. } = root {
        head.push(0);
        root = pattern.unannotated();
    }
    let mut sites = Vec::new();
    let mut pending = vec![(body, vec![0_u32], Vec::<u32>::new())];
    // Invariant: `pending` holds the unvisited nodes of the body's left projection with their typing and left-side paths, and `sites` every parametric application below the head visited so far; each iteration visits one node.
    while let Some((term, typing, left)) = pending.pop() {
        let step = |path: &Vec<u32>, index: usize| {
            let mut path = path.clone();
            path.push(u32::try_from(index).expect("a term has fewer than 2^32 children"));
            path
        };
        match term.unannotated() {
            // The left side of a rewrite stands where the rewrite stands.
            Term::Rewrite { left: written, .. } => pending.push((written, step(&typing, 0), left)),
            Term::Apply { label, arguments } => {
                if left != head
                    && let Some((parameters, ..)) = production_parameters(productions, label)
                {
                    sites.push((left.clone(), typing.clone(), parameters.len()));
                }
                for (index, argument) in arguments.iter().enumerate() {
                    pending.push((argument, step(&typing, index), step(&left, index)));
                }
            }
            Term::As { pattern, alias } => {
                pending.push((pattern, step(&typing, 0), step(&left, 0)));
                pending.push((alias, step(&typing, 1), step(&left, 1)));
            }
            _ => {}
        }
    }
    sites
}

/// Whether `term` applies a production with sort parameters.
fn applies_parametric(productions: &ProductionCatalog<'_>, term: &Term) -> bool {
    let mut pending = vec![term];
    // Invariant: no node visited so far applies a parametric production, and `pending` holds the unvisited children of the visited nodes.
    while let Some(term) = pending.pop() {
        if let Term::Apply { label, .. } = term.unannotated()
            && production_parameters(productions, label).is_some()
        {
            return true;
        }
        pending.extend(children_of(term));
    }
    false
}

/// Whether `right`, a macro rule's right side, has a variable at an argument of a parametric
/// application whose declared sort mentions a sort parameter: there [`Expander::substitute`]
/// places the variable's binding ([`Expander::placed`]).
fn places_bindings(productions: &ProductionCatalog<'_>, right: &Term) -> bool {
    let mut pending = vec![right];
    // Invariant: no node visited so far is such an application, and `pending` holds the unvisited children of the visited nodes.
    while let Some(term) = pending.pop() {
        if let Term::Apply { label, arguments } = term.unannotated()
            && let Some((parameters, _, sorts)) = production_parameters(productions, label)
            && arguments.iter().zip(&sorts).any(|(argument, sort)| {
                matches!(argument.unannotated(), Term::Variable { .. })
                    && mentions_parameter(sort, parameters)
            })
        {
            return true;
        }
        pending.extend(children_of(term));
    }
    false
}

/// Whether some variable occurs more than once in `left`, a macro rule's left side; an
/// anonymous variable is another at each occurrence.
fn has_repeated_variable(left: &Term) -> bool {
    let mut names = BTreeSet::new();
    let mut pending = vec![left];
    // Invariant: `names` holds the names of the variables visited so far, each visited once, and `pending` the unvisited children of the visited nodes.
    while let Some(term) = pending.pop() {
        if let Term::Variable { name, .. } = term.unannotated()
            && !crate::kast::binding::is_unresolved_anonymous(name)
            && !names.insert(name.as_str())
        {
            return true;
        }
        pending.extend(children_of(term));
    }
    false
}

/// Whether `sentence` is a macro rule and, if it is, whether it is recursive (`macro-rec` or
/// `alias-rec`, on the rule or on the production at the root of its left-hand side).
fn macro_rule_recursion(sentence: &Sentence, productions: &ProductionCatalog<'_>) -> Option<bool> {
    let Sentence::Rule {
        body, attributes, ..
    } = sentence
    else {
        return None;
    };
    // Whether the rule is a macro rule depends only on its attributes and on the production at
    // the root of its left-hand side, so the other rules of the module, of any size or depth,
    // are not walked. The root is the rule's head as every stage reads it ([`RuleHead::of`]):
    // `m(X) #as V => R` is a rule of `m`.
    let production_attributes = if attributes.has(AttributeKey::Simplification) {
        None
    } else {
        RuleHead::of(body)
            .label()
            .and_then(|label| productions.attributes_for(&LabelHead::from(label)))
    };
    if !attributes.has_any(&AttributeKey::MACRO_LIKE)
        && !production_attributes
            .is_some_and(|attributes| attributes.has_any(&AttributeKey::MACRO_LIKE))
    {
        return None;
    }
    Some(
        attributes.has(AttributeKey::MacroRec)
            || attributes.has(AttributeKey::AliasRec)
            || production_attributes.is_some_and(|attributes| {
                attributes.has(AttributeKey::MacroRec) || attributes.has(AttributeKey::AliasRec)
            }),
    )
}

/// Whether `sentence` may be a macro rule, by a test that reads no production's attributes:
/// [`macro_rule_recursion`] accepts no sentence this rejects.
///
/// That function accepts a rule that is macro-like itself, or whose head's production
/// attributes (`attributes_for` the head's label) are macro-like. Those attributes are the
/// attributes of the label's one production, or the merge of those of its productions, and a
/// merge keeps only keys some of them carry; either way some production of that label is
/// macro-like, and its label is among `macro_heads`, the module's `macro_labels`.
fn may_be_macro_rule(sentence: &Sentence, macro_heads: &FxHashSet<&str>) -> bool {
    let Sentence::Rule {
        body, attributes, ..
    } = sentence
    else {
        return false;
    };
    attributes.has_any(&AttributeKey::MACRO_LIKE)
        || RuleHead::of(body)
            .label()
            .is_some_and(|label| macro_heads.contains(label.name.as_str()))
}

/// The sides of the macro rule `sentence`, which [`macro_rule_recursion`] accepts, `depth`
/// deep: its two sides projected out of its body, and its rank. Copying and projecting recurse
/// over the rule's depth.
fn macro_sides(sentence: &Sentence, depth: usize) -> MacroSides {
    let Sentence::Rule { body, .. } = sentence else {
        unreachable!("only rules are macro rules")
    };
    let left = rewrite_projection(body, false);
    MacroSides {
        sentence: sentence.clone(),
        right: rewrite_projection(body, true),
        depth,
        nonlinear: has_repeated_variable(&left),
        left,
        rank: macro_priority(sentence.attributes()),
        readings: crate::inner::listed_parse_readings(sentence.attributes()),
    }
}

fn rewrite_projection(term: &Term, right: bool) -> Term {
    match term {
        Term::Annotated { term, metadata } => {
            rewrite_projection(term, right).with_metadata(metadata.clone())
        }
        Term::Rewrite {
            left,
            right: rewrite_right,
        } => rewrite_projection(if right { rewrite_right } else { left }, right),
        Term::Apply { label, arguments } => Term::Apply {
            label: label.clone(),
            arguments: arguments
                .iter()
                .map(|argument| rewrite_projection(argument, right))
                .collect(),
        },
        Term::As { pattern, alias } => Term::As {
            pattern: Box::new(rewrite_projection(pattern, right)),
            alias: Box::new(rewrite_projection(alias, right)),
        },
        Term::Sequence(items) => Term::Sequence(
            items
                .iter()
                .map(|item| rewrite_projection(item, right))
                .collect(),
        ),
        Term::InjectedLabel(_) | Term::Variable { .. } | Term::Token { .. } => term.clone(),
    }
}

fn sentence_roots(sentence: &Sentence) -> Vec<&Term> {
    match sentence {
        Sentence::Rule {
            body,
            requires,
            ensures,
            ..
        }
        | Sentence::Claim {
            body,
            requires,
            ensures,
            ..
        } => vec![body, requires, ensures],
        Sentence::Context { body, requires, .. } => vec![body, requires],
        Sentence::SyntaxSort { .. }
        | Sentence::SortSynonym { .. }
        | Sentence::SyntaxLexical { .. }
        | Sentence::Production { .. }
        | Sentence::SyntaxAssociativity { .. }
        | Sentence::SyntaxPriority { .. }
        | Sentence::ContextAlias { .. }
        | Sentence::Configuration { .. }
        | Sentence::Bubble { .. } => Vec::new(),
    }
}

fn contains_macro_symbol(sentence: &Sentence, productions: &ProductionCatalog<'_>) -> bool {
    let mut found = false;
    for root in sentence_roots(sentence) {
        root.visit_preorder(&mut |term| {
            if let Term::Apply { label, .. } = term.unannotated()
                && productions
                    .attributes_for(&LabelHead::from(label))
                    .is_some_and(|attributes| attributes.has_any(&AttributeKey::MACRO_LIKE))
            {
                found = true;
            }
        });
    }
    found
}

/// A macro or alias rule's place in expansion order: rules are tried by ascending rank.
///
/// A `priority` attribute names a non-negative integer in decimal digits, and a rule without one
/// ranks at the default rule priority. An `owise` rule applies only where no other rule of its head applies, whatever that
/// rule's priority, so it ranks after every rank a priority can name; the derived order, which
/// compares variants first, places [`MacroRank::Owise`] after every [`MacroRank::Ranked`].
///
/// A sign and digits naming a non-negative integer (`+5`, `-0`) are the registry row
/// priority-not-a-numeral, whose pick `as-integer` would read them as their digits; expansion
/// records no reading, so it does not take the pick and refuses the rule naming the row
/// ([`macro_priority`]). A negative integer (`-1`) states no number, the row's `unstated`, which
/// the backend refuses; expansion refuses it the same way, naming the row.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum MacroRank {
    Ranked(i64),
    Owise,
}

fn macro_priority(attributes: &Attributes) -> Result<MacroRank, Diagnostic> {
    if let Some(value) = attributes.string(AttributeKey::Priority) {
        // The digits are `value` itself exactly where it is a numeral of digits only; a signed
        // one is read by the pick.
        if k_rust_backend::open_point::priority_numeral_digits(value)
            .is_some_and(|digits| digits.len() != value.len())
        {
            return Err(Diagnostic::error_at(
                DiagnosticCode::InvalidMacroExpansion,
                format!(
                    "Invalid value for priority attribute: '{value}' is a sign and digits, which \
                     the registry row {row}'s pick as-integer reads as its digits; macro \
                     expansion records no reading, so it does not take the pick; write the \
                     digits alone.",
                    row = k_rust_backend::registry_rows::PRIORITY_NOT_A_NUMERAL,
                ),
                attributes,
            ));
        }
        // A `-` and digits the row does not read as a non-negative integer (`-1`) states no
        // number: the policy's `unstated`, which the backend refuses, so expansion does too
        // rather than rank the rule by a reading of its own.
        if value
            .strip_prefix('-')
            .is_some_and(|digits| !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()))
        {
            return Err(Diagnostic::error_at(
                DiagnosticCode::InvalidMacroExpansion,
                format!(
                    "Invalid value for priority attribute: '{value}' states no numeral, so the \
                     rule's rank is the registry row {row}, whose steps k-rust does not compute; \
                     write a natural number in decimal digits.",
                    row = k_rust_backend::registry_rows::PRIORITY_NOT_A_NUMERAL,
                ),
                attributes,
            ));
        }
        value.parse().map(MacroRank::Ranked).map_err(|_| {
            Diagnostic::error_at(
                DiagnosticCode::InvalidMacroExpansion,
                format!("Invalid value for priority attribute: {value}. Must be an integer."),
                attributes,
            )
        })
    } else if attributes.has(AttributeKey::Owise) {
        Ok(MacroRank::Owise)
    } else {
        Ok(MacroRank::Ranked(
            i64::try_from(DEFAULT_RULE_PRIORITY).expect("the default rule priority is 50"),
        ))
    }
}

/// The rewrites by `macro-rec` and `alias-rec` rules one sentence's or standalone term's
/// expansion may make before it is reported as not terminating.
///
/// Rules that are not recursive apply at most once on a path and are not counted. A terminating
/// recursive rule makes about one rewrite per node of the input it recurses over.
const MAX_RECURSIVE_REWRITES: usize = 100_000;

/// The least depth recursive rewrites may add along one path of a term before the expansion is
/// reported as not terminating; [`growth_allowance`] raises it to the depth of the input.
const MIN_RECURSIVE_GROWTH: usize = 1_000;

/// The depth recursive rewrites may add along one path of a term `input_depth` deep.
///
/// A recursion over its input adds about as much depth as it consumes: rebuilding a list in
/// reverse adds half the list's depth, doubling a numeral its depth. Allowing the larger of the
/// input's depth and [`MIN_RECURSIVE_GROWTH`] admits such recursion over any input, and still
/// ends a divergence that deepens the term after a number of steps in proportion to the input.
fn growth_allowance(input_depth: usize) -> usize {
    MIN_RECURSIVE_GROWTH.max(input_depth)
}

/// Bytes of native stack the recursive walks over one level of a term may take: cloning,
/// comparing, matching, and the sort-injection typing of a sentence with a parametric macro
/// head, the deepest of them at about 2 KiB per level in an unoptimized build.
#[cfg(not(target_family = "wasm"))]
const STACK_PER_LEVEL: usize = 2 * 1024;

/// The stack that must remain on entering one level of the expansion of a term `input_depth`
/// deep: enough for a walk over the deepest term the expansion may hold, the input plus what
/// recursive rewrites may add ([`growth_allowance`]), with a factor of two to spare.
#[cfg(not(target_family = "wasm"))]
fn stack_zone(input_depth: usize) -> usize {
    2 * STACK_PER_LEVEL * (input_depth + growth_allowance(input_depth))
}

#[cfg(target_family = "wasm")]
fn stack_zone(_: usize) -> usize {
    0
}

/// The stack that must remain for a recursive walk over a term `depth` deep that adds no depth
/// (a copy, a projection, a typing), with a factor of two to spare.
#[cfg(not(target_family = "wasm"))]
fn walk_zone(depth: usize) -> usize {
    2 * STACK_PER_LEVEL * depth
}

#[cfg(target_family = "wasm")]
fn walk_zone(_: usize) -> usize {
    0
}

/// The depth of the deepest term of any sentence of `definition`, measured without recursion.
fn definition_depth(definition: &Definition) -> usize {
    definition
        .modules
        .iter()
        .flat_map(|module| &module.local_sentences)
        .map(|sentence| sentence_depth(sentence))
        .max()
        .unwrap_or(0)
}

/// The depth of the deepest of the body, requires and ensures of a rule, claim or context, and
/// 0 for any other sentence, measured without recursion.
fn sentence_depth(sentence: &Sentence) -> usize {
    sentence_roots(sentence)
        .into_iter()
        .map(term_depth)
        .max()
        .unwrap_or(0)
}

/// The root rewrites of one application, each made to the expanded result of the one before.
///
/// `repeats` stores one subject at a time as Brent's cycle-finding algorithm does: the stored
/// subject is replaced after 1, 2, 4, ... further steps, so a chain that enters a cycle of
/// length λ after μ steps meets its stored subject again within 2(μ + λ) steps. A subject is
/// stored and compared by its identity ([`Identities`]), which decides equality exactly, so
/// storing it copies nothing.
struct Chain {
    /// The number of rules applied above the stored subject, and its identity.
    checkpoint: Option<(usize, u32)>,
    /// Steps after which the stored subject is replaced.
    power: usize,
    /// Steps since the stored subject was stored.
    steps: usize,
}

impl Default for Chain {
    fn default() -> Self {
        Self {
            checkpoint: None,
            power: 1,
            steps: 0,
        }
    }
}

impl Chain {
    /// Whether the subject of identity `identity`, about to be rewritten under `applied`
    /// applied rules, is the stored subject under as many; otherwise count the step and store
    /// it when its turn comes.
    fn repeats(&mut self, applied: usize, identity: u32) -> bool {
        debug_assert_ne!(identity, 0, "a recursive rewrite's subject has an identity");
        if self.checkpoint == Some((applied, identity)) {
            return true;
        }
        self.steps += 1;
        if self.steps >= self.power {
            self.checkpoint = Some((applied, identity));
            self.power = self.power.saturating_mul(2);
            self.steps = 0;
        }
        false
    }
}

/// Bytes of each stack segment allocated when less than the red zone remains, beyond the red
/// zone itself; pages are committed only as they are used.
#[cfg(not(target_family = "wasm"))]
const STACK_SEGMENT: usize = 32 * 1024 * 1024;

/// Run `work` with at least `red_zone` bytes of native stack, on a fresh heap-allocated
/// segment when the current one has less, so that expansion and the walks over the terms it
/// holds cannot overflow the native stack. On wasm32 the engine's stack limit is invisible to
/// the module and `work` runs directly.
#[inline]
fn with_stack<T>(red_zone: usize, work: impl FnOnce() -> T) -> T {
    #[cfg(not(target_family = "wasm"))]
    {
        stacker::maybe_grow(red_zone, red_zone + STACK_SEGMENT, work)
    }
    #[cfg(target_family = "wasm")]
    {
        let _ = red_zone;
        work()
    }
}

/// The number of terms on the longest path from `term` to a leaf, counted without recursion so
/// that a term of any depth can be measured.
///
/// Expansion measures each definition, sentence and standalone term it is given with this walk
/// (`KompileMacroMeasuredNodes`), for the stack and the growth allowance of its expansion; the
/// terms expansion builds carry their depths in their shapes ([`Shape`]) instead. It is written
/// with plain loops: iterator adapters made it several times slower in unoptimized builds,
/// where the test suite runs.
#[expect(
    clippy::wildcard_enum_match_arm,
    reason = "Term is syntax; only the listed variants have children"
)]
fn term_depth(term: &Term) -> usize {
    let mut deepest = 0;
    let mut visited = 0;
    let mut pending = vec![(term, 1)];
    // Invariant: `deepest` is the greatest depth of the `visited` terms visited so far, and `pending` holds every unvisited child of a visited term with its depth; each iteration visits one term.
    while let Some((term, depth)) = pending.pop() {
        visited += 1;
        if depth > deepest {
            deepest = depth;
        }
        let children: &[Term] = match term.unannotated() {
            Term::Apply { arguments, .. } => arguments,
            Term::Sequence(items) => items,
            Term::Rewrite { left, right } => {
                pending.push((left, depth + 1));
                pending.push((right, depth + 1));
                continue;
            }
            Term::As { pattern, alias } => {
                pending.push((pattern, depth + 1));
                pending.push((alias, depth + 1));
                continue;
            }
            _ => continue,
        };
        for child in children {
            pending.push((child, depth + 1));
        }
    }
    measure::add(Counter::KompileMacroMeasuredNodes, visited);
    deepest
}

/// `term` as K text for a diagnostic, shortened to its first 120 characters.
fn shown(term: &Term) -> String {
    let text = term.to_string();
    match text.char_indices().nth(120) {
        Some((end, _)) => format!("{}...", &text[..end]),
        None => text,
    }
}

fn with_metadata(term: Term, metadata: Option<crate::kast::TermMetadata>) -> Term {
    match metadata {
        Some(metadata) => term.with_metadata(metadata),
        None => term,
    }
}

fn truth() -> Term {
    Term::Token {
        token: "true".into(),
        sort: Sort::builtin(BuiltinSort::Bool),
    }
}

fn plain_error(message: impl Into<String>) -> Diagnostic {
    Diagnostic {
        severity: Severity::Error,
        code: DiagnosticCode::InvalidMacroExpansion,
        message: message.into(),
        source: None,
        location: None,
        input_addresses: Vec::new(),
    }
}

fn located_at(mut diagnostic: Diagnostic, sentence: &Sentence) -> Diagnostic {
    if diagnostic.source.is_none() && diagnostic.location.is_none() {
        diagnostic.source = sentence.attributes().source().map(str::to_owned);
        diagnostic.location = sentence.attributes().location();
        if diagnostic.input_addresses.is_empty() {
            diagnostic.input_addresses = sentence.attributes().input_addresses().to_vec();
        }
    }
    diagnostic
}

#[cfg(test)]
#[allow(clippy::wildcard_enum_match_arm)]
mod tests {
    use super::*;
    use crate::definition::ProductionItem;
    use serde_json::{Value, json};

    fn attrs(entries: &[(&str, Value)]) -> Attributes {
        Attributes::new(
            entries
                .iter()
                .map(|(key, value)| ((*key).into(), value.clone()))
                .collect::<BTreeMap<_, _>>(),
        )
    }

    fn truth() -> Term {
        Term::Token {
            token: "true".into(),
            sort: Sort::new("Bool"),
        }
    }

    fn production(
        label: Option<&str>,
        sort: &str,
        arguments: &[&str],
        attributes: Attributes,
    ) -> Sentence {
        Sentence::Production {
            label: label.map(Label::new),
            parameters: Vec::new(),
            sort: Sort::new(sort),
            items: arguments
                .iter()
                .map(|argument| ProductionItem::NonTerminal {
                    sort: Sort::new(*argument),
                    name: None,
                })
                .collect(),
            attributes,
        }
    }

    #[test]
    fn smt_lemma_terms_require_smt_backed_visible_productions() {
        let good = production(
            Some("good"),
            "Bool",
            &["Bool"],
            attrs(&[("smt-hook", json!("good"))]),
        );
        let bad = production(Some("bad"), "Bool", &[], Attributes::default());
        let rule = Sentence::Rule {
            body: Term::apply(
                "good",
                vec![
                    Term::apply("bad", Vec::new()),
                    Term::apply("unknown", Vec::new()),
                ],
            ),
            requires: truth(),
            ensures: truth(),
            attributes: attrs(&[("smt-lemma", json!(""))]),
        };
        let productions = ProductionCatalog::from_visible([&good, &bad]);
        let diagnostics = check_smt_lemmas(&[&rule], &productions);

        assert_eq!(diagnostics.len(), 1);
        assert_eq!(diagnostics[0].code, DiagnosticCode::InvalidSmtLemma);
    }
}

/// The stage on the definition the pipeline gives it ([`crate::kompile::stage_harness`]).
#[cfg(test)]
mod stage_tests {
    use crate::kompile::stage_harness::{labelled, render, rendered_changes, run_to_stage};

    /// A `macro` production is notation: every application of it in the other sentences is
    /// replaced by its rule's right-hand side, instantiated, until no application is left, so
    /// an expansion that yields macro applications (`twice(b)` gives `dup(dup(b))`) is expanded
    /// again, inside and out. The stage changes only the sentences that apply a macro; the macro
    /// rules themselves stay, unchanged.
    #[test]
    fn macro_applications_are_replaced_by_their_expansion_to_a_fixed_point() {
        let run = run_to_stage(
            r#"
module MAIN
  syntax K
  syntax Exp ::= "a" [symbol(a)] | "b" [symbol(b)] | pair(Exp, Exp) [symbol(pair)]
               | dup(Exp) [macro, symbol(dup)] | twice(Exp) [macro, symbol(twice)]
  rule dup(E) => pair(E, E)
  rule twice(E) => dup(dup(E))
  configuration <k> a </k>
  rule <k> a => twice(b) </k> [label(use)]
endmodule
"#,
            "expand macros",
        );
        let (added, removed) = rendered_changes(&run);
        assert_eq!(
            removed,
            [
                r#"rule `<k>`(#noDots(.KList),a(.KList)=>twice(b(.KList)),#noDots(.KList)) requires #token("true","Bool") ensures #token("true","Bool")"#
            ]
        );
        assert_eq!(
            added,
            [
                r#"rule `<k>`(#noDots(.KList),a(.KList)=>pair(pair(b(.KList),b(.KList)),pair(b(.KList),b(.KList))),#noDots(.KList)) requires #token("true","Bool") ensures #token("true","Bool")"#
            ]
        );
        assert_eq!(render(labelled(run.output(), "MAIN", "use")[0]), added[0]);
    }
}

#[cfg(test)]
mod identity_tests {
    use proptest::{
        strategy::{Strategy, ValueTree},
        test_runner::{Config, RngAlgorithm, TestRng, TestRunner},
    };

    use super::{Identities, Shape, children_of};
    use crate::kast::{
        Term,
        test_terms::{one_edit_neighbours, varied_fields},
    };

    /// The identity expansion gives `term` when it records `term` and its subterms, children
    /// first, as `Expander` records a node after its children.
    fn recorded(identities: &mut Identities, term: &Term) -> Shape {
        let children = children_of(term)
            .into_iter()
            .map(|child| recorded(identities, child))
            .collect::<Vec<_>>();
        let identity = identities.identify(term, &children);
        Shape {
            settled: false,
            depth: 0,
            identity,
            children,
        }
    }

    /// Two recorded terms get one identity exactly when they are equal under `Term::eq`
    /// (`Identities`' own statement), checked on each term against each of its one-edit
    /// neighbours, which differ from it in one token text or sort, variable name or sort, or
    /// label name or parameter: the pairs a head comparison blind to that field would merge. A
    /// wrong merge turns a terminating expansion into "Macro expansion does not terminate"; a
    /// head comparison that ignores the variable sort, or the variable name, passes every other
    /// test of the crate. Every edited field occurs.
    #[test]
    fn identities_are_term_equality_on_one_edit_neighbours() {
        let mut runner = TestRunner::new_with_rng(
            Config::default(),
            TestRng::deterministic_rng(RngAlgorithm::ChaCha),
        );
        let strategy = varied_fields();
        let mut fields = std::collections::BTreeMap::<&str, usize>::new();
        for _ in 0..1024 {
            let term = strategy.new_tree(&mut runner).expect("a case").current();
            for (field, neighbour) in one_edit_neighbours(&term) {
                assert_ne!(term, neighbour);
                let mut identities = Identities::default();
                let identity = recorded(&mut identities, &term).identity;
                assert_eq!(recorded(&mut identities, &term.clone()).identity, identity);
                assert_ne!(
                    recorded(&mut identities, &neighbour).identity,
                    identity,
                    "{field}: {term:?} and {neighbour:?} got one identity"
                );
                *fields.entry(field).or_default() += 1;
            }
        }
        for field in [
            "token text",
            "token sort",
            "variable name",
            "variable sort",
            "label name",
            "label parameters",
        ] {
            assert!(
                fields.get(field).is_some_and(|count| *count > 0),
                "{fields:?}"
            );
        }
    }
}

/// Selection of a parametric macro rule when its head's instance is or is not known.
#[cfg(test)]
mod head_instance_tests {
    use std::collections::BTreeSet;

    use super::{
        Agreement, Expander, HeadTyping, Instance, MacroExpansionDefinition, instances_agree,
    };
    use crate::{
        definition::LabelHead,
        diagnostic::DiagnosticCode,
        kast::{Label, Sort, Term},
        outer::{ResolvedSource, load},
    };

    fn sort(name: &str) -> Option<Sort> {
        Some(Sort::new(name))
    }

    /// An open parameter agrees with every value, a fixed one only with itself; an unknown
    /// application instance agrees only with a head that fixes nothing. A head whose instance
    /// is not known is undecided against every application, known or not, and so are two
    /// instances of different lengths: neither is read as an open head.
    #[test]
    fn an_unknown_head_instance_is_undecided_never_open() {
        let int = HeadTyping::Instance(vec![sort("Int")]);
        let open = HeadTyping::Instance(vec![None]);
        let unknown = HeadTyping::Unknown("no typing".to_owned());
        let at_int = Instance::Known(vec![sort("Int")]);
        let at_bool = Instance::Known(vec![sort("Bool")]);
        let at_open = Instance::Known(vec![None]);
        let two = Instance::Known(vec![sort("Int"), sort("Int")]);
        let cases = [
            (None, &at_bool, Agreement::Agrees),
            (None, &Instance::Unknown, Agreement::Agrees),
            (Some(&int), &at_int, Agreement::Agrees),
            (Some(&int), &at_bool, Agreement::Disagrees),
            (Some(&int), &at_open, Agreement::Agrees),
            (Some(&int), &Instance::Unknown, Agreement::Disagrees),
            (Some(&open), &at_bool, Agreement::Agrees),
            (Some(&open), &Instance::Unknown, Agreement::Agrees),
            (Some(&unknown), &at_int, Agreement::Undecided),
            (Some(&unknown), &at_bool, Agreement::Undecided),
            (Some(&unknown), &at_open, Agreement::Undecided),
            (Some(&unknown), &Instance::Unknown, Agreement::Undecided),
            (Some(&int), &two, Agreement::Undecided),
            (Some(&open), &two, Agreement::Undecided),
        ];
        for (index, (head, subject, expected)) in cases.into_iter().enumerate() {
            assert_eq!(instances_agree(head, subject), expected, "case {index}");
        }
    }

    /// `m():Int => 1` and `m():Bool => true` have one left side, so only their head instances
    /// tell which applies to `m()` at `Bool`. When the first rule's head instance is not known,
    /// selection neither takes it (its right side is an `Int`) nor passes over it to the
    /// second: it reports that it cannot decide. Where the first rule would not apply anyway
    /// (it is not recursive and has applied on this path), it is passed over.
    #[test]
    fn a_matching_rule_with_an_unknown_head_instance_is_reported_not_applied() {
        let source = r#"
module MAIN
  syntax Int ::= r"[0-9]+" [token]
  syntax Bool ::= "true" [token] | "false" [token]
  syntax {S} S ::= "m" "(" ")" [macro, symbol(m)]
  rule m():Int => 1
  rule m():Bool => true
endmodule
"#;
        let mut resolver = |_: &str, required: &str| Err(format!("unexpected require {required}"));
        let definition = load(
            ResolvedSource::new("definition.k", source),
            "MAIN",
            &mut resolver,
        )
        .expect("the source loads")
        .into_definition();
        let prepared = MacroExpansionDefinition::prepare(&definition).expect("prepared");
        let views = prepared.resolved.views();
        let module = views.definition().module_id("MAIN").expect("MAIN");
        let head = LabelHead::from(&Label::new("m"));
        let subject = Term::apply("m", Vec::new());
        let at = |name: &str| Instance::Known(vec![sort(name)]);

        // Both heads typed: each instance selects its own rule.
        let expander = Expander::new(&views, module, module).expect("an expander");
        let rules = expander.macros.get(&head).expect("rules of m");
        assert_eq!(rules.len(), 2);
        expander.type_heads(&rules);
        assert_eq!(
            rules[0].head_typing(),
            Some(&HeadTyping::Instance(vec![sort("Int")]))
        );
        assert_eq!(
            rules[1].head_typing(),
            Some(&HeadTyping::Instance(vec![sort("Bool")]))
        );
        for (name, index) in [("Int", 0), ("Bool", 1)] {
            assert_eq!(
                expander
                    .select_rule(
                        &subject,
                        &rules,
                        &BTreeSet::new(),
                        Some(&at(name)),
                        None,
                        &mut false
                    )
                    .expect("no diagnostic"),
                Some(index),
                "{name}"
            );
        }

        // The first rule's head instance not known.
        let expander = Expander::new(&views, module, module).expect("an expander");
        let rules = expander.macros.get(&head).expect("rules of m");
        rules[0]
            .head_instance
            .as_ref()
            .expect("a parametric head")
            .instance
            .set(HeadTyping::Unknown("forced by the test".to_owned()))
            .expect("not typed yet");
        expander.type_heads(&rules);
        let diagnostic = expander
            .select_rule(
                &subject,
                &rules,
                &BTreeSet::new(),
                Some(&at("Bool")),
                None,
                &mut false,
            )
            .expect_err("an undecided matching rule is reported");
        assert_eq!(diagnostic.code, DiagnosticCode::InvalidMacroExpansion);
        assert!(
            diagnostic.message.contains("forced by the test")
                && diagnostic.message.contains("{Bool}"),
            "{}",
            diagnostic.message
        );
        assert!(
            expander
                .select_rule(
                    &subject,
                    &rules,
                    &BTreeSet::new(),
                    Some(&Instance::Unknown),
                    None,
                    &mut false
                )
                .is_err()
        );
        let applied = BTreeSet::from([rules[0].id]);
        assert_eq!(
            expander
                .select_rule(
                    &subject,
                    &rules,
                    &applied,
                    Some(&at("Bool")),
                    None,
                    &mut false
                )
                .expect("a rule that would not apply is passed over"),
            Some(1)
        );
    }
}
