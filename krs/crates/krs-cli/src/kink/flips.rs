//! Condition flips: the mutations derived from the definition, one per minimal closed set of
//! sentences in which negating one condition atom (or toggling one bit of a `k::bits!` encoding)
//! keeps the sentences apart ([`krs_compiler::guard_families`]).
//!
//! A flip asks whether the corpus notices that a condition's two outcomes are swapped where the
//! definition tests it. Each command that needs flips computes them from the definition, so each flip has
//! no list file and no misunderstanding: the rule that generates it is its justification.
//!
//! A flip that changes only claim helpers (equations of a function only claims apply,
//! [`FlowManifest::is_claim_helper`]) is not generated. No coverage family counts a claim helper,
//! whatever the programs did, so such a flip is no obligation; it is listed under `not_generated`
//! with the reason `claim-helper` before it is spelled or judged, and no mutant is spent on it. A
//! flip that also changes a sentence in scope is an obligation of that sentence, and is kept.
//!
//! Each flip is spelled as a K patch of `definition.k` in the mutation format a list uses, one
//! `rule = <label>` edit per flipped sentence, and judged by the front end's checks
//! ([`super::checks`]) through the judge cache shared with `check` and `run`, as an authored
//! mutation is: KRS's admission, not the generator's propositional argument, decides whether a
//! flipped definition is one a Rust source writes.
//!
//! The spelling edits the nodes that render each occurrence of the atom:
//!
//! - a Boolean atom `T` becomes `notBool (T)`, except where the occurrence is the operand of a
//!   rendered negation, which then becomes the operand itself (Rust's `!c` becomes `c`); each is
//!   a Rust spelling of the negated condition;
//! - a bit `k` of an encoding toggles the constant of every node that fixes it: a template's
//!   fixed run `bitRangeInt(x, i, n) ==Int c` becomes `c ⊕ 2^(k−i)`, and a literal pattern or a
//!   hole `x =/=Int v` becomes `v ⊕ 2^k`, so that the encodings of the flipped arms are permuted
//!   by `x ↦ x ⊕ 2^k`.
//!
//! An edit's `find` is the smallest emitted node that holds every edited occurrence of its
//! sentence and occurs once in the sentence's text, so that it addresses one place; the whole
//! sentence is the last resort. A flip the spelling cannot write (an occurrence the emission does
//! not render, a constant that is not one) is refused with the reason `not-judged` and its next
//! step, as a judge's refusal is: either is a disagreement between the generator and KRS's
//! admission, which a definition's tests pin to zero.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

use kink_corpus::LoadedSource;
use kink_flow::flips::{DerivedEntry, DerivedList, SentenceRef};
use kink_flow::{EditAction, EditSpec, FlowManifest, InvalidMutation, Mutation};
use krs_compiler::{
    AtomKind, FamilyKind, FamilySentence, Flip, FlipOperator, GuardAtom, GuardFamily, Rederived,
    guard_families, negate_guard_occurrences,
};
use krs_ir::{
    ApplicationRef, BuiltinOperation, BuiltinSort, InsertedNode, SentenceKind, SourceMapKey,
    StableItemId,
};
use krs_ir_levels::definedness::{self, Sorts};
use krs_ir_levels::{
    DefinitionTerm, IrCondition, IrTermKind, SemanticCondition, SemanticModule, SemanticRule,
    SemanticRuleCondition, SemanticSortRef, SemanticTerm, SemanticTermKind,
};
use serde_json::{Value, json};

use super::checks::{
    Baseline, DefinednessJoin, KrsChecks, NEXT_NOT_JUDGED, NOT_JUDGED, emitted_rule_keys,
};
use crate::EmittedRule;

/// The condition flips of a definition: every flip obligation of its guard families, each
/// spelled as a K patch and judged, and the flips the families do not generate.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DerivedFlips {
    /// The number of guard families: the families of sentences with a guard or a `k::bits!`
    /// argument.
    pub families: usize,
    /// Every flip obligation, in generation order (family, then atom, then component).
    pub flips: Vec<DerivedFlip>,
    /// The flips not generated, with their reasons, in family order.
    pub not_generated: Vec<FlipNotGenerated>,
}

/// One flip obligation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DerivedFlip {
    /// The flip's presentation identity (`flip--boundary_halted+boundary_wake--Requested`),
    /// unique in the definition and stable while the definition's families are.
    pub id: String,
    /// `flip` (a Boolean atom negated) or `bitflip` (a bit of an encoding toggled).
    pub operator: &'static str,
    /// The flipped atom.
    pub atom: FlipAtom,
    /// Whether the flip edits every sentence that mentions the atom.
    pub whole: bool,
    /// The flipped sentences, in family order.
    pub sentences: Vec<FlipSentence>,
    /// The edits of `definition.k`, one per flipped sentence: the K patch.
    pub edits: Vec<EditSpec>,
    /// Whether the front end admits the flipped definition.
    pub status: FlipStatus,
}

/// The atom a flip changes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FlipAtom {
    /// A Boolean atom of the guards, by the head of its first occurrence.
    Boolean {
        /// The first declared production the atom applies, else its builtin operation.
        head: String,
    },
    /// Bit `bit` of argument `column` (zero-based) of the family's function.
    Bit {
        /// The argument.
        column: usize,
        /// The bit, the least significant being 0.
        bit: u32,
    },
}

/// A flipped sentence.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FlipSentence {
    /// The emitted label.
    pub label: String,
    /// The emitted K module that holds the sentence.
    pub module: String,
    /// The sentence as kink-flow addresses it in `definition.k` (its module and index, as a
    /// `coverage` rule item names it), when kink-flow reads a rule of this label.
    pub at: Option<SentenceRef>,
    /// The KRS item that wrote the sentence, as a stop names it.
    pub item: Option<String>,
    /// The authored file, package-relative.
    pub file: Option<String>,
    /// The line of the sentence's first authored range.
    pub line: Option<u32>,
    /// The bytes of `definition.k` that render each occurrence of the atom in the sentence.
    pub occurrences: Vec<Range<usize>>,
}

/// Whether the front end admits a flipped definition.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FlipStatus {
    /// Admitted: the K patch resolves to this patch digest and KRS admits the Rust source it
    /// stands for.
    Admitted {
        /// The patch digest (kink-flow's mutation identity).
        digest: String,
    },
    /// Refused, with the first refusal: kink-flow's resolution or the front end's checks.
    Refused {
        /// The refusal's reason.
        reason: String,
        /// What the refusal says to do next.
        next: Option<String>,
        /// What the refusal is about.
        detail: String,
    },
}

/// A flip, or a family's flips, the families do not generate.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FlipNotGenerated {
    /// Why: the generator's reason ([`krs_compiler::NotGeneratedReason::as_str`]),
    /// [`kink_flow::coverage::CLAIM_HELPER`] for a flip that changes only claim helpers, or
    /// `open-function` for a single-equation flip of a function without a lower-rank fallback.
    pub reason: &'static str,
    /// The flip's id, for a flip the generator generated and the front end moves out of scope
    /// (`claim-helper` or `open-function`).
    pub id: Option<String>,
    /// The atom concerned, when there is one.
    pub atom: Option<FlipAtom>,
    /// The labels of the sentences concerned.
    pub sentences: Vec<String>,
    /// The labels of the pair the reason names, when there is one.
    pub pair: Option<[String; 2]>,
    /// What the reason is about.
    pub detail: String,
}

impl DerivedFlips {
    /// Why the definition has no flip, or `None` when it has one.
    #[must_use]
    pub fn none_reason(&self) -> Option<String> {
        none_reason(self.families, self.flips.len(), self.not_generated.len())
    }

    /// The flips as one JSON value, a function of the definition and the build alone.
    #[must_use]
    pub fn value(&self) -> Value {
        json!({
            "families": self.families,
            "flips": self.flips.iter().map(DerivedFlip::value).collect::<Vec<_>>(),
            "not_generated": self.not_generated.iter().map(FlipNotGenerated::value).collect::<Vec<_>>(),
            "none": self.none_reason(),
        })
    }
}

fn none_reason(families: usize, flips: usize, not_generated: usize) -> Option<String> {
    if flips != 0 {
        return None;
    }
    Some(if families == 0 {
        "no sentence of the definition has a guard or a k::bits! argument, so no sentences \
             are kept apart by a condition a flip could negate"
            .to_owned()
    } else {
        format!(
            "the definition's {} guard famil{} generate no flip ({} not generated)",
            families,
            if families == 1 { "y" } else { "ies" },
            not_generated
        )
    })
}

impl DerivedFlip {
    /// The flip as a list's mutation, with no misunderstanding: the generator's rule is its
    /// justification.
    #[must_use]
    pub fn mutation(&self) -> Mutation {
        Mutation {
            id: self.id.clone(),
            misunderstanding: String::new(),
            expect: None,
            edits: self.edits.clone(),
            insertions: Vec::new(),
        }
    }

    fn value(&self) -> Value {
        let status = match &self.status {
            FlipStatus::Admitted { digest } => json!({"status": "admitted", "digest": digest}),
            FlipStatus::Refused {
                reason,
                next,
                detail,
            } => json!({"status": "refused", "reason": reason, "next": next, "detail": detail}),
        };
        json!({
            "id": self.id,
            "operator": self.operator,
            "atom": self.atom.value(),
            "whole": self.whole,
            "sentences": self.sentences.iter().map(|sentence| json!({
                "label": sentence.label,
                "module": sentence.module,
                "index": sentence.at.as_ref().map(|at| at.index),
                "item": sentence.item,
                "file": sentence.file,
                "line": sentence.line,
                "occurrences": sentence.occurrences.iter().map(|range| [range.start, range.end]).collect::<Vec<_>>(),
            })).collect::<Vec<_>>(),
            "edits": self.edits.iter().map(edit_value).collect::<Vec<_>>(),
            "judged": status,
        })
    }
}

impl FlipAtom {
    fn of(kind: &AtomKind) -> Self {
        match kind {
            AtomKind::Boolean { head } => Self::Boolean { head: head.clone() },
            AtomKind::Bit { column, bit } => Self::Bit {
                column: *column,
                bit: *bit,
            },
        }
    }

    pub(crate) fn value(&self) -> Value {
        match self {
            Self::Boolean { head } => json!({"kind": "boolean", "head": head}),
            Self::Bit { column, bit } => json!({"kind": "bit", "column": column, "bit": bit}),
        }
    }
}

impl FlipNotGenerated {
    /// `{reason, atom, sentences, pair, detail}`, and `id` for a flip the generator generated
    /// (the shape kink-flow gives a flip it moves out of scope).
    pub(crate) fn value(&self) -> Value {
        let mut value = json!({
            "reason": self.reason,
            "atom": self.atom.as_ref().map(FlipAtom::value),
            "sentences": self.sentences,
            "pair": self.pair,
            "detail": self.detail,
        });
        if let Some(id) = &self.id {
            value["id"] = json!(id);
        }
        value
    }
}

fn edit_value(edit: &EditSpec) -> Value {
    match &edit.action {
        EditAction::Replace { find, replace } => {
            json!({"rule": edit.rule, "find": find, "replace": replace})
        }
        EditAction::Delete => json!({"rule": edit.rule, "delete": true}),
    }
}

/// The flips of `baseline`'s definition, each judged by `checks` after kink-flow resolves its
/// patch against the corpus `manifest` bound to `definition.k`, whose specification is `loaded`;
/// a flip that changes only `manifest`'s claim helpers is not generated ([`claim_helper_flip`]).
pub(crate) fn derive<'a>(
    baseline: &Baseline<'a>,
    checks: &KrsChecks<'a>,
    manifest: &FlowManifest,
    loaded: &LoadedSource,
) -> DerivedFlips {
    let plan = FlipPlan::new(baseline, manifest, loaded);
    plan.judge(baseline, checks, manifest, loaded, &plan.obligations)
}

/// The generator's flip obligations and their intended sentences, independent of spelling.
pub(crate) struct FlipPlan {
    families: Vec<GuardFamily>,
    slots: Vec<(usize, usize)>,
    not_generated: Vec<FlipNotGenerated>,
    pub(crate) obligations: DerivedList<()>,
}

impl FlipPlan {
    pub(crate) fn new(
        baseline: &Baseline<'_>,
        manifest: &FlowManifest,
        loaded: &LoadedSource,
    ) -> Self {
        let pre_derivation = baseline.retained.pre_derivation();
        let families = guard_families(pre_derivation);
        let fallbacks = EquationFallbacks::of(pre_derivation);
        let emitted_rules = semantic_rule_keys(baseline);
        let addresses = rule_addresses(loaded);

        let mut plan = Self {
            families,
            slots: Vec::new(),
            not_generated: Vec::new(),
            obligations: DerivedList::default(),
        };
        for (family_index, family) in plan.families.iter().enumerate() {
            let rules = family
                .sentences
                .iter()
                .map(|sentence| emitted_rules.get(&sentence.key).map(|(_, rule)| *rule))
                .collect::<Vec<_>>();
            let labels = family
                .sentences
                .iter()
                .zip(&rules)
                .map(|(sentence, rule)| {
                    rule.map_or_else(
                        || sentence.rule.item_name().to_owned(),
                        |rule| rule.label.clone(),
                    )
                })
                .collect::<Vec<_>>();
            let addresses = rules
                .iter()
                .map(|rule| {
                    let rule = (*rule)?;
                    rule_address(&addresses, rule).cloned()
                })
                .collect::<Vec<_>>();
            for (flip_index, flip) in family.obligations.iter().enumerate() {
                if let Some(not) = claim_helper_flip(family, flip, &labels, &rules, manifest)
                    .or_else(|| delegated_flip(family, flip, &labels, &rules, manifest))
                    .or_else(|| {
                        open_function_flip(pre_derivation, family, flip, &labels, &fallbacks)
                    })
                {
                    plan.not_generated.push(not);
                    continue;
                }
                let atom = FlipAtom::of(&family.atoms[flip.atom].kind);
                let text = match &atom {
                    FlipAtom::Boolean { head } => head.clone(),
                    FlipAtom::Bit { column, bit } => {
                        format!("bit {bit} of argument {}", column + 1)
                    }
                };
                let sentences = flip
                    .sentences
                    .iter()
                    .map(|&index| addresses[index].clone())
                    .collect::<Option<Vec<_>>>()
                    .unwrap_or_default();
                let atom = atom.value();
                plan.obligations.entries.push(DerivedEntry {
                    id: flip.id.clone(),
                    operator: flip.operator.as_str().to_owned(),
                    text,
                    atom,
                    occurrences: Vec::new(),
                    sentences: Some(sentences),
                    judged: (),
                });
                plan.slots.push((family_index, flip_index));
            }
            for not in &family.not_generated {
                plan.not_generated.push(FlipNotGenerated {
                    reason: not.reason.as_str(),
                    id: None,
                    atom: not.atom.map(|atom| FlipAtom::of(&family.atoms[atom].kind)),
                    sentences: not
                        .sentences
                        .iter()
                        .map(|&sentence| labels[sentence].clone())
                        .collect(),
                    pair: not
                        .pair
                        .map(|[left, right]| [labels[left].clone(), labels[right].clone()]),
                    detail: not.detail.clone(),
                });
            }
        }
        plan.obligations.none = none_reason(
            plan.families.len(),
            plan.slots.len(),
            plan.not_generated.len(),
        );
        plan.obligations.not_generated = plan
            .not_generated
            .iter()
            .map(FlipNotGenerated::value)
            .collect();
        plan
    }

    pub(crate) fn judge<'a>(
        &self,
        baseline: &Baseline<'a>,
        checks: &KrsChecks<'a>,
        manifest: &FlowManifest,
        loaded: &LoadedSource,
        selected: &DerivedList<()>,
    ) -> DerivedFlips {
        let mut derived = DerivedFlips {
            families: self.families.len(),
            flips: Vec::with_capacity(selected.entries.len()),
            not_generated: self.not_generated.clone(),
        };
        if selected.entries.is_empty() {
            return derived;
        }
        let selected = selected
            .entries
            .iter()
            .map(|entry| entry.id.as_str())
            .collect::<BTreeSet<_>>();
        let modules = baseline.retained.pre_derivation();
        let speller = Speller::new(baseline, checks, manifest, loaded);
        for &(family_index, flip_index) in &self.slots {
            let family = &self.families[family_index];
            let flip = &family.obligations[flip_index];
            if !selected.contains(flip.id.as_str()) {
                continue;
            }
            let atom = &family.atoms[flip.atom];
            let mut flipped = DerivedFlip {
                id: flip.id.clone(),
                operator: flip.operator.as_str(),
                atom: FlipAtom::of(&atom.kind),
                whole: flip.whole,
                sentences: Vec::new(),
                edits: Vec::new(),
                status: FlipStatus::Admitted {
                    digest: String::new(),
                },
            };
            let mut detail = None;
            for &sentence in &flip.sentences {
                let (sentence, edits) =
                    speller.sentence(modules, family, atom, sentence, flip.operator);
                if let Some(sentence) = sentence {
                    flipped.sentences.push(sentence);
                }
                match edits {
                    Ok(edits) => flipped.edits.extend(edits),
                    Err(error) => {
                        detail.get_or_insert(error);
                    }
                }
            }
            flipped.status = match detail {
                Some(detail) => {
                    flipped.edits.clear();
                    FlipStatus::Refused {
                        reason: NOT_JUDGED.to_owned(),
                        next: Some(NEXT_NOT_JUDGED.to_owned()),
                        detail,
                    }
                }
                None => judge(&flipped.mutation(), checks, manifest, loaded),
            };
            derived.flips.push(flipped);
        }
        derived
    }
}

/// Reason for a flip not generated because it flips a single equation of a function without a
/// lower-priority / `owise` fallback equation.
const OPEN_FUNCTION: &str = "open-function";

/// Per-function equation instances and ranks declared across a definition's modules, used to
/// decide whether a lower-rank fallback equation could apply when a single equation is flipped.
struct EquationFallbacks<'m> {
    equations: BTreeMap<&'m StableItemId, Vec<(&'m [SemanticSortRef], u32)>>,
    has_raw_sentences: bool,
}

impl<'m> EquationFallbacks<'m> {
    fn of(modules: &'m [SemanticModule]) -> Self {
        let mut equations = BTreeMap::<&'m StableItemId, Vec<(&'m [SemanticSortRef], u32)>>::new();
        let has_raw_sentences = modules
            .iter()
            .any(|module| !module.raw_sentences().is_empty());
        for rule in modules.iter().flat_map(SemanticModule::rules) {
            if rule.kind() != SentenceKind::Equation {
                continue;
            }
            if let Some(body) = rule.body()
                && let SemanticTermKind::Application {
                    application: ApplicationRef::Declared(head),
                    instance,
                    ..
                } = body.from().kind()
            {
                let rank = rule
                    .priority()
                    .map_or(50, krs_ir_levels::IrRulePriority::value);
                equations
                    .entry(head)
                    .or_default()
                    .push((instance.as_slice(), rank));
            }
        }
        Self {
            equations,
            has_raw_sentences,
        }
    }

    fn has_lower_rank_fallback(
        &self,
        function: &StableItemId,
        instance: &[SemanticSortRef],
        priority: u32,
    ) -> bool {
        if self.has_raw_sentences {
            // Conservative: a `raw_k!` sentence could state an `owise` or lower-rank equation.
            return true;
        }
        self.equations.get(function).is_some_and(|entries| {
            entries
                .iter()
                .any(|(other_instance, rank)| *rank > priority && *other_instance == instance)
        })
    }
}

/// The entry of `flip` under `not_generated` when it edits a single equation of a function that
/// has no lower-rank (higher priority number / `owise`) fallback equation: a shared model
/// extending the function with the equation's right-hand side across both domains exists, and
/// uncovered inputs on either side remain open function applications rather than concrete data,
/// so no program can soundly kill the flip under kink's semantics.
fn open_function_flip(
    modules: &[SemanticModule],
    family: &GuardFamily,
    flip: &Flip,
    labels: &[String],
    fallbacks: &EquationFallbacks<'_>,
) -> Option<FlipNotGenerated> {
    let FamilyKind::Equations { function, priority } = &family.kind else {
        return None;
    };
    if flip.sentences.len() != 1 {
        return None;
    }
    let rule = semantic_rule(modules, &family.sentences[flip.sentences[0]])?;
    let SemanticTermKind::Application { instance, .. } = rule.body()?.from().kind() else {
        return None;
    };
    if fallbacks.has_lower_rank_fallback(function, instance, *priority) {
        return None;
    }
    let sentences = flip
        .sentences
        .iter()
        .map(|&sentence| labels[sentence].clone())
        .collect::<Vec<_>>();
    Some(FlipNotGenerated {
        reason: OPEN_FUNCTION,
        id: Some(flip.id.clone()),
        atom: Some(FlipAtom::of(&family.atoms[flip.atom].kind)),
        detail: format!(
            "`{}` flips a single equation (`{}`) of `{}` with no lower-priority or `owise` \
             fallback equation: inputs uncovered by the flip become open function applications \
             rather than concrete values, so no program can soundly distinguish the mutant",
            flip.id,
            sentences[0],
            function.item_name(),
        ),
        sentences,
        pair: None,
    })
}

/// The entry of `flip`, a flip of `family`, under `not_generated` when every sentence it edits
/// is a claim helper of `manifest` ([`only_claim_helpers`]): no coverage family counts a claim
/// helper whatever the programs did, so such a flip is no obligation, and it is neither spelled
/// nor judged. A flip that also edits a sentence in scope is kept: it is an obligation of that
/// sentence, which a program can distinguish through that edit alone.
fn claim_helper_flip(
    family: &GuardFamily,
    flip: &Flip,
    labels: &[String],
    rules: &[Option<&EmittedRule>],
    manifest: &FlowManifest,
) -> Option<FlipNotGenerated> {
    let edited = flip
        .sentences
        .iter()
        .map(|sentence| rules[*sentence].map(|rule| (rule.module.as_str(), rule.label.as_str())))
        .collect::<Vec<_>>();
    if !only_claim_helpers(&edited, manifest) {
        return None;
    }
    let sentences = flip
        .sentences
        .iter()
        .map(|sentence| labels[*sentence].clone())
        .collect::<Vec<_>>();
    let function = match &family.kind {
        FamilyKind::Equations { function, .. } => {
            format!(", equations of `{}`", function.item_name())
        }
        FamilyKind::Rules { .. } => String::new(),
    };
    Some(FlipNotGenerated {
        reason: kink_flow::coverage::CLAIM_HELPER,
        id: Some(flip.id.clone()),
        atom: Some(FlipAtom::of(&family.atoms[flip.atom].kind)),
        detail: format!(
            "`{}` changes only claim helpers ({}{function}, which only claims apply): no coverage \
             family counts a claim helper, so the flip is no obligation and is neither spelled \
             nor judged",
            flip.id,
            sentences
                .iter()
                .map(|label| format!("`{label}`"))
                .collect::<Vec<_>>()
                .join(", "),
        ),
        sentences,
        pair: None,
    })
}

/// A flip that changes only sentences delegated by `manifest`'s `[coverage] delegate_packages` or
/// `delegate_modules` is not generated.
fn delegated_flip(
    family: &GuardFamily,
    flip: &Flip,
    labels: &[String],
    rules: &[Option<&EmittedRule>],
    manifest: &FlowManifest,
) -> Option<FlipNotGenerated> {
    let edited = flip
        .sentences
        .iter()
        .map(|sentence| rules[*sentence].map(|rule| (rule.module.as_str(), rule.label.as_str())))
        .collect::<Vec<_>>();
    if edited.is_empty()
        || !edited.iter().all(|sentence| {
            sentence.is_some_and(|(module, label)| manifest.is_delegated_rule(module, label))
        })
    {
        return None;
    }
    let sentences = flip
        .sentences
        .iter()
        .map(|sentence| labels[*sentence].clone())
        .collect::<Vec<_>>();
    let function = match &family.kind {
        FamilyKind::Equations { function, .. } => {
            format!(", equations of `{}`", function.item_name())
        }
        FamilyKind::Rules { .. } => String::new(),
    };
    Some(FlipNotGenerated {
        reason: kink_flow::coverage::DELEGATED_DEPENDENCY,
        id: Some(flip.id.clone()),
        atom: Some(FlipAtom::of(&family.atoms[flip.atom].kind)),
        detail: format!(
            "`{}` changes only delegated dependency rules ({}{function}): delegated dependency \
             rules are no obligations here, so the flip is neither spelled nor judged",
            flip.id,
            sentences
                .iter()
                .map(|label| format!("`{label}`"))
                .collect::<Vec<_>>()
                .join(", "),
        ),
        sentences,
        pair: None,
    })
}

/// Whether every sentence a flip edits, each by its emitted module and label (`None` where it is
/// not rendered), is a claim helper of `manifest`; a flip that edits no sentence edits none.
fn only_claim_helpers(edited: &[Option<(&str, &str)>], manifest: &FlowManifest) -> bool {
    !edited.is_empty()
        && edited.iter().all(|sentence| {
            sentence.is_some_and(|(module, label)| manifest.is_claim_helper(module, label))
        })
}

/// Resolve `mutation` and judge it as `run` judges a list's mutation.
fn judge(
    mutation: &Mutation,
    checks: &KrsChecks<'_>,
    manifest: &FlowManifest,
    loaded: &LoadedSource,
) -> FlipStatus {
    let refused = |refusal: InvalidMutation| FlipStatus::Refused {
        reason: refusal.reason.as_str().to_owned(),
        next: Some(refusal.reason.next_step().to_owned()),
        detail: refusal.detail,
    };
    match kink_flow::resolve(manifest, loaded, mutation) {
        Err(refusal) => refused(refusal),
        Ok(resolved) => match checks.refusal(&resolved) {
            Some(refusal) => refused(refusal),
            None => FlipStatus::Admitted {
                digest: resolved.digest.to_string(),
            },
        },
    }
}

/// Map a family's semantic sentence to the emitted rule shared by planning and spelling.
fn semantic_rule_keys<'a>(
    baseline: &Baseline<'a>,
) -> BTreeMap<&'a SourceMapKey, (&'a SourceMapKey, &'a EmittedRule)> {
    let rules = emitted_rule_keys(baseline).collect::<BTreeMap<_, _>>();
    let rendered = baseline
        .emitted
        .source_map
        .entries()
        .iter()
        .filter_map(|entry| {
            let generated = entry.generated()?;
            (generated.artifact() == krs_compiler::DEFINITION_ARTIFACT).then_some(entry.key())
        })
        .collect::<BTreeSet<_>>();
    let mut by_semantic = BTreeMap::new();
    for (key, semantic) in baseline.lowered.semantic_keys() {
        if let Some(rule) = rules.get(key)
            && rendered.contains(key)
        {
            by_semantic.entry(semantic).or_insert((key, *rule));
        }
    }
    by_semantic
}

/// Index parsed rule labels within their actual module. K may qualify the emitted label.
fn rule_addresses(loaded: &LoadedSource) -> BTreeMap<(String, String), SentenceRef> {
    use k_rust::definition::{AttributeKey, Sentence};

    let mut at_by_label = BTreeMap::new();
    for (at, sentence) in loaded.baseline.authored_sentences() {
        if !matches!(sentence, Sentence::Rule { .. }) {
            continue;
        }
        if let Some(label) = sentence.attributes().string(AttributeKey::Label) {
            at_by_label.insert((at.module.clone(), label.to_owned()), at);
        }
    }
    at_by_label
}

fn rule_address<'a>(
    addresses: &'a BTreeMap<(String, String), SentenceRef>,
    rule: &EmittedRule,
) -> Option<&'a SentenceRef> {
    addresses
        .get(&(rule.module.clone(), rule.label.clone()))
        .or_else(|| {
            let qualified = format!("{}.{}", rule.module, rule.label);
            addresses.get(&(rule.module.clone(), qualified))
        })
}

/// One byte-range replacement in `definition.k`.
type SpanEdit = (Range<usize>, String);

/// What spelling a flip reads: the emitted sentences and nodes, and each Definition IR node of a
/// semantic node.
struct Speller<'a, 'checks> {
    checks: &'checks KrsChecks<'a>,
    definition: &'a str,
    sorts: Sorts,
    /// The Definition IR nodes of each semantic node.
    definition_keys: BTreeMap<&'a SourceMapKey, Vec<&'a SourceMapKey>>,
    emitted_rules: BTreeMap<&'a SourceMapKey, (&'a SourceMapKey, &'a EmittedRule)>,
    /// The K text of each rule of the specification kink-flow loaded, by `(module, stored_label)`:
    /// the text in which an edit's `find` must occur once, or `None` when kink-flow loaded the
    /// rule but could not slice its source span.
    texts: Vec<(String, String, Option<String>)>,
    /// The sentence of each rule of the specification kink-flow loaded, by its stored label.
    sentences: BTreeMap<(String, String), SentenceRef>,
}

impl<'a, 'checks> Speller<'a, 'checks> {
    fn new(
        baseline: &Baseline<'a>,
        checks: &'checks KrsChecks<'a>,
        manifest: &FlowManifest,
        loaded: &LoadedSource,
    ) -> Self {
        let mut definition_keys = BTreeMap::<_, Vec<_>>::new();
        for (definition, semantic) in baseline.lowered.semantic_keys() {
            definition_keys
                .entry(semantic)
                .or_default()
                .push(definition);
        }
        let rules = kink_flow::mutation::rule_texts(manifest, loaded);
        let sentences = rule_addresses(loaded);
        let texts = rules
            .into_iter()
            .filter_map(|rule| Some((rule.at.module, rule.label?, rule.text)))
            .collect();
        Self {
            checks,
            definition: &baseline.emitted.definition,
            sorts: Sorts::of_modules(baseline.retained.theory().modules()),
            definition_keys,
            emitted_rules: semantic_rule_keys(baseline),
            texts,
            sentences,
        }
    }

    /// The emitted sentence of the family sentence `sentence`: its Definition IR key, its bytes,
    /// and its rule.
    fn emitted(
        &self,
        sentence: &FamilySentence,
    ) -> Option<(&'a SourceMapKey, Range<usize>, &'a EmittedRule)> {
        let (key, _) = self.emitted_rules.get(&sentence.key)?;
        let (range, rule) = self.checks.sentence(key)?;
        Some((*key, range, rule))
    }

    /// The emitted ranges of the Definition IR nodes lowered from semantic key `key` inside
    /// `sentence`.
    fn rendered(&self, sentence: &Range<usize>, key: &SourceMapKey) -> Vec<Range<usize>> {
        let mut ranges = self
            .definition_keys
            .get(key)
            .into_iter()
            .flatten()
            .filter_map(|key| self.checks.node(key))
            .map(|(node, _)| node)
            .filter(|node| sentence.start <= node.start && node.end <= sentence.end)
            .collect::<Vec<_>>();
        ranges.sort_by_key(|node| (node.start, node.end));
        ranges.dedup();
        ranges
    }

    /// The flipped sentence `index` of `family` and its edits, or why the flip cannot be spelled.
    ///
    /// Even when spelling fails after the sentence is located in `definition.k`, the resolved
    /// `FlipSentence` metadata (label, module, baseline address, and any rendered occurrences) is
    /// still returned so refused flips keep their `rules` and Rust-spelled condition text.
    #[expect(
        clippy::too_many_lines,
        reason = "One pass over a sentence's occurrences, each failure kept beside the sentence."
    )]
    fn sentence(
        &self,
        modules: &[SemanticModule],
        family: &GuardFamily,
        atom: &GuardAtom,
        index: usize,
        operator: FlipOperator,
    ) -> (Option<FlipSentence>, Result<Vec<EditSpec>, String>) {
        let sentence = &family.sentences[index];
        let Some((def_key, range, rule)) = self.emitted(sentence) else {
            return (
                None,
                Err(format!(
                    "the sentence `{}` is not rendered in definition.k",
                    sentence.rule.item_name()
                )),
            );
        };
        let at = rule_address(&self.sentences, rule).cloned();
        let mut edits = Vec::new();
        let mut occurrences = Vec::new();
        let mut occurrence_keys = BTreeSet::new();
        let mut error = None;
        for occurrence in atom
            .occurrences
            .iter()
            .filter(|occurrence| occurrence.sentence == index)
        {
            occurrence_keys.insert(&occurrence.key);
            let nodes = self.rendered(&range, &occurrence.key);
            if nodes.is_empty() {
                error.get_or_insert_with(|| {
                    format!(
                        "an occurrence of the atom in `{}` is not rendered in definition.k",
                        rule.label
                    )
                });
                continue;
            }
            match (operator, &atom.kind) {
                (FlipOperator::Flip, _) => {
                    for node in nodes {
                        edits.push(self.negation(&range, &node));
                        occurrences.push(node);
                    }
                }
                (FlipOperator::BitFlip, AtomKind::Bit { bit, .. }) => {
                    occurrences.extend(nodes.iter().cloned());
                    let Some(term) = semantic_rule(modules, sentence)
                        .and_then(|rule| find_term(rule, &occurrence.key))
                    else {
                        error.get_or_insert_with(|| {
                            format!("an occurrence of the bit in `{}` is not found", rule.label)
                        });
                        continue;
                    };
                    let Some((token, value)) = toggled(term, *bit) else {
                        error.get_or_insert_with(|| {
                            format!(
                                "`{}` in `{}` holds no constant a bit flip can toggle",
                                self.text(&nodes[0]),
                                rule.label
                            )
                        });
                        continue;
                    };
                    let token_nodes = self.rendered(&range, token.origin().key());
                    let [token_node] = token_nodes.as_slice() else {
                        error.get_or_insert_with(|| {
                            format!(
                                "the constant `{}` in `{}` is not rendered once in definition.k",
                                self.text(&nodes[0]),
                                rule.label
                            )
                        });
                        continue;
                    };
                    edits.push((token_node.clone(), value.to_string()));
                }
                (FlipOperator::BitFlip, AtomKind::Boolean { .. }) => {
                    error.get_or_insert_with(|| "a bit flip of a Boolean atom".to_owned());
                }
            }
        }
        edits.sort_by_key(|(edited, _)| (edited.start, edited.end));
        edits.dedup();
        occurrences.sort_by_key(|node| (node.start, node.end));
        occurrences.dedup();
        let flipped_sentence = FlipSentence {
            label: rule.label.clone(),
            module: rule.module.clone(),
            at,
            item: rule.item.clone(),
            file: rule.file.clone(),
            line: rule.line,
            occurrences,
        };
        if let Some(detail) = error {
            return (Some(flipped_sentence), Err(detail));
        }
        let specs = if operator == FlipOperator::Flip {
            match self.rederive_definedness_edits(def_key, &range, rule, &occurrence_keys, &edits) {
                Ok(Some(rederived)) => Ok(rederived),
                Ok(None) => self.edit(&range, rule, &edits).map(|spec| vec![spec]),
                Err(detail) => Err(detail),
            }
        } else {
            self.edit(&range, rule, &edits).map(|spec| vec![spec])
        };
        (Some(flipped_sentence), specs)
    }

    /// Re-derives KRS's definedness guards for a Boolean flip of `def_key` when flipping
    /// `occurrence_keys` adds, removes, or changes any `InsertedNode::DefinednessTest` conjunct.
    ///
    /// Returns `Ok(None)` when the derived definedness guards are unchanged (so the minimal raw
    /// flip edit stands as-is) or when the sentence is not eligible for re-derivation (left to
    /// the judge).
    fn rederive_definedness_edits(
        &self,
        def_key: &SourceMapKey,
        sentence: &Range<usize>,
        rule: &EmittedRule,
        occurrence_keys: &BTreeSet<&SourceMapKey>,
        raw_edits: &[(Range<usize>, String)],
    ) -> Result<Option<Vec<EditSpec>>, String> {
        let Some(rederivation) = self.checks.rederiver() else {
            return Ok(None);
        };
        let Ok(site) = rederivation.site(def_key) else {
            return Ok(None);
        };
        let Some(pre_requires) = site.pre_derivation.requires().and_then(IrCondition::as_bool)
        else {
            return Ok(None);
        };
        let baseline_joins = self.checks.definedness_joins(sentence);
        if baseline_joins.is_empty()
            && !definedness::condition_has_partial(pre_requires.term(), &self.sorts)
        {
            return Ok(None);
        }
        let flipped_term = negate_guard_occurrences(pre_requires.term(), occurrence_keys);
        let Ok(flipped_pre) = site
            .pre_derivation
            .clone()
            .with_requires(Some(SemanticCondition::Bool(SemanticRuleCondition::new(
                pre_requires.origin().clone(),
                flipped_term,
            ))))
        else {
            return Ok(None);
        };
        let Ok(rederived) = rederivation.rederive(&site, flipped_pre) else {
            return Ok(None);
        };
        let (Some(base_cond), Some(new_cond), Some(new_def_cond)) = (
            site.derived.requires().and_then(IrCondition::as_bool),
            rederived.derived.requires().and_then(IrCondition::as_bool),
            rederived
                .definition
                .requires()
                .and_then(IrCondition::as_bool),
        ) else {
            return Ok(None);
        };
        let mut diffs = Vec::new();
        collect_definedness_diffs(
            base_cond.term(),
            new_cond.term(),
            new_def_cond.term(),
            &mut diffs,
        );
        if diffs.is_empty() {
            return Ok(None);
        }
        // When the baseline sentence holds no inserted definedness joins and no `#let` (which the
        // lift cannot re-read as a new `#let`), replacing the whole `requires` condition carries
        // every newly derived test in one clean edit.
        if baseline_joins.is_empty() && !contains_let(base_cond.term()) {
            let Some(base_cond_range) = self.checks.rule_condition(sentence) else {
                return Ok(None);
            };
            let Some(new_cond_text) = rederived_term_text(&rederived, new_def_cond.term()) else {
                return Ok(None);
            };
            let spec = self.edit(sentence, rule, &[(base_cond_range, new_cond_text)])?;
            return Ok(Some(vec![spec]));
        }
        // When the baseline sentence already holds inserted definedness joins, emit disjoint
        // edits: prefix-delete dropped/replaced joins strictly before their guarded conjunct,
        // wrap conjuncts that gain or reorder tests in exact re-derived order inside their core
        // span, and keep each remaining raw flip edit separate so `edit_origin` and
        // `lift::strip_tests` see every baseline join cleanly.
        let Some(groups) = self.build_definedness_edit_groups(
            sentence,
            &baseline_joins,
            &rederived,
            &diffs,
            raw_edits,
        ) else {
            return Ok(None);
        };
        self.edit_groups(sentence, rule, &groups)
    }

    /// Builds non-overlapping edit groups adjusting baseline `DefinednessJoin`s and adding or
    /// reordering tests alongside `raw_edits`.
    fn build_definedness_edit_groups(
        &self,
        sentence: &Range<usize>,
        baseline_joins: &[DefinednessJoin],
        rederived: &Rederived,
        diffs: &[ConjunctDiff<'_>],
        raw_edits: &[SpanEdit],
    ) -> Option<Vec<Vec<SpanEdit>>> {
        let mut groups: Vec<Vec<SpanEdit>> = Vec::new();
        let mut consumed = vec![false; raw_edits.len()];
        for diff in diffs {
            if let Some(dropped) = dropped_only_joins(&diff.base_tests, &diff.new_tests) {
                for join_sem_key in dropped {
                    let join = self.matching_join(join_sem_key, baseline_joins)?;
                    groups.push(vec![(join.whole.start..join.prefix_end, String::new())]);
                }
                continue;
            }
            // When tests are only prepended ahead of all existing baseline tests (or ahead of a
            // `#let` with a Bool body), insert the new tests strictly outside the existing joins /
            // `#let` span so kept baseline joins (including `_Krs_Defined` match tests) and inner
            // `#let` bodies stay untouched for `lift::strip_tests` and inner diffs.
            if let Some(prepended) = prepended_only_tests(&diff.base_tests, &diff.new_tests)
                && let Some((prefix_at, suffix_at, already_parenthesized)) =
                    self.outer_wrap_bounds(sentence, diff, baseline_joins)
            {
                let (prefix, suffix) =
                    format_prepended_wrap(rederived, &prepended, already_parenthesized)?;
                groups.push(vec![(prefix_at..prefix_at, prefix)]);
                groups.push(vec![(suffix_at..suffix_at, suffix)]);
                continue;
            }
            // General case (tests both dropped/reordered and added, or unparenthesized non-`#let`
            // conjunct without baseline joins): prefix-delete all baseline joins on this conjunct
            // and re-wrap `mutated_core` with all `new_tests` in exact `rederived` order.
            let mut enclosing_join: Option<&DefinednessJoin> = None;
            for (join_sem_key, _) in &diff.base_tests {
                let join = self.matching_join(join_sem_key, baseline_joins)?;
                groups.push(vec![(join.whole.start..join.prefix_end, String::new())]);
                enclosing_join = Some(join);
            }
            let new_texts = diff
                .new_tests
                .iter()
                .map(|(_, def_test)| rederived_term_text(rederived, def_test))
                .collect::<Option<Vec<_>>>()?;
            let core_range = self.resolve_core_range(
                sentence,
                diff.base_core.origin().key(),
                enclosing_join,
            )?;
            // Fail closed if `core_range` still contains an unstripped inner baseline join.
            if baseline_joins.iter().any(|join| {
                core_range.start <= join.whole.start && join.whole.end <= core_range.end
            }) {
                return None;
            }
            let mut inner = Vec::new();
            for (index, edit) in raw_edits.iter().enumerate() {
                if core_range.start <= edit.0.start && edit.0.end <= core_range.end {
                    consumed[index] = true;
                    inner.push(edit.clone());
                }
            }
            let mutated_core = apply_subedits(self.definition, &core_range, &inner);
            let wrapped = new_texts.into_iter().rev().fold(mutated_core, |acc, test| {
                format!("(({test}) andThenBool ({acc}))")
            });
            groups.push(vec![(core_range, wrapped)]);
        }
        for (index, edit) in raw_edits.iter().enumerate() {
            if !consumed[index] {
                groups.push(vec![edit.clone()]);
            }
        }
        groups.sort_by_key(|group| {
            let start = group
                .iter()
                .map(|(range, _)| range.start)
                .min()
                .unwrap_or(usize::MAX);
            let end = group
                .iter()
                .map(|(range, _)| range.end)
                .max()
                .unwrap_or(usize::MAX);
            (start, end)
        });
        // Reject any overlapping raw edit spans before resolving `find` windows.
        let spans = groups
            .iter()
            .map(|group| {
                let start = group.iter().map(|(r, _)| r.start).min()?;
                let end = group.iter().map(|(r, _)| r.end).max()?;
                Some(start..end)
            })
            .collect::<Option<Vec<_>>>()?;
        if spans.windows(2).any(|pair| {
            pair[0].end > pair[1].start
                || (pair[0].is_empty() && pair[1].is_empty() && pair[0].start == pair[1].start)
        }) {
            return None;
        }
        Some(groups)
    }

    /// Returns `(prefix_at, suffix_at, already_parenthesized)` when `diff` should wrap its target
    /// with two zero-length insertions outside existing baseline joins or a `#let` Bool body.
    fn outer_wrap_bounds(
        &self,
        sentence: &Range<usize>,
        diff: &ConjunctDiff<'_>,
        baseline_joins: &[DefinednessJoin],
    ) -> Option<(usize, usize, bool)> {
        if let Some((outer_key, _)) = diff.base_tests.first() {
            let outer = self.matching_join(outer_key, baseline_joins)?;
            let before = outer.whole.start.checked_sub(1)?;
            let bytes = self.definition.as_bytes();
            if bytes.get(before) == Some(&b'(') && bytes.get(outer.whole.end) == Some(&b')') {
                return Some((before, outer.whole.end + 1, true));
            }
            return None;
        }
        if let IrTermKind::Let { body, .. } = diff.base_core.kind()
            && *body.sort() == SemanticSortRef::Builtin(BuiltinSort::Bool)
        {
            let core_range = self.resolve_core_range(sentence, diff.base_core.origin().key(), None)?;
            return Some((core_range.start, core_range.end, false));
        }
        None
    }

    /// Resolves `base_core`'s emitted range inside `sentence`, using `enclosing_join` to
    /// disambiguate if the same semantic key renders more than once.
    fn resolve_core_range(
        &self,
        sentence: &Range<usize>,
        key: &SourceMapKey,
        enclosing_join: Option<&DefinednessJoin>,
    ) -> Option<Range<usize>> {
        let mut ranges = self.rendered(sentence, key);
        if ranges.len() > 1
            && let Some(join) = enclosing_join
        {
            ranges.retain(|range| join.prefix_end <= range.start && range.end <= join.whole.end);
        }
        match ranges.as_slice() {
            [only] => Some(only.clone()),
            _ => None,
        }
    }

    /// Resolves non-overlapping `EditSpec`s for `groups` on `rule`, constraining each group's
    /// `find` span so it cannot overlap any neighboring group.
    fn edit_groups(
        &self,
        sentence: &Range<usize>,
        rule: &EmittedRule,
        groups: &[Vec<SpanEdit>],
    ) -> Result<Option<Vec<EditSpec>>, String> {
        if groups.len() == 1 {
            return Ok(Some(vec![self.edit(sentence, rule, &groups[0])?]));
        }
        let text = self.rule_text(rule)?;
        let trimmed = trimmed_range(self.definition, sentence);
        let bounds = groups
            .iter()
            .map(|group| {
                let start = group.iter().map(|(r, _)| r.start).min().unwrap_or(0);
                let end = group.iter().map(|(r, _)| r.end).max().unwrap_or(0);
                start..end
            })
            .collect::<Vec<_>>();
        let unique = |range: &Range<usize>| {
            kink_flow::mutation::occurrences(text, self.text(range)).len() == 1
        };
        let mut specs = Vec::with_capacity(groups.len());
        let mut min_bound = trimmed.start;
        for (index, group) in groups.iter().enumerate() {
            let span = &bounds[index];
            let max_bound = bounds
                .get(index + 1)
                .map_or(trimmed.end, |next| next.start);
            let within = |range: &Range<usize>| min_bound <= range.start && range.end <= max_bound;
            let find = if span.is_empty() {
                self.expand_unique_within(span, min_bound..max_bound, &unique)
            } else {
                std::iter::once(span.clone())
                    .chain(self.checks.enclosing(sentence, span))
                    .filter(&within)
                    .find(&unique)
                    .or_else(|| {
                        self.expand_unique_within(span, min_bound..max_bound, &unique)
                    })
            };
            let Some(find) = find else {
                return Ok(None);
            };
            min_bound = find.end;
            let replace = apply_subedits(self.definition, &find, group);
            specs.push(EditSpec {
                file: None,
                rule: Some(rule.label.clone()),
                production: None,
                line: None,
                action: EditAction::Replace {
                    find: self.text(&find).to_owned(),
                    replace,
                },
            });
        }
        Ok(Some(specs))
    }

    /// Expands `span` within `window` (preferring rightward, then leftward char boundaries) to
    /// find the shortest substring occurring once in the rule text without crossing neighboring
    /// edits.
    fn expand_unique_within(
        &self,
        span: &Range<usize>,
        window: Range<usize>,
        unique: &impl Fn(&Range<usize>) -> bool,
    ) -> Option<Range<usize>> {
        if let Some(after) = self.definition.get(span.end..window.end) {
            for (offset, ch) in after.char_indices() {
                let candidate = span.start..span.end + offset + ch.len_utf8();
                if unique(&candidate) {
                    return Some(candidate);
                }
            }
        }
        if let Some(before) = self.definition.get(window.start..span.start) {
            for (offset, _) in before.char_indices().rev() {
                let candidate = window.start + offset..span.end;
                if unique(&candidate) {
                    return Some(candidate);
                }
            }
        }
        (!window.is_empty() && unique(&window)).then_some(window)
    }

    fn rule_text(&self, rule: &EmittedRule) -> Result<&str, String> {
        lookup_rule_text(&self.texts, &rule.module, &rule.label)
    }

    /// Finds the baseline `DefinednessJoin` corresponding to the semantic join key `join_sem_key`.
    fn matching_join<'j>(
        &self,
        join_sem_key: &SourceMapKey,
        joins: &'j [DefinednessJoin],
    ) -> Option<&'j DefinednessJoin> {
        let def_keys = self.definition_keys.get(join_sem_key)?;
        joins
            .iter()
            .find(|join| def_keys.iter().any(|key| **key == join.key))
    }

    fn text(&self, range: &Range<usize>) -> &'a str {
        self.definition.get(range.clone()).unwrap_or_default()
    }

    /// The edit that negates the occurrence `node` of the sentence `sentence`: the operand of a
    /// rendered negation in place of the negation, else `notBool (T)` in place of `T`.
    fn negation(&self, sentence: &Range<usize>, node: &Range<usize>) -> (Range<usize>, String) {
        let operand = self.text(node);
        if let Some(parent) = self.checks.parent(sentence, node) {
            let text = self.text(&parent);
            let before = &text[..node.start - parent.start];
            let after = &text[node.end - parent.start..];
            let bare = |text: &str| {
                text.chars()
                    .all(|c| c.is_whitespace() || c == '(' || c == ')')
            };
            if before
                .trim()
                .trim_start_matches('(')
                .trim()
                .strip_prefix("notBool")
                .is_some_and(bare)
                && bare(after)
            {
                return (parent, operand.to_owned());
            }
        }
        (node.clone(), format!("(notBool ({operand}))"))
    }

    /// The edit of the sentence `sentence` (`rule`) that makes `edits`: `find` the smallest
    /// emitted node holding every edited range that occurs once in the sentence's text, then the
    /// `requires` clause when it holds the edited ranges, and finally the trimmed sentence text.
    fn edit(
        &self,
        sentence: &Range<usize>,
        rule: &EmittedRule,
        edits: &[(Range<usize>, String)],
    ) -> Result<EditSpec, String> {
        let (Some(start), Some(end)) = (
            edits.iter().map(|(range, _)| range.start).min(),
            edits.iter().map(|(range, _)| range.end).max(),
        ) else {
            return Err(format!("no occurrence of the atom in `{}`", rule.label));
        };
        if edits.windows(2).any(|pair| pair[0].0.end > pair[1].0.start) {
            return Err(format!("two edited nodes of `{}` overlap", rule.label));
        }
        let text = self.rule_text(rule)?;
        // Counted as kink-flow counts a `find` when it applies the patch, overlaps included.
        let unique = |range: &Range<usize>| {
            kink_flow::mutation::occurrences(text, self.text(range)).len() == 1
        };
        let find = self
            .checks
            .enclosing(sentence, &(start..end))
            .into_iter()
            .find(&unique)
            .or_else(|| {
                self.checks
                    .requires_clause(sentence)
                    .filter(|clause| clause.start <= start && end <= clause.end && unique(clause))
            })
            .or_else(|| {
                let trimmed = trimmed_range(self.definition, sentence);
                unique(&trimmed).then_some(trimmed)
            })
            .ok_or_else(|| {
                format!(
                    "no node of `{}` holding the edited occurrences occurs once in its text",
                    rule.label
                )
            })?;
        let replace = apply_subedits(self.definition, &find, edits);
        Ok(EditSpec {
            file: None,
            rule: Some(rule.label.clone()),
            production: None,
            line: None,
            action: EditAction::Replace {
                find: self.text(&find).to_owned(),
                replace,
            },
        })
    }
}

/// Applies non-overlapping `edits` inside `container` in `source` and returns the resulting text.
fn apply_subedits(source: &str, container: &Range<usize>, edits: &[(Range<usize>, String)]) -> String {
    let mut replace = String::new();
    let mut at = container.start;
    for (range, replacement) in edits {
        replace.push_str(source.get(at..range.start).unwrap_or_default());
        replace.push_str(replacement);
        at = range.end;
    }
    replace.push_str(source.get(at..container.end).unwrap_or_default());
    replace
}

/// `range` in `source` with leading and trailing whitespace trimmed (matching the sentence span
/// K's parser and `kink_flow::mutation::rule_texts` read).
fn trimmed_range(source: &str, range: &Range<usize>) -> Range<usize> {
    let slice = source.get(range.clone()).unwrap_or_default();
    let leading = slice.len() - slice.trim_start().len();
    let end = range.start + slice.trim_end().len();
    let start = (range.start + leading).min(end);
    start..end
}

/// Difference in derived definedness tests at one top-level conjunct (or `#let` Bool body).
struct ConjunctDiff<'a> {
    base_tests: Vec<(&'a SourceMapKey, &'a SemanticTerm)>,
    new_tests: Vec<(&'a SemanticTerm, &'a DefinitionTerm)>,
    base_core: &'a SemanticTerm,
}

fn is_sem_definedness_join(term: &SemanticTerm) -> Option<(&SemanticTerm, &SemanticTerm)> {
    if term.origin().origin().inserted().map(|(kind, _)| kind)
        == Some(InsertedNode::DefinednessTest)
        && let SemanticTermKind::Application {
            application: ApplicationRef::Builtin(BuiltinOperation::BoolAndThen),
            arguments,
            ..
        } = term.kind()
        && let [test, guarded] = arguments.as_slice()
        && test.origin().origin().inserted().map(|(kind, _)| kind)
            == Some(InsertedNode::DefinednessTest)
    {
        return Some((test, guarded));
    }
    None
}

fn is_def_definedness_join(term: &DefinitionTerm) -> Option<(&DefinitionTerm, &DefinitionTerm)> {
    if term.origin().origin().inserted().map(|(kind, _)| kind)
        == Some(InsertedNode::DefinednessTest)
        && let IrTermKind::Application { arguments, .. } = term.kind()
        && let [test, guarded] = arguments.as_slice()
        && test.origin().origin().inserted().map(|(kind, _)| kind)
            == Some(InsertedNode::DefinednessTest)
    {
        return Some((test, guarded));
    }
    None
}

fn peel_sem_definedness(
    mut term: &SemanticTerm,
) -> (Vec<(&SourceMapKey, &SemanticTerm)>, &SemanticTerm) {
    let mut tests = Vec::new();
    while let Some((test, guarded)) = is_sem_definedness_join(term) {
        tests.push((term.origin().key(), test));
        term = guarded;
    }
    (tests, term)
}

fn peel_new_definedness<'a>(
    mut sem: &'a SemanticTerm,
    mut def: &'a DefinitionTerm,
) -> (
    Vec<(&'a SemanticTerm, &'a DefinitionTerm)>,
    &'a SemanticTerm,
    &'a DefinitionTerm,
) {
    let mut tests = Vec::new();
    while let (Some((sem_test, sem_guarded)), Some((def_test, def_guarded))) =
        (is_sem_definedness_join(sem), is_def_definedness_join(def))
    {
        tests.push((sem_test, def_test));
        sem = sem_guarded;
        def = def_guarded;
    }
    (tests, sem, def)
}

/// When `new_tests` is an ordered subsequence of `base_tests` (tests were only dropped, none
/// added or reordered), returns the semantic join keys of the dropped baseline tests.
fn dropped_only_joins<'a>(
    base_tests: &[(&'a SourceMapKey, &'a SemanticTerm)],
    new_tests: &[(&'a SemanticTerm, &'a DefinitionTerm)],
) -> Option<Vec<&'a SourceMapKey>> {
    let mut dropped = Vec::new();
    let mut next = 0usize;
    for &(join_key, base_test) in base_tests {
        if next < new_tests.len() && definedness::same(base_test, new_tests[next].0) {
            next += 1;
        } else {
            dropped.push(join_key);
        }
    }
    (next == new_tests.len()).then_some(dropped)
}

/// Formats the `(prefix, suffix)` strings wrapping an expression with `prepended` tests.
///
/// Leading spaces prevent `lift::trim` from absorbing a neighbouring `(` or `)` into a common
/// prefix/suffix and shifting the insertion point inside a kept baseline `DefinednessJoin`.
fn format_prepended_wrap(
    rederived: &Rederived,
    prepended: &[&DefinitionTerm],
    already_parenthesized: bool,
) -> Option<(String, String)> {
    use std::fmt::Write as _;

    let mut prefix = String::from(" ");
    for def_test in prepended {
        let test = rederived_term_text(rederived, def_test)?;
        if already_parenthesized {
            _ = write!(prefix, "(({test}) andThenBool ");
        } else {
            _ = write!(prefix, "(({test}) andThenBool (");
        }
    }
    let mut suffix = String::from(" ");
    if already_parenthesized {
        for _ in 0..prepended.len() {
            suffix.push(')');
        }
    } else {
        for _ in 0..prepended.len() {
            suffix.push_str("))");
        }
    }
    Some((prefix, suffix))
}

fn contains_let(term: &SemanticTerm) -> bool {
    matches!(term.kind(), IrTermKind::Let { .. })
        || term.children().into_iter().any(contains_let)
}

/// When `base_tests` is a suffix of `new_tests` (tests were only prepended ahead of all existing
/// baseline tests, preserving their order), returns the prepended Definition IR tests.
fn prepended_only_tests<'a>(
    base_tests: &[(&'a SourceMapKey, &'a SemanticTerm)],
    new_tests: &[(&'a SemanticTerm, &'a DefinitionTerm)],
) -> Option<Vec<&'a DefinitionTerm>> {
    let added = new_tests.len().checked_sub(base_tests.len())?;
    if added == 0 {
        return None;
    }
    let suffix_matches = base_tests
        .iter()
        .zip(&new_tests[added..])
        .all(|((_, base), (new, _))| definedness::same(base, new));
    suffix_matches.then(|| new_tests[..added].iter().map(|(_, def)| *def).collect())
}

fn collect_definedness_diffs<'a>(
    base: &'a SemanticTerm,
    new_sem: &'a SemanticTerm,
    new_def: &'a DefinitionTerm,
    diffs: &mut Vec<ConjunctDiff<'a>>,
) {
    if is_sem_definedness_join(base).is_none()
        && is_sem_definedness_join(new_sem).is_none()
        && let (Some((base_l, base_r, _)), Some((new_l, new_r, _))) = (
            definedness::conjunction(base),
            definedness::conjunction(new_sem),
        )
        && let IrTermKind::Application { arguments, .. } = new_def.kind()
        && let [def_l, def_r] = arguments.as_slice()
    {
        collect_definedness_diffs(base_l, new_l, def_l, diffs);
        collect_definedness_diffs(base_r, new_r, def_r, diffs);
        return;
    }
    let (base_tests, base_core) = peel_sem_definedness(base);
    let (new_tests, new_core, new_def_core) = peel_new_definedness(new_sem, new_def);
    let same = base_tests.len() == new_tests.len()
        && base_tests
            .iter()
            .zip(&new_tests)
            .all(|((_, b), (n, _))| definedness::same(b, n));
    let keeps_core = same
        || dropped_only_joins(&base_tests, &new_tests).is_some()
        || prepended_only_tests(&base_tests, &new_tests).is_some();
    if !same {
        diffs.push(ConjunctDiff {
            base_tests,
            new_tests,
            base_core,
        });
    }
    if keeps_core
        && let (
            IrTermKind::Let {
                body: base_body, ..
            },
            IrTermKind::Let { body: new_body, .. },
            IrTermKind::Let {
                body: new_def_body, ..
            },
        ) = (base_core.kind(), new_core.kind(), new_def_core.kind())
        && *base_body.sort() == SemanticSortRef::Builtin(BuiltinSort::Bool)
    {
        collect_definedness_diffs(base_body, new_body, new_def_body, diffs);
    }
}

fn rederived_term_text(rederived: &Rederived, term: &DefinitionTerm) -> Option<String> {
    let key = term.origin().key();
    let (_, range) = rederived
        .ranges
        .iter()
        .find(|(candidate, _)| candidate == key)?;
    Some(rederived.text.get(range.clone())?.to_owned())
}

/// The pre-derivation rule of the family sentence `sentence`.
fn semantic_rule<'m>(
    modules: &'m [SemanticModule],
    sentence: &FamilySentence,
) -> Option<&'m SemanticRule> {
    modules
        .iter()
        .flat_map(SemanticModule::rules)
        .find(|rule| *rule.id() == sentence.rule)
}

/// The term of `rule` whose source-map key is `key`.
fn find_term<'m>(rule: &'m SemanticRule, key: &SourceMapKey) -> Option<&'m SemanticTerm> {
    let mut stack = rule
        .requires()
        .map(|condition| condition.terms())
        .unwrap_or_default();
    if let Some(body) = rule.body() {
        stack.extend([body.from(), body.to()]);
    }
    let mut seen = BTreeSet::new();
    while let Some(term) = stack.pop() {
        if term.origin().key() == key {
            return Some(term);
        }
        if seen.insert(std::ptr::from_ref(term)) {
            stack.extend(term.children());
        }
    }
    None
}

/// The integer value of a token.
fn int_value(term: &SemanticTerm) -> Option<i128> {
    match term.kind() {
        SemanticTermKind::Token { value } => value.parse().ok(),
        _ => None,
    }
}

/// The token of the constant a bit flip of `bit` toggles in `term`, and its toggled value: the
/// literal itself; the `c` of a fixed run `bitRangeInt(x, i, n) ==Int c`, toggled at `bit − i`;
/// the literal of a hole `x =/=Int v`.
fn toggled(term: &SemanticTerm, bit: u32) -> Option<(&SemanticTerm, i128)> {
    let flip = |value: i128, at: u32| Some(value ^ 1_i128.checked_shl(at)?);
    if let Some(value) = int_value(term) {
        return Some((term, flip(value, bit)?));
    }
    let SemanticTermKind::Application { arguments, .. } = term.kind() else {
        return None;
    };
    let tokens = arguments
        .iter()
        .filter(|argument| int_value(argument).is_some())
        .collect::<Vec<_>>();
    let [token] = tokens.as_slice() else {
        return None;
    };
    let value = int_value(token)?;
    let run = arguments.iter().find_map(|argument| match argument.kind() {
        SemanticTermKind::Application {
            application: ApplicationRef::Builtin(BuiltinOperation::IntBitRange),
            arguments,
            ..
        } => match arguments.as_slice() {
            [_, offset, length] => Some((int_value(offset)?, int_value(length)?)),
            _ => None,
        },
        _ => None,
    });
    match run {
        Some((offset, length)) => {
            let at = i128::from(bit).checked_sub(offset)?;
            if at < 0 || at >= length {
                return None;
            }
            Some((token, flip(value, u32::try_from(at).ok()?)?))
        }
        None => Some((token, flip(value, bit)?)),
    }
}

/// The flips family's obligations as kink-flow's `coverage` and `fuzz --kill <flip-id>` take them
/// ([`kink_flow::flips::DerivedList`]), every flip in generation order, refused ones too; or why
/// the definition derives none, where it has no flip and no flip not generated either.
///
/// Each flip names every occurrence it changes, which kink-flow's unreached deduction reads:
///
/// - a Boolean flip, one operand per node of `definition.k` that renders the atom in a flipped
///   sentence ([`FlipSentence::occurrences`]), by the display path of that node in the sentence's
///   guard ([`super::guards::GuardNames::condition_nodes`]); a node the walk does not place has
///   the empty path, which no guard node has, so the occurrence counts as reached;
/// - a bit flip, the match of each flipped arm: toggling a fixed bit changes which inputs the arm
///   matches, and nothing else of it.
///
/// A flip with a sentence kink-flow does not address names no occurrence, so it runs: leaving one
/// out would let the deduction call reached occurrences unreached.
pub(crate) fn derived_list(
    derived: &DerivedFlips,
    names: &super::guards::GuardNames,
    obligations: &DerivedList<()>,
) -> DerivedList {
    use kink_flow::flips::{Occurrence, Reach};
    let sentences = obligations
        .entries
        .iter()
        .map(|entry| (entry.id.as_str(), &entry.sentences))
        .collect::<BTreeMap<_, _>>();
    let mut entries = Vec::with_capacity(derived.flips.len());
    for flip in &derived.flips {
        let mut occurrences = Vec::new();
        let mut text = None;
        let mut placed = true;
        for sentence in &flip.sentences {
            let nodes = matches!(flip.atom, FlipAtom::Boolean { .. })
                .then(|| names.condition_nodes(&sentence.label));
            if let Some(nodes) = &nodes
                && text.is_none()
            {
                for range in &sentence.occurrences {
                    if let Some(found) = nodes
                        .get(&(range.start, range.end))
                        .and_then(|node| node.text.clone())
                    {
                        text = Some(found);
                        break;
                    }
                }
            }
            let Some(at) = &sentence.at else {
                placed = false;
                continue;
            };
            match flip.atom {
                FlipAtom::Boolean { .. } => {
                    let nodes = nodes.as_ref().expect("computed for boolean flips");
                    for range in &sentence.occurrences {
                        let node = nodes.get(&(range.start, range.end));
                        occurrences.push(Occurrence {
                            sentence: at.clone(),
                            reach: Reach::Operand {
                                path: node.map(|node| node.path.clone()).unwrap_or_default(),
                            },
                        });
                    }
                }
                FlipAtom::Bit { .. } => occurrences.push(Occurrence {
                    sentence: at.clone(),
                    reach: Reach::Match,
                }),
            }
        }
        if !placed {
            occurrences.clear();
        }
        let text = match &flip.atom {
            FlipAtom::Boolean { head } => text.unwrap_or_else(|| head.clone()),
            FlipAtom::Bit { column, bit } => {
                format!("bit {bit} of argument {}", column + 1)
            }
        };
        let mut atom = flip.atom.value();
        atom["rust"] = json!(text);
        entries.push(DerivedEntry {
            id: flip.id.clone(),
            operator: flip.operator.to_owned(),
            text,
            atom,
            occurrences,
            sentences: sentences[flip.id.as_str()].clone(),
            judged: judgement(flip),
        });
    }
    DerivedList {
        entries,
        not_generated: derived
            .not_generated
            .iter()
            .map(FlipNotGenerated::value)
            .collect(),
        none: obligations.none.clone(),
    }
}

fn judgement(flip: &DerivedFlip) -> kink_flow::flips::Judged {
    use kink_flow::flips::Judged;
    match &flip.status {
        FlipStatus::Admitted { .. } => Judged::Admitted {
            edits: flip.edits.clone(),
        },
        FlipStatus::Refused {
            reason,
            next,
            detail,
        } => Judged::Refused {
            reason: reason.clone(),
            next: next.clone(),
            detail: detail.clone(),
        },
    }
}

/// Resolves the sliced K source text of `(module, label)` from kink-flow's loaded rule texts,
/// matching the exact module and preferring any sliced `Some(text)` entry over an unsliced `None`.
fn lookup_rule_text<'a>(
    texts: &'a [(String, String, Option<String>)],
    module: &str,
    label: &str,
) -> Result<&'a str, String> {
    let mut matches = texts
        .iter()
        .filter(|(entry_module, entry_label, _)| {
            entry_module == module
                && kink_flow::label_match(entry_label, module, label)
                    == Some(kink_flow::mutation::LabelMatch::Exact)
        })
        .peekable();
    if matches.peek().is_none() {
        return Err(format!("kink-flow reads no rule labelled `{label}`"));
    }
    matches
        .find_map(|(_, _, text)| text.as_deref())
        .ok_or_else(|| {
            format!("kink-flow read rule `{label}` but could not slice its source text")
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::Path;

    /// A flip is not generated for a claim helper only where every sentence it edits is one: a
    /// flip that also edits a sentence in scope is that sentence's obligation and is kept, and so
    /// is one that edits a sentence the emission does not render.
    #[test]
    fn only_a_flip_of_claim_helpers_alone_is_skipped() {
        let manifest = FlowManifest::decode(
            "[spec]\nentry = \"m.k\"\nmain_module = \"M\"\n[[program]]\nid = \"a\"\ntext = \"a\"\n",
            Path::new("corpus"),
        )
        .unwrap()
        .with_claim_helpers([
            ("M".to_owned(), "helper_1".to_owned()),
            ("M".to_owned(), "helper_2".to_owned()),
        ]);
        let helper_1 = Some(("M", "helper_1"));
        let helper_2 = Some(("M", "helper_2"));
        let in_scope = Some(("M", "step"));
        assert!(only_claim_helpers(&[helper_1, helper_2], &manifest));
        assert!(only_claim_helpers(&[helper_2], &manifest));
        assert!(!only_claim_helpers(&[helper_1, in_scope], &manifest));
        assert!(!only_claim_helpers(&[in_scope], &manifest));
        assert!(!only_claim_helpers(&[helper_1, None], &manifest));
        assert!(!only_claim_helpers(&[Some(("N", "helper_1"))], &manifest));
        assert!(!only_claim_helpers(&[], &manifest));
    }

    #[test]
    fn derived_list_preserves_occurrences_and_sentences_on_refused_flips() {
        let at = SentenceRef {
            module: "M".into(),
            index: 7,
        };
        let derived = DerivedFlips {
            families: 1,
            flips: vec![DerivedFlip {
                id: "flip--escape--StringEqual".into(),
                operator: "flip",
                atom: FlipAtom::Boolean {
                    head: "StringEqual".into(),
                },
                whole: true,
                sentences: vec![FlipSentence {
                    label: "m--escape".into(),
                    module: "M".into(),
                    at: Some(at.clone()),
                    item: Some("crate::escape".into()),
                    file: Some("src/lib.rs".into()),
                    line: Some(12),
                    occurrences: vec![std::ops::Range { start: 10, end: 20 }],
                }],
                edits: Vec::new(),
                status: FlipStatus::Refused {
                    reason: NOT_JUDGED.to_owned(),
                    next: Some(NEXT_NOT_JUDGED.to_owned()),
                    detail: "kink-flow read rule `m--escape` but could not slice its source text"
                        .into(),
                },
            }],
            not_generated: Vec::new(),
        };
        let obligations = DerivedList {
            entries: vec![DerivedEntry {
                id: "flip--escape--StringEqual".into(),
                operator: "flip".into(),
                text: "StringEqual".into(),
                atom: json!({"kind": "boolean", "head": "StringEqual"}),
                occurrences: Vec::new(),
                sentences: Some(vec![at.clone()]),
                judged: (),
            }],
            not_generated: Vec::new(),
            none: None,
        };
        let names = super::super::guards::GuardNames::empty();
        let list = derived_list(&derived, &names, &obligations);
        assert_eq!(list.entries.len(), 1);
        let entry = &list.entries[0];
        assert_eq!(entry.occurrences.len(), 1);
        assert_eq!(entry.occurrences[0].sentence, at);
        assert_eq!(entry.sentences, Some(vec![at]));
        match &entry.judged {
            kink_flow::flips::Judged::Refused { reason, detail, .. } => {
                assert_eq!(reason, "not-judged");
                assert!(detail.contains("could not slice its source text"));
            }
            other @ kink_flow::flips::Judged::Admitted { .. } => {
                panic!("expected Refused, got {other:?}")
            }
        }
    }

    #[test]
    fn lookup_rule_text_matches_module_and_prefers_sliced_text() {
        let texts = vec![
            ("OTHER".into(), "shared".into(), None),
            ("TARGET".into(), "shared".into(), None),
            (
                "TARGET".into(),
                "TARGET.shared".into(),
                Some("rule shared => 1".into()),
            ),
            ("ONLY_NONE".into(), "missing_span".into(), None),
        ];
        assert_eq!(
            lookup_rule_text(&texts, "TARGET", "shared").unwrap(),
            "rule shared => 1"
        );
        assert!(
            lookup_rule_text(&texts, "OTHER", "shared")
                .unwrap_err()
                .contains("could not slice its source text")
        );
        assert!(
            lookup_rule_text(&texts, "ABSENT", "shared")
                .unwrap_err()
                .contains("reads no rule labelled `shared`")
        );
        assert!(
            lookup_rule_text(&texts, "ONLY_NONE", "missing_span")
                .unwrap_err()
                .contains("could not slice its source text")
        );
    }
}
