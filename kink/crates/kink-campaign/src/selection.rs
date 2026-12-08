//! Coverage chooses test order only; it does not supply an oracle outcome.
//!
//! A mutant's tests run in two groups: first the tests whose baseline run's coverage witnesses an
//! edited site ([`coverage_selected`]), then the rest, each group in manifest order. No test is
//! ever left out (`deselected` is always empty), so, while no wall-clock bound fires, the order
//! decides only which killing test is found first under `FirstKill` and what the run costs, never
//! a status (a run near its time bound can time out in one order and finish in another: review
//! L2-1-tail-1 D2), in the no-Z3 profile and under Z3 with a solver bounded by resource units.
//! That premise is that each test's outcome does not depend on the tests run before it, which
//! k-rust's Execute promise gives without Z3, and under Z3 for a backend whose queries are
//! bounded by Z3 resource units (kink-native `BACKEND_OPTIONS`, the runner's default), whose
//! answers are functions of the query, the units and the Z3 build. Under a solver that the clock
//! bounds, an SMT query can time out, and the mutant's backend and the baseline's are reused for
//! every test in schedule order and keep a cache of satisfiability answers across requests
//! (k-rust `docs/compatibility.md`, Execute), so a test may get an answer after another test
//! warmed the cache where it times out when run first: the order can move a status between
//! `Killed`, `Unknown` and `Survived` (the warmed answer can make the test kill or agree, and
//! with no kill the fold reads `Survived` where the timeout reads `Unknown`; review L2-1-tail-1
//! D1). It never makes a false kill, since a kill is still a proved `Distinguish` (re-pin
//! L2-1-tail, review L2-1-1 D4; `tests/all/selection.rs`'s Theorem 2 assumes that no wall-clock
//! bound fires, and a Z3 query timeout is one).
//!
//! A run witnesses an edit when it could observe a difference the edit makes. What witnesses an
//! edit ([`CompiledEdit::between`], re-pin L2-1, findings D-01 and D-03):
//! - a rewrite rule edit confined to its right-hand side or `ensures`: a run that applied the
//!   rule (k-rust `applied`). The rule keeps its left-hand side, `requires` and attributes, so it
//!   is tried, matched and decided at every state as before, and only what it builds differs,
//!   which a run sees only where the step built a candidate of it;
//! - every other site-local rewrite rule edit (its `requires`, its left-hand side, an attribute,
//!   a deletion, or one whose edited form cannot be paired with it): a run that began to decide
//!   its condition (`matched`, which contains `applied`). Each changes whether the rule takes a
//!   step from a state its left-hand side matches, not only what the step builds:
//!   - an edit of the `requires` or the left-hand side changes the guard or the bindings it is
//!     decided under, so a run that matched the rule and refuted its old guard can take the
//!     edited rule's step;
//!   - an attribute edit keeps the left-hand side and the guard, and a deletion only takes the
//!     rule away. At a state where the guard was refuted, the rule takes no step and
//!     blocks no lower priority group wherever it is placed, or whether it exists, so the run is
//!     the same there; the runs that can observe the edit at a state the rule matched are those
//!     that applied it and those that left its guard undecided (which blocks the lower priority
//!     groups). k-rust's `matched` holds the rule whatever its guard's verdict, so it cannot
//!     tell an undecided guard from a refuted one, and `matched` is the smallest recorded
//!     superset of those runs;
//!   - an edit that pairs no one removed axiom with one added axiom is not shown to keep the
//!     left-hand side, so it is read as a left-hand side edit.
//!
//!   A widened left-hand side, or an attribute edit that raises the rule in its site's trial
//!   order (a higher priority, a removed `owise`), can also observe a state where the old rule
//!   was not tried or its match was left undecided, and a deletion, or an attribute edit that
//!   lowers the rule (a lower priority, an added `owise`), a state where its match was left
//!   undecided, since such a match blocks the lower priority groups of its site: k-rust's lists
//!   reach no left-hand side edit there, and an attribute edit or a deletion only through
//!   `offered`, which kink does not collect. Such a run is no witness, and runs after the
//!   witnesses;
//! - an equation edit confined to its `requires`, or to its `requires` and its right-hand side
//!   or `ensures`: a run that matched the equation; confined to its right-hand side or
//!   `ensures`: a run that applied it;
//! - every other edit selects every test (`global`, the fallback order): an equation edit of its
//!   left-hand side, of an attribute (priority, owise, concrete/symbolic, simplification, ...),
//!   of an `smt-lemma` axiom or of an equation that carries `owise`, `concrete` or `symbolic`
//!   (findings D-03: a set-aside instance with an empty `requires` is not counted); a removed or
//!   inserted equation; a changed declaration, claim, macro, syntax or rewrite order. An
//!   equation edit of its left-hand side is global because a changed pattern can match terms no
//!   baseline run tried, an application its coverage holds nothing of.
//!
//! An alias of a left-hand side (K's `P #as V`, which k-rust's compiler also writes for a subterm
//! of the left-hand side that the right-hand side builds again) is read as the pattern it names,
//! with `P` for `V` in the rest of the axiom ([`unaliased`]): the axiom has the same instances.
//! So an edit whose result reuses a subterm of the left-hand side, such as
//! `plus(s(M), N) => s(plus(s(M), N))` for `plus(s(M), N) => s(plus(M, N))`, is confined to its
//! result like any other, whatever its mutant then does (here it recurses without end).
//!
//! kink-flow's kill search reads the same classification ([`CompiledEdit::witness`]) over the
//! coverage its result records keep by baseline sentence, ordering each mutant's programs once it
//! compiles (`run_campaign_multi_ordered`). Its programs are ground, and it reads the edit as a
//! ground test witnesses it ([`CompiledEdit::for_ground_tests`]): the definedness claims kink
//! withdraws from the mutant (`total`, `functional`, `preserves-definedness`) are a change of
//! the declarations, which the claim-free side's edit reads as `global`, but no ground test can
//! tell the two definitions apart through them alone, so that edit is the author's patch, the
//! mutant as written against the baseline.
//!
//! k-rust's sets are no over-approximation of what can affect a result (a higher-priority rule
//! that failed to match is absent, though its failure lets the owise rule fire), so a test that
//! does not witness an edit may still kill it; it only runs later.

use std::collections::{BTreeMap, BTreeSet};

use k_rust::{
    backend::{ExecutionRole, execution_role},
    definition::AttributeKey,
    kore::{
        ast::{Attributes, Definition, Pattern, Sentence, Sort, Variable, VariableKind},
        walk,
    },
    names::KoreAttribute,
};
use kink_native::{
    ValidatedDefinition,
    coverage::{Authorship, RuleAuthors, TestCoverage},
};
use kink_patch::{SentenceRef, Withdrawal};
use serde_json::{Value, json};

/// The campaign's test scheduling policy.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum SelectionPolicy {
    #[default]
    None,
    Prioritize(Sel),
}

/// Coverage key and domain are fixed in this version.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Sel {
    pub coupled: Coupled,
}

/// Whether coverage of any edited site or every edited site comes first.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum Coupled {
    #[default]
    Union,
    AllSites,
}

impl SelectionPolicy {
    /// The exact manifest declaration; replay rebuilds scheduling from this input.
    #[must_use]
    pub fn value(self) -> Value {
        match self {
            Self::None => json!("none"),
            Self::Prioritize(selection) => json!({"prioritize": {
                "key": "compiled-rule-ids",
                "coupled": match selection.coupled {
                    Coupled::Union => "union",
                    Coupled::AllSites => "all-sites",
                },
                "coverage": kink_native::coverage::COVERAGE_DOMAIN,
            }}),
        }
    }
}

/// A compiled-side diff, computed for the actual side a test runs on.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompiledEdit {
    pub removed_rule_ids: BTreeSet<String>,
    pub global: bool,
    /// The removed ids a run witnesses by `matched` ([`TestCoverage::rule_ids`]): every removed
    /// rewrite rule id whose edit is not confined to its right-hand side or `ensures`, and every
    /// removed equation id whose edit changed its condition, alone or with its right-hand side or
    /// `ensures` (module doc). A run witnesses every other removed id by `applied`
    /// ([`TestCoverage::applied_ids`]). Empty when `global`.
    pub matched_ids: BTreeSet<String>,
    /// Removed compiled ids whose paired edited axiom changed its `requires` condition
    /// (`Change::Condition` or `Change::Both`), populated even when [`Self::global`] is true
    /// (for example `owise`-touching or `concrete`/`symbolic` `requires` edits, or condition edits
    /// alongside claim withdrawal). Used by search-order prioritization to interleave `applied`
    /// and `refuted` candidates on guard edits without ever skipping a test.
    pub condition_changed_ids: BTreeSet<String>,
}

impl CompiledEdit {
    /// Compares the baseline with a patched or claim-withdrawn side.
    ///
    /// Only removed and added axioms may differ, each changed equation paired one to one with
    /// its edited form by the baseline sentence behind it and changed only in its `requires`,
    /// right-hand side or `ensures` (module doc). Unparseable KORE, any other change, and
    /// additions without any removed identity select every test.
    #[must_use]
    pub fn between(baseline: &ValidatedDefinition, side: &ValidatedDefinition) -> Self {
        Self::between_with_authors(baseline, side, None)
    }

    /// [`Self::between`], reusing `baseline_authors` when already computed for `baseline`.
    #[must_use]
    pub fn between_with_authors(
        baseline: &ValidatedDefinition,
        side: &ValidatedDefinition,
        baseline_authors: Option<&RuleAuthors>,
    ) -> Self {
        let left = baseline.artifacts();
        let right = side.artifacts();
        let baseline_ids = left
            .sentence_provenance
            .keys()
            .cloned()
            .collect::<BTreeSet<_>>();
        let side_ids = right
            .sentence_provenance
            .keys()
            .cloned()
            .collect::<BTreeSet<_>>();
        let removed_rule_ids = baseline_ids
            .difference(&side_ids)
            .cloned()
            .collect::<BTreeSet<_>>();
        let added = side_ids
            .difference(&baseline_ids)
            .cloned()
            .collect::<BTreeSet<_>>();
        let unchanged_order = left
            .execution_rewrite_order
            .iter()
            .filter(|id| !removed_rule_ids.contains(*id))
            .eq(right
                .execution_rewrite_order
                .iter()
                .filter(|id| !added.contains(*id)));
        let preconditions = baseline.compile_options() == side.compile_options()
            && left.configuration_variables == right.configuration_variables
            && left.syntax_definition_kore == right.syntax_definition_kore
            && left.macros_kore == right.macros_kore
            && unchanged_order
            && !(removed_rule_ids.is_empty() && !added.is_empty());
        let mut condition_changed_ids = BTreeSet::new();
        let need_parsed = preconditions || (!removed_rule_ids.is_empty() && !added.is_empty());
        let local = if need_parsed
            && let (Ok(left_parsed), Ok(right_parsed)) =
                (baseline.parsed_definition(), side.parsed_definition())
        {
            let owned_baseline_authors;
            let baseline_authors = match baseline_authors {
                Some(authors) => authors,
                None => {
                    owned_baseline_authors = RuleAuthors::of(baseline);
                    &owned_baseline_authors
                }
            };
            let side_authors = RuleAuthors::of(side);
            let baseline_of = sentences_of(baseline_authors);
            let side_of = sentences_of(&side_authors);
            let (removed_axioms, added_axioms, other_identical) =
                collect_changed_axioms(&left_parsed, &right_parsed, &removed_rule_ids, &added);
            if !removed_axioms.is_empty() && !added_axioms.is_empty() {
                condition_changed_ids = condition_changed_from_axioms(
                    &removed_axioms,
                    &added_axioms,
                    &baseline_of,
                    &side_of,
                );
            }
            if preconditions
                && other_identical
                && removed_axioms.len() == removed_rule_ids.len()
                && added_axioms.len() == added.len()
            {
                site_local_from_axioms(
                    &removed_axioms,
                    &added_axioms,
                    &removed_rule_ids,
                    &added,
                    &baseline_of,
                    &side_of,
                )
            } else {
                None
            }
        } else {
            None
        };
        Self {
            removed_rule_ids,
            global: local.is_none(),
            matched_ids: local.unwrap_or_default(),
            condition_changed_ids,
        }
    }

    /// Which coverage predicate witnesses the removed id `id` (module doc): `matched` for an id of
    /// [`Self::matched_ids`] (a rewrite rule edit that is not confined to its right-hand side or
    /// `ensures`, an equation edit that changed its condition), `applied` for every other removed
    /// id (an edit confined to its right-hand side or `ensures`). Meaningful only when the edit is
    /// not [`Self::global`], which every run witnesses.
    #[must_use]
    pub fn witness(&self, id: &str) -> Witness {
        if self.matched_ids.contains(id) {
            Witness::Matched
        } else {
            Witness::Applied
        }
    }

    /// Whether `coverage` witnesses the removed id `id` (module doc).
    fn witnessed(&self, coverage: &TestCoverage, id: &str) -> bool {
        match self.witness(id) {
            Witness::Matched => coverage.rule_ids.contains(id),
            Witness::Applied => coverage.applied_ids.contains(id),
        }
    }
}

/// The trusted claims that state only that terms are defined: a symbol's `total` and
/// `functional` (each of its applications to defined arguments is defined) and a rule's
/// `preserves-definedness` (its right-hand side is defined wherever its left-hand side is).
/// Their withdrawal from a mutant ([`kink_patch::ClaimSupport::withdraw`]) adds no ground
/// witness of its edit through coverage ([`CompiledEdit::for_ground_tests`]).
pub const DEFINEDNESS_CLAIMS: [AttributeKey; 3] = [
    AttributeKey::Total,
    AttributeKey::Functional,
    AttributeKey::PreservesDefinedness,
];

/// Whether a ground test witnesses a mutant's edit as the mutant as written gives it, given the
/// keys of the claims kink withdrew from it (`withdrawn_keys`, [`kink_patch::Claim::key`]):
/// when every withdrawn claim is one of [`DEFINEDNESS_CLAIMS`]
/// ([`CompiledEdit::for_ground_tests`]). With no claim withdrawn the two sides are one
/// definition, and both readings are the same edit.
#[must_use]
pub fn ground_reading_is_as_written<'k>(withdrawn_keys: impl IntoIterator<Item = &'k str>) -> bool {
    withdrawn_keys
        .into_iter()
        .all(|key| DEFINEDNESS_CLAIMS.iter().any(|claim| claim.as_str() == key))
}

impl CompiledEdit {
    /// The edit as a ground test witnesses it, given the mutant as written (`as_written`, the
    /// author's patch applied) and the claims kink withdrew from it (`claims`) to build the
    /// claim-free side every test runs on: the edit of `as_written` against `baseline` when
    /// every withdrawn claim is one of [`DEFINEDNESS_CLAIMS`] ([`ground_reading_is_as_written`]),
    /// else `None`, and the claim-free side's own edit ([`Self::between`]) is read instead.
    ///
    /// A ground test witnesses an edit when its run under the baseline uses a sentence the
    /// mutant changes, so that its run can tell the two apart. Withdrawing a definedness claim
    /// changes no sentence a run uses; it only takes away an answer k-rust reads when it asks
    /// whether a term is defined. Take a ground test whose baseline coverage is complete and
    /// reaches no sentence the patch changes. Its run under the claim-free mutant applies the
    /// baseline's sentences to the same terms and decides the same ground conditions, since
    /// nothing it uses differs. Each application its equations evaluate is defined because it
    /// equals the value they compute, which needs no claim. An application they leave
    /// unevaluated in a step's result contradicts a `total` or `functional` claim, a
    /// contradicted claim, or leaves a function application in an end, which is no data, on
    /// either side.
    ///
    /// One case escapes coverage: an application in an operand that a short-circuit operator
    /// skipped in the baseline run (the right operand of `orElseBool` after `true`, say) was
    /// trusted defined by the claim and never evaluated, so the test's coverage holds none of
    /// its equations. Without the claim, k-rust's strict reading must establish its definedness,
    /// and can do so through an equation the patch edited: where that equation now leaves the
    /// application undefined, the claim-free mutant's step is undefined where the baseline's
    /// was not. That run is judged as any run is (the withdrawal makes the symbol partial, so
    /// where the mutant's short-circuit analysis flags the rule that read the operand, the run
    /// is excluded as `short-circuit-reading`), but its coverage reaches no edited sentence, and
    /// it is no witness. So the withdrawal adds no witness through coverage, and a test it lets
    /// reach an edit in this way runs after the witnesses. Witnesses only order the tests and
    /// name a cached killer; every test still runs, so no status depends on the reading.
    ///
    /// The other withdrawn claims are not read so: an `injective`, `smt-hook`, `smtlib` or
    /// `smt-lemma` withdrawal changes how a step or a solver query is decided. A deleted
    /// `simplification` lemma removes a sentence, and a run that used the lemma then evaluates the
    /// terms it rewrote by their equations, which can reach an edited one. For these the
    /// claim-free side's edit stays the reading, as for a symbolic test, whose run can hold an
    /// application no equation evaluates wherever a claimed symbol is applied.
    #[must_use]
    pub fn for_ground_tests(
        baseline: &ValidatedDefinition,
        as_written: &ValidatedDefinition,
        claims: &Withdrawal,
    ) -> Option<Self> {
        Self::for_ground_tests_with_authors(baseline, as_written, claims, None)
    }

    /// [`Self::for_ground_tests`], reusing `baseline_authors` when already computed for
    /// `baseline`.
    #[must_use]
    pub fn for_ground_tests_with_authors(
        baseline: &ValidatedDefinition,
        as_written: &ValidatedDefinition,
        claims: &Withdrawal,
        baseline_authors: Option<&RuleAuthors>,
    ) -> Option<Self> {
        ground_reading_is_as_written(claims.withdrawn.iter().map(|claim| claim.key.as_str()))
            .then(|| Self::between_with_authors(baseline, as_written, baseline_authors))
    }
}

/// The k-rust coverage predicate by which a run witnesses one removed id of a [`CompiledEdit`]
/// ([`CompiledEdit::witness`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Witness {
    /// The run began to decide a matched instance's condition (k-rust `matched`,
    /// [`TestCoverage::rule_ids`]).
    Matched,
    /// The run built a candidate of the axiom, defined or rolled back (k-rust `applied`,
    /// [`TestCoverage::applied_ids`]).
    Applied,
}

/// The regenerated per-mutant schedule. Prioritize has no deselected tests.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MutantSelection {
    pub policy: SelectionPolicy,
    pub order: Vec<String>,
    pub deselected: Vec<String>,
    pub global: bool,
    pub removed_rule_ids: BTreeSet<String>,
}

impl MutantSelection {
    /// The exact report value, with no policy duplicate.
    #[must_use]
    pub fn value(&self) -> Value {
        if self.policy == SelectionPolicy::None {
            return Value::Null;
        }
        json!({
            "order": self.order,
            "deselected": self.deselected,
            "global": self.global,
            "removed_rule_ids": self.removed_rule_ids,
        })
    }
}

/// Whether one test comes first. `site_groups` contains the baseline identities
/// authored by each edited site, intersected with this actual side's removed ids.
/// The caller handles the campaign-wide empty-selection fallback.
#[must_use]
pub fn coverage_selected(
    coverage: &TestCoverage,
    edit: &CompiledEdit,
    coupled: Coupled,
    site_groups: &[BTreeSet<String>],
) -> bool {
    if !coverage.complete || edit.global {
        return true;
    }
    match coupled {
        Coupled::Union => edit
            .removed_rule_ids
            .iter()
            .any(|id| edit.witnessed(coverage, id)),
        Coupled::AllSites => {
            !site_groups.is_empty()
                && site_groups
                    .iter()
                    .all(|ids| ids.iter().any(|id| edit.witnessed(coverage, id)))
        }
    }
}

/// One changed `UNIQUE_ID` axiom of `definition_kore`.
struct Changed {
    parameters: Vec<String>,
    pattern: Pattern,
    /// Its attributes without `UNIQUE_ID` and the origin attributes.
    attributes: Vec<Pattern>,
    rewrite: bool,
}

/// What changed between a removed axiom and its edited form.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Change {
    /// Only the `requires`.
    Condition,
    /// Only the right-hand side and `ensures`.
    Result,
    /// The `requires` and the right-hand side or `ensures`.
    Both,
    /// Anything else: a left-hand side, an attribute, a sort, the axiom's shape.
    Other,
}

/// The baseline sentences behind an id of one side, for pairing a removed axiom with its edited
/// form; `None` for an id with no baseline sentence.
fn sentences_of(authors: &RuleAuthors) -> impl Fn(&str) -> Option<BTreeSet<SentenceRef>> + '_ {
    move |id| match authors.get(id) {
        Some(Authorship::Sentences(sentences)) => Some(sentences.clone()),
        Some(Authorship::Unmapped(_)) | None => None,
    }
}

/// The removed ids a run witnesses by `matched` ([`CompiledEdit::matched_ids`]), when every
/// change between the two definitions is site-local (module doc); `None` when the edit must
/// select every test.
/// `baseline_author` and `side_author` give the baseline sentences behind a removed and an added
/// id, which pair each changed equation with its edited form.
#[cfg(test)]
fn site_local(
    left: &str,
    right: &str,
    removed: &BTreeSet<String>,
    added: &BTreeSet<String>,
    baseline_author: &dyn Fn(&str) -> Option<BTreeSet<SentenceRef>>,
    side_author: &dyn Fn(&str) -> Option<BTreeSet<SentenceRef>>,
) -> Option<BTreeSet<String>> {
    let (Ok(left), Ok(right)) = (
        k_rust::kore::parser::parse_definition(left),
        k_rust::kore::parser::parse_definition(right),
    ) else {
        return None;
    };
    site_local_parsed(&left, &right, removed, added, baseline_author, side_author)
}

/// Non-cloning [`site_local`] over pre-parsed KORE definitions.
#[cfg(test)]
fn site_local_parsed(
    left: &Definition,
    right: &Definition,
    removed: &BTreeSet<String>,
    added: &BTreeSet<String>,
    baseline_author: &dyn Fn(&str) -> Option<BTreeSet<SentenceRef>>,
    side_author: &dyn Fn(&str) -> Option<BTreeSet<SentenceRef>>,
) -> Option<BTreeSet<String>> {
    let (removed_axioms, added_axioms, other_identical) =
        collect_changed_axioms(left, right, removed, added);
    if !other_identical
        || removed_axioms.len() != removed.len()
        || added_axioms.len() != added.len()
    {
        return None;
    }
    site_local_from_axioms(
        &removed_axioms,
        &added_axioms,
        removed,
        added,
        baseline_author,
        side_author,
    )
}

/// Normalized view of a changed axiom for `condition_changed_from_axioms` only (leaving
/// `site_local_from_axioms` untouched): unwraps `emit_owise_equation`'s synthesized
/// `\and(\not(competitors), \and(requires, own_matches))` wrapper and ignores claim attributes
/// (`preserves-definedness`, `smt-lemma`) that `ClaimSupport::withdraw` strips on the claim-free
/// side.
#[derive(Eq, PartialEq)]
struct ConditionView {
    rewrite: bool,
    parameters: Vec<String>,
    attributes: Vec<Pattern>,
    rest: Pattern,
    condition: Pattern,
}

impl ConditionView {
    fn of(axiom: &Changed) -> Option<Self> {
        let attributes: Vec<Pattern> = axiom
            .attributes
            .iter()
            .filter(|attribute| {
                !named(attribute, KoreAttribute::PreservesDefinedness)
                    && !named(attribute, KoreAttribute::SmtLemma)
            })
            .cloned()
            .collect();
        let is_owise = !axiom.rewrite
            && axiom
                .attributes
                .iter()
                .any(|attribute| named(attribute, KoreAttribute::Owise));
        let pattern = if is_owise
            && let Pattern::Implies { sort, left, right } = &axiom.pattern
            && let Pattern::And { arguments, .. } = left.as_ref()
            && let [Pattern::Not { .. }, inner] = arguments.as_slice()
        {
            Pattern::Implies {
                sort: sort.clone(),
                left: Box::new(inner.clone()),
                right: right.clone(),
            }
        } else {
            axiom.pattern.clone()
        };
        let normalized = Changed {
            parameters: axiom.parameters.clone(),
            pattern,
            attributes: attributes.clone(),
            rewrite: axiom.rewrite,
        };
        let unaliased = unaliased(&normalized)?;
        let (condition, _result, rest) = parts(&unaliased)?;
        Some(Self {
            rewrite: normalized.rewrite,
            parameters: normalized.parameters,
            attributes,
            rest,
            condition: condition.clone(),
        })
    }

    fn same_skeleton(&self, other: &Self) -> bool {
        self.rewrite == other.rewrite
            && self.parameters == other.parameters
            && self.attributes == other.attributes
            && self.rest == other.rest
    }
}

/// Removed compiled ids whose paired edited axiom changed its `requires` condition
/// (`Change::Condition` or `Change::Both`), regardless of whether other parts of the definition
/// changed or whether the axiom carries `owise` / `concrete` / `symbolic` / withdrawn claim
/// attributes.
fn condition_changed_from_axioms(
    removed_axioms: &BTreeMap<String, Changed>,
    added_axioms: &BTreeMap<String, Changed>,
    baseline_author: &dyn Fn(&str) -> Option<BTreeSet<SentenceRef>>,
    side_author: &dyn Fn(&str) -> Option<BTreeSet<SentenceRef>>,
) -> BTreeSet<String> {
    let mut groups = BTreeMap::<BTreeSet<SentenceRef>, (Vec<&str>, Vec<&str>)>::new();
    for id in removed_axioms.keys() {
        if let Some(sentences) = baseline_author(id) {
            groups.entry(sentences).or_default().0.push(id.as_str());
        }
    }
    for id in added_axioms.keys() {
        if let Some(sentences) = side_author(id) {
            groups.entry(sentences).or_default().1.push(id.as_str());
        }
    }
    let mut out = BTreeSet::new();
    for (old, new) in groups.values() {
        if old.is_empty() || new.is_empty() {
            continue;
        }
        if let ([old_id], [new_id]) = (old.as_slice(), new.as_slice()) {
            if let (Some(old_v), Some(new_v)) = (
                ConditionView::of(&removed_axioms[*old_id]),
                ConditionView::of(&added_axioms[*new_id]),
            ) && old_v.same_skeleton(&new_v)
                && old_v.condition != new_v.condition
            {
                out.insert((*old_id).to_owned());
            }
        } else {
            // Cancel out 1-to-1 same-condition matches first so a pure RHS edit on a multi-axiom
            // rule (or a rule whose `requires`/RHS adds or removes lifted `:=K`/`#let`/`#fun`
            // lambda axioms sharing its `SentenceRef`) never cross-pairs branches.
            let old_views: Vec<(&str, Option<ConditionView>)> = old
                .iter()
                .map(|&id| (id, ConditionView::of(&removed_axioms[id])))
                .collect();
            let mut new_views: Vec<Option<ConditionView>> = new
                .iter()
                .map(|&id| ConditionView::of(&added_axioms[id]))
                .collect();
            let mut unmatched_old = Vec::new();
            for (old_id, old_v) in old_views {
                let Some(old_v) = old_v else {
                    continue;
                };
                if let Some(pos) = new_views.iter().position(|new_v| {
                    new_v
                        .as_ref()
                        .is_some_and(|nv| old_v.same_skeleton(nv) && old_v.condition == nv.condition)
                }) {
                    new_views[pos] = None;
                } else {
                    unmatched_old.push((old_id, old_v));
                }
            }
            for (old_id, old_v) in unmatched_old {
                if new_views.iter().flatten().any(|new_v| {
                    old_v.same_skeleton(new_v) && old_v.condition != new_v.condition
                }) {
                    out.insert(old_id.to_owned());
                }
            }
        }
    }
    out
}

fn site_local_from_axioms(
    removed_axioms: &BTreeMap<String, Changed>,
    added_axioms: &BTreeMap<String, Changed>,
    removed: &BTreeSet<String>,
    added: &BTreeSet<String>,
    baseline_author: &dyn Fn(&str) -> Option<BTreeSet<SentenceRef>>,
    side_author: &dyn Fn(&str) -> Option<BTreeSet<SentenceRef>>,
) -> Option<BTreeSet<String>> {
    let mut matched = BTreeSet::new();
    // The changed axioms of each baseline sentence set: (removed, added).
    let mut groups = BTreeMap::<BTreeSet<SentenceRef>, (Vec<&str>, Vec<&str>)>::new();
    for id in removed {
        if let Some(sentences) = baseline_author(id) {
            groups.entry(sentences).or_default().0.push(id);
        } else if removed_axioms[id.as_str()].rewrite {
            // A rewrite rule with no baseline sentence has no edited form to pair it with, so
            // its edit is not shown to be confined to its result.
            matched.insert(id.clone());
        } else {
            return None;
        }
    }
    for id in added {
        if let Some(sentences) = side_author(id) {
            groups.entry(sentences).or_default().1.push(id);
        } else if !added_axioms[id.as_str()].rewrite {
            return None;
        }
    }
    for (old, new) in groups.values() {
        let pair = match (old.as_slice(), new.as_slice()) {
            ([old], [new]) => Some((&removed_axioms[*old], &added_axioms[*new])),
            _ => None,
        };
        let equation = old
            .iter()
            .map(|id| &removed_axioms[*id])
            .chain(new.iter().map(|id| &added_axioms[*id]))
            .any(|axiom| !axiom.rewrite);
        if !equation {
            // A rewrite rule edit stays site-local whatever it changed. Only one paired with its
            // edited form and confined to its right-hand side or `ensures` is witnessed by
            // `applied`; every other (its `requires`, left-hand side or attributes, a deletion, an
            // edit that pairs no one removed axiom with one added axiom) changes whether the rule
            // takes a step from a state it matches, so it is witnessed by `matched` (module doc).
            let result_only = pair.is_some_and(|(old_axiom, new_axiom)| {
                change(old_axiom, new_axiom) == Change::Result
            });
            if !result_only {
                matched.extend(old.iter().map(|id| (*id).to_owned()));
            }
            continue;
        }
        let (old_axiom, new_axiom) = pair?;
        if !old_axiom.recorded_equation() || !new_axiom.recorded_equation() {
            return None;
        }
        match change(old_axiom, new_axiom) {
            Change::Result => {}
            Change::Condition | Change::Both if !old_axiom.sets_aside() => {
                matched.insert(old[0].to_owned());
            }
            Change::Condition | Change::Both | Change::Other => return None,
        }
    }
    Some(matched)
}

impl Changed {
    /// An equation that k-rust's coverage records and whose instances it decides like any other:
    /// not an `smt-lemma` axiom (no recording site) and not an `owise` equation (its condition
    /// is the negation of its competitors').
    fn recorded_equation(&self) -> bool {
        !self.rewrite
            && !self.attributes.iter().any(|attribute| {
                named(attribute, KoreAttribute::SmtLemma) || named(attribute, KoreAttribute::Owise)
            })
    }

    /// The equation carries `concrete` or `symbolic`: an instance it sets aside with an empty
    /// `requires` is neither decided nor counted (findings D-03).
    fn sets_aside(&self) -> bool {
        self.attributes.iter().any(|attribute| {
            named(attribute, KoreAttribute::Concrete) || named(attribute, KoreAttribute::Symbolic)
        })
    }
}

fn named(pattern: &Pattern, attribute: KoreAttribute) -> bool {
    matches!(pattern, Pattern::Application { symbol, .. } if symbol.name == attribute.as_str())
}

/// The condition, the result and the rest of an axiom: a rewrite rule
/// `\rewrites(\and(lhs, requires), right)`, a function equation
/// `\implies(\and(requires, matches), \equals(f(X...), \and(rhs, ensures)))`, and a direct
/// equation `\implies(requires, \equals(lhs, \and(rhs, ensures)))` (k-rust's emitter;
/// `requires` is `\top` or `\equals(.., true)`). `None` for any other shape.
fn parts(axiom: &Changed) -> Option<(&Pattern, &Pattern, Pattern)> {
    let placeholder = || Pattern::String("".into());
    match &axiom.pattern {
        Pattern::Rewrites { sort, left, right } if axiom.rewrite => match left.as_ref() {
            Pattern::And {
                sort: and_sort,
                arguments,
            } if arguments.len() == 2 => Some((
                &arguments[1],
                right.as_ref(),
                Pattern::Rewrites {
                    sort: sort.clone(),
                    left: Box::new(Pattern::And {
                        sort: and_sort.clone(),
                        arguments: vec![arguments[0].clone(), placeholder()],
                    }),
                    right: Box::new(placeholder()),
                },
            )),
            _ => None,
        },
        Pattern::Implies { sort, left, right } if !axiom.rewrite => {
            let Pattern::Equals {
                operand_sort,
                result_sort,
                left: head,
                right: result,
            } = right.as_ref()
            else {
                return None;
            };
            let (condition, condition_rest) = match left.as_ref() {
                Pattern::And {
                    sort: and_sort,
                    arguments,
                } if arguments.len() == 2 => (
                    &arguments[0],
                    Pattern::And {
                        sort: and_sort.clone(),
                        arguments: vec![placeholder(), arguments[1].clone()],
                    },
                ),
                condition @ (Pattern::Top { .. } | Pattern::Equals { .. }) => {
                    (condition, placeholder())
                }
                _ => return None,
            };
            Some((
                condition,
                result.as_ref(),
                Pattern::Implies {
                    sort: sort.clone(),
                    left: Box::new(condition_rest),
                    right: Box::new(Pattern::Equals {
                        operand_sort: operand_sort.clone(),
                        result_sort: result_sort.clone(),
                        left: head.clone(),
                        right: Box::new(placeholder()),
                    }),
                },
            ))
        }
        _ => None,
    }
}

fn change(old: &Changed, new: &Changed) -> Change {
    if old.rewrite != new.rewrite
        || old.parameters != new.parameters
        || old.attributes != new.attributes
    {
        return Change::Other;
    }
    let (Some(old), Some(new)) = (unaliased(old), unaliased(new)) else {
        return Change::Other;
    };
    let (Some((old_condition, old_result, old_rest)), Some((new_condition, new_result, new_rest))) =
        (parts(&old), parts(&new))
    else {
        return Change::Other;
    };
    if old_rest != new_rest {
        return Change::Other;
    }
    match (old_condition != new_condition, old_result != new_result) {
        (true, false) => Change::Condition,
        (false, true) => Change::Result,
        (true, true) => Change::Both,
        (false, false) => Change::Other,
    }
}

/// `axiom` with every alias of its left-hand side taken out ([`Change`]'s reading of an edit):
/// `None` when taking one out would capture a variable, which leaves the edit read as
/// [`Change::Other`].
///
/// An alias is a conjunction `\and{S}(P, V)` (or `\and{S}(V, P)`) of a pattern and an element
/// variable of the same sort at a position of the left-hand side (the term of a rewrite rule, the
/// patterns of a function equation's `\in` arguments, the left-hand side of a direct equation).
/// It is K's `P #as V`, and k-rust's compiler writes one for a subterm of the left-hand side that
/// the right-hand side builds again (`minimize_term_construction`): the edit of
/// `plus(s(M), N) => s(plus(M, N))` into `plus(s(M), N) => s(plus(s(M), N))` compiles to a
/// left-hand side `plus(s(M) #as _Gen0, N)`. In a term position the conjunction matches exactly
/// the terms `P` matches, under the same bindings of `P`'s variables, and binds `V` to the
/// matched term, which is `P`'s instance under those bindings. So the axiom with the alias
/// replaced by `P` and every other free occurrence of `V` by `P` has the same instances: it is
/// tried and matched at the same terms, its condition decided under the same bindings, and its
/// result built the same. An alias is an author's choice of names for the left-hand side, not a
/// change of it, and reading an edit through its aliases is what keeps a result-only edit
/// result-only when the edited result reuses a subterm of the left-hand side.
///
/// Each alias taken out is one with no alias inside `P`, so the substitution copies no alias and
/// each round takes one conjunction out of the left-hand side.
fn unaliased(axiom: &Changed) -> Option<Changed> {
    let mut pattern = axiom.pattern.clone();
    loop {
        let mut found = None;
        'roots: for root in matching_roots(&mut pattern, axiom.rewrite) {
            let mut work = vec![root];
            while let Some(node) = work.pop() {
                let hit = alias(node)
                    .filter(|(_, inner)| !contains_alias(inner))
                    .map(|(variable, inner)| (variable.clone(), inner.clone()));
                if let Some((variable, inner)) = hit {
                    *node = inner.clone();
                    found = Some((variable, inner));
                    break 'roots;
                }
                work.extend(children_mut(node));
            }
        }
        let Some((variable, inner)) = found else {
            return Some(Changed {
                parameters: axiom.parameters.clone(),
                pattern,
                attributes: axiom.attributes.clone(),
                rewrite: axiom.rewrite,
            });
        };
        pattern = pattern.substitute_free(&variable, &inner)?;
    }
}

/// The positions of an axiom's left-hand side ([`unaliased`]): the term of a rewrite rule
/// `\rewrites(\and(lhs, requires), right)`, the pattern of each `\in` argument of a function
/// equation `\implies(\and(requires, matches), ..)` (its conjuncts through `\and`), and the
/// left-hand side of a direct equation `\implies(requires, \equals(lhs, ..))`; none for another
/// shape, which [`parts`] reads as [`Change::Other`].
fn matching_roots(pattern: &mut Pattern, rewrite: bool) -> Vec<&mut Pattern> {
    match pattern {
        Pattern::Rewrites { left, .. } if rewrite => match left.as_mut() {
            Pattern::And { arguments, .. } if arguments.len() == 2 => {
                arguments.first_mut().into_iter().collect()
            }
            _ => Vec::new(),
        },
        Pattern::Implies { left, right, .. } if !rewrite => match left.as_mut() {
            Pattern::And { arguments, .. } if arguments.len() == 2 => {
                let mut roots = Vec::new();
                let mut work = vec![&mut arguments[1]];
                while let Some(conjunct) = work.pop() {
                    match conjunct {
                        Pattern::And { arguments, .. } => work.extend(arguments.iter_mut()),
                        Pattern::In { right, .. } => roots.push(right.as_mut()),
                        _ => {}
                    }
                }
                roots
            }
            _ => match right.as_mut() {
                Pattern::Equals { left, .. } => vec![left.as_mut()],
                _ => Vec::new(),
            },
        },
        _ => Vec::new(),
    }
}

/// The variable and the pattern of an alias `\and{S}(P, V)` or `\and{S}(V, P)` ([`unaliased`]),
/// `V` an element variable of sort `S`.
fn alias(pattern: &Pattern) -> Option<(&Variable, &Pattern)> {
    let Pattern::And { sort, arguments } = pattern else {
        return None;
    };
    let [first, second] = arguments.as_slice() else {
        return None;
    };
    fn variable<'p>(pattern: &'p Pattern, sort: &Sort) -> Option<&'p Variable> {
        match pattern {
            Pattern::Variable(variable)
                if variable.kind == VariableKind::Element && variable.sort == *sort =>
            {
                Some(variable)
            }
            _ => None,
        }
    }
    variable(second, sort)
        .map(|v| (v, first))
        .or_else(|| variable(first, sort).map(|v| (v, second)))
}

/// Whether `pattern` holds an alias ([`alias`]).
fn contains_alias(pattern: &Pattern) -> bool {
    let mut work = vec![pattern];
    while let Some(node) = work.pop() {
        if alias(node).is_some() {
            return true;
        }
        work.extend(walk::children(node));
    }
    false
}

/// The children of `pattern`, mutably, in [`walk::children`]'s order.
fn children_mut(pattern: &mut Pattern) -> Vec<&mut Pattern> {
    match pattern {
        Pattern::Application { arguments, .. }
        | Pattern::And { arguments, .. }
        | Pattern::Or { arguments, .. }
        | Pattern::AssociativeApplication { arguments, .. } => arguments.iter_mut().collect(),
        Pattern::Not { argument, .. }
        | Pattern::Next { argument, .. }
        | Pattern::Ceil { argument, .. }
        | Pattern::Floor { argument, .. } => vec![argument.as_mut()],
        Pattern::Implies { left, right, .. }
        | Pattern::Iff { left, right, .. }
        | Pattern::Rewrites { left, right, .. }
        | Pattern::Equals { left, right, .. }
        | Pattern::In { left, right, .. } => vec![left.as_mut(), right.as_mut()],
        Pattern::Exists { body, .. }
        | Pattern::Forall { body, .. }
        | Pattern::Mu { body, .. }
        | Pattern::Nu { body, .. } => vec![body.as_mut()],
        Pattern::String(_)
        | Pattern::Variable(_)
        | Pattern::Top { .. }
        | Pattern::Bottom { .. }
        | Pattern::DomainValue { .. } => Vec::new(),
    }
}

fn rule_identity(attributes: &Attributes) -> Option<&str> {
    attributes.0.iter().find_map(|attribute| match attribute {
        Pattern::Application { symbol, arguments }
            if symbol.name == KoreAttribute::UniqueId.as_str() =>
        {
            let [Pattern::String(id)] = arguments.as_slice() else {
                return None;
            };
            id.as_utf8().ok()
        }
        _ => None,
    })
}

/// Collects axioms whose ids are in `removed` / `added` without cloning the full ASTs, and
/// reports whether `left` and `right` are identical outside those axioms (and every changed id
/// named a unique axiom, never a claim or duplicate).
fn collect_changed_axioms(
    left: &Definition,
    right: &Definition,
    removed: &BTreeSet<String>,
    added: &BTreeSet<String>,
) -> (BTreeMap<String, Changed>, BTreeMap<String, Changed>, bool) {
    let mut other_identical =
        left.attributes == right.attributes && left.modules.len() == right.modules.len();
    let mut removed_axioms = BTreeMap::new();
    let mut added_axioms = BTreeMap::new();
    if other_identical {
        for (left_module, right_module) in left.modules.iter().zip(&right.modules) {
            if left_module.name != right_module.name
                || left_module.attributes != right_module.attributes
            {
                other_identical = false;
            }
            let (left_kept, left_clean) =
                collect_module_changed(&left_module.sentences, removed, &mut removed_axioms);
            let (right_kept, right_clean) =
                collect_module_changed(&right_module.sentences, added, &mut added_axioms);
            if !left_clean
                || !right_clean
                || left_kept.len() != right_kept.len()
                || !left_kept.into_iter().zip(right_kept).all(|(l, r)| l == r)
            {
                other_identical = false;
            }
        }
    } else {
        for module in &left.modules {
            let _ = collect_module_changed(&module.sentences, removed, &mut removed_axioms);
        }
        for module in &right.modules {
            let _ = collect_module_changed(&module.sentences, added, &mut added_axioms);
        }
    }
    (removed_axioms, added_axioms, other_identical)
}

/// Filters `sentences` into those not in `changed`, inserting matching axioms into `taken`;
/// returns `(kept, clean)` where `clean` is false if any changed id names a claim or appears twice.
fn collect_module_changed<'s>(
    sentences: &'s [Sentence],
    changed: &BTreeSet<String>,
    taken: &mut BTreeMap<String, Changed>,
) -> (Vec<&'s Sentence>, bool) {
    let mut kept = Vec::with_capacity(sentences.len());
    let mut clean = true;
    for sentence in sentences {
        let (attributes, axiom) = match sentence {
            Sentence::Axiom {
                parameters,
                pattern,
                attributes,
            } => (attributes, Some((parameters, pattern))),
            Sentence::Claim { attributes, .. } => (attributes, None),
            _ => {
                kept.push(sentence);
                continue;
            }
        };
        let Some(id) = rule_identity(attributes).filter(|id| changed.contains(*id)) else {
            kept.push(sentence);
            continue;
        };
        let Some((parameters, pattern)) = axiom else {
            clean = false;
            continue;
        };
        let entry = Changed {
            parameters: parameters.clone(),
            pattern: pattern.as_ref().clone(),
            attributes: attributes
                .0
                .iter()
                .filter(|attribute| {
                    !named(attribute, KoreAttribute::UniqueId)
                        && !KoreAttribute::ALL.iter().any(|origin| {
                            execution_role(*origin) == ExecutionRole::Origin
                                && named(attribute, *origin)
                        })
                })
                .cloned()
                .collect(),
            rewrite: matches!(pattern.as_ref(), Pattern::Rewrites { .. }),
        };
        if taken.insert(id.to_owned(), entry).is_some() {
            clean = false;
        }
    }
    (kept, clean)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn kore(body: &str) -> String {
        format!("[]\nmodule M\n{body}\nendmodule []")
    }

    const ID: &str = "UNIQUE'Unds'ID";

    /// A rewrite `a => <right> requires <requires>`.
    fn rewrite(id: &str, right: &str, requires: &str) -> String {
        format!(
            r#"axiom{{}} \rewrites{{S{{}}}}(\and{{S{{}}}}(a{{}}(), {requires}), {right}) [{ID}{{}}("{id}")]"#
        )
    }

    /// A function equation `f(X) = <right> requires <requires>` with the given attributes.
    fn equation(id: &str, right: &str, requires: &str, attributes: &str) -> String {
        format!(
            r#"axiom{{R}} \implies{{R}}(\and{{R}}({requires}, \in{{S{{}},R}}(X0:S{{}}, a{{}}())), \equals{{S{{}},R}}(f{{}}(X0:S{{}}), \and{{S{{}}}}({right}, \top{{S{{}}}}()))) [{ID}{{}}("{id}"){attributes}]"#
        )
    }

    fn ids(ids: &[&str]) -> BTreeSet<String> {
        ids.iter().map(|id| (*id).to_owned()).collect()
    }

    /// The removed axioms' condition ids for one removed and one added axiom of one sentence,
    /// or `None` when the edit is global.
    fn local(old: &str, new: &str) -> Option<BTreeSet<String>> {
        let one = |_: &str| Some(BTreeSet::from([SentenceRef::new("M", 0)]));
        site_local(
            &kore(old),
            &kore(new),
            &ids(&["old"]),
            &ids(&["new"]),
            &one,
            &one,
        )
    }

    const TOP: &str = r"\top{S{}}()";
    const COND: &str = r#"\equals{SortBool{},S{}}(c{}(), \dv{SortBool{}}("true"))"#;
    const ECOND: &str = r#"\equals{SortBool{},R}(c{}(), \dv{SortBool{}}("true"))"#;

    /// A ground test reads the mutant as written's edit exactly when every withdrawn claim is a
    /// definedness claim; any other withdrawn claim, alone or beside one, keeps the claim-free
    /// side's edit, since its withdrawal changes how a run is decided.
    #[test]
    fn only_definedness_withdrawals_read_the_mutant_as_written() {
        let definedness = ["total", "functional", "preserves-definedness"];
        for key in definedness {
            assert!(ground_reading_is_as_written([key]), "{key}");
        }
        assert!(ground_reading_is_as_written(definedness));
        assert!(ground_reading_is_as_written([]), "no claim withdrawn");
        for key in [
            "injective",
            "smt-hook",
            "smtlib",
            "smt-lemma",
            "simplification",
        ] {
            assert!(!ground_reading_is_as_written([key]), "{key}");
            assert!(
                !ground_reading_is_as_written(["total", key]),
                "total and {key}"
            );
            assert!(
                !ground_reading_is_as_written([key, "preserves-definedness"]),
                "{key} and preserves-definedness"
            );
        }
    }

    #[test]
    fn a_changed_rewrite_is_site_local_and_only_a_result_only_change_is_witnessed_by_applied() {
        assert_eq!(
            local(&rewrite("old", "b{}()", TOP), &rewrite("new", "c{}()", TOP)),
            Some(BTreeSet::new()),
            "right-hand side: applied"
        );
        assert_eq!(
            local(
                &rewrite("old", "b{}()", COND),
                &rewrite("new", &format!(r"\and{{S{{}}}}(b{{}}(), {COND})"), COND)
            ),
            Some(BTreeSet::new()),
            "ensures: applied"
        );
        // A left-hand side edit changes the bindings the guard is decided under, so a run that
        // matched the rule and refuted its guard can take the edited rule's step; an attribute
        // edit is observed where the guard was left undecided, which `matched` holds and
        // `applied` does not. Either is witnessed by `matched`, not `applied` alone.
        let lhs = rewrite("new", "b{}()", COND).replace(r"(a{}(), ", r"(d{}(), ");
        assert_eq!(
            local(&rewrite("old", "b{}()", COND), &lhs),
            Some(ids(&["old"])),
            "left-hand side: matched"
        );
        let lhs_and_requires = rewrite("new", "b{}()", TOP).replace(r"(a{}(), ", r"(d{}(), ");
        assert_eq!(
            local(&rewrite("old", "b{}()", COND), &lhs_and_requires),
            Some(ids(&["old"])),
            "left-hand side and requires: matched"
        );
        let attribute =
            rewrite("new", "b{}()", TOP).replace(r#"("new")]"#, r#"("new"), priority{}("40")]"#);
        assert_eq!(
            local(&rewrite("old", "b{}()", TOP), &attribute),
            Some(ids(&["old"])),
            "attribute: matched"
        );
        assert_eq!(
            local(
                &rewrite("old", "b{}()", TOP),
                &rewrite("new", "b{}()", COND)
            ),
            Some(ids(&["old"])),
            "requires: matched"
        );
        // Re-pin L2-1-tail (review L2-1-1, D3): the requires and the right-hand side both
        // changed is witnessed by matched, as for an equation.
        assert_eq!(
            local(
                &rewrite("old", "b{}()", TOP),
                &rewrite("new", "c{}()", COND)
            ),
            Some(ids(&["old"])),
            "both: matched"
        );
        let declaration = kore(&rewrite("new", "c{}()", TOP))
            .replace("module M", "module M\nsymbol z{}(): S{} []");
        let one = |_: &str| Some(BTreeSet::from([SentenceRef::new("M", 0)]));
        let none = |_: &str| None;
        let old = kore(&rewrite("old", "b{}()", TOP));
        let (removed, added) = (ids(&["old"]), ids(&["new"]));
        assert_eq!(
            site_local(&old, &declaration, &removed, &added, &one, &one),
            None
        );
        assert_eq!(
            site_local("malformed", &old, &removed, &added, &one, &one),
            None
        );
        // An inserted rewrite rule beside a removed one stays site-local, as before L2-1; the
        // removed one has no edited form to pair it with, so `matched` witnesses it.
        assert_eq!(
            site_local(
                &old,
                &kore(&rewrite("new", "c{}()", TOP)),
                &removed,
                &added,
                &one,
                &none
            ),
            Some(ids(&["old"]))
        );
        // A deleted rewrite rule: a run that left its guard undecided loses the group that
        // blocked the lower ones, so `matched` witnesses it too.
        assert_eq!(
            site_local(&old, &kore(""), &removed, &BTreeSet::new(), &one, &one),
            Some(ids(&["old"])),
            "deletion: matched"
        );
        // A removed rewrite rule with no baseline sentence is not paired, so `matched`.
        assert_eq!(
            site_local(
                &old,
                &kore(&rewrite("new", "c{}()", TOP)),
                &removed,
                &added,
                &none,
                &none
            ),
            Some(ids(&["old"])),
            "no baseline sentence: matched"
        );
    }

    /// An alias of the left-hand side (K's `#as`, which k-rust's compiler writes for a subterm of
    /// the left-hand side that the right-hand side builds again) names the pattern it stands for:
    /// `f(s(M)) = s(f(M))` edited into `f(s(M)) = s(f(s(M)))` compiles to
    /// `f(s(M) #as G) = s(f(G))`, which has the same left-hand side and only another result, so it
    /// is witnessed by `applied`, as a rewrite rule edit of that shape is. An alias around another
    /// pattern is still a left-hand side edit (global for an equation, `matched` for a rewrite
    /// rule), and so is a variable aliased to two different patterns.
    #[test]
    fn an_alias_of_the_left_hand_side_is_no_edit_of_it() {
        let eq = |id: &str, pattern: &str, right: &str| {
            format!(
                r#"axiom{{R}} \implies{{R}}(\and{{R}}(\top{{R}}(), \and{{R}}(\in{{S{{}},R}}(X0:S{{}}, {pattern}), \top{{R}}())), \equals{{S{{}},R}}(f{{}}(X0:S{{}}), \and{{S{{}}}}({right}, \top{{S{{}}}}()))) [{ID}{{}}("{id}")]"#
            )
        };
        let rw = |id: &str, pattern: &str, right: &str| {
            format!(
                r#"axiom{{}} \rewrites{{S{{}}}}(\and{{S{{}}}}({pattern}, {TOP}), {right}) [{ID}{{}}("{id}")]"#
            )
        };
        let (m, g) = ("M:S{}", "G:S{}");
        let succ = |x: &str| format!("s{{}}({x})");
        let f = |x: &str| format!("f{{}}({x})");
        let alias = |p: &str, v: &str| format!(r"\and{{S{{}}}}({p}, {v})");
        let old = eq("old", &succ(m), &succ(&f(m)));
        assert_eq!(
            local(&old, &eq("new", &alias(&succ(m), g), &succ(&f(g)))),
            Some(BTreeSet::new()),
            "an aliased subterm the result reuses: applied"
        );
        assert_eq!(
            local(&old, &eq("new", &alias(&succ(m), g), &succ(&f(m)))),
            None,
            "an alias that changes nothing else leaves the axioms equal, which no edit pairs"
        );
        assert_eq!(
            local(
                &eq("old", &alias(&succ(m), g), &f(g)),
                &eq("new", &alias(&succ(m), g), &succ(&f(g)))
            ),
            Some(BTreeSet::new()),
            "an alias on both sides: applied"
        );
        assert_eq!(
            local(&old, &eq("new", &alias(&succ(&succ(m)), g), &succ(&f(g)))),
            None,
            "an alias of another pattern: a left-hand side edit, global"
        );
        assert_eq!(
            local(
                &old,
                &eq(
                    "new",
                    &alias(&succ(&alias(m, "H:S{}")), g),
                    &succ(&f(&format!("p{{}}(H:S{{}}, {g})")))
                )
            ),
            Some(BTreeSet::new()),
            "nested aliases: applied"
        );
        let old = rw("old", &succ(m), &succ(&f(m)));
        assert_eq!(
            local(&old, &rw("new", &alias(&succ(m), g), &succ(&f(g)))),
            Some(BTreeSet::new()),
            "a rewrite rule's aliased subterm the result reuses: applied"
        );
        assert_eq!(
            local(&old, &rw("new", &alias(&succ(&succ(m)), g), &succ(&f(g)))),
            Some(ids(&["old"])),
            "a rewrite rule's alias of another pattern: matched"
        );
    }

    #[test]
    fn an_equation_edit_is_site_local_only_in_its_requires_right_hand_side_or_ensures() {
        let top = r"\top{R}()";
        assert_eq!(
            local(
                &equation("old", "b{}()", top, ""),
                &equation("new", "c{}()", top, "")
            ),
            Some(BTreeSet::new()),
            "right-hand side: applied"
        );
        assert_eq!(
            local(
                &equation("old", "b{}()", top, ""),
                &equation("new", "b{}()", ECOND, "")
            ),
            Some(ids(&["old"])),
            "requires: matched"
        );
        assert_eq!(
            local(
                &equation("old", "b{}()", top, ""),
                &equation("new", "c{}()", ECOND, "")
            ),
            Some(ids(&["old"])),
            "both: matched"
        );
        let lhs = equation("new", "b{}()", top, "").replace(r"a{}()), \equals", r"d{}()), \equals");
        assert_eq!(
            local(&equation("old", "b{}()", top, ""), &lhs),
            None,
            "left-hand side"
        );
        assert_eq!(
            local(
                &equation("old", "b{}()", top, ""),
                &equation("new", "b{}()", top, r#", priority{}("40")"#)
            ),
            None,
            "attribute"
        );
        for attribute in [r#", concrete{}()"#, r#", symbolic{}()"#] {
            assert_eq!(
                local(
                    &equation("old", "b{}()", top, attribute),
                    &equation("new", "b{}()", ECOND, attribute)
                ),
                None,
                "requires of a set-aside equation"
            );
            assert_eq!(
                local(
                    &equation("old", "b{}()", top, attribute),
                    &equation("new", "c{}()", top, attribute)
                ),
                Some(BTreeSet::new()),
                "right-hand side of a set-aside equation"
            );
        }
        let one = |_: &str| Some(BTreeSet::from([SentenceRef::new("M", 0)]));
        let none = |_: &str| None;
        assert_eq!(
            site_local(
                &kore(&equation("old", "b{}()", top, "")),
                &kore(&equation("new", "c{}()", top, "")),
                &ids(&["old"]),
                &ids(&["new"]),
                &one,
                &none
            ),
            None,
            "an equation without a baseline author (inserted)"
        );
        for attribute in [r#", smt-lemma{}()"#, r#", owise{}()"#] {
            assert_eq!(
                local(
                    &equation("old", "b{}()", top, attribute),
                    &equation("new", "c{}()", top, attribute)
                ),
                None,
                "{attribute}"
            );
        }
    }

    #[test]
    fn condition_changed_detects_requires_edits_even_when_global() {
        let top = r"\top{R}()";
        let cond2 = r"\equals{SortS{}, R}(a{}(), c{}())";
        let one = |_: &str| Some(BTreeSet::from([SentenceRef::new("M", 0)]));
        let check = |left_ax: &str, right_ax: &str, rem: &[&str], add: &[&str]| {
            let left = k_rust::kore::parser::parse_definition(&kore(left_ax)).unwrap();
            let right = k_rust::kore::parser::parse_definition(&kore(right_ax)).unwrap();
            let rem_set = ids(rem);
            let add_set = ids(add);
            let (removed, added, _) = collect_changed_axioms(&left, &right, &rem_set, &add_set);
            condition_changed_from_axioms(&removed, &added, &one, &one)
        };
        let owise_equation = |id: &str, competitors: &str, rhs: &str, req: &str| {
            format!(
                r#"axiom {{R}} \implies{{R}}(\and{{R}}(\not{{R}}({competitors}), \and{{R}}({req}, \in{{SortS{{}}, R}}(X:SortS{{}}, a{{}}()))), \equals{{SortS{{}}, R}}(f{{}}(X:SortS{{}}), \and{{SortS{{}}}}({rhs}, \top{{SortS{{}}}}()))) [UNIQUE'Unds'ID{{}}("{id}"), owise{{}}()]"#
            )
        };
        // Real `emit_owise_equation` KORE shape: editing `requires` IS detected.
        assert_eq!(
            check(
                &owise_equation("old", r"\bottom{R}()", "b{}()", top),
                &owise_equation("new", r"\bottom{R}()", "b{}()", ECOND),
                &["old"],
                &["new"],
            ),
            ids(&["old"]),
            "owise requires edit"
        );
        // Real `emit_owise_equation` KORE shape: competitor change + RHS edit with unchanged
        // `requires` is NOT falsely flagged as a condition edit.
        assert_eq!(
            check(
                &owise_equation("old", r"\bottom{R}()", "b{}()", top),
                &owise_equation("new", ECOND, "c{}()", top),
                &["old"],
                &["new"],
            ),
            BTreeSet::new(),
            "owise competitor + RHS edit without requires edit"
        );
        // `owise` rewrite rule (`\rewrites(\and(lhs, requires), rhs) [owise{}()]`): no `\not`
        // wrapper, editing `requires` IS detected and pure RHS is NOT.
        let owise_rewrite = |id: &str, rhs: &str, req: &str| {
            rewrite(id, rhs, req).replacen(']', ", owise{}()]", 1)
        };
        assert_eq!(
            check(
                &owise_rewrite("old", "b{}()", r"\top{SortS{}}()"),
                &owise_rewrite("new", "b{}()", COND),
                &["old"],
                &["new"],
            ),
            ids(&["old"]),
            "owise rewrite requires edit"
        );
        assert_eq!(
            check(
                &owise_rewrite("old", "b{}()", r"\top{SortS{}}()"),
                &owise_rewrite("new", "c{}()", r"\top{SortS{}}()"),
                &["old"],
                &["new"],
            ),
            BTreeSet::new(),
            "owise rewrite pure RHS edit"
        );
        // `concrete` `requires` edit is global for `site_local`, yet detected as a condition edit.
        assert_eq!(
            check(
                &equation("old", "b{}()", top, r#", concrete{}()"#),
                &equation("new", "b{}()", ECOND, r#", concrete{}()"#),
                &["old"],
                &["new"],
            ),
            ids(&["old"]),
            "concrete requires edit"
        );
        // Claim withdrawal stripping `preserves-definedness` / `smt-lemma` alongside a `requires`
        // edit still detects the condition edit.
        for stripped in [r#", preserves-definedness{}()"#, r#", smt-lemma{}()"#] {
            assert_eq!(
                check(
                    &equation("old", "b{}()", top, stripped),
                    &equation("new", "b{}()", ECOND, ""),
                    &["old"],
                    &["new"],
                ),
                ids(&["old"]),
                "requires edit with stripped {stripped}"
            );
        }
        // Multi-axiom rule expansion: pure RHS edit across branches with distinct conditions does
        // NOT cross-pair, whereas editing one branch's condition detects only that branch.
        let multi_old = format!(
            "{}\n{}",
            equation("old1", "b{}()", ECOND, ""),
            equation("old2", "b{}()", cond2, "")
        );
        let multi_rhs = format!(
            "{}\n{}",
            equation("new1", "c{}()", ECOND, ""),
            equation("new2", "c{}()", cond2, "")
        );
        assert_eq!(
            check(&multi_old, &multi_rhs, &["old1", "old2"], &["new1", "new2"]),
            BTreeSet::new(),
            "multi-axiom pure RHS edit"
        );
        let multi_cond = format!(
            "{}\n{}",
            equation("new1", "b{}()", top, ""),
            equation("new2", "b{}()", cond2, "")
        );
        assert_eq!(
            check(&multi_old, &multi_cond, &["old1", "old2"], &["new1", "new2"]),
            ids(&["old1"]),
            "multi-axiom single-branch requires edit"
        );
        // Unequal axiom counts (`old.len() != new.len()`, e.g. `:=K`/`#let`/`#fun` lifted lambda
        // axioms sharing the rule's `SentenceRef`): removing a lifted lambda via a `requires` edit
        // detects the main rule, whereas removing a lifted lambda via a pure RHS edit does NOT.
        let lifted = equation("lambda", "b{}()", top, "").replace("f{}(", "g{}( ");
        let with_lifted_old = format!("{}\n{}", equation("old", "b{}()", ECOND, ""), lifted);
        assert_eq!(
            check(
                &with_lifted_old,
                &equation("new", "b{}()", top, ""),
                &["old", "lambda"],
                &["new"],
            ),
            ids(&["old"]),
            "requires edit removing lifted lambda (old.len() != new.len())"
        );
        assert_eq!(
            check(
                &with_lifted_old,
                &equation("new", "c{}()", ECOND, ""),
                &["old", "lambda"],
                &["new"],
            ),
            BTreeSet::new(),
            "pure RHS edit removing lifted lambda (old.len() != new.len())"
        );
        // Pure RHS edit and pure deletion are NOT condition changes.
        assert_eq!(
            check(
                &equation("old", "b{}()", top, ""),
                &equation("new", "c{}()", top, ""),
                &["old"],
                &["new"],
            ),
            BTreeSet::new(),
            "pure RHS"
        );
        assert_eq!(
            check(&equation("old", "b{}()", top, ""), "", &["old"], &[]),
            BTreeSet::new(),
            "pure deletion"
        );
    }
}
