//! Coverage chooses test order, and, through [`PrunePlan`] alone, proves that a program agrees.
//! The order part supplies no oracle outcome: everything below up to [`PrunePlan`] is about order.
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
//!
//! Agreement pruning ([`PrunePlan`]) is the one place where coverage decides an outcome: a pruned
//! program is folded as `Agree` without running the mutant. It does not read the sets above as a
//! witness of the edit. It reads k-rust's `matched` with `tie_matched` (the matches made in
//! speculative same-priority checks and SMT summaries), and it is eligible only for edits under
//! which a rule the run never matched cannot take a step the baseline did not take: an edit
//! confined to a `requires`, a right-hand side or an `ensures`, a deletion, or an `owise` sibling
//! whose only change is the premise its edited competitors induce. It refuses every left-hand side
//! edit (which could match where the old rule did not), every attribute edit (which could move the
//! rule in its site's trial order, where an undecided match blocks lower priority groups and
//! `offered` is not collected), every added rule, and every mutant that withdraws a claim: a
//! run's `definedness_trusted` names only the definedness claims an instrumented reader noted, so
//! it cannot show that the run relied on none of them.

use std::collections::{BTreeMap, BTreeSet};

use k_rust::{
    backend::{ExecutionRole, execution_role},
    definition::AttributeKey,
    k_rust_backend::{
        definition::BackendDefinition,
        rule::{RewriteRule, TermIndex},
    },
    kore::{
        ast::{Attributes, Definition, Pattern, Sentence, Sort, Variable, VariableKind},
        walk,
    },
    names::KoreAttribute,
};
use kink_native::{
    ValidatedDefinition,
    coverage::{Authorship, RuleAuthors, TestCoverage},
    data::{DataFacts, FreezerReadings, Freezers},
    exclusion::DefinitionExclusions,
};
use kink_patch::{SentenceOrigin, SentenceRef, Withdrawal};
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

fn changed_from_axiom(
    parameters: &[String],
    pattern: &Pattern,
    attributes: &Attributes,
) -> Changed {
    Changed {
        parameters: parameters.to_vec(),
        pattern: pattern.clone(),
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
        rewrite: matches!(pattern, Pattern::Rewrites { .. }),
    }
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
        let entry = changed_from_axiom(parameters, pattern, attributes);
        if taken.insert(id.to_owned(), entry).is_some() {
            clean = false;
        }
    }
    (kept, clean)
}

/// Sound per-program agreement-pruning plan for a compiled and admitted mutant.
///
/// When [`Self::Eligible`] is returned, any comparable ground baseline program `P` whose baseline
/// run was complete, had no ticket (`!has_ticket`), had no open observation horizon, recorded
/// complete `tie_matched` (with no unmapped tie ids) and `definedness_trusted` telemetry, and
/// satisfies `(P.matches ∪ P.tie_matched) ∩ dirty_sentences == ∅` executes the exact same rewrite
/// and equation trace on the mutant and must agree. An eligible mutant withdraws no claim, so it
/// runs on the baseline's definedness facts.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PrunePlan {
    Eligible {
        /// Baseline sentences that a prunable program must not have matched or tie-matched:
        /// edited/deleted sentences, rules whose `preserves-definedness` was withdrawn,
        /// rewrite rules whose load-time definedness discharge changed, and rewrite rules newly
        /// flagged by `DefinitionExclusions` short-circuit analysis.
        dirty_sentences: BTreeSet<SentenceRef>,
        /// KORE symbol names whose `total`/`functional` claims were withdrawn (or that dropped
        /// out of `data_heads` on the mutant). Always empty while [`Self::of`] refuses every
        /// mutant that withdraws a claim (C2); [`Self::prunes`] still reads it against
        /// `definedness_trusted`, for a plan built by hand.
        withdrawn_symbols: BTreeSet<String>,
    },
    /// Pruning is disabled for this mutant (fallback: run all candidates normally), for the
    /// reason given: the first gate of [`Self::of`] the mutant failed.
    Ineligible(&'static str),
}

impl Default for PrunePlan {
    fn default() -> Self {
        Self::Ineligible("no plan was computed")
    }
}

impl PrunePlan {
    /// Whether this mutant is eligible for per-program agreement pruning.
    #[must_use]
    pub fn is_eligible(&self) -> bool {
        matches!(self, Self::Eligible { .. })
    }

    /// Whether a baseline program with the given coverage metadata is provably unaffected by this
    /// mutant and may be pruned as `Agree` without executing the mutant.
    #[must_use]
    pub fn prunes(
        &self,
        matches: &BTreeSet<(String, u64)>,
        tie_matched: Option<&BTreeSet<(String, u64)>>,
        tie_matched_unmapped: bool,
        definedness_trusted: Option<&BTreeSet<String>>,
        has_short_circuit_readings: bool,
    ) -> bool {
        let Self::Eligible {
            dirty_sentences,
            withdrawn_symbols,
        } = self
        else {
            return false;
        };
        let (Some(tie_matched), Some(definedness_trusted)) = (tie_matched, definedness_trusted)
        else {
            return false;
        };
        if tie_matched_unmapped || has_short_circuit_readings {
            return false;
        }
        let dirty_hit = dirty_sentences.iter().any(|r| {
            let key = (r.module.clone(), u64::from(r.index));
            matches.contains(&key) || tie_matched.contains(&key)
        });
        if dirty_hit {
            return false;
        }
        withdrawn_symbols.is_disjoint(definedness_trusted)
    }

    /// Computes a sound agreement-pruning plan for a compiled and admitted mutant.
    ///
    /// Fails closed to [`Self::Ineligible`] whenever any structural, edit-shape, claim-withdrawal,
    /// load-analysis, pre-`matched` monotonicity, or exclusion precondition is not provably met.
    #[allow(clippy::too_many_arguments)]
    #[must_use]
    pub fn of(
        baseline: &ValidatedDefinition,
        as_written: &ValidatedDefinition,
        claim_free: &ValidatedDefinition,
        baseline_authors: &RuleAuthors,
        baseline_def: &BackendDefinition,
        mutant_def: &BackendDefinition,
        baseline_exclusions: &DefinitionExclusions,
        mutant_exclusions: &DefinitionExclusions,
        baseline_freezers: &Freezers,
        mutant_freezers: &Freezers,
        baseline_data: &DataFacts,
        mutant_data: &DataFacts,
        claims: &Withdrawal,
        has_observation: bool,
    ) -> Self {
        // 1. Claims gate: only definedness claims (`total`, `functional`, `preserves-definedness`)
        //    may be withdrawn. Non-definedness withdrawals (`injective`, `smt-hook`, `smtlib`,
        //    `smt-lemma`, `simplification`) alter semantics outside recorded rule coverage.
        if !ground_reading_is_as_written(claims.withdrawn.iter().map(|c| c.key.as_str())) {
            return Self::Ineligible("a claim other than a definedness claim is withdrawn");
        }
        // Fail closed on every withdrawn claim (C2). A run records the `total` and `functional`
        // claims it relies on (`definedness_trusted`) only where a reader notes them, and the
        // readers of a symbol's definedness are not all instrumented, nor are the load-time facts
        // derived from it; so no recorded run can show that it relied on no withdrawn claim. A
        // mutant that withdraws none runs on the baseline's claims, and its plan needs no such
        // record. Making the record complete by construction is filed (AGREEPRUNE2, C2 (a)).
        if !claims.withdrawn.is_empty() {
            return Self::Ineligible("the mutant withdraws a claim");
        }

        // 2. Definition & load-time analysis gate (exhaustive diff of all exclusions, load-time
        //    caches, lazy catalogs, symbol signatures, and symbol attributes).
        if !baseline_exclusions.monotone_for_prune(mutant_exclusions)
            || !mutant_def.load_record_clean()
        {
            return Self::Ineligible("the load-time analysis differs");
        }
        let Some(mut withdrawn_symbols) = baseline_def.load_analysis_diff(mutant_def) else {
            return Self::Ineligible("the load-time analysis differs");
        };

        // 3. Strict edit classification (`baseline` vs `as_written`) and claim-free pipeline parity.
        let left = baseline.artifacts();
        let right = as_written.artifacts();
        let cf_art = claim_free.artifacts();
        if baseline.compile_options() != claim_free.compile_options()
            || left.configuration_variables != cf_art.configuration_variables
            || !syntax_kore_matches_modulo_definedness(
                &left.syntax_definition_kore,
                &cf_art.syntax_definition_kore,
            )
            || left.macros_kore != cf_art.macros_kore
        {
            return Self::Ineligible(
                "the edit is not a requires, right-hand side or ensures edit of a rule",
            );
        }
        let baseline_ids: BTreeSet<String> = left.sentence_provenance.keys().cloned().collect();
        let side_ids: BTreeSet<String> = right.sentence_provenance.keys().cloned().collect();
        let removed: BTreeSet<String> = baseline_ids.difference(&side_ids).cloned().collect();
        let added: BTreeSet<String> = side_ids.difference(&baseline_ids).cloned().collect();
        let unchanged_order = left
            .execution_rewrite_order
            .iter()
            .filter(|id| !removed.contains(*id))
            .eq(right
                .execution_rewrite_order
                .iter()
                .filter(|id| !added.contains(*id)));
        let preconditions = baseline.compile_options() == as_written.compile_options()
            && left.configuration_variables == right.configuration_variables
            && left.syntax_definition_kore == right.syntax_definition_kore
            && left.macros_kore == right.macros_kore
            && unchanged_order
            && !(removed.is_empty() && !added.is_empty());

        let (Ok(left_parsed), Ok(right_parsed)) =
            (baseline.parsed_definition(), as_written.parsed_definition())
        else {
            return Self::Ineligible(
                "the edit is not a requires, right-hand side or ensures edit of a rule",
            );
        };
        let side_authors = RuleAuthors::of(as_written);
        let baseline_of = sentences_of(baseline_authors);
        let side_of = sentences_of(&side_authors);
        let Some(kore_analysis) = analyze_prune_kore(
            &left_parsed,
            &right_parsed,
            &removed,
            &added,
            preconditions,
            &baseline_of,
            &side_of,
        ) else {
            return Self::Ineligible(
                "the edit is not a requires, right-hand side or ensures edit of a rule",
            );
        };

        // 4. Verify backend-level invariants on paired edits, deleted equations, and induced owise
        //    siblings directly on `baseline_def` vs `mutant_def`.
        let mutant_authors = RuleAuthors::of(claim_free);
        let base_rules = index_backend_rules(baseline_def);
        let mut_rules = index_backend_rules(mutant_def);
        // Every removed id must be a rule of the baseline backend's rewrite or function theory:
        // a run's `matched` and `tie_matched` record only consultations of those rules, so a
        // removed axiom the backend holds anywhere else could change a run that records nothing
        // of it.
        if removed.iter().any(|id| !base_rules.contains_key(id.as_str())) {
            return Self::Ineligible("the backend rules do not pair one to one in their buckets");
        }

        // Map claim-free mutant SentenceRef sets -> unique_ids (fallback when claim stripping
        // regenerated an edited rule's UNIQUE_ID).
        let mut cf_by_sentences = BTreeMap::<BTreeSet<SentenceRef>, Vec<&str>>::new();
        for id in claim_free.artifacts().sentence_provenance.keys() {
            if let Some(Authorship::Sentences(refs)) = mutant_authors.get(id)
                && !refs.is_empty()
            {
                cf_by_sentences
                    .entry(refs.clone())
                    .or_default()
                    .push(id.as_str());
            }
        }
        let lookup_mutant_rule =
            |new_id: &str, sentences: &BTreeSet<SentenceRef>| -> Option<&RewriteRule> {
                if let Some(rules) = mut_rules.get(new_id) {
                    return (rules.len() == 1).then(|| rules[0]);
                }
                let cf_ids = cf_by_sentences.get(sentences)?;
                if cf_ids.len() != 1 {
                    return None;
                }
                let rules = mut_rules.get(cf_ids[0])?;
                (rules.len() == 1).then(|| rules[0])
            };

        let mut dirty_sentences = kore_analysis.dirty_sentences;
        let mut paired_old_to_mut_id = BTreeMap::<&str, &str>::new();
        let mut paired_mut_ids = BTreeSet::<&str>::new();

        // Lazy claim-free KORE lookup, only needed if a `paired_edits` rule has a compiler `#as`
        // alias diff on its LHS AND `claim_free` differs from `as_written` (claims were withdrawn).
        let mut cf_axioms_cache: Option<BTreeMap<String, Changed>> = None;
        let mut base_axioms_cache: Option<BTreeMap<String, Changed>> = None;
        let same_as_written = std::ptr::eq(as_written, claim_free);

        for (old_id, new_id, sentences) in &kore_analysis.paired_edits {
            let Some(old_list) = base_rules.get(old_id.as_str()) else {
                return Self::Ineligible("the backend rules do not pair one to one in their buckets");
            };
            if old_list.len() != 1 {
                return Self::Ineligible("the backend rules do not pair one to one in their buckets");
            }
            let old_rule = old_list[0];
            let Some(new_rule) = lookup_mutant_rule(new_id, sentences) else {
                return Self::Ineligible("the backend rules do not pair one to one in their buckets");
            };
            if !old_rule.pre_matched_monotone_for_prune(new_rule) {
                return Self::Ineligible("the backend rules do not pair one to one in their buckets");
            }
            if !old_rule.lhs.eq_ignoring_symbol_attrs(&new_rule.lhs) {
                if !same_as_written {
                    let cf_axioms = match &cf_axioms_cache {
                        Some(map) => map,
                        None => {
                            let Ok(cf_parsed) = claim_free.parsed_definition() else {
                                return Self::Ineligible("the backend rules do not pair one to one in their buckets");
                            };
                            let mut map = BTreeMap::new();
                            for module in &cf_parsed.modules {
                                for sentence in &module.sentences {
                                    if let Sentence::Axiom {
                                        parameters,
                                        pattern,
                                        attributes,
                                    } = sentence
                                        && let Some(uid) = rule_identity(attributes)
                                    {
                                        let ax = changed_from_axiom(parameters, pattern, attributes);
                                        if map.insert(uid.to_owned(), ax).is_some() {
                                            return Self::Ineligible("the backend rules do not pair one to one in their buckets");
                                        }
                                    }
                                }
                            }
                            cf_axioms_cache = Some(map);
                            cf_axioms_cache.as_ref().expect("populated")
                        }
                    };
                    let base_axioms = match &base_axioms_cache {
                        Some(map) => map,
                        None => {
                            let mut map = BTreeMap::new();
                            for module in &left_parsed.modules {
                                for sentence in &module.sentences {
                                    if let Sentence::Axiom {
                                        parameters,
                                        pattern,
                                        attributes,
                                    } = sentence
                                        && let Some(uid) = rule_identity(attributes)
                                        && removed.contains(uid)
                                    {
                                        let ax = changed_from_axiom(parameters, pattern, attributes);
                                        if map.insert(uid.to_owned(), ax).is_some() {
                                            return Self::Ineligible("the backend rules do not pair one to one in their buckets");
                                        }
                                    }
                                }
                            }
                            base_axioms_cache = Some(map);
                            base_axioms_cache.as_ref().expect("populated")
                        }
                    };
                    let Some(old_ax) = base_axioms.get(old_id.as_str()) else {
                        return Self::Ineligible("the backend rules do not pair one to one in their buckets");
                    };
                    let Some(cf_ax) = cf_axioms.get(new_rule.attributes.unique_id.as_str()) else {
                        return Self::Ineligible("the backend rules do not pair one to one in their buckets");
                    };
                    if old_ax.rewrite != cf_ax.rewrite
                        || old_ax.parameters != cf_ax.parameters
                        || has_disallowed_prune_attr(cf_ax)
                    {
                        return Self::Ineligible("the backend rules do not pair one to one in their buckets");
                    }
                    let (Some(old_u), Some(cf_u)) = (
                        prune_unaliased(&strip_owise_not(old_ax)),
                        prune_unaliased(&strip_owise_not(cf_ax)),
                    ) else {
                        return Self::Ineligible("the backend rules do not pair one to one in their buckets");
                    };
                    let (Some((_, _, old_rest)), Some((_, _, cf_rest))) =
                        (parts(&old_u), parts(&cf_u))
                    else {
                        return Self::Ineligible("the backend rules do not pair one to one in their buckets");
                    };
                    if old_rest != cf_rest {
                        return Self::Ineligible("the backend rules do not pair one to one in their buckets");
                    }
                }
            }
            let mut_uid = new_rule.attributes.unique_id.as_str();
            if paired_old_to_mut_id.insert(old_id.as_str(), mut_uid).is_some()
                || !paired_mut_ids.insert(mut_uid)
            {
                return Self::Ineligible("the backend rules do not pair one to one in their buckets");
            }
        }

        // Verify induced `owise` siblings on `mutant_def` (`claim_free`). When `requires` is
        // unchanged (the non-dirty path), require full `eq_for_prune(false)`; when `requires`
        // changed (because `owise_premise` was false and the `\not(...)` premise was kept in
        // `requires`), verify `lhs`, `rhs`, `ensures`, `existentials`, and `rule_pre_matched_monotone`
        // and add `sentences` to `dirty_sentences`.
        if !kore_analysis.induced_owise.is_empty() {
            if kore_analysis.edited_eq_heads.is_empty() {
                return Self::Ineligible("the backend rules do not pair one to one in their buckets");
            }
            for (old_id, new_id, head, sentences) in &kore_analysis.induced_owise {
                if !kore_analysis.edited_eq_heads.contains(head) {
                    return Self::Ineligible("the backend rules do not pair one to one in their buckets");
                }
                let Some(old_list) = base_rules.get(old_id.as_str()) else {
                    return Self::Ineligible("the backend rules do not pair one to one in their buckets");
                };
                if old_list.len() != 1 {
                    return Self::Ineligible("the backend rules do not pair one to one in their buckets");
                }
                let old_rule = old_list[0];
                let Some(new_rule) = lookup_mutant_rule(new_id, sentences) else {
                    return Self::Ineligible("the backend rules do not pair one to one in their buckets");
                };
                if old_rule.requires.eq_ignoring_symbol_attrs(&new_rule.requires) {
                    if !old_rule.eq_for_prune(new_rule, true)
                        || !old_rule.pre_matched_monotone_for_prune(new_rule)
                    {
                        return Self::Ineligible("the backend rules do not pair one to one in their buckets");
                    }
                    if !old_rule.eq_for_prune(new_rule, false) {
                        dirty_sentences.extend(sentences.iter().cloned());
                    }
                } else {
                    if !old_rule.lhs.eq_ignoring_symbol_attrs(&new_rule.lhs)
                        || !old_rule.rhs.eq_ignoring_symbol_attrs(&new_rule.rhs)
                        || !old_rule.ensures.eq_ignoring_symbol_attrs(&new_rule.ensures)
                        || old_rule.existentials != new_rule.existentials
                        || !old_rule.pre_matched_monotone_for_prune(new_rule)
                    {
                        return Self::Ineligible("the backend rules do not pair one to one in their buckets");
                    }
                    dirty_sentences.extend(sentences.iter().cloned());
                }
                let mut_uid = new_rule.attributes.unique_id.as_str();
                if paired_old_to_mut_id.insert(old_id.as_str(), mut_uid).is_some()
                    || !paired_mut_ids.insert(mut_uid)
                {
                    return Self::Ineligible("the backend rules do not pair one to one in their buckets");
                }
            }
        }

        let mut matched_paired_old_ids = BTreeSet::<&str>::new();

        // For every edited/deleted function head, verify `function_theory` bucket-by-bucket
        // between `baseline_def` and `mutant_def` (preserving exact priority groups, relative
        // order, no silent drops or duplicates, and `eq_for_prune(false)` on every unchanged
        // sibling — authored or `Unmapped`). For deleted heads, also verify at least one equation
        // remains so `introduced_count` does not shift from >0 to 0.
        for head in &kore_analysis.edited_eq_heads {
            let key = TermIndex::Symbol(head.as_str().into());
            let Some(base_groups) = baseline_def.function_theory().get(&key) else {
                return Self::Ineligible("the backend rules do not pair one to one in their buckets");
            };
            let mut_groups = mutant_def.function_theory().get(&key);
            let still_has_eq =
                mut_groups.is_some_and(|g| g.values().any(|rules| !rules.is_empty()));
            if kore_analysis.deleted_eq_heads.contains(head) && !still_has_eq {
                return Self::Ineligible("the backend rules do not pair one to one in their buckets");
            }
            if let Some(mg) = mut_groups {
                for prio in mg.keys() {
                    if !base_groups.contains_key(prio) {
                        return Self::Ineligible("the backend rules do not pair one to one in their buckets");
                    }
                }
            }
            for (prio, base_rules_in_prio) in base_groups {
                let kept_base: Vec<_> = base_rules_in_prio
                    .iter()
                    .filter(|rule| {
                        let id = rule.attributes.unique_id.as_str();
                        !removed.contains(id) || paired_old_to_mut_id.contains_key(id)
                    })
                    .collect();
                let mut_rules_in_prio = mut_groups.and_then(|mg| mg.get(prio));
                if kept_base.is_empty() {
                    if mut_rules_in_prio.is_some_and(|rules| !rules.is_empty()) {
                        return Self::Ineligible("the backend rules do not pair one to one in their buckets");
                    }
                    continue;
                }
                let Some(mut_rules_in_prio) = mut_rules_in_prio else {
                    return Self::Ineligible("the backend rules do not pair one to one in their buckets");
                };
                if kept_base.len() != mut_rules_in_prio.len() {
                    return Self::Ineligible("the backend rules do not pair one to one in their buckets");
                }
                for (b_rule, m_rule) in kept_base.into_iter().zip(mut_rules_in_prio.iter()) {
                    let b_id = b_rule.attributes.unique_id.as_str();
                    if let Some(&expected_mut_id) = paired_old_to_mut_id.get(b_id) {
                        if m_rule.attributes.unique_id != expected_mut_id
                            || !matched_paired_old_ids.insert(b_id)
                        {
                            return Self::Ineligible("the backend rules do not pair one to one in their buckets");
                        }
                    } else {
                        if !b_rule.eq_for_prune(m_rule, true)
                            || !b_rule.pre_matched_monotone_for_prune(m_rule)
                        {
                            return Self::Ineligible("the backend rules do not pair one to one in their buckets");
                        }
                        if !b_rule.eq_for_prune(m_rule, false) {
                            let Some(refs) = baseline_of(b_id) else {
                                return Self::Ineligible("the backend rules do not pair one to one in their buckets");
                            };
                            dirty_sentences.extend(refs);
                        }
                    }
                }
            }
        }

        // Verify EVERY `function_theory` head OUTSIDE `edited_eq_heads` is semantically identical
        // between `baseline_def` and `mutant_def` (catches any claim-free re-kompilation drift,
        // e.g. constant folding declining when `[total]` is stripped from an overloaded hook).
        {
            let edited_keys: BTreeSet<TermIndex> = kore_analysis
                .edited_eq_heads
                .iter()
                .map(|head| TermIndex::Symbol(head.as_str().into()))
                .collect();
            for key in mutant_def.function_theory().keys() {
                if !edited_keys.contains(key) && !baseline_def.function_theory().contains_key(key) {
                    return Self::Ineligible("the backend rules do not pair one to one in their buckets");
                }
            }
            for (key, base_groups) in baseline_def.function_theory() {
                if edited_keys.contains(key) {
                    continue;
                }
                let Some(mut_groups) = mutant_def.function_theory().get(key) else {
                    return Self::Ineligible("the backend rules do not pair one to one in their buckets");
                };
                if base_groups.len() != mut_groups.len() {
                    return Self::Ineligible("the backend rules do not pair one to one in their buckets");
                }
                for ((bp, br), (mp, mr)) in base_groups.iter().zip(mut_groups.iter()) {
                    if bp != mp || br.len() != mr.len() {
                        return Self::Ineligible("the backend rules do not pair one to one in their buckets");
                    }
                    for (a, b) in br.iter().zip(mr.iter()) {
                        if !a.eq_for_prune(b, true) || !a.pre_matched_monotone_for_prune(b) {
                            return Self::Ineligible("the backend rules do not pair one to one in their buckets");
                        }
                        if !a.eq_for_prune(b, false) {
                            let Some(refs) = baseline_of(a.attributes.unique_id.as_str()) else {
                                return Self::Ineligible("the backend rules do not pair one to one in their buckets");
                            };
                            dirty_sentences.extend(refs);
                        }
                    }
                }
            }
        }

        // Verify EVERY `(TermIndex, priority)` bucket in `rewrite_theory` preserves exact relative
        // order and `RuleIndex` of all kept/paired rules, and every unedited rule matches
        // `eq_for_prune(true)` — marking any rule whose `preserves_definedness` or load-time
        // definedness discharge changed into `dirty_sentences` (even if `claim_free` regenerated
        // its `UNIQUE_ID`).
        for key in mutant_def.rewrite_theory().keys() {
            if !baseline_def.rewrite_theory().contains_key(key) {
                return Self::Ineligible("the backend rules do not pair one to one in their buckets");
            }
        }
        for (key, base_groups) in baseline_def.rewrite_theory() {
            let mut_groups = mutant_def.rewrite_theory().get(key);
            if let Some(mg) = mut_groups {
                for prio in mg.keys() {
                    if !base_groups.contains_key(prio) {
                        return Self::Ineligible("the backend rules do not pair one to one in their buckets");
                    }
                }
            }
            for (prio, base_entries) in base_groups {
                let kept_base: Vec<_> = base_entries
                    .iter()
                    .filter(|entry| {
                        let id = entry.rule.attributes.unique_id.as_str();
                        !removed.contains(id) || paired_old_to_mut_id.contains_key(id)
                    })
                    .collect();
                let mut_entries = mut_groups.and_then(|mg| mg.get(prio));
                if kept_base.is_empty() {
                    if mut_entries.is_some_and(|entries| !entries.is_empty()) {
                        return Self::Ineligible("the backend rules do not pair one to one in their buckets");
                    }
                    continue;
                }
                let Some(mut_entries) = mut_entries else {
                    return Self::Ineligible("the backend rules do not pair one to one in their buckets");
                };
                if kept_base.len() != mut_entries.len() {
                    return Self::Ineligible("the backend rules do not pair one to one in their buckets");
                }
                for (b_entry, m_entry) in kept_base.into_iter().zip(mut_entries.iter()) {
                    if b_entry.index != m_entry.index {
                        return Self::Ineligible("the backend rules do not pair one to one in their buckets");
                    }
                    let b_rule = b_entry.rule.as_ref();
                    let m_rule = m_entry.rule.as_ref();
                    let b_id = b_rule.attributes.unique_id.as_str();
                    if let Some(&expected_mut_id) = paired_old_to_mut_id.get(b_id) {
                        if m_rule.attributes.unique_id != expected_mut_id
                            || !matched_paired_old_ids.insert(b_id)
                        {
                            return Self::Ineligible("the backend rules do not pair one to one in their buckets");
                        }
                    } else {
                        if !b_rule.eq_for_prune(m_rule, true)
                            || !b_rule.pre_matched_monotone_for_prune(m_rule)
                        {
                            return Self::Ineligible("the backend rules do not pair one to one in their buckets");
                        }
                        if !b_rule.eq_for_prune(m_rule, false) {
                            let Some(refs) = baseline_of(b_id) else {
                                return Self::Ineligible("the backend rules do not pair one to one in their buckets");
                            };
                            dirty_sentences.extend(refs);
                        }
                    }
                }
            }
        }

        // Every paired edit and induced `owise` rule must have been matched in its exact original
        // `(TermIndex, priority)` bucket (no theory migration, duplication, or silent drop).
        if matched_paired_old_ids.len() != paired_old_to_mut_id.len() {
            return Self::Ineligible("the backend rules do not pair one to one in their buckets");
        }

        // 5. Collect withdrawn `preserves-definedness` rules and any symbol that lost `data_heads`
        //    status on the mutant, closing `withdrawn_symbols` under baseline overload families.
        //    Also reject if `FreezerReadings::between` produces any non-default freezer reading in
        //    either direction, since `judge_across` refuses such freezers as `OracleSide::Unknown`.
        if baseline_data.has_data() != mutant_data.has_data()
            || FreezerReadings::between(mutant_freezers, baseline_freezers)
                .iter()
                .next()
                .is_some()
            || FreezerReadings::between(baseline_freezers, mutant_freezers)
                .iter()
                .next()
                .is_some()
        {
            return Self::Ineligible("the freezers or data facts differ");
        }
        for claim in &claims.withdrawn {
            match claim.key.as_str() {
                "total" | "functional" => {}
                "preserves-definedness" => match &claim.origin {
                    SentenceOrigin::Baseline(r) => {
                        dirty_sentences.insert(r.clone());
                    }
                    _ => return Self::Ineligible("a non-definedness claim is withdrawn"),
                },
                _ => return Self::Ineligible("a non-definedness claim is withdrawn"),
            }
        }
        let mutant_data_heads: BTreeSet<&str> = mutant_data.head_names().collect();
        for base_head in baseline_data.head_names() {
            if !mutant_data_heads.contains(base_head) {
                if has_observation {
                    return Self::Ineligible("the freezers or data facts differ");
                }
                withdrawn_symbols.insert(base_head.to_owned());
            }
        }
        // Close `withdrawn_symbols` under baseline overload families conservatively.
        if !withdrawn_symbols.is_empty() {
            let mut families = BTreeSet::new();
            for sym in &withdrawn_symbols {
                if let Some(idx) = baseline_def
                    .overloads()
                    .family_index(&sym.as_str().into())
                {
                    families.insert(idx);
                }
            }
            if !families.is_empty() {
                for name in baseline_def.symbols().keys() {
                    if let Some(idx) = baseline_def.overloads().family_index(name)
                        && families.contains(&idx)
                    {
                        withdrawn_symbols.insert(name.to_string());
                    }
                }
            }
        }

        // 6. Newly short-circuit-flagged rewrite rules (`mutant_exclusions \ baseline_exclusions`),
        //    keyed by unique rule id (never display name) across both `short_circuit_causes` and
        //    `short_circuit_rules`.
        let base_sc_causes: BTreeSet<(&str, kink_native::exclusion::ShortCircuitEffect)> =
            baseline_exclusions
                .short_circuit_causes
                .iter()
                .filter_map(|c| c.rule.id.as_deref().map(|id| (id, c.effect)))
                .collect();
        let mut mark_sc_rule_dirty = |uid: &str| -> bool {
            if let Some(refs) = baseline_of(uid) {
                dirty_sentences.extend(refs);
                true
            } else if let Some(Authorship::Sentences(refs)) = mutant_authors.get(uid)
                && !refs.is_empty()
            {
                dirty_sentences.extend(refs.iter().cloned());
                true
            } else {
                false
            }
        };
        for cause in &mutant_exclusions.short_circuit_causes {
            let Some(uid) = cause.rule.id.as_deref() else {
                return Self::Ineligible("an edited rule is newly short-circuit flagged");
            };
            if base_sc_causes.contains(&(uid, cause.effect)) {
                continue;
            }
            if !mark_sc_rule_dirty(uid) {
                return Self::Ineligible("an edited rule is newly short-circuit flagged");
            }
        }
        for uid in &mutant_exclusions.short_circuit_rules {
            if baseline_exclusions.short_circuit_rules.contains(uid) {
                continue;
            }
            if !mark_sc_rule_dirty(uid) {
                return Self::Ineligible("an edited rule is newly short-circuit flagged");
            }
        }
        // Fail closed (C2): a symbol whose definedness differs on the mutant, by its load-time
        // analysis or by leaving the data heads, is a withdrawn claim by another route.
        if !withdrawn_symbols.is_empty() {
            return Self::Ineligible("the mutant withdraws the definedness of a symbol");
        }

        Self::Eligible {
            dirty_sentences,
            withdrawn_symbols,
        }
    }
}

/// Checks that `left_kore` (baseline) and `cf_kore` (claim-free mutant) `syntax_definition_kore`
/// are identical, or differ solely by `ClaimSupport::withdraw` stripping `total` / `functional`
/// attributes from `SymbolDeclaration` sentences (and never adding them or altering any other
/// sentence, sort, attribute, or grammar production).
fn syntax_kore_matches_modulo_definedness(left_kore: &str, cf_kore: &str) -> bool {
    if left_kore == cf_kore {
        return true;
    }
    let (Ok(left), Ok(cf)) = (
        k_rust::kore::parser::parse_definition(left_kore),
        k_rust::kore::parser::parse_definition(cf_kore),
    ) else {
        return false;
    };
    if left.attributes != cf.attributes || left.modules.len() != cf.modules.len() {
        return false;
    }
    fn strip_def_and_origin(attrs: &Attributes) -> Vec<&Pattern> {
        attrs
            .0
            .iter()
            .filter(|a| {
                !named(a, KoreAttribute::Total)
                    && !named(a, KoreAttribute::Functional)
                    && !KoreAttribute::ALL.iter().any(|origin| {
                        execution_role(*origin) == ExecutionRole::Origin && named(a, *origin)
                    })
            })
            .collect()
    }
    fn strip_origin(attrs: &Attributes) -> Vec<&Pattern> {
        attrs
            .0
            .iter()
            .filter(|a| {
                !KoreAttribute::ALL.iter().any(|origin| {
                    execution_role(*origin) == ExecutionRole::Origin && named(a, *origin)
                })
            })
            .collect()
    }
    let has_attr = |attrs: &Attributes, key: KoreAttribute| -> bool {
        attrs.0.iter().any(|a| named(a, key))
    };
    for (lm, cm) in left.modules.iter().zip(&cf.modules) {
        if lm.name != cm.name
            || lm.attributes != cm.attributes
            || lm.sentences.len() != cm.sentences.len()
        {
            return false;
        }
        for (ls, cs) in lm.sentences.iter().zip(&cm.sentences) {
            if ls == cs {
                continue;
            }
            match (ls, cs) {
                (
                    Sentence::SymbolDeclaration {
                        hooked: lh,
                        symbol: lsym,
                        argument_sorts: la,
                        result_sort: lr,
                        attributes: lattrs,
                    },
                    Sentence::SymbolDeclaration {
                        hooked: ch,
                        symbol: csym,
                        argument_sorts: ca,
                        result_sort: cr,
                        attributes: cattrs,
                    },
                ) if lh == ch
                    && lsym == csym
                    && la == ca
                    && lr == cr
                    && (!has_attr(cattrs, KoreAttribute::Total)
                        || has_attr(lattrs, KoreAttribute::Total))
                    && (!has_attr(cattrs, KoreAttribute::Functional)
                        || has_attr(lattrs, KoreAttribute::Functional))
                    && strip_def_and_origin(lattrs) == strip_def_and_origin(cattrs) => {}
                (
                    Sentence::SortDeclaration {
                        hooked: lh,
                        name: ln,
                        parameters: lp,
                        attributes: lattrs,
                    },
                    Sentence::SortDeclaration {
                        hooked: ch,
                        name: cn,
                        parameters: cp,
                        attributes: cattrs,
                    },
                ) if lh == ch
                    && ln == cn
                    && lp == cp
                    && strip_origin(lattrs) == strip_origin(cattrs) => {}
                (
                    Sentence::Axiom {
                        parameters: lp,
                        pattern: lpat,
                        attributes: lattrs,
                    },
                    Sentence::Axiom {
                        parameters: cp,
                        pattern: cpat,
                        attributes: cattrs,
                    },
                ) if lp == cp
                    && lpat == cpat
                    && strip_origin(lattrs) == strip_origin(cattrs) => {}
                _ => return false,
            }
        }
    }
    true
}

/// Pure-KORE structural result from [`analyze_prune_kore`].
#[derive(Debug, Default)]
struct KorePruneAnalysis {
    dirty_sentences: BTreeSet<SentenceRef>,
    paired_edits: Vec<(String, String, BTreeSet<SentenceRef>)>,
    induced_owise: Vec<(String, String, String, BTreeSet<SentenceRef>)>,
    edited_eq_heads: BTreeSet<String>,
    deleted_eq_heads: BTreeSet<String>,
}

fn strip_owise_not(axiom: &Changed) -> Changed {
    let is_owise = !axiom.rewrite
        && axiom
            .attributes
            .iter()
            .any(|attr| named(attr, KoreAttribute::Owise));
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
    Changed {
        parameters: axiom.parameters.clone(),
        pattern,
        attributes: axiom.attributes.clone(),
        rewrite: axiom.rewrite,
    }
}

/// Exhaustive allowlist over [`KoreAttribute`] for edited axioms eligible for agreement pruning.
/// Every new [`KoreAttribute`] variant added to `k-rust-kore` fails to compile here until
/// explicitly classified.
#[deny(clippy::wildcard_enum_match_arm)]
const fn is_allowed_prune_attr(attribute: KoreAttribute) -> bool {
    match attribute {
        // Non-semantic provenance / display / rule-name / heating-cooling markers, plus rule
        // ordering (`priority`, `owise`), `preserves-definedness` (tracked via `claims.withdrawn`),
        // and `axiom-readings` (verified equal via `RuleAttributes::frontend_readings`).
        KoreAttribute::Label
        | KoreAttribute::Priority
        | KoreAttribute::Owise
        | KoreAttribute::PreservesDefinedness
        | KoreAttribute::AxiomReadings
        | KoreAttribute::UniqueId
        | KoreAttribute::Source
        | KoreAttribute::Location
        | KoreAttribute::Colors
        | KoreAttribute::Format
        | KoreAttribute::Deprecated
        | KoreAttribute::Syntactic
        | KoreAttribute::Cool
        | KoreAttribute::CoolLike
        | KoreAttribute::Depends => true,
        // All semantic / structural / auxiliary-theory / claim / declaration attributes fail
        // closed when attached to an edited axiom.
        KoreAttribute::Concrete
        | KoreAttribute::Symbolic
        | KoreAttribute::Token
        | KoreAttribute::Hook
        | KoreAttribute::Comm
        | KoreAttribute::Circularity
        | KoreAttribute::Trusted
        | KoreAttribute::NonExecutable
        | KoreAttribute::SmtLemma
        | KoreAttribute::Anywhere
        | KoreAttribute::Simplification
        | KoreAttribute::Element
        | KoreAttribute::Klabel
        | KoreAttribute::Smtlib
        | KoreAttribute::SmtHook
        | KoreAttribute::Unit
        | KoreAttribute::Update
        | KoreAttribute::Symbol
        | KoreAttribute::Alias
        | KoreAttribute::AliasRec
        | KoreAttribute::Assoc
        | KoreAttribute::Binder
        | KoreAttribute::Bracket
        | KoreAttribute::Cell
        | KoreAttribute::Constructor
        | KoreAttribute::FreshGenerator
        | KoreAttribute::Function
        | KoreAttribute::Functional
        | KoreAttribute::Idem
        | KoreAttribute::Impure
        | KoreAttribute::Injective
        | KoreAttribute::Macro
        | KoreAttribute::MacroRec
        | KoreAttribute::Memo
        | KoreAttribute::NoEvaluators
        | KoreAttribute::Total
        | KoreAttribute::Concat
        | KoreAttribute::HasDomainValues
        | KoreAttribute::Nat
        | KoreAttribute::Priorities
        | KoreAttribute::SymbolOverload
        | KoreAttribute::Terminals
        | KoreAttribute::ValueProduction
        | KoreAttribute::SortInjection
        | KoreAttribute::Subsort
        | KoreAttribute::TopCellInitializer
        | KoreAttribute::Overload
        | KoreAttribute::ClaimReadings => false,
    }
}

/// Whether `axiom` carries an attribute that rules it out of agreement pruning: one that
/// [`is_allowed_prune_attr`] refuses, or one whose name is no [`KoreAttribute`] and is not the
/// KORE spelling of a k-rust key that records only provenance or a source position
/// ([`AttributeKey::is_provenance_only`], [`AttributeKey::is_source_position`]). An attribute of
/// any other name is unknown here, so its effect on a run is unknown, and it fails closed.
fn has_disallowed_prune_attr(axiom: &Changed) -> bool {
    axiom.attributes.iter().any(|attr| {
        let Pattern::Application { symbol, .. } = attr else {
            return true;
        };
        match KoreAttribute::ALL
            .iter()
            .find(|k| k.as_str() == symbol.name)
        {
            Some(&k) => !is_allowed_prune_attr(k),
            None => !AttributeKey::ALL.iter().any(|key| {
                (key.is_provenance_only() || key.is_source_position())
                    && k_rust::kast::identifier::encode(key.as_str()) == symbol.name
            }),
        }
    })
}

/// The head symbol name of a function equation's LHS, returning `None` for `\ceil`, predicate
/// `\equals`, `#Top`, or variable-headed equations (all of which are ineligible for pruning).
fn equation_app_head(axiom: &Changed) -> Option<String> {
    if axiom.rewrite {
        return None;
    }
    let Pattern::Implies { right, .. } = &axiom.pattern else {
        return None;
    };
    let Pattern::Equals { left, .. } = right.as_ref() else {
        return None;
    };
    match left.as_ref() {
        Pattern::Application { symbol, .. } => Some(symbol.name.clone()),
        _ => None,
    }
}

fn count_all_vars(pattern: &Pattern) -> BTreeMap<(VariableKind, String), usize> {
    let mut counts = BTreeMap::new();
    walk::for_each_post_order(pattern, |node| {
        if let Pattern::Variable(Variable { kind, name, .. }) = node {
            *counts.entry((*kind, name.clone())).or_insert(0) += 1;
        }
    });
    counts
}

fn is_pure_term_pattern(pattern: &Pattern) -> bool {
    match pattern {
        Pattern::Application { arguments, .. }
        | Pattern::AssociativeApplication { arguments, .. } => {
            arguments.iter().all(is_pure_term_pattern)
        }
        Pattern::Variable(variable) => variable.kind == VariableKind::Element,
        Pattern::DomainValue { .. } => true,
        _ => false,
    }
}

fn count_var_occurrences(pattern: &Pattern, target: &Variable) -> usize {
    let mut count = 0;
    walk::for_each_post_order(pattern, |node| {
        if let Pattern::Variable(variable) = node
            && variable == target
        {
            count += 1;
        }
    });
    count
}

/// Strict sound alias elimination for [`analyze_prune_kore`]: only eliminates `\and{S}(P, V)` (or
/// `\and{S}(V, P)`) at pure term/conjunction positions (never descending through binders or
/// logical connectives) when `P` is a pure element-term pattern, `V` does not occur in `P`, and
/// `V` occurs nowhere else in the axiom's left-hand side (`parts(...).2`).
fn prune_unaliased(axiom: &Changed) -> Option<Changed> {
    let mut pattern = axiom.pattern.clone();
    loop {
        let rest = {
            let probe = Changed {
                parameters: axiom.parameters.clone(),
                pattern: pattern.clone(),
                attributes: axiom.attributes.clone(),
                rewrite: axiom.rewrite,
            };
            parts(&probe)?.2
        };
        let mut found = None;
        'roots: for root in matching_roots(&mut pattern, axiom.rewrite) {
            let mut work = vec![root];
            while let Some(node) = work.pop() {
                let hit = alias(node)
                    .filter(|(variable, inner)| {
                        is_pure_term_pattern(inner)
                            && count_var_occurrences(inner, variable) == 0
                            && count_var_occurrences(&rest, variable) == 1
                    })
                    .map(|(variable, inner)| (variable.clone(), inner.clone()));
                if let Some((variable, inner)) = hit {
                    *node = inner.clone();
                    found = Some((variable, inner));
                    break 'roots;
                }
                match node {
                    Pattern::Application { arguments, .. }
                    | Pattern::AssociativeApplication { arguments, .. }
                    | Pattern::And { arguments, .. } => work.extend(arguments.iter_mut()),
                    _ => {}
                }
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

fn change_for_prune(old: &Changed, new: &Changed) -> Change {
    if old.rewrite != new.rewrite
        || old.parameters != new.parameters
        || old.attributes != new.attributes
    {
        return Change::Other;
    }
    let (Some(old), Some(new)) = (prune_unaliased(old), prune_unaliased(new)) else {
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

/// Conservative pure-KORE variable-multiplicity / predicate-variable drop check (mirrors
/// `hookless_repeated` + `predicate_variables` across BOTH Element and Set variables).
fn kore_drops_var_multiplicity(old: &Changed, new: &Changed) -> bool {
    let (Some(old_u), Some(new_u)) = (
        prune_unaliased(&strip_owise_not(old)),
        prune_unaliased(&strip_owise_not(new)),
    ) else {
        return true;
    };
    let (Some((old_cond, old_res, _)), Some((new_cond, new_res, _))) =
        (parts(&old_u), parts(&new_u))
    else {
        return true;
    };
    let old_cond_vars = count_all_vars(old_cond);
    let new_cond_vars = count_all_vars(new_cond);
    // Any variable dropped from `requires` shrinks `predicate_variables`.
    if old_cond_vars
        .keys()
        .any(|var| !new_cond_vars.contains_key(var))
    {
        return true;
    }
    let old_res_vars = count_all_vars(old_res);
    let new_res_vars = count_all_vars(new_res);
    // Combine `requires + result` counts (mirrors `hookless_repeated` across requires + ensures + RHS).
    let mut old_total = old_cond_vars;
    for (k, v) in &old_res_vars {
        *old_total.entry(k.clone()).or_insert(0) += *v;
    }
    let mut new_total = new_cond_vars;
    for (k, v) in &new_res_vars {
        *new_total.entry(k.clone()).or_insert(0) += *v;
    }
    old_total
        .iter()
        .any(|(var, &old_c)| old_c >= 2 && new_total.get(var).copied().unwrap_or(0) < 2)
}

/// Like [`collect_changed_axioms`], but also accepts unchanged-`UNIQUE_ID` `[owise]` equations
/// whose synthesized `\not(competitors)` guard changed because a sibling equation was edited
/// (k-rust computes an `[owise]` axiom's `UNIQUE_ID` from its own source sentence, so its ID stays
/// identical even when its compiled `\not(...)` premise changes).
fn collect_prune_changed_axioms(
    left: &Definition,
    right: &Definition,
    removed: &BTreeSet<String>,
    added: &BTreeSet<String>,
) -> (
    BTreeMap<String, Changed>,
    BTreeMap<String, Changed>,
    Vec<(String, Changed, Changed)>,
    bool,
) {
    if left.attributes != right.attributes || left.modules.len() != right.modules.len() {
        return (BTreeMap::new(), BTreeMap::new(), Vec::new(), false);
    }
    let mut removed_axioms = BTreeMap::new();
    let mut added_axioms = BTreeMap::new();
    let mut same_id_owise = Vec::new();
    let mut seen_same_id = BTreeSet::new();
    for (left_module, right_module) in left.modules.iter().zip(&right.modules) {
        if left_module.name != right_module.name
            || left_module.attributes != right_module.attributes
        {
            return (BTreeMap::new(), BTreeMap::new(), Vec::new(), false);
        }
        let (left_kept, left_clean) =
            collect_module_changed(&left_module.sentences, removed, &mut removed_axioms);
        let (right_kept, right_clean) =
            collect_module_changed(&right_module.sentences, added, &mut added_axioms);
        if !left_clean || !right_clean || left_kept.len() != right_kept.len() {
            return (BTreeMap::new(), BTreeMap::new(), Vec::new(), false);
        }
        for (l, r) in left_kept.into_iter().zip(right_kept) {
            if l == r {
                continue;
            }
            let (
                Sentence::Axiom {
                    parameters: lp,
                    pattern: lpat,
                    attributes: lattrs,
                },
                Sentence::Axiom {
                    parameters: rp,
                    pattern: rpat,
                    attributes: rattrs,
                },
            ) = (l, r)
            else {
                return (BTreeMap::new(), BTreeMap::new(), Vec::new(), false);
            };
            let (Some(lid), Some(rid)) = (rule_identity(lattrs), rule_identity(rattrs)) else {
                return (BTreeMap::new(), BTreeMap::new(), Vec::new(), false);
            };
            if lid != rid || !seen_same_id.insert(lid.to_owned()) {
                return (BTreeMap::new(), BTreeMap::new(), Vec::new(), false);
            }
            let old_ax = changed_from_axiom(lp, lpat, lattrs);
            let new_ax = changed_from_axiom(rp, rpat, rattrs);
            let both_owise = !old_ax.rewrite
                && !new_ax.rewrite
                && old_ax
                    .attributes
                    .iter()
                    .any(|a| named(a, KoreAttribute::Owise))
                && new_ax
                    .attributes
                    .iter()
                    .any(|a| named(a, KoreAttribute::Owise));
            if !both_owise {
                return (BTreeMap::new(), BTreeMap::new(), Vec::new(), false);
            }
            same_id_owise.push((lid.to_owned(), old_ax, new_ax));
        }
    }
    (removed_axioms, added_axioms, same_id_owise, true)
}

fn analyze_prune_kore(
    left_parsed: &Definition,
    right_parsed: &Definition,
    removed: &BTreeSet<String>,
    added: &BTreeSet<String>,
    preconditions: bool,
    baseline_of: &dyn Fn(&str) -> Option<BTreeSet<SentenceRef>>,
    side_of: &dyn Fn(&str) -> Option<BTreeSet<SentenceRef>>,
) -> Option<KorePruneAnalysis> {
    let (removed_axioms, added_axioms, same_id_owise, other_identical) =
        collect_prune_changed_axioms(left_parsed, right_parsed, removed, added);
    if !preconditions
        || !other_identical
        || removed_axioms.len() != removed.len()
        || added_axioms.len() != added.len()
    {
        return None;
    }

    let mut groups = BTreeMap::<BTreeSet<SentenceRef>, (Vec<&str>, Vec<&str>)>::new();
    for id in removed {
        let sentences = baseline_of(id)?;
        if sentences.is_empty() {
            return None;
        }
        groups.entry(sentences).or_default().0.push(id.as_str());
    }
    for id in added {
        let sentences = side_of(id)?;
        if sentences.is_empty() {
            return None;
        }
        groups.entry(sentences).or_default().1.push(id.as_str());
    }

    let mut out = KorePruneAnalysis::default();
    for (uid, old_ax, new_ax) in &same_id_owise {
        if has_disallowed_prune_attr(old_ax) || has_disallowed_prune_attr(new_ax) {
            return None;
        }
        let sentences = baseline_of(uid)?;
        if sentences.is_empty() || side_of(uid).as_ref() != Some(&sentences) {
            return None;
        }
        let old_head = equation_app_head(old_ax)?;
        let new_head = equation_app_head(new_ax)?;
        if old_head != new_head {
            return None;
        }
        let (old_s, new_s) = (strip_owise_not(old_ax), strip_owise_not(new_ax));
        if old_s.parameters != new_s.parameters || old_s.attributes != new_s.attributes {
            return None;
        }
        let old_u = prune_unaliased(&old_s)?;
        let new_u = prune_unaliased(&new_s)?;
        let (old_c, old_r, old_rest) = parts(&old_u)?;
        let (new_c, new_r, new_rest) = parts(&new_u)?;
        if old_rest != new_rest || old_c != new_c || old_r != new_r {
            return None;
        }
        out.induced_owise
            .push((uid.clone(), uid.clone(), old_head, sentences));
    }
    for (sentences, (old, new)) in groups {
        for &id in &old {
            if has_disallowed_prune_attr(&removed_axioms[id]) {
                return None;
            }
        }
        for &id in &new {
            if has_disallowed_prune_attr(&added_axioms[id]) {
                return None;
            }
        }
        let any_eq = old
            .iter()
            .map(|id| &removed_axioms[*id])
            .chain(new.iter().map(|id| &added_axioms[*id]))
            .any(|ax| !ax.rewrite);
        let any_rw = old
            .iter()
            .map(|id| &removed_axioms[*id])
            .chain(new.iter().map(|id| &added_axioms[*id]))
            .any(|ax| ax.rewrite);
        if any_eq && any_rw {
            return None;
        }

        if any_rw {
            match (old.as_slice(), new.as_slice()) {
                ([old_id], [new_id]) => {
                    let (old_ax, new_ax) = (&removed_axioms[*old_id], &added_axioms[*new_id]);
                    if matches!(change_for_prune(old_ax, new_ax), Change::Other)
                        || kore_drops_var_multiplicity(old_ax, new_ax)
                    {
                        return None;
                    }
                    out.dirty_sentences.extend(sentences.iter().cloned());
                    out.paired_edits
                        .push(((*old_id).to_owned(), (*new_id).to_owned(), sentences));
                }
                (old_ids, []) if !old_ids.is_empty() => {
                    out.dirty_sentences.extend(sentences);
                }
                _ => return None,
            }
            continue;
        }

        // Equation group.
        match (old.as_slice(), new.as_slice()) {
            ([old_id], [new_id]) => {
                let (old_ax, new_ax) = (&removed_axioms[*old_id], &added_axioms[*new_id]);
                let old_head = equation_app_head(old_ax)?;
                let new_head = equation_app_head(new_ax)?;
                if old_head != new_head {
                    return None;
                }
                let old_owise = old_ax
                    .attributes
                    .iter()
                    .any(|attr| named(attr, KoreAttribute::Owise));
                let new_owise = new_ax
                    .attributes
                    .iter()
                    .any(|attr| named(attr, KoreAttribute::Owise));
                if old_owise != new_owise {
                    return None;
                }
                if old_owise {
                    let (old_s, new_s) = (strip_owise_not(old_ax), strip_owise_not(new_ax));
                    if old_s.parameters != new_s.parameters || old_s.attributes != new_s.attributes
                    {
                        return None;
                    }
                    let old_u = prune_unaliased(&old_s)?;
                    let new_u = prune_unaliased(&new_s)?;
                    let (old_c, old_r, old_rest) = parts(&old_u)?;
                    let (new_c, new_r, new_rest) = parts(&new_u)?;
                    if old_rest != new_rest {
                        return None;
                    }
                    if old_c == new_c && old_r == new_r {
                        // Purely induced `\not(competitors)` sibling diff.
                        out.induced_owise.push((
                            (*old_id).to_owned(),
                            (*new_id).to_owned(),
                            old_head,
                            sentences,
                        ));
                    } else {
                        if kore_drops_var_multiplicity(old_ax, new_ax) {
                            return None;
                        }
                        out.edited_eq_heads.insert(old_head);
                        out.dirty_sentences.extend(sentences.iter().cloned());
                        out.paired_edits
                            .push(((*old_id).to_owned(), (*new_id).to_owned(), sentences));
                    }
                } else {
                    if matches!(change_for_prune(old_ax, new_ax), Change::Other)
                        || kore_drops_var_multiplicity(old_ax, new_ax)
                    {
                        return None;
                    }
                    out.edited_eq_heads.insert(old_head);
                    out.dirty_sentences.extend(sentences.iter().cloned());
                    out.paired_edits
                        .push(((*old_id).to_owned(), (*new_id).to_owned(), sentences));
                }
            }
            (old_ids, []) if !old_ids.is_empty() => {
                for &old_id in old_ids {
                    let head = equation_app_head(&removed_axioms[old_id])?;
                    out.edited_eq_heads.insert(head.clone());
                    out.deleted_eq_heads.insert(head);
                }
                out.dirty_sentences.extend(sentences);
            }
            _ => return None,
        }
    }

    if !out.induced_owise.is_empty() && out.edited_eq_heads.is_empty() {
        return None;
    }
    Some(out)
}

fn index_backend_rules(definition: &BackendDefinition) -> BTreeMap<&str, Vec<&RewriteRule>> {
    let mut map = BTreeMap::<&str, Vec<&RewriteRule>>::new();
    for groups in definition.rewrite_theory().values() {
        for rules in groups.values() {
            for entry in rules {
                map.entry(entry.rule.attributes.unique_id.as_str())
                    .or_default()
                    .push(entry.rule.as_ref());
            }
        }
    }
    for groups in definition.function_theory().values() {
        for rules in groups.values() {
            for rule in rules {
                map.entry(rule.attributes.unique_id.as_str())
                    .or_default()
                    .push(rule.as_ref());
            }
        }
    }
    map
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

    #[test]
    fn analyze_prune_kore_accepts_sound_edits_and_rejects_adversarial_counterexamples() {
        let wrap = |axioms: &str| {
            format!(
                "[]\nmodule M\n\
                 sort SortS{{}} []\n\
                 symbol a{{}}() : SortS{{}} []\n\
                 symbol b{{}}() : SortS{{}} []\n\
                 symbol c{{}}() : SortS{{}} []\n\
                 symbol f{{}}(SortS{{}}) : SortS{{}} [function{{}}()]\n\
                 symbol g{{}}(SortS{{}}, SortS{{}}) : SortS{{}} [function{{}}()]\n\
                 symbol p{{}}(SortS{{}}) : SortS{{}} [function{{}}()]\n\
                 {axioms}\n\
                 endmodule []\n"
            )
        };
        let eq = |id: &str, lhs: &str, rhs: &str, req: &str, extra_attrs: &str| {
            format!(
                "axiom{{R}} \\implies{{R}}({req}, \\equals{{SortS{{}}, R}}({lhs}, \
                 \\and{{SortS{{}}}}({rhs}, \\top{{SortS{{}}}}()))) \
                 [UNIQUE'Unds'ID{{}}(\"{id}\"){extra_attrs}]"
            )
        };
        let top = r"\top{R}()";
        let cond = r"\equals{SortS{}, R}(p{}(X:SortS{}), a{}())";
        let cond2 = r"\equals{SortS{}, R}(p{}(X:SortS{}), b{}())";
        let not_a = r"\and{R}(\not{R}(\equals{SortS{}, R}(X:SortS{}, a{}())), \top{R}())";
        let sref = |i: u32| SentenceRef {
            module: "M".to_owned(),
            index: i,
        };
        let map_of = |pairs: &[(&str, u32)]| -> BTreeMap<String, BTreeSet<SentenceRef>> {
            pairs
                .iter()
                .map(|(id, idx)| ((*id).to_owned(), BTreeSet::from([sref(*idx)])))
                .collect()
        };
        let analyze = |left_ax: &str,
                       right_ax: &str,
                       removed: &[&str],
                       added: &[&str],
                       left_refs: &[(&str, u32)],
                       right_refs: &[(&str, u32)]| {
            let l = k_rust::kore::parser::parse_definition(&wrap(left_ax)).unwrap();
            let r = k_rust::kore::parser::parse_definition(&wrap(right_ax)).unwrap();
            let rem: BTreeSet<String> = removed.iter().map(|s| (*s).to_owned()).collect();
            let add: BTreeSet<String> = added.iter().map(|s| (*s).to_owned()).collect();
            let lmap = map_of(left_refs);
            let rmap = map_of(right_refs);
            let lof = |id: &str| lmap.get(id).cloned();
            let rof = |id: &str| rmap.get(id).cloned();
            analyze_prune_kore(&l, &r, &rem, &add, true, &lof, &rof)
        };

        // 1. Pure RHS edit on equation -> eligible, paired.
        let res = analyze(
            &eq("e1", "f{}(a{}())", "b{}()", top, ""),
            &eq("e1_mut", "f{}(a{}())", "c{}()", top, ""),
            &["e1"],
            &["e1_mut"],
            &[("e1", 0)],
            &[("e1_mut", 0)],
        );
        let res = res.expect("pure RHS edit should be eligible");
        assert_eq!(res.dirty_sentences, BTreeSet::from([sref(0)]));
        assert_eq!(res.paired_edits.len(), 1);

        // 2. Requires/condition edit keeping `X` in `requires` (like a condition flip) -> eligible.
        let res = analyze(
            &eq("e1", "f{}(X:SortS{})", "b{}()", cond, ""),
            &eq("e1_mut", "f{}(X:SortS{})", "b{}()", cond2, ""),
            &["e1"],
            &["e1_mut"],
            &[("e1", 0)],
            &[("e1_mut", 0)],
        );
        assert!(res.is_some(), "requires edit keeping predicate variables should be eligible");

        // 2b. Adversarial: dropping a variable from `requires` (`p(X) == a` -> `\top()`) shrinks
        //     `predicate_variables` -> INELIGIBLE.
        assert!(
            analyze(
                &eq("e1", "f{}(X:SortS{})", "b{}()", cond, ""),
                &eq("e1_mut", "f{}(X:SortS{})", "b{}()", top, ""),
                &["e1"],
                &["e1_mut"],
                &[("e1", 0)],
                &[("e1_mut", 0)],
            )
            .is_none(),
            "dropping a variable from requires must be ineligible"
        );

        // 3. Equation deletion with remaining owise sibling -> eligible, both dirty!
        let left_owise = format!(
            "{}\n{}",
            eq("e1", "f{}(a{}())", "b{}()", top, ""),
            eq("e_ow", "f{}(X:SortS{})", "c{}()", not_a, ", owise{}()"),
        );
        let right_owise = eq("e_ow_mut", "f{}(X:SortS{})", "c{}()", top, ", owise{}()");
        let res = analyze(
            &left_owise,
            &right_owise,
            &["e1", "e_ow"],
            &["e_ow_mut"],
            &[("e1", 0), ("e_ow", 1)],
            &[("e_ow_mut", 1)],
        )
        .expect("equation deletion with owise sibling should be eligible");
        // Only the deleted equation `e1` (`sref(0)`) is dirty; the `owise` sibling `e_ow` only
        // had its compiler-induced `\not(e1)` guard updated and is tracked in `induced_owise` for
        // backend-level pre-`matched` monotonicity verification.
        assert_eq!(res.dirty_sentences, BTreeSet::from([sref(0)]));
        assert_eq!(res.deleted_eq_heads, BTreeSet::from(["f".to_owned()]));
        assert_eq!(res.induced_owise.len(), 1);

        // 4. Adversarial: LHS widening (`f(a)` -> `f(X)`) -> INELIGIBLE.
        assert!(
            analyze(
                &eq("e1", "f{}(a{}())", "b{}()", top, ""),
                &eq("e1_mut", "f{}(X:SortS{})", "b{}()", top, ""),
                &["e1"],
                &["e1_mut"],
                &[("e1", 0)],
                &[("e1_mut", 0)],
            )
            .is_none(),
            "LHS widening must be ineligible"
        );

        // 5. Equation deletion records `deleted_eq_heads` so `PrunePlan::of` rejects sole-equation
        //    deletions when `mutant_def.function_theory()` has no remaining equations for `f`.
        let del = analyze(
            &eq("e1", "f{}(a{}())", "b{}()", top, ""),
            "",
            &["e1"],
            &[],
            &[("e1", 0)],
            &[],
        )
        .expect("pure-KORE analysis records deleted head for backend check");
        assert_eq!(del.deleted_eq_heads, BTreeSet::from(["f".to_owned()]));
        assert_eq!(del.dirty_sentences, BTreeSet::from([sref(0)]));

        // 5b. Adversarial: non-Application equation LHS (`\ceil` equation) -> INELIGIBLE.
        assert!(
            analyze(
                &eq("e1", r"\ceil{SortS{}, SortS{}}(f{}(a{}()))", "b{}()", top, ""),
                &eq("e1_mut", r"\ceil{SortS{}, SortS{}}(f{}(a{}()))", "c{}()", top, ""),
                &["e1"],
                &["e1_mut"],
                &[("e1", 0)],
                &[("e1_mut", 0)],
            )
            .is_none(),
            "non-Application equation head must be ineligible"
        );

        // 6. Adversarial: Unrecorded / special attrs (`smt-lemma`, `simplification`, `anywhere`,
        //    `non-executable`, `overload`, `concrete`, `symbolic`) -> INELIGIBLE.
        for attr in [
            ", smt-lemma{}()",
            ", simplification{}()",
            ", anywhere{}()",
            ", non-executable{}()",
            ", overload{}()",
            ", concrete{}()",
            ", symbolic{}()",
        ] {
            assert!(
                analyze(
                    &eq("e1", "f{}(a{}())", "b{}()", top, attr),
                    &eq("e1_mut", "f{}(a{}())", "c{}()", top, attr),
                    &["e1"],
                    &["e1_mut"],
                    &[("e1", 0)],
                    &[("e1_mut", 0)],
                )
                .is_none(),
                "special attribute {attr} must be ineligible"
            );
        }

        // 7. Adversarial: Adding a brand new equation -> INELIGIBLE.
        assert!(
            analyze(
                &eq("e1", "f{}(a{}())", "b{}()", top, ""),
                &format!(
                    "{}\n{}",
                    eq("e1", "f{}(a{}())", "b{}()", top, ""),
                    eq("e2", "f{}(b{}())", "c{}()", top, "")
                ),
                &[],
                &["e2"],
                &[("e1", 0)],
                &[("e1", 0), ("e2", 1)],
            )
            .is_none(),
            "adding a new equation must be ineligible"
        );

        // 8. `PrunePlan::prunes` fail-closed checks: matches, tie_matched, tie_matched_unmapped,
        //    definedness_trusted, and absent telemetry fields.
        let plan = PrunePlan::Eligible {
            dirty_sentences: BTreeSet::from([sref(0)]),
            withdrawn_symbols: BTreeSet::from(["Lbltotal".to_owned()]),
        };
        let empty = BTreeSet::<(String, u64)>::new();
        let empty_syms = BTreeSet::<String>::new();
        let hit_sent = BTreeSet::from([("M".to_owned(), 0u64)]);
        let other_sent = BTreeSet::from([("M".to_owned(), 1u64)]);
        let hit_sym = BTreeSet::from(["Lbltotal".to_owned()]);
        let other_sym = BTreeSet::from(["Lblother".to_owned()]);

        // Disjoint & complete -> pruned.
        assert!(plan.prunes(
            &other_sent,
            Some(&other_sent),
            false,
            Some(&other_sym),
            false
        ));
        // Hit in matched -> NOT pruned.
        assert!(!plan.prunes(&hit_sent, Some(&empty), false, Some(&empty_syms), false));
        // Hit in tie_matched -> NOT pruned.
        assert!(!plan.prunes(&empty, Some(&hit_sent), false, Some(&empty_syms), false));
        // Unmapped tie_matched -> fail-closed, NOT pruned.
        assert!(!plan.prunes(&empty, Some(&empty), true, Some(&empty_syms), false));
        // Short-circuit readings present/unknown -> fail-closed, NOT pruned.
        assert!(!plan.prunes(&empty, Some(&empty), false, Some(&empty_syms), true));
        // Hit in definedness_trusted -> NOT pruned.
        assert!(!plan.prunes(&empty, Some(&empty), false, Some(&hit_sym), false));
        // Missing telemetry (`None`) -> fail-closed, NOT pruned.
        assert!(!plan.prunes(&empty, None, false, Some(&empty_syms), false));
        assert!(!plan.prunes(&empty, Some(&empty), false, None, false));
        // Ineligible plan never prunes.
        assert!(!PrunePlan::default().prunes(
            &empty,
            Some(&empty),
            false,
            Some(&empty_syms),
            false
        ));
    }

    #[test]
    fn prune_unaliased_rejects_cyclic_nonlinear_and_predicate_aliases_but_accepts_pure_aliases() {
        let wrap = |axioms: &str| {
            format!(
                "[]\nmodule M\n\
                 sort SortS{{}} []\n\
                 symbol a{{}}() : SortS{{}} []\n\
                 symbol b{{}}() : SortS{{}} []\n\
                 symbol c{{}}() : SortS{{}} []\n\
                 symbol f{{}}(SortS{{}}) : SortS{{}} [function{{}}()]\n\
                 symbol pair{{}}(SortS{{}}, SortS{{}}) : SortS{{}} [constructor{{}}()]\n\
                 {axioms}\n\
                 endmodule []\n"
            )
        };
        let rw = |id: &str, lhs: &str, rhs: &str| {
            format!(
                "axiom{{}} \\rewrites{{SortS{{}}}}(\\and{{SortS{{}}}}({lhs}, \\top{{SortS{{}}}}()), {rhs}) \
                 [UNIQUE'Unds'ID{{}}(\"{id}\")]"
            )
        };
        let sref = SentenceRef {
            module: "M".to_owned(),
            index: 0,
        };
        let analyze_rw = |old_lhs: &str, old_rhs: &str, new_lhs: &str, new_rhs: &str| {
            let l = k_rust::kore::parser::parse_definition(&wrap(&rw("r1", old_lhs, old_rhs)))
                .unwrap();
            let r = k_rust::kore::parser::parse_definition(&wrap(&rw("r2", new_lhs, new_rhs)))
                .unwrap();
            let rem = BTreeSet::from(["r1".to_owned()]);
            let add = BTreeSet::from(["r2".to_owned()]);
            let lof = |_: &str| Some(BTreeSet::from([sref.clone()]));
            let rof = |_: &str| Some(BTreeSet::from([sref.clone()]));
            analyze_prune_kore(&l, &r, &rem, &add, true, &lof, &rof)
        };

        // Genuine compiler alias `\and(a(), Gen0)` where `Gen0` occurs once in LHS -> eligible.
        assert!(
            analyze_rw(
                "pair{}(\\and{SortS{}}(a{}(), Gen0:SortS{}), X:SortS{})",
                "Gen0:SortS{}",
                "pair{}(a{}(), X:SortS{})",
                "b{}()",
            )
            .is_some(),
            "pure linear compiler alias should remain eligible"
        );

        // Adversarial: cyclic alias `\and(pair(V, a()), V)` -> INELIGIBLE.
        assert!(
            analyze_rw(
                "\\and{SortS{}}(pair{}(V:SortS{}, a{}()), V:SortS{})",
                "b{}()",
                "pair{}(V:SortS{}, a{}())",
                "c{}()",
            )
            .is_none(),
            "cyclic alias must be ineligible"
        );

        // Adversarial: non-linear alias `\and(a(), V)` where `V` also appears elsewhere in LHS -> INELIGIBLE.
        assert!(
            analyze_rw(
                "pair{}(\\and{SortS{}}(a{}(), V:SortS{}), V:SortS{})",
                "b{}()",
                "pair{}(a{}(), a{}())",
                "c{}()",
            )
            .is_none(),
            "non-linear alias must be ineligible"
        );

        // Adversarial: predicate / logical pattern `\and(\top(), V)` -> INELIGIBLE.
        assert!(
            analyze_rw(
                "pair{}(\\and{SortS{}}(\\top{SortS{}}(), V:SortS{}), X:SortS{})",
                "b{}()",
                "pair{}(\\top{SortS{}}(), X:SortS{})",
                "c{}()",
            )
            .is_none(),
            "non-pure logical alias must be ineligible"
        );
    }
}
