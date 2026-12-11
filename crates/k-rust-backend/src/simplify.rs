//! ```toml algorithm
//! id = "backend.simplify.term"
//! name = "innermost equational simplification to a budgeted fixed point"
//! sites = ["simplify_with_optional_execution", "simplify_term_entry", "simplify", "simplify_with_solver", "simplify_ground_subterms", "simplify_with_budget", "simplify_children", "simplify_root", "failed_unspecified_frame", "hook_argument_definedness", "apply_theory", "apply_theory_noting_cuts", "literal_candidate", "apply_literal_equation_instance", "classify_equation_instance", "apply_prepared_equation_instance"]
//! variable = "r = rounds; t = term nodes; c = candidate equations per node; n = items of a collection; u = items of a collection the summaries admit"
//! counters = ["SimplifyInvocations", "SimplifyRounds", "SimplifyEquationAttempts", "SimplifyEquationsRefutedByKey", "SimplifyBuiltinEvaluations", "SimplifyNodesSkippedEvaluated", "SimplifyRetractionNodes"]
//! span = "per call"
//! consumes = [{ type = "k_rust_backend::matching::MatchResult", role = "match result" }]
//!
//! [[cost]]
//! mode = "one term lineage"
//! bound = "O(r x |t| x c), with the rounds that are not determined ground function-theory steps bounded by max_iterations; determined ground steps are bounded only by the definition's own computation, the caller's interrupt, the stack guard, and the recurrence watch, which ends a lineage whose determined steps reach a term again (EvaluationCycle) at one term comparison per step"
//!
//! [[cost]]
//! mode = "the items of a map, set or list of n items (simplify_children)"
//! bound = "O(u log n) nodes for the u items that are not evaluated or mention a variable the path condition binds, found by the items' summaries; every item when the path condition replaces terms, which no summary locates"
//!
//! [[cost]]
//! mode = "selected symbolic primitive identity after concrete evaluation declines"
//! bound = "constant root/rank checks and at most two scans of the k explicit key facts for a map law, then one memoized iterative walk of the distinct operand DAG nodes for functional purity; no solver calls. Every reduction removes an operation. Reducing a chain of n writes can scan O(n squared) nodes across its reductions; strict argument obligations use the existing hook_argument_definedness path."
//!
//! [[cost]]
//! mode = "literal equation candidate"
//! bound = "matching records forced literal equalities without scanning their subjects; only term-equation application checks functionality and effects, in one iterative memoized walk of the distinct nodes and edges across all candidate subjects, polling cancellation/deadlines once per distinct node. No solver call is needed for eligibility; deciding the equalities uses the ordinary condition path."
//!
//! [[cost]]
//! mode = "rule condition"
//! bound = "one nested predicate simplification per evaluated rule condition, with its own budget of max_iterations, skipped when the (rule, term) key is already active, which one walk of the d keys active around it decides by their cached hashes; the condition's set of active keys is the one around it with its key added, one node sharing that set, so a recursion of depth d through equation conditions holds d nodes at once (ActiveConditions); an equation whose map or set pattern matches the term in several ways has one condition per matching, evaluated in the matcher's order until one holds"
//!
//! [[cost]]
//! mode = "Unspecified application (UnspecifiedEvaluation)"
//! bound = "only at a root whose hook is Unspecified: one hash lookup in the stack of Unspecified applications with an open attempt (one not found is added to the innermost attempt's reads, at most 256 applications and keys), one in the records by the application and the hash of the assumed predicates, each recorded evaluation of that hash checked against what it read (options, solver and console position, assumptions by content, the stack up to the deepest open attempt it reached, one pointer comparison while that prefix stands, the active rule-condition keys, the applications open now above that prefix, one pointer comparison while the stack it began on stands); per step taken on one, a frame of constant size (marks into the lineage's result, the console state); at the lineage's end, per frame that cut an occurrence, one walk of the outcome and of the conditions added since its step, each shared node once. Within one evaluation of an application each equation's step is taken at most once (a failed one is excluded for the rest of it); the value a nested lineage computed, and an evaluation that ended unevaluated after a failed attempt, are recorded with what they read until the outermost lineage that took such a step ends, and are not computed again wherever an evaluation would read the same (a failed one's later evaluation re-decides only the other equations' conditions), rule conditions included once one conjunct is left open (a conjunct is evaluated with the others not yet decided as assumptions, and shares records only with evaluations under them). Every rule condition adds its key to the innermost open attempt's reads (one thread-local access, nothing when none is open), as does a console hook at a root; at any root while an attempt is open, each equation attempt notes the lowest depth cut while it ran (one thread-local push and pop)"
//!
//! [[cost]]
//! mode = "report retraction (retract_dropped)"
//! bound = "only when the call raised a report of an equation passed over on a kept subterm: one search of the result's conditions and of the term nodes, in both, that lack the evaluated attribute (the part the simplifier walks), each shared node once, stopping when every subject is found"
//!
//! [[cost]]
//! mode = "path condition replacements"
//! bound = "per round of a term the path condition may change, when it holds a replacement (a sibling equality with a value side): one containment walk (term_contains_replacement_original) and one rebuilding walk (replace_terms_bottom_up) of the term, each visiting a node once however many times the term holds it, so O(DAG size of the term) with one hash lookup per node; each walk charges its nodes to the poll budget in force (stop::charge). Run verdicts are unchanged by the charge, since a run's step has no poll budget; request-time records (coverage::isolated, under stop::off_the_clock's budget) and the load-time checks (confluence::budgeted, data_term::instance::budgeted) are bounded by the same work measure"
//!
//! [[cost]]
//! mode = "stated comparisons of the known predicates (with_stated_comparisons), on entry"
//! bound = "as in backend.simplify.predicates: one walk of the known predicates' conjunctions, and a copy of their handles only where a Boolean fact states a (dis)equality"
//! ```
//!
//! ```toml algorithm
//! id = "backend.simplify.predicates"
//! name = "conjunct-set predicate normalization"
//! sites = ["simplify_predicates_with_solver", "simplify_predicates_entry", "distinct_conjuncts", "simplify_predicates_with_budget", "simplify_conjunction_with_budget", "only_true_or_known", "known_defined_subterms", "expansion_obligations", "simplify_predicate_with_budget", "KnownConjuncts", "LevelConjuncts", "ShallowKey", "PredicateAssumptions", "written_predicate", "set_aside_definedness", "reattach_set_aside", "apply_predicate_theory", "match_predicate", "collect_predicate_term_pairs", "normalize_root", "normalize_hereditary"]
//! variable = "b = simplification budget; n = conjuncts; e = equalities among the known and additional conjuncts; s = predicate nodes of a visited sub-predicate; w = the nodes a key reads: a visited sub-predicate's top node and its operands, each through one \\not; c = assumed conjuncts that share its key; k = known predicates"
//! counters = ["SimplifyInvocations", "SimplifyAssumptionNodes", "SimplifyPredicateNodesVisited", "SimplifyConjunctNodes", "SimplifyKnownPredicates"]
//! span = "per call"
//! consumes = [{ type = "k_rust_backend::matching::MatchResult", role = "match result" }]
//!
//! [[cost]]
//! mode = "one round"
//! bound = "n predicate simplifications plus up to n rebuilds of PathConditionReplacements from e equalities, for at most b + 1 rounds; per round, one copy of each input conjunct and of the k known predicates other than \\top into the assumption list (the known ones are indexed borrowed), and one key per conjunct and known conjunct"
//!
//! [[cost]]
//! mode = "assumption lookups"
//! bound = "per visited sub-predicate and its simplified form: its key and its negation's, O(w) each, then one comparison with each of the c assumed conjuncts of each key, down to their first difference; the conjunct being simplified is skipped by its slot before any comparison, and no negation is built"
//!
//! [[cost]]
//! mode = "predicate equations (apply_predicate_theory)"
//! bound = "per visited sub-predicate: the equations of its top connective only (indexed at load), each matched against it as deep as its left-hand side; the sub-predicate is walked for a name shared with the equation, and the equation renamed apart, only when the equation matched, could match, or met a shared name; a quantifier hides from the assumptions under it only the assumed conjuncts that mention its variable, the conjunct being simplified not among them; before the equations, when its top connective has any, one walk of the sub-predicate, no deeper than the deepest left-hand side of those equations, that sets aside hoisted definedness conjuncts (written_predicate), with one ceil_term call per atom of each conjunction that holds a \\ceil, deferred, membership, absence or negation conjunct, and after an equation applies, one ceil_term call per conjunct atom of its result when a conjunct was set aside on the whole subject"
//!
//! [[cost]]
//! mode = "normalization of a simplified sub-predicate (normalize_root, normalize_hereditary)"
//! bound = "a connective's: one level over its simplified operands, which are hereditarily normalized, reading each operand's top node only, plus the comparisons that remove repeated conjuncts of the flattened conjunction; an atom's, which may conjoin the unsimplified conditions of its terms' simplification: one bottom-up pass over that result, O(its predicate nodes) plus the same comparisons"
//!
//! [[cost]]
//! mode = "ceil conjunct (known_defined_subterms)"
//! bound = "only in a round with a \\ceil conjunct: one walk of the known predicates' asserted terms down to their ceil_free subterms, each distinct subterm hashed once, then one set lookup per \\ceil conjunct"
//!
//! [[cost]]
//! mode = "opaque \\ceil or absence expansion (expansion_obligations)"
//! bound = "per ceil_term expansion of a \\ceil or absence atom: one containment test of each member against the assumption list (the known predicates and the conjunction's other conjuncts); only when a member besides the atom remains, one more walk of that whole list's asserted terms as in known_defined_subterms, not cached across expansions, then one set lookup per member; then, per remaining \\ceil member other than the atom, one definedness judgement of its subject (defined_where_its_arguments_are: defined_on_every_argument and implementation_chosen read the hook and its arguments, then builtin::evaluated_definedness evaluates the hook at most once, on constructor-like arguments), and per member it holds of, one ceil_term walk of the subject with, per obligation, one hash lookup among the members, one containment test against the assumption list and one hash lookup among the known-defined terms"
//!
//! [[cost]]
//! mode = "further pass of a \\ceil or absence atom's arm (settled)"
//! bound = "in that pass and in every conjunction simplification reached from the re-simplification of its result by the ceil or predicate theory, which keeps its assumptions: one comparison with the atom per conjunct, and per round, at the conjunct equal to the atom, one walk of the other conjuncts' current values, descending into conjunctions, with one key and containment test against the known predicates each, stopping at the first that is neither \\top nor known; one Option test per conjunct in every other conjunction simplification"
//!
//! [[cost]]
//! mode = "report retraction (retract_dropped)"
//! bound = "only when the call raised a report of an equation passed over on a kept subject: one search of the resulting predicates and of their term nodes that lack the evaluated attribute, each shared node once, stopping when every subject is found"
//!
//! [[cost]]
//! mode = "stated comparisons of the known predicates (with_stated_comparisons), on entry"
//! bound = "one walk of the k known predicates' conjunctions, reading each conjunct's top node and, for a Boolean fact, the comparison under its BOOL.not chain; nothing is allocated where no conjunct states a (dis)equality; otherwise, per Boolean fact, the (dis)equality it states and its converse (two predicates, the converse built from the two side handles after one comparison of the sides down to their first difference), per such predicate containment tests against the known list (O(k) comparisons, each down to the first difference), and one copy of the k predicate handles"
//! ```
//!
//! ```toml algorithm
//! id = "backend.simplify.condition_memo"
//! name = "equation-condition verdict memoization within a proof or an outermost condition"
//! sites = ["ConditionMemo::served", "ConditionMemo", "ConditionMemo::record", "ConditionMemo::intern_known", "ConditionMemo::intern_active", "ConditionMemo::intern_rule_id", "ConditionMemoProbe::new", "ConditionMemoProbe::into_pending", "InternTable::find", "InternTable::insert", "ConditionMemoScope", "condition_memo_scope", "condition_memo_aside", "Interned", "KeyView"]
//! variable = "q = predicates of the instantiated requires and of the binding obligations; k = known predicates; a = active rule-condition keys; f = path facts and e = diagnostics a decision noted and emitted"
//! counters = []
//! no_counter = "This procedure has no dedicated counter; a served verdict skips the decision, whose callees keep their own measurements."
//! span = "none"
//! invariant = "A kept verdict is Refuted or Indeterminate, from a decision outside an execution and outside any run with a console, with no Unspecified attempt or lineage open, no dismissed stack stop, and no undecided solver answer unless the solver's undecided answers are reproducible; its key holds everything that decision reads but the solver's answers. It is served only where the facts and diagnostics it holds are all a new decision would note and emit; a serve counts again the equation conditions and attempts its decision left undecided inside, and the verdict where it is Indeterminate."
//! tests = ["crates/k-rust-backend/src/simplify.rs"]
//!
//! [[cost]]
//! mode = "lookup (every nested equation-condition decision outside an execution and outside any run with a console)"
//! bound = "no allocation: the key's own part (the rule id, the anchor, the q predicates) is hashed where it is (term hashes are cached), and one set lookup of that hash ends the lookup where no kept key has the part; otherwise the memo's copies of the known list and the active set are found, each by one comparison with the copy last found at the caller's place, O(k) predicates compared down to the first difference and, for the active set, its size and kept hash and then O(a) nodes walked to the part it shares with the copy, the keys above that part compared pairwise (the copy's hashed once where both have many there), and where that fails one hash lookup by content, which hashes the known list and reads the active set's kept hash; then one map lookup, whose own part compares by content and whose shared parts by allocation. A hit replays f facts and e diagnostics in place of the decision; a miss copies the q predicate handles, for a verdict kept after the decision, which it pays (backend.simplify.term, rule condition)."
//!
//! [[cost]]
//! mode = "retention"
//! bound = "per kept verdict: its key's own part (q predicate handles, the anchor handle, a shared rule id), the hash of that part, its f facts, and one shared handle per diagnostic of the e it emitted (the diagnostics' content is shared with every other copy); per distinct known list and rule id, one copy (k predicate handles), and per distinct active set one handle on it, which keeps its a nodes alive and is counted as holding all of them, each shared by every key that names it, and at most 4,096 noted places of a caller's copy per kind. At most 65,536 verdicts and an estimate of 64 MiB of these allocations; reaching either clears the memo. The term nodes the keys hold are shared handles, kept alive until the outermost scope (a proof, or an outermost condition) closes or the memo clears."
//! ```
//!
//! Innermost (bottom-up) equational rewriting to a budgeted fixed point with priority groups,
//! builtin hooks, and evaluated-attribute memoisation: cost O(rounds x
//! |term| x candidates per node), rounds that are not determined ground function-theory steps
//! <= `max_iterations` per lineage (`RootStep`);
//! `Counter::SimplifyInvocations`, `Counter::SimplifyRounds`,
//! `Counter::SimplifyEquationAttempts`, `Counter::SimplifyEquationsRefutedByKey`,
//! `Counter::SimplifyBuiltinEvaluations`,
//! `Counter::SimplifyNodesSkippedEvaluated`, `Counter::SimplifyRetractionNodes`.
//! Conjunct-set predicate normalisation with conjunct indexes keyed by a predicate's top two
//! levels (`ShallowKey`; `KnownConjuncts` borrows the known predicates, `LevelConjuncts` keys the
//! conjunction's own conjuncts to their slots), one predicate simplification per conjunct per
//! round, budget-bounded re-entry through the ceil and predicate theories;
//! `Counter::SimplifyAssumptionNodes`, `Counter::SimplifyPredicateNodesVisited`,
//! `Counter::SimplifyConjunctNodes`, `Counter::SimplifyKnownPredicates`.

use std::{
    borrow::Cow,
    cell::{Cell, RefCell},
    collections::BTreeSet,
    ops::ControlFlow,
    sync::Arc,
};

use k_rust_kore::measure::{self, Algorithm, Counter};
use k_rust_kore::names::{BuiltinSort, WellKnownSymbol};
use rustc_hash::{FxHashMap, FxHashSet};

use crate::{
    builtin::{
        BuiltinEffect, BuiltinError, BuiltinResult, HookDefinedness, UnsupportedHookReason,
        evaluate_in_definition as evaluate_builtin,
        evaluate_in_execution as evaluate_builtin_in_execution, k_sequence_element,
        k_sequence_item,
    },
    condition::{
        Condition, Conjunct, ConsumedDefinedness, DecidedEquation, DeferredVariables,
        EquationInstance, InstantiatedCondition, MatchSolution, MatchedEquation,
    },
    deferred::{
        DeferredDecision, DeferredOutcome, Folded, ShortCircuit, bool_literal,
        deferred_obligations, deferred_positions,
    },
    definedness::{ceil_term, terms_apart},
    definition::BackendDefinition,
    diagnostic::{self, BackendDiagnostic, Occurrences, Subject},
    evaluation::EvaluationMode,
    matching::{
        Bindings, CollectionMatchHint, CollectionMatches, DecidedSolutions, InjectionEquality,
        MatchFailed, MatchMode, MatchResult, SortGraph, UndecidedReason,
        match_collection_remainders_with_hint, match_equation_in_definition,
        match_injection_equality, match_term_pairs_in_definition,
    },
    path_facts::{FactSet, ReadingOutcome},
    rewrite::{
        Pattern, Truth, check_concreteness, normalize_pattern_substitution, predicate_root_truth,
        predicate_truth, predicates_truth, retain_substitution_predicates,
        violates_finite_constructor_domain,
    },
    rule::{
        Absence, Predicate, PredicateRewriteRule, RewriteRule, RuleAttributes, RuleOrigin, RuleRhs,
        applicable_groups, mentions_any, mentions_free, rename_apart, rename_predicate_rule_apart,
        term_index,
    },
    smt::{NoSolver, SmtError, SmtSolver, TranslationError, Validity},
    stop::{self, Layered, Stoppable, Unwind},
    substitution::{Substitution, compose, substitute, substitution_binding},
    term::{
        DomainKind, Symbol, Term, TermKind, Variable, VariableKind,
        head::{
            CertifiedOnly, Head, NormalFormCertificate, RootComparison, classify_value,
            compare_roots,
        },
    },
    transition::{ExecutionEvaluationContext, ExecutionIoState},
};

pub(crate) mod active;
mod log;
pub(crate) mod normal_forms;
mod result;
pub(crate) mod scan;

use crate::coverage::{Selection, by_priority, every};
pub(crate) use active::ActiveConditions;
pub use log::{Iter as LogIter, Log};
pub(crate) use result::FoundBottom;
use result::{Accumulated, AccumulatedMark, HookOutcome};
pub use result::{Simplification, SimplificationParts};
use scan::{
    EquationAttempt, FunctionTheory, GroupScan, IndeterminateAttempts, SetAsideRequires,
    SimplificationTheory, TermTheory, TheoryScan, UntriedGuards, scan_group, scan_instances,
    scan_term_theory,
};

/// Default equation iterations allowed for each simplification fixed point.
///
/// The budget counts the rounds of one lineage whose root rewrite is a simplification rule, a
/// builtin, or a function equation on a symbolic redex or with residual constraints. A function
/// equation applied to a variable-free redex with a determined result is the definition's own
/// computation and is not counted; its divergence ends through cancellation, the step deadline,
/// or the stack guard, each returned as a stop on the outer layer of the simplifier's result.
pub const DEFAULT_MAX_SIMPLIFICATION_ITERATIONS: usize = 100;

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum BudgetPolicy {
    #[default]
    Fail,
    KeepPartial,
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum BudgetSubject {
    Term,
    Predicates,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct BudgetExhaustion {
    pub limit: usize,
    pub subject: BudgetSubject,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SimplificationOptions {
    pub max_iterations: usize,
    pub budget: BudgetPolicy,
}

impl Default for SimplificationOptions {
    fn default() -> Self {
        Self {
            max_iterations: DEFAULT_MAX_SIMPLIFICATION_ITERATIONS,
            budget: BudgetPolicy::Fail,
        }
    }
}

impl SimplificationOptions {
    /// Evaluate to a fixed point with no bound on equation iterations.
    ///
    /// The default bound ([`DEFAULT_MAX_SIMPLIFICATION_ITERATIONS`]) stops a lineage that needs
    /// more counted rounds, even when its evaluation would terminate; this mode removes that
    /// bound, so the iteration counter never interrupts evaluation. Evaluation can still stop
    /// before the normal form: through cancellation tokens and step deadlines, and through the
    /// stack guard, which stops an evaluation that nests deeper than the stack it has left with
    /// [`StopCause::StackExhausted`](crate::stop::StopCause::StackExhausted), even when that
    /// evaluation would terminate.
    pub const fn unbounded() -> Self {
        Self {
            max_iterations: usize::MAX,
            budget: BudgetPolicy::Fail,
        }
    }

    pub const fn keep_partial(max_iterations: usize) -> Self {
        Self {
            max_iterations,
            budget: BudgetPolicy::KeepPartial,
        }
    }
}

/// An application of a symbol the definition declares `total` (or `functional`) that one of the
/// symbol's own equations, or its own hook, reduced to `\bottom`.
///
/// The hook route ([`ContradictingAxiom::Hook`]): a hook's semantics are axioms of the definition
/// as its equations are, and where the text states the application undefined in every model
/// (`builtin::Undefinedness::Stated`: `#False`, `#Bottom`, "not total" with the inputs named, or
/// a description no element satisfies, such as kk:t174's `chrChar` off `[0, 0x10FFFF]` and
/// `ordChar` off one code point, or a stated domain an argument falls outside, such as kk:t466's
/// `String2Int` off INT's syntax), the symbol's `total` declaration contradicts it at defined
/// arguments: the theory has no model there. The application is `\bottom` as the hook states,
/// and the record names the symbol, the hook and the input, and cites the entry that settles
/// that hook's no value there ([`ContradictedTotal::hook_entry`]). Only the application at which the
/// hook was evaluated is checked: a definition whose other sentences imply such an application
/// elsewhere is not looked for. It is innermost as an equation's record is: a `total` equation
/// whose result reaches it is not named in its place.
///
/// The attribute states that every application of the symbol to defined arguments denotes
/// exactly one element; the equation `f(args) = rhs` is an axiom of the same definition. When
/// the arguments are defined (they were simplified before the equation fired, without becoming
/// `\bottom`) and the instantiated `rhs` simplifies to `\bottom` (`undefined_term` is the
/// innermost undefined builtin application or repeated collection it reached), the two axioms
/// contradict each other on this application. The backend keeps trusting the attribute
/// elsewhere and changes no verdict of its own for it: the record names the symbol, the equation
/// and the input on which the definition is inconsistent. What a run answers for it is the
/// front end's: `krun`, `kore-exec` and RPC `execute` answer "no model" for a ground record and
/// "possibly no model" for a non-ground one, and withhold the finals either way
/// (`k_rust::backend::execution::claim_means_no_model`).
///
/// Only the equation applied last to a `total` application before the undefined term appeared
/// in the same lineage is named, and an application nested in the result reports itself first
/// (innermost), so the named equation is the one whose own result is undefined.
///
/// The result reaches `\bottom` by other routes too: an equation whose right-hand side is
/// `#Bottom` or whose `ensures` is refuted, applied in the result or as the `total` equation
/// itself, or a subterm whose bindings an equation finds empty. The claim is contradicted
/// alike, and the record names the term where `\bottom` was found (`FoundBottom`): the
/// application itself when the equation's own result is `\bottom`. Such a record is only noted;
/// it is not carried by the simplification (`Simplification::contradicted_total` goes with an
/// undefined term, which an undefined step's halt names).
///
/// Each one is also noted where it is found, as a contradicted claim of the paths whose
/// decisions rest on it and of the run (`crate::path_facts::ContradictedClaim`), whatever becomes
/// of the simplification's result.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ContradictedTotal {
    /// The application the equation rewrote, or the hook evaluated, with its arguments already
    /// simplified.
    pub application: Term,
    /// The equation's `UNIQUE_ID`; for a hook, `builtin:` and the hook's name, as the applied
    /// rules of a hook's step name it.
    pub rule_id: String,
    /// The equation's label, when it has one; `None` for a hook.
    pub label: Option<String>,
    /// Where the equation is written (its first origin), when the KORE carries it; `None` for a
    /// hook.
    pub origin: Option<RuleOrigin>,
    /// The axiom that reduced the application to `\bottom`.
    pub axiom: ContradictingAxiom,
    /// The undefined term the equation's result reached, or the term at which it was found
    /// `\bottom` otherwise (`application` itself when the equation's own result is `\bottom`, and
    /// for a hook).
    pub undefined_term: Term,
    /// The facts of the text that state the application exactly one value, the other half of
    /// the contradiction: each alone, with the axiom, leaves the text no model there.
    pub one_value: OneValueFacts,
    /// What gives the application no value, the first half of the contradiction.
    pub source: NoValueSource,
}

/// What gives a [`ContradictedTotal`]'s application no value. A reader names the entry that
/// settles that half of the contradiction by it: only an equation's condition is
/// kk:t190-eq-ens-total's (an `ensures` false at the instance gives the application no value,
/// its reason (1); kk:t15-eq-ensures).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NoValueSource {
    /// The equation applies at the instance and its condition, the `ensures`, is false there:
    /// the equation's own result is `\bottom` though its right side is a term
    /// (kk:t15-eq-ensures [ruling] (2)).
    EquationCondition,
    /// The equation's right side is `\bottom`: it states the application the empty set
    /// (kk:t128-eq-rhs-bottom).
    EmptyRightSide,
    /// The equation's result reached a term with no value after the equation's step: an undefined
    /// builtin application, a repeated collection, or an application an inner equation or hook
    /// gives no value ([`ContradictedTotal::undefined_term`]).
    ReachedUndefined,
    /// The symbol's hook states the application no value ([`ContradictingAxiom::Hook`]), a set's
    /// or map's concatenation hook at a repeated element or key among them.
    Hook,
}

impl NoValueSource {
    /// The source of an equation's own result found `\bottom` at the root step that applied
    /// `rule`: its right side where that is `\bottom`, otherwise its condition, the `ensures`,
    /// refuted (the root step's result conjoins `\bottom` by no other route,
    /// `Lineage::after_root`). An equation with neither is read as its right side's.
    fn own_result(rule: &RewriteRule) -> Self {
        if !matches!(rule.rhs, crate::rule::RuleRhs::Bottom) && !rule.ensures.is_empty() {
            Self::EquationCondition
        } else {
            Self::EmptyRightSide
        }
    }
}

/// Which facts of the text state that an application of a symbol has exactly one value, as a
/// [`ContradictedTotal`] records them at its application. More than one may hold; each states
/// the one value by itself, so each, with the axiom that gives the application no value,
/// suffices for the contradiction.
///
/// They are read from the symbol's declaration and the text's written sentences at the
/// application's instance, and ask nothing: a record is made only where a step concluded the one
/// value (`is_total_application`, `claimed_one_value`), and that step asked the reading a
/// fact rests on ([`Self::functional_axiom`]) and recorded it on the path.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct OneValueFacts {
    /// The symbol carries `function{}()` beside `total{}()`, which together state exactly one
    /// value at every argument (kk:t465-total-with-function). Recorded whatever else the symbol
    /// carries, its hook included: whether a hooked symbol's attributes state its value is the
    /// reader's to decide, the record keeps the fact.
    pub total_attribute: bool,
    /// A written sentence `\exists V. V = f(X̄)` (form F1) states it at the application's
    /// instance (introduction-to-matching-logic.tex:960-964;
    /// `crate::term::StatedSymbolFacts::one_value_at`).
    pub written_sentence: bool,
    /// The one value rests on `functional{}()` alone, under the reading `functional-axiom` of
    /// kk:t397-functional-attribute-alone, which the step that concluded it took and recorded.
    pub functional_axiom: bool,
}

impl OneValueFacts {
    /// The facts that state one value of `symbol`'s instance at `sort_arguments`.
    fn of(symbol: &Symbol, sort_arguments: &[crate::term::Sort]) -> Self {
        let attributes = &symbol.attributes;
        Self {
            total_attribute: attributes.total_declared_with_function(),
            written_sentence: attributes.stated_facts().one_value_at(sort_arguments),
            functional_axiom: attributes.one_value_rests_on_functional_axiom_at(sort_arguments),
        }
    }

    /// The facts at `application`, an application of a symbol; none for any other term.
    fn at(application: &Term) -> Self {
        match application.kind() {
            TermKind::Application {
                symbol,
                sort_arguments,
                ..
            } => Self::of(symbol, sort_arguments),
            _ => Self::default(),
        }
    }
}

/// What a [`ContradictedTotal`] names as contradicting the `total` claim.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ContradictingAxiom {
    /// One of the symbol's equations, by its attributes, by which a diagnostic names it
    /// ([`RuleAttributes::diagnostic_name`]); `rule_id`, `label` and `origin` are the parts of
    /// them a reply carries.
    Equation(RuleAttributes),
    /// The symbol's hook, named here, whose stated semantics give the application no value.
    Hook(String),
}

impl ContradictedTotal {
    /// The symbol whose `total` (or `functional`) attribute is contradicted: the application's,
    /// or, for a set or map holding an element or key twice ([`Self::repeated_collection`]),
    /// its concatenation symbol, of which the collection is an application.
    pub fn symbol(&self) -> &str {
        match self.application.kind() {
            TermKind::Application { symbol, .. } => symbol.name.as_ref(),
            TermKind::Set { definition, .. } => definition.symbols.concat.as_ref(),
            TermKind::Map { definition, .. } => definition.symbols.concat.as_ref(),
            _ => unreachable!("a contradicted total is recorded only for an application"),
        }
    }

    /// Whether the contradicted claim of one value rests on `functional{}()` alone
    /// (`SymbolAttributes::one_value_rests_on_functional_axiom_at` at the application's
    /// instance): the claim is that attribute's under kk:t397-functional-attribute-alone's
    /// reading `functional-axiom`, which the record holds under, and no `total` declaration
    /// or written sentence makes it.
    pub fn rests_on_functional_attribute(&self) -> bool {
        rests_on_functional_attribute(&self.application)
    }

    /// Whether the contradicted symbol ([`Self::symbol`]) carries a hook: a set's or map's
    /// concatenation always does ([`Self::repeated_collection`]). The equation route's symbol
    /// may carry one too.
    pub fn symbol_hooked(&self) -> bool {
        match self.application.kind() {
            TermKind::Application { symbol, .. } => symbol.attributes.hook.is_some(),
            _ => true,
        }
    }

    /// The kk entry a record of the hook route cites ([`ContradictingAxiom::Hook`]) beside the
    /// symbol's `total` declaration: the entry that settles the no value the hook states at this
    /// application's arguments (kk:t174-chr-off-range for `chrChar` and `ordChar` off the
    /// characters, kk:t466-string-int-conversions-off-syntax and kk:t173-string2base-sign for the
    /// integer conversions off their domains; `builtin::stated_no_value_entry`). A `total`
    /// declaration against a settled no value leaves the whole text no model (a8's ruling,
    /// kk:t340; kk:t296-total-silent-hook covers only arguments where the text is silent). The
    /// step is `\bottom` and the contradiction is noted. `None` for an equation's record, and for
    /// a hook whose stated no value no kk entry settles: its own text states it.
    pub fn hook_entry(&self) -> Option<&'static str> {
        let ContradictingAxiom::Hook(hook) = &self.axiom else {
            return None;
        };
        let TermKind::Application { arguments, .. } = self.application.kind() else {
            return None;
        };
        crate::builtin::stated_no_value_entry(hook, arguments)
    }

    fn new(
        application: Term,
        rule: &RewriteRule,
        undefined_term: Term,
        source: NoValueSource,
    ) -> Box<Self> {
        Box::new(Self {
            one_value: OneValueFacts::at(&application),
            application,
            rule_id: rule.attributes.unique_id.clone(),
            label: rule.attributes.label.clone(),
            origin: rule.attributes.origins.first().cloned(),
            axiom: ContradictingAxiom::Equation(rule.attributes.clone()),
            undefined_term,
            source,
        })
    }

    /// The record of `hook` stating `application`, an application of a `total` symbol, undefined.
    fn hook(application: Term, hook: &str) -> Box<Self> {
        Box::new(Self {
            one_value: OneValueFacts::at(&application),
            undefined_term: application.clone(),
            application,
            rule_id: format!("builtin:{hook}"),
            label: None,
            origin: None,
            axiom: ContradictingAxiom::Hook(hook.to_owned()),
            source: NoValueSource::Hook,
        })
    }

    /// The record of a set or map `collection` holding an element or key twice, where its
    /// concatenation symbol has exactly one value at every argument by a fact of the text (its
    /// `total` declaration or a written one-value sentence, [`is_total_application`]'s test).
    ///
    /// The collection is the concatenation of its items, so the repeat is an application of
    /// the concatenation symbol whose two operands share an element or key. The symbol's hook
    /// states that application empty (`root_builtin`: concatenation is defined only on disjoint
    /// operands; kk:t35-set-concat-overlap, kk:t36-map-concat), and the text's fact states it
    /// exactly one element: no subset of the carrier is both, at operands that are defined, and
    /// the lineage notes the record only where they are (`Lineage::after_root`). Under any
    /// bracketing of the items, the innermost concatenation that is empty has defined operands,
    /// so the contradiction holds at an application every model has. `None` where the symbol
    /// has no such fact, or no hook.
    fn repeated_collection(definition: &BackendDefinition, collection: &Term) -> Option<Box<Self>> {
        let concat = match collection.kind() {
            TermKind::Set { definition, .. } => &definition.symbols.concat,
            TermKind::Map { definition, .. } => &definition.symbols.concat,
            _ => return None,
        };
        let symbol = definition.symbols().get(concat)?;
        let one_value = symbol.attributes.is_computed()
            && symbol.sort_variables.is_empty()
            && symbol
                .attributes
                .has_one_value_at(crate::term::OneValue::Exactly, &[]);
        if one_value {
            symbol.note_definedness_trusted();
        }
        let hook = symbol.attributes.hook.as_deref()?;
        one_value.then(|| {
            let mut record = Self::hook(collection.clone(), hook);
            // A collection is no application term, so its concatenation symbol's facts are
            // read here, at the symbol's only instance.
            record.one_value = OneValueFacts::of(symbol, &[]);
            record
        })
    }
}

/// Whether `term` is an application of a symbol the definition declares `total` or `functional`,
/// or of which a written F1 sentence states one value at the application's instance.
fn is_total_application(term: &Term) -> bool {
    match term.kind() {
        TermKind::Application {
            symbol,
            sort_arguments,
            ..
        } if symbol.attributes.is_computed()
            && symbol
                .attributes
                .has_one_value_at(crate::term::OneValue::Exactly, sort_arguments) =>
        {
            symbol.note_definedness_trusted();
            true
        }
        _ => false,
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PatternSimplification {
    pub pattern: Pattern,
    pub applied_rules: Vec<String>,
    pub effects: Vec<BuiltinEffect>,
}

/// Why a simplification could not produce its answer, a fact about the term or predicates asked
/// about under the definition and the backend's capabilities.
///
/// A stop (a cancelled request, a passed step deadline, a failed solver prelude, an exhausted
/// native stack) is not a failure of the simplification: it is returned on the outer layer of
/// every entry point's result (design CBC-04), and this type has no variant that can spell one,
/// so a caller's fallback on a failure cannot turn a missing answer into a decision:
///
/// ```compile_fail,E0599
/// use k_rust_backend::{simplify::SimplificationError, stop::StopCause};
///
/// let _ = SimplificationError::Stopped(StopCause::Cancelled);
/// ```
///
/// A failure is a value of the failure layer:
///
/// ```
/// use k_rust_backend::simplify::SimplificationError;
///
/// let _ = SimplificationError::DisjunctiveResult { rule_id: "rule".into(), alternatives: 2 };
/// ```
impl SimplificationError {
    /// A hook evaluation's failure as the simplification's: a stop at an open point stays one
    /// ([`Self::OpenPoint`]), which a step reports as its open-point cause and a condition never
    /// reads as merely undecided; every other failure is [`Self::Builtin`].
    pub(crate) fn of_builtin(failure: BuiltinError) -> Self {
        match failure {
            BuiltinError::OpenPoint { points, term } => Self::OpenPoint { points, term },
            failure => Self::Builtin(failure),
        }
    }
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum SimplificationError {
    /// The condition cannot be stated faithfully for simplification or solver decisions.
    UnstatedDefinedness {
        reason: String,
    },
    Builtin(BuiltinError),
    DisjunctiveResult {
        rule_id: String,
        alternatives: usize,
    },
    Smt {
        rule_id: String,
        error: SmtError,
    },
    SmtPredicate {
        predicate: Box<Predicate>,
        error: SmtError,
    },
    IterationLimit {
        limit: usize,
        term: Term,
    },
    /// The evaluation of a term reached `term` again after `steps` equation steps, each a
    /// determined step on a ground application that charges no budget, with nothing read or
    /// written and no attempt open between: each step is a function of the term it rewrites, so
    /// the evaluation repeats those steps without end and the term has no normal form to give
    /// (`Lineage::root_step`).
    EvaluationCycle {
        steps: usize,
        term: Term,
    },
    PredicateIterationLimit {
        limit: usize,
        predicate: Predicate,
    },
    InvalidBuiltinResultSymbol {
        hook: &'static str,
        symbol: &'static str,
    },
    UnsupportedHook {
        hook: String,
        reason: UnsupportedHookReason,
        term: Term,
    },
    /// The evaluation stopped at a step depending on `point`'s parameter, taking no reading of
    /// it ([`crate::open_point`]), at `term`: a set of a sort at which the concatenation of sets
    /// with an element in common depends on hook-at-declared-sort
    /// ([`crate::term::SetSortKind::repeat_open_point`]) holding an element twice, where the
    /// work takes no reading of it (a strict run, or work that must hold in every reading), or an
    /// application an equation holding an out-of-range machine-integer literal may rewrite
    /// (mint-literal-out-of-range), or an application an `owise` equation applies to where a
    /// non-executable equation of its function may match (equation-nonexecutable-beside-owise,
    /// `scan`). It names the parameter instead of answering `\bottom` or a value. `points` is the
    /// set the stop is open at (`open_point::OpenPoints`), one point at each of these.
    OpenPoint {
        points: crate::open_point::OpenPoints,
        term: Term,
    },
    /// The evaluation stopped at `term`, a ground application whose `owise` equation's written
    /// premise is undecided there: an equation the premise waits on, or the premise itself, is
    /// neither shown to apply nor refuted at the application (`scan`). Whether the `owise`
    /// equation states the application's value is then not decided, so a run stops there,
    /// taking no reading of the premise, instead of reading the unevaluated application as the
    /// function's value.
    UndecidedPremise {
        term: Term,
    },
}

/// The result of a simplification inside this module: `?` propagates a stop and a failure alike.
/// Every entry point returns it layered ([`Layered::layered`]): the stop outside, the failure
/// inside, so that a caller's fallback on a failure cannot see a stop.
type SimplifyResult<T> = Result<T, Unwind<SimplificationError>>;

/// Simplify `term` without a solver.
///
/// Like every entry point of the simplifier, the result has two layers: the outer `Err` is a
/// [`Stop`](crate::stop::Stop) (the request was cancelled, the step deadline passed, the
/// solver's prelude failed, or the thread's stack ran low), for which no answer exists; the
/// inner `Result` is the simplification or its failure. A fallback on a failure is written
/// against the inner layer, after `?` (see [`simplify_predicates_with_solver`]).
pub fn simplify(
    definition: &BackendDefinition,
    term: &Term,
    options: SimplificationOptions,
) -> Stoppable<Result<Simplification, SimplificationError>> {
    simplify_with_solver(definition, term, &[], options, &NoSolver)
}

/// Simplify `term` under `known_predicates` with `solver`.
///
/// The readings of open parameters the work took outside every reading scope are the result's
/// [`Simplification::readings`] (`open_point::read_outside_scopes`): a point that work in no
/// scope answers as a default-mode run does is answered here, and its reading given with the
/// answer. Inside a scope the work reads and records there, and the field is empty.
pub fn simplify_with_solver(
    definition: &BackendDefinition,
    term: &Term,
    known_predicates: &[Predicate],
    options: SimplificationOptions,
    solver: &dyn SmtSolver,
) -> Stoppable<Result<Simplification, SimplificationError>> {
    let (result, readings) = crate::open_point::read_outside_scopes(|| {
        simplify_with_optional_execution(definition, term, known_predicates, options, solver, None)
            .layered()
    });
    Ok(result?.map(|mut simplification| {
        simplification.set_readings(readings);
        simplification
    }))
}

/// `term` with each of its maximal ground subterms that lacks the evaluated mark, and that a
/// simplification of `term` would evaluate, replaced by its simplification under no assumption,
/// and the conditions those simplifications conjoin to their terms, each once.
///
/// A ground term has no variable, so it denotes the same element (or none) under every
/// valuation; a simplification under no assumption states `g = g'` together with its conditions
/// on every valuation, so replacing `g` by `g'` and conjoining the conditions gives a term that
/// denotes the same set as `term` everywhere, whatever path condition a later use reads it under.
///
/// The walk keeps the invariant of `crate::deferred`: the operands that `#if`, `andThenBool` and
/// `orElseBool` do not evaluate are never simplified, only their definedness stated, since
/// evaluating one could diverge where the conditional guards a recursion. Of a non-ground
/// application of those hooks (`deferred::ShortCircuit`) the walk enters only the deciding
/// operand, which every simplification of the application evaluates, and keeps the others as
/// written; a ground one is simplified whole, by the simplifier, which keeps the invariant itself.
/// Every other node's children are operands a simplification evaluates.
///
/// A subterm is replaced only when its simplification decided every equation condition and
/// equation attempt it met: a decision reached with no assumption is reached on a closed formula
/// and holds under every consistent path condition, so the result is the one a simplification of
/// the subterm under such a path condition reaches wherever it reaches the same decisions. A
/// subterm whose simplification left a decision undecided (a function equation's or a
/// simplification lemma's; a lemma does not block, so a lower one may apply in its place), fails
/// (a budget the caller's options make a failure included) or performs a builtin effect is kept
/// as written, for a later simplification under its own path condition to take up as it would
/// have. Equal ground subterms are simplified once. A stop is returned.
pub(crate) fn simplify_ground_subterms(
    definition: &BackendDefinition,
    term: &Term,
    options: SimplificationOptions,
    solver: &dyn SmtSolver,
) -> Stoppable<(Term, Vec<Predicate>)> {
    let mut conditions = Vec::new();
    let mut simplified = FxHashMap::<Term, Term>::default();
    // `None`: the term is still to be entered; `Some(count)`: its `count` children are rebuilt
    // on top of `rebuilt`. The walk keeps its pending work on the heap, as
    // `replace_terms_bottom_up` does; it enters no ground subterm.
    let mut pending = vec![(term.clone(), None::<usize>)];
    let mut rebuilt = Vec::<Term>::new();
    while let Some((current, state)) = pending.pop() {
        match state {
            None if current.attributes().variables.is_empty() => {
                let value = match simplified.get(&current) {
                    Some(value) => value.clone(),
                    None => {
                        let value = simplify_ground_subterm(
                            definition,
                            &current,
                            options,
                            solver,
                            &mut conditions,
                        )?;
                        simplified.insert(current, value.clone());
                        value
                    }
                };
                rebuilt.push(value);
            }
            None => {
                // The children the walk enters; the operands a short-circuit hook may leave
                // unevaluated are kept as written.
                let entered = |index: usize| {
                    crate::deferred::ShortCircuit::of(&current).is_none() || index == 0
                };
                let mut children = Vec::new();
                let mut index = 0;
                let _ = current.try_map_children(|child| {
                    if entered(index) {
                        children.push(child.clone());
                    }
                    index += 1;
                    Ok::<_, std::convert::Infallible>(child.clone())
                });
                pending.push((current, Some(children.len())));
                pending.extend(children.into_iter().rev().map(|child| (child, None)));
            }
            Some(count) => {
                let mut children = rebuilt.split_off(rebuilt.len() - count).into_iter();
                let short_circuit = crate::deferred::ShortCircuit::of(&current).is_some();
                let mut index = 0;
                let term = current
                    .try_map_children(|child| {
                        let entered = !short_circuit || index == 0;
                        index += 1;
                        Ok::<_, std::convert::Infallible>(if entered {
                            children
                                .next()
                                .expect("one rebuilt child per entered child")
                        } else {
                            child.clone()
                        })
                    })
                    .expect("an infallible term transformation cannot fail");
                rebuilt.push(term);
            }
        }
    }
    let term = rebuilt.pop().expect("the walk rebuilds the root");
    Ok((term, conditions))
}

/// One ground subterm for [`simplify_ground_subterms`]: its simplification under no
/// assumption, with its conditions added to `conditions`, or the subterm itself.
fn simplify_ground_subterm(
    definition: &BackendDefinition,
    term: &Term,
    options: SimplificationOptions,
    solver: &dyn SmtSolver,
    conditions: &mut Vec<Predicate>,
) -> Stoppable<Term> {
    if term.attributes().evaluated {
        return Ok(term.clone());
    }
    let undecided_from = UNDECIDED.get();
    let simplified = simplify_with_solver(definition, term, &[], options, solver)?;
    // A decision left undecided with no assumption may be reached under a state's constraints,
    // and a simplification lemma passed over for it lets a lower one apply in its place
    // (`scan::scan_term_theory`): the result is then not the one every consistent path condition
    // gives, so the subterm is kept for the checks to simplify under theirs.
    if UNDECIDED.get() != undecided_from {
        return Ok(term.clone());
    }
    let Ok(simplification) = simplified else {
        return Ok(term.clone());
    };
    let parts = simplification.into_parts();
    // A partial result (`exhausted`) arises only under a keep-partial budget policy; under the
    // proof's options an exhausted budget is a failure, kept as written above. A partial result
    // is kept as written too, so that a caller with either policy prepares nothing a later
    // simplification would not reach from the written form.
    if !parts.effects.is_empty() || parts.exhausted.is_some() {
        return Ok(term.clone());
    }
    for condition in parts.conditions.into_predicates() {
        if !conditions.contains(&condition) {
            conditions.push(condition);
        }
    }
    Ok(parts.term)
}

pub(crate) fn simplify_in_execution_with_solver(
    definition: &BackendDefinition,
    term: &Term,
    known_predicates: &[Predicate],
    options: SimplificationOptions,
    solver: &dyn SmtSolver,
    execution: &mut ExecutionEvaluationContext,
) -> Stoppable<Result<Simplification, SimplificationError>> {
    simplify_with_optional_execution(
        definition,
        term,
        known_predicates,
        options,
        solver,
        Some(execution),
    )
    .layered()
}

/// The term simplifier's entry: a report of an equation passed over on a subterm survives only if
/// the result, its term or the conditions it carries, still holds that subterm
/// ([`diagnostic::retract_dropped`]).
fn simplify_with_optional_execution(
    definition: &BackendDefinition,
    term: &Term,
    known_predicates: &[Predicate],
    options: SimplificationOptions,
    solver: &dyn SmtSolver,
    execution: Option<&mut ExecutionEvaluationContext>,
) -> SimplifyResult<Simplification> {
    diagnostic::retract_dropped(
        || {
            simplify_term_entry(
                definition,
                term,
                known_predicates,
                options,
                solver,
                execution,
            )
        },
        |result| {
            result
                .as_ref()
                .ok()
                .map(|simplified| Occurrences::of([&simplified.term], simplified.conjoined()))
        },
    )
}

fn simplify_term_entry(
    definition: &BackendDefinition,
    term: &Term,
    known_predicates: &[Predicate],
    options: SimplificationOptions,
    solver: &dyn SmtSolver,
    execution: Option<&mut ExecutionEvaluationContext>,
) -> SimplifyResult<Simplification> {
    let _apart = crate::rule::ApartScope::enter();
    let _domain = crate::term::domain::DomainScope::enter(definition);
    let _hook_values = crate::deferred::HookValueScope::enter(definition);
    let _span = measure::algorithm_span(Algorithm::BackendSimplifyTerm);
    measure::bump(Counter::SimplifyInvocations);
    let _budget = OwnBudget::enter();
    let mut remaining = options.max_iterations;
    let active_conditions = ActiveConditions::new();
    // The caller's Boolean comparison facts, read also as the (dis)equalities they state.
    let known_predicates = with_stated_comparisons(definition, known_predicates);
    let path_condition = PathConditionReplacements::new(&known_predicates);
    let assumptions = TermAssumptions {
        predicates: &known_predicates,
        path_condition: &path_condition,
    };
    let result = simplify_with_budget(
        definition,
        term,
        &assumptions,
        options,
        &mut remaining,
        &active_conditions,
        solver,
        execution,
    )?;
    if let Some(exhausted) = result.exhausted {
        diagnostic::emit(BackendDiagnostic::SimplificationBudgetExhausted {
            limit: exhausted.limit,
            subject: exhausted.subject,
        });
    }
    Ok(result)
}

/// Simplify a constrained term while retaining and normalizing its path constraints.
pub fn simplify_pattern_with_solver(
    definition: &BackendDefinition,
    pattern: &Pattern,
    options: SimplificationOptions,
    solver: &dyn SmtSolver,
) -> Stoppable<Result<Pattern, SimplificationError>> {
    Ok(
        simplify_pattern_details_with_solver(definition, pattern, options, solver)?
            .map(|simplified| simplified.pattern),
    )
}

/// Simplify a constrained term while retaining the equation trace and builtin effects produced
/// by term simplification. Execution needs this richer form when normalizing terminal, cut-point,
/// and branching payloads before returning them to a caller.
pub(crate) fn simplify_pattern_details_with_solver(
    definition: &BackendDefinition,
    pattern: &Pattern,
    options: SimplificationOptions,
    solver: &dyn SmtSolver,
) -> Stoppable<Result<PatternSimplification, SimplificationError>> {
    diagnostic::retract_dropped(
        || simplify_pattern_details(definition, pattern, options, solver),
        |result| {
            result.as_ref().ok().map(|simplified| {
                Occurrences::of([&simplified.pattern.term], &simplified.pattern.constraints)
            })
        },
    )
    .layered()
}

fn simplify_pattern_details(
    definition: &BackendDefinition,
    pattern: &Pattern,
    options: SimplificationOptions,
    solver: &dyn SmtSolver,
) -> SimplifyResult<PatternSimplification> {
    let mut pattern = pattern.clone();
    let retained_substitution =
        normalize_pattern_substitution(&mut pattern, definition.sort_graph());
    let simplified = simplify_with_optional_execution(
        definition,
        &pattern.term,
        &pattern.constraints,
        options,
        solver,
        None,
    )?
    .into_parts();
    let mut constraints = pattern.constraints;
    for constraint in simplified.conditions {
        if !constraints.contains(&constraint) {
            constraints.push(constraint);
        }
    }
    let mut constraints =
        simplify_predicates_with_solver(definition, &constraints, &[], options, solver)??;
    if constraints
        .iter()
        .any(|constraint| predicate_refutes_term(constraint, &simplified.term))
    {
        constraints = vec![Predicate::False];
    }
    constraints.retain(|constraint| !ceil_entailed_by_term(constraint, &simplified.term));
    let mut constraints = discharge_valid_constraints(definition, constraints, solver)?;
    retain_substitution_predicates(
        &mut constraints,
        &retained_substitution,
        definition.sort_graph(),
    );
    let mut pattern = Pattern {
        term: simplified.term,
        constraints,
    };
    normalize_pattern_substitution(&mut pattern, definition.sort_graph());
    Ok(PatternSimplification {
        pattern,
        applied_rules: simplified.applied_rules,
        effects: simplified.effects,
    })
}

/// Whether `predicate` is `\ceil(t)` for a `t` whose definedness `term` already entails.
///
/// Symbol application is strict, so the pattern `C[t] /\ P` has an element only where `t` has
/// one, and `\ceil(t) /\ C[t] /\ P = C[t] /\ P`. The port drops the conjunct only when the
/// context `C` consists of total symbols (constructors, cells, injections, `kseq`, `dotk`, and
/// collections), whose own definedness is not an open obligation. Under a partial application
/// the conjunct stays explicit, as the obligation `ceil_term` reports for that application.
///
/// The opaque `\ceil` of a collection whose value rests on the reading `hook-carries` of
/// hook-at-declared-sort (`term::element_open_point`), the atom the definedness walk leaves
/// where it takes no reading, also stays explicit, though the term entails it (a8 Q-C3): where
/// it is undecided, the pattern holds only where it holds, and a pattern that does not state it
/// reads as unconditional, so an answer would appear without the condition it carries (as a
/// proof's `start_defined_where` states the start's, a8 Q69). Keeping an entailed conjunct
/// denotes the same instances in every reading, so no reading is asked here.
fn ceil_entailed_by_term(predicate: &Predicate, term: &Term) -> bool {
    let (Predicate::Ceil(subject) | Predicate::Defined(subject)) = predicate else {
        return false;
    };
    crate::term::element_open_point(subject.kind()).is_none()
        && occurs_under_total_context(term, subject)
}

/// Whether `predicate` states only the definedness of `term` itself: `\ceil(t)` or `Defined(t)`
/// of a `t` under a total context of `term`, which `term` entails ([`ceil_entailed_by_term`],
/// the collection kept explicit included). A pattern whose constraints are all such denotes
/// `term` where it exists and nothing else: for a ground `term`, at most one configuration.
pub(crate) fn states_the_terms_own_definedness(predicate: &Predicate, term: &Term) -> bool {
    let (Predicate::Ceil(subject) | Predicate::Defined(subject)) = predicate else {
        return false;
    };
    occurs_under_total_context(term, subject)
}

fn occurs_under_total_context(term: &Term, subject: &Term) -> bool {
    if term == subject {
        return true;
    }
    let occurs = |term: &Term| occurs_under_total_context(term, subject);
    match term.kind() {
        TermKind::Application {
            symbol,
            sort_arguments,
            arguments,
        } => {
            let ok = arguments.iter().any(occurs)
                && symbol
                    .attributes
                    .has_one_value_at(crate::term::OneValue::Exactly, sort_arguments);
            if ok {
                symbol.note_definedness_trusted();
            }
            ok
        }
        TermKind::Injection { term, .. } => occurs(term),
        TermKind::And(left, right) => occurs(left) || occurs(right),
        TermKind::Map { entries, rest, .. } => {
            entries
                .iter()
                .any(|(key, value)| occurs(key) || occurs(value))
                || rest.as_ref().is_some_and(occurs)
        }
        TermKind::List { heads, rest, .. } => {
            heads.iter().any(occurs)
                || rest
                    .as_ref()
                    .is_some_and(|(middle, tails)| occurs(middle) || tails.iter().any(occurs))
        }
        TermKind::Set { elements, rest, .. } => {
            elements.iter().any(occurs) || rest.as_ref().is_some_and(occurs)
        }
        TermKind::DomainValue { .. } | TermKind::Variable(_) => false,
    }
}

/// The subterms of the terms that `known` states defined, as far as their definedness can be an
/// open obligation (`ceil_free` subterms are left out, since no `\ceil` of one is ever open).
///
/// Every KORE application is strict (`σ(.., \bottom, ..)` is `\bottom`), and so is a term-level
/// `\and` and a collection, so a term that denotes an element has defined subterms at every depth,
/// under partial symbols too. A known predicate states its term defined when it asserts that term
/// equal to a defined value: a Boolean term read as `true = P`, an equality one side of which is
/// provably defined (both sides then are), or `\ceil` of the term. A negation or a disjunction
/// states no term defined (`\not(t = 0)` holds where `t` is undefined), nor does a predicate
/// under a binder, whose variable it does not fix.
fn known_defined_subterms(definition: &BackendDefinition, known: &[Predicate]) -> FxHashSet<Term> {
    /// The children that are `ceil_free` are skipped as their parent is: a collection's are
    /// passed over through its trees' summaries (`children_lacking`).
    fn collect(term: &Term, subterms: &mut FxHashSet<Term>) {
        if term.ceil_free() || !subterms.insert(term.clone()) {
            return;
        }
        for child in crate::term::children_lacking(term.kind(), crate::term::Flag::CeilFree) {
            collect(child, subterms);
        }
    }

    fn visit(
        definition: &BackendDefinition,
        known: &[Predicate],
        predicate: &Predicate,
        subterms: &mut FxHashSet<Term>,
    ) {
        let defined = |term: &Term| {
            term_is_provably_defined(definition, term, |obligation| known.contains(obligation))
        };
        match predicate {
            Predicate::And(conjuncts) => {
                for conjunct in conjuncts.iter() {
                    visit(definition, known, conjunct, subterms);
                }
            }
            Predicate::Term(term) | Predicate::Ceil(term) | Predicate::Defined(term) => {
                collect(term, subterms);
            }
            Predicate::Equals(left, right) if defined(left) || defined(right) => {
                collect(left, subterms);
                collect(right, subterms);
            }
            _ => {}
        }
    }

    let mut subterms = FxHashSet::default();
    for predicate in known {
        visit(definition, known, predicate, &mut subterms);
    }
    subterms
}

/// Keep in `expanded`, the `ceil_term` expansion of the definedness atom `atom` (a `\ceil` or an
/// absence) being simplified under `assumptions`, only the members that are still obligations
/// there; `true` when `atom` itself holds under them, so the expansion is not needed.
///
/// A member the assumptions contain holds. So does a `\ceil` (or definedness atom) of a term
/// the assumptions state defined (`known_defined_subterms`: every application is strict, so a
/// defined term has defined subterms), and `atom` itself when it is such a `\ceil`. The further
/// pass over the expansion's conjunction (`simplify_predicate_on_stack`) receives these same
/// assumptions as its known predicates and drops those members for that reason, so they are
/// dropped here too: an expansion that adds only such members beside the opaque `atom` leaves
/// that pass with `atom` alone under the same assumptions, which is this simplification again.
/// The pass keeps `atom` as it is there (`simplify_conjunction_with_budget`), so dropping them
/// here spares it a round; before that stop (K10) the two recurred without end. KEVM's
/// `#parseByteStack` of an unevaluated `Keccak256(B)` reaches
/// `\ceil(findString(Keccak256(B), "0x", 0))` under a known
/// `lengthString(replace(Keccak256(B), ..)) <Int 2`: `\ceil(Keccak256(B))` is such a member.
///
/// For the same reason a member `\ceil(s)` is dropped when the definedness of `s` is that of
/// its arguments ([`defined_where_its_arguments_are`]) and every other obligation of `s`
/// (`ceil_term`) is a member too or holds: the members then state everything `\ceil(s)`
/// states, and the further pass would discharge it by that same judgement and be left with
/// `atom` alone, under the same assumptions. With a digest stated defined on every byte string
/// (`builtin::defined_on_every_argument`), `\ceil(Keccak256(B))` of the same expansion is such
/// a member under no assumption at all, and before it was dropped here (K9) the pass and this
/// simplification recurred until the native stack ran out.
///
/// The known-defined terms and the judgements are read only when a member besides `atom`
/// remains after the contained ones are dropped, the case that would take the further pass.
fn expansion_obligations(
    definition: &BackendDefinition,
    expanded: &mut Vec<Predicate>,
    atom: &Predicate,
    assumptions: &PredicateAssumptions<'_>,
) -> SimplifyResult<bool> {
    expanded.retain(|predicate| !assumptions.contains(predicate));
    if expanded.iter().all(|predicate| predicate == atom) {
        return Ok(false);
    }
    let known = known_defined_subterms(definition, assumptions.terms.predicates);
    let holds = |predicate: &Predicate| match predicate {
        Predicate::Ceil(subject) => known.contains(subject),
        // As in `simplify_predicates_with_budget`: a deferred atom over an impure application
        // goes to its own arm, which raises the unsupported-hook outcome.
        Predicate::Defined(subject) => {
            known.contains(subject)
                && crate::deferred::impure_outcome(definition, subject).is_none()
        }
        _ => false,
    };
    if holds(atom) {
        return Ok(true);
    }
    expanded.retain(|predicate| !holds(predicate));
    // A member `\ceil(s)` is dropped only when the judgement holds of `s` and every other
    // obligation of `ceil_term(s)` is a member, assumed or held. `ceil_term` emits the
    // obligations of every node below `s`, whether or not a ceil equation applies at a node, so
    // those of `s`'s arguments are among the ones checked, and with the judgement they imply
    // `\ceil(s)`. Each member is judged against the expansion as it stands here, dropped members
    // included: a cited member that is dropped too rests in turn on the obligations below its own
    // subject, so the citations descend through ever smaller subterms to members that are kept
    // or hold, as long as each ceil equation in the expansion states an application's
    // definedness through its own subterms (every `#Ceil` equation of the embedded `domains.md`
    // does). A ceil equation whose right-hand side holds `\ceil(t)` of a `t` that is no subterm
    // of its left-hand side could let two dropped members cite each other.
    let members = expanded.iter().collect::<FxHashSet<&Predicate>>();
    let mut dropped = Vec::with_capacity(expanded.len());
    for predicate in expanded.iter() {
        let stated = match predicate {
            Predicate::Ceil(subject) if predicate != atom => {
                defined_where_its_arguments_are(definition, subject)?
                    && ceil_term(definition, subject)
                        .map_err(SimplificationError::from)?
                        .iter()
                        .all(|obligation| {
                            obligation == predicate
                                || members.contains(obligation)
                                || assumptions.contains(obligation)
                                || holds(obligation)
                        })
            }
            _ => false,
        };
        dropped.push(stated);
    }
    drop(members);
    let mut dropped = dropped.into_iter();
    expanded.retain(|_| !dropped.next().unwrap_or(false));
    Ok(false)
}

/// Whether the application `term`, a partial one whose `\ceil` no ceil theory states, is defined
/// wherever its arguments are, by k-rust's reading of its hook
/// ([`crate::builtin::hook_definedness`], which the solver's domain of the application reads
/// too). A failure of the hook's evaluator is reported.
fn defined_where_its_arguments_are(
    definition: &BackendDefinition,
    term: &Term,
) -> SimplifyResult<bool> {
    Ok(matches!(
        crate::builtin::hook_definedness(definition, term)?
            .map_err(SimplificationError::of_builtin)?,
        HookDefinedness::Defined
    ))
}

/// Drop every residual constraint that the other constraints and the definition's `smt-lemma`
/// axioms make valid, and collapse the constraints to `\bottom` when the solver refutes one.
///
/// The equation fixed point has evaluated what hooks and equations decide; a residual conjunct
/// `P` of `t /\ P /\ Q` is then a question for the theories of the hooked sorts and for the
/// lemma axioms, which only the solver answers. When `Q => P` is valid, `t /\ P /\ Q = t /\ Q`.
/// When `P /\ Q` is unsatisfiable the pattern is empty, and so it is when `Q` alone is. An
/// `Unknown` verdict and an unavailable solver keep the conjunct.
///
/// Cost: one validity query per residual constraint, each bounded by the solver's timeout and
/// retry options (`--smt-timeout`, `--smt-retry-limit`), once per pattern simplification after
/// the equation fixed point. The pass is deliberately not part of the predicate fixed point or
/// of rule-condition evaluation, which run once per equation attempt. Substitution bindings
/// `V = t` are not candidates: after `normalize_pattern_substitution` the variable `V` occurs
/// nowhere else, so `V = t` and its negation are both satisfiable under the other conjuncts and
/// the query could decide nothing.
fn discharge_valid_constraints(
    definition: &BackendDefinition,
    constraints: Vec<Predicate>,
    solver: &dyn SmtSolver,
) -> SimplifyResult<Vec<Predicate>> {
    let mut pending = std::collections::VecDeque::from(constraints);
    let mut retained = Vec::with_capacity(pending.len());
    // Invariant: `retained` holds, in order, the popped constraints that are substitution bindings or that the solver left undecided, and `pending` holds the unexamined ones; each iteration pops one constraint and pushes none, so the loop runs at most |constraints| times.
    while let Some(constraint) = pending.pop_front() {
        if substitution_binding(&constraint, definition.sort_graph()).is_some() {
            retained.push(constraint);
            continue;
        }
        let known = retained
            .iter()
            .chain(pending.iter())
            .cloned()
            .collect::<Vec<_>>();
        // A stop of the query propagates on its own layer; only a failure is the constraint's.
        match decide_condition(std::slice::from_ref(&constraint), &known, solver)? {
            Ok(RuleCondition::Satisfied) => {}
            Ok(
                RuleCondition::Refuted
                | RuleCondition::Indeterminate(ConditionIndeterminacy::InconsistentPathCondition),
            ) => return Ok(vec![Predicate::False]),
            Ok(RuleCondition::Indeterminate(reason)) => {
                report_undecided_predicate(&constraint, reason);
                retained.push(constraint);
            }
            Err(error) => {
                return Err(SimplificationError::SmtPredicate {
                    predicate: Box::new(constraint),
                    error,
                }
                .into());
            }
        }
    }
    Ok(retained)
}

fn predicate_refutes_term(predicate: &Predicate, term: &Term) -> bool {
    match predicate {
        Predicate::Not(inner) => {
            matches!(inner.as_ref(), Predicate::Term(candidate) if candidate == term)
        }
        Predicate::And(conjuncts) => conjuncts
            .iter()
            .any(|conjunct| predicate_refutes_term(conjunct, term)),
        _ => false,
    }
}

/// Simplify a conjunction of predicates under `known_predicates`.
///
/// The result has two layers: the outer `Err` is a [`Stop`](crate::stop::Stop), for which no
/// simplified form exists; the inner `Result` is the simplified conjunction or the
/// simplification's failure. The unsimplified predicates are the same condition, so a caller
/// may keep them on a failure, but not on a stop: a stop says nothing about the predicates, and
/// the owner of the exhausted resource publishes it. The single-layer fallback, which kept the
/// predicates on a stop, no longer compiles:
///
/// ```compile_fail,E0308
/// use k_rust_backend::{
///     definition::BackendDefinition,
///     rule::Predicate,
///     simplify::{SimplificationOptions, simplify_predicates_with_solver},
///     smt::NoSolver,
/// };
///
/// fn f(definition: &BackendDefinition, predicates: Vec<Predicate>) -> Vec<Predicate> {
///     simplify_predicates_with_solver(
///         definition,
///         &predicates,
///         &[],
///         SimplificationOptions::default(),
///         &NoSolver,
///     )
///     .unwrap_or(predicates)
/// }
/// ```
///
/// The same fallback with the stop propagated first, so that it applies to a failure only:
///
/// ```
/// use k_rust_backend::{
///     definition::BackendDefinition,
///     rule::Predicate,
///     simplify::{SimplificationOptions, simplify_predicates_with_solver},
///     smt::NoSolver,
///     stop::Stoppable,
/// };
///
/// fn f(definition: &BackendDefinition, predicates: Vec<Predicate>) -> Stoppable<Vec<Predicate>> {
///     Ok(simplify_predicates_with_solver(
///         definition,
///         &predicates,
///         &[],
///         SimplificationOptions::default(),
///         &NoSolver,
///     )?
///     .unwrap_or(predicates))
/// }
/// ```
pub fn simplify_predicates_with_solver(
    definition: &BackendDefinition,
    predicates: &[Predicate],
    known_predicates: &[Predicate],
    options: SimplificationOptions,
    solver: &dyn SmtSolver,
) -> Stoppable<Result<Vec<Predicate>, SimplificationError>> {
    // The empty conjunction is `\top` and simplifies to itself, `[]`, under any facts and any
    // budget: the fixed point below meets no conjunct, finds no finite-domain violation and
    // returns its input before the budget is read, emitting nothing and noting nothing. A ground
    // rewrite step meets it four or five times (the match conditions, the definedness of
    // `ceil_free` bindings, an absent `requires` or `ensures`, the successor's constraints), so
    // it is answered here without the entry's scopes and indexes. The `ApartScope` is still
    // opened, since opening an outermost one restarts the thread's `!apart` counter, and the
    // entry is still counted.
    if predicates.is_empty() {
        let _apart = crate::rule::ApartScope::enter();
        measure::bump(Counter::SimplifyInvocations);
        return Ok(Ok(Vec::new()));
    }
    diagnostic::retract_dropped(
        || simplify_predicates_entry(definition, predicates, known_predicates, options, solver),
        |result| match result {
            Ok(Ok(simplified)) => Some(Occurrences::of([], simplified)),
            Ok(Err(_)) | Err(_) => None,
        },
    )
}

fn simplify_predicates_entry(
    definition: &BackendDefinition,
    predicates: &[Predicate],
    known_predicates: &[Predicate],
    options: SimplificationOptions,
    solver: &dyn SmtSolver,
) -> Stoppable<Result<Vec<Predicate>, SimplificationError>> {
    let _span = measure::algorithm_span(Algorithm::BackendSimplifyPredicates);
    measure::bump(Counter::SimplifyInvocations);
    let _budget = OwnBudget::enter();
    let mut remaining = options.max_iterations;
    let active_conditions = ActiveConditions::new();
    // The caller's Boolean comparison facts, read also as the (dis)equalities they state.
    let known_predicates = with_stated_comparisons(definition, known_predicates);
    match simplify_predicates_with_budget(
        definition,
        predicates,
        &known_predicates,
        options.max_iterations,
        &mut remaining,
        &active_conditions,
        solver,
    ) {
        // A stop is handled first and propagates: the unsimplified predicates answer an
        // exhausted budget, never a stop.
        Err(Unwind::Stop(stop)) => Err(Unwind::Stop(stop)),
        Err(Unwind::Fail(failure))
            if matches!(
                *failure,
                SimplificationError::IterationLimit { .. }
                    | SimplificationError::PredicateIterationLimit { .. }
            ) && options.budget == BudgetPolicy::KeepPartial =>
        {
            diagnostic::emit(BackendDiagnostic::SimplificationBudgetExhausted {
                limit: options.max_iterations,
                subject: BudgetSubject::Predicates,
            });
            Ok(predicates.to_vec())
        }
        result => result,
    }
    .layered()
}

struct TermAssumptions<'a> {
    predicates: &'a [Predicate],
    path_condition: &'a PathConditionReplacements,
}

impl TermAssumptions<'_> {
    /// Whether nothing is assumed but `\top`: every known predicate is `\top` and the path
    /// condition replaces nothing. A bottom found under such assumptions is found from the
    /// definition and the term alone (`crate::path_facts::note_contradicted_total_depending`).
    fn unconditional(&self) -> bool {
        self.predicates
            .iter()
            .all(|predicate| *predicate == Predicate::True)
            && self.path_condition.is_empty()
    }
}

/// The assumptions of one predicate simplification: the known predicates and their path
/// condition, for terms, and the assumed conjuncts. Those are the known ones and, inside a
/// conjunction simplification, the current values of its conjuncts other than the one being
/// simplified.
struct PredicateAssumptions<'a> {
    terms: TermAssumptions<'a>,
    known: &'a KnownConjuncts<'a>,
    /// The conjuncts of the conjunction being simplified, kept in their slots of
    /// `terms.predicates`, with the slot of the conjunct being simplified: it is not an
    /// assumption of its own simplification.
    level: Option<(&'a LevelConjuncts, Option<usize>)>,
    /// For the further pass of a definedness atom's arm over the atom's expansion, the atom: a
    /// conjunction simplification under these assumptions keeps it as it is once it is alone
    /// beside the known predicates ([`simplify_conjunction_with_budget`]). Read by the `And` arm
    /// alone. It also reaches the re-simplification of that pass's result: the ceil and predicate
    /// theories rewrite the result and simplify it again under the same assumptions, and so does
    /// any re-entry from there that passes them on (a negation, a disjunction, an implication, a
    /// term conjunction of a `\ceil`'s subject). A conjunction met there holds the atom alone
    /// beside the known predicates only under the same known list, where simplifying it would
    /// enter the atom's arm and come back through the same rewrite, so keeping it is the same
    /// identity; any other conjunction pays only the comparison with the atom.
    settled: Option<&'a Predicate>,
}

impl<'a> PredicateAssumptions<'a> {
    fn new(
        terms: TermAssumptions<'a>,
        known: &'a KnownConjuncts<'a>,
        level: Option<(&'a LevelConjuncts, Option<usize>)>,
    ) -> Self {
        Self {
            terms,
            known,
            level,
            settled: None,
        }
    }

    /// These assumptions, for the further pass of the arm of the definedness atom `atom` over
    /// its expansion.
    fn settling_at<'b>(&'b self, atom: &'b Predicate) -> PredicateAssumptions<'b> {
        PredicateAssumptions {
            terms: TermAssumptions {
                predicates: self.terms.predicates,
                path_condition: self.terms.path_condition,
            },
            known: self.known,
            level: self.level,
            settled: Some(atom),
        }
    }

    fn contains(&self, predicate: &Predicate) -> bool {
        if self.is_empty() {
            return false;
        }
        let key = counted_key(ShallowKey::of(predicate));
        self.any_assumed(key, |assumed| assumed == predicate)
    }

    /// `Some(true)` when `predicate` is an assumption, `Some(false)` when its negation is (and
    /// it is not), `None` otherwise. Each lookup reads the top two levels of `predicate` for its
    /// key and compares `predicate` only with the assumptions of that key; the negation's key
    /// is computed from `predicate`, and the negation is not built. So one level of a deep
    /// connective chain does not hash or copy the rest of the chain.
    fn truth(&self, predicate: &Predicate) -> Option<bool> {
        if self.is_empty() {
            return None;
        }
        if self.contains(predicate) {
            return Some(true);
        }
        let key = counted_key(ShallowKey::of_negation(predicate));
        self.any_assumed(
            key,
            |assumed| matches!(assumed, Predicate::Not(inner) if **inner == *predicate),
        )
        .then_some(false)
    }

    /// Whether no conjunct is assumed (none is indexed outside the excluded slot), so that no
    /// lookup needs a key.
    fn is_empty(&self) -> bool {
        self.known.by_key.is_empty()
            && self
                .level
                .is_none_or(|(level, excluded)| level.is_empty_outside(excluded))
    }

    /// Whether an assumed conjunct of key `key` satisfies `matches`, each one tried counted.
    fn any_assumed(&self, key: u64, matches: impl Fn(&Predicate) -> bool) -> bool {
        let tried = |assumed: &Predicate| {
            count_assumption_nodes(1);
            matches(assumed)
        };
        self.known.with_key(key).any(tried)
            || self.level.is_some_and(|(level, excluded)| {
                level
                    .with_key(key, excluded, self.terms.predicates)
                    .any(tried)
            })
    }

    /// The assumed conjuncts, the one being simplified not among them.
    fn conjuncts(&self) -> impl Iterator<Item = &'a Predicate> + '_ {
        self.known.iter().chain(
            self.level
                .into_iter()
                .flat_map(|(level, excluded)| level.iter(excluded, self.terms.predicates)),
        )
    }
}

/// [`ShallowKey`]'s key, with the nodes it read counted as assumption-lookup work.
fn counted_key((key, nodes): (u64, usize)) -> u64 {
    count_assumption_nodes(nodes);
    key
}

fn count_assumption_nodes(nodes: usize) {
    measure::add(
        Counter::SimplifyAssumptionNodes,
        u64::try_from(nodes).unwrap_or(u64::MAX),
    );
}

/// The key under which an assumed conjunct is found: a hash of its top two levels, so equal
/// predicates have equal keys and computing one does not read the rest of a deep predicate.
///
/// Each of the two levels hashes its nodes' shapes: the connective, an atom's terms (by the hash
/// each term caches), a quantifier's binder, and the number of operands of a conjunction or a
/// disjunction. A `\not` does not count as a level: the top node passes through one `\not`, and
/// so does each node of the second level, so the conjuncts `\not \equals(t, u)` do not all share
/// one key, and neither do the operands `\not \exists X . p` of disjunctions that differ only in
/// their binders. The key of `\not p` is computed from `p` ([`ShallowKey::of_negation`]).
///
/// Distinct predicates can share a key (their top two levels agree); a lookup confirms a key's
/// candidates by `==`, which compares them down to their first difference.
struct ShallowKey {
    hasher: rustc_hash::FxHasher,
    nodes: usize,
}

impl ShallowKey {
    /// The key of `predicate`, with the number of nodes it read.
    fn of(predicate: &Predicate) -> (u64, usize) {
        match predicate {
            Predicate::Not(inner) => Self::of_negation(inner),
            predicate => Self::top(false, predicate),
        }
    }

    /// The key of `\not predicate`, without building it.
    fn of_negation(predicate: &Predicate) -> (u64, usize) {
        Self::top(true, predicate)
    }

    /// The key of `predicate`, or of its negation when `negated`.
    fn top(negated: bool, predicate: &Predicate) -> (u64, usize) {
        use std::hash::Hasher;
        let mut key = Self {
            hasher: rustc_hash::FxHasher::default(),
            nodes: 0,
        };
        key.hasher.write_u8(u8::from(negated));
        key.node(predicate);
        match predicate {
            Predicate::Not(inner) | Predicate::Exists(_, inner) | Predicate::Forall(_, inner) => {
                key.node(inner);
            }
            Predicate::Implies(left, right) | Predicate::Iff(left, right) => {
                key.node(left);
                key.node(right);
            }
            Predicate::And(operands) | Predicate::Or(operands) => {
                for operand in operands.iter() {
                    key.node(operand);
                }
            }
            Predicate::True
            | Predicate::False
            | Predicate::Term(_)
            | Predicate::Equals(..)
            | Predicate::Ceil(_)
            | Predicate::Defined(_)
            | Predicate::Floor(_)
            | Predicate::In(..)
            | Predicate::Absent(_) => {}
        }
        (key.hasher.finish(), key.nodes)
    }

    /// One node's shape, and that of its operand when it is a `\not`.
    fn node(&mut self, predicate: &Predicate) {
        self.shape(predicate);
        if let Predicate::Not(inner) = predicate {
            self.shape(inner);
        }
    }

    fn shape(&mut self, predicate: &Predicate) {
        use std::hash::{Hash, Hasher};
        self.nodes += 1;
        std::mem::discriminant(predicate).hash(&mut self.hasher);
        match predicate {
            Predicate::Term(term)
            | Predicate::Ceil(term)
            | Predicate::Defined(term)
            | Predicate::Floor(term) => {
                term.hash(&mut self.hasher);
            }
            Predicate::Equals(left, right) | Predicate::In(left, right) => {
                left.hash(&mut self.hasher);
                right.hash(&mut self.hasher);
            }
            Predicate::Absent(absence) => absence.hash(&mut self.hasher),
            Predicate::Exists(variable, _) | Predicate::Forall(variable, _) => {
                variable.hash(&mut self.hasher);
            }
            Predicate::And(operands) | Predicate::Or(operands) => {
                self.hasher.write_usize(operands.len());
            }
            Predicate::True
            | Predicate::False
            | Predicate::Not(_)
            | Predicate::Implies(..)
            | Predicate::Iff(..) => {}
        }
    }
}

/// The number of predicate nodes of `predicate` (each constant, atom and connective once; a
/// term is part of its atom), when it is at most `bound`. The walk keeps its pending nodes on a
/// work list and stops once it has found more than `bound` nodes, so it takes a bounded native
/// stack and O(min(nodes, bound)) steps.
fn predicate_nodes_within(predicate: &Predicate, bound: usize) -> Option<usize> {
    let mut nodes = 1usize;
    let mut pending = Vec::new();
    let mut next = Some(predicate);
    loop {
        if nodes > bound {
            return None;
        }
        let Some(node) = next.take().or_else(|| pending.pop()) else {
            return Some(nodes);
        };
        match node {
            Predicate::True
            | Predicate::False
            | Predicate::Term(_)
            | Predicate::Equals(..)
            | Predicate::Ceil(_)
            | Predicate::Defined(_)
            | Predicate::Floor(_)
            | Predicate::In(..)
            | Predicate::Absent(_) => {}
            Predicate::Not(inner) | Predicate::Exists(_, inner) | Predicate::Forall(_, inner) => {
                nodes += 1;
                next = Some(inner);
            }
            Predicate::Implies(left, right) | Predicate::Iff(left, right) => {
                nodes += 2;
                pending.push(&**right);
                next = Some(left);
            }
            Predicate::And(children) | Predicate::Or(children) => {
                nodes = nodes.saturating_add(children.len());
                if nodes <= bound {
                    pending.extend(children.iter().rev());
                }
            }
        }
    }
}

/// Assumed conjuncts, borrowed, found by their [`ShallowKey`] and confirmed by `==`. A
/// conjunction is entered as its conjuncts, and `\top`, which states nothing, is not entered.
#[derive(Default)]
struct KnownConjuncts<'a> {
    by_key: FxHashMap<u64, Vec<&'a Predicate>>,
}

impl<'a> KnownConjuncts<'a> {
    fn of(predicates: impl IntoIterator<Item = &'a Predicate>) -> Self {
        let mut known = Self::default();
        for predicate in predicates {
            known.insert_conjuncts(predicate);
        }
        known
    }

    /// Enter the conjuncts of `predicate`: itself, or those of a nested `And`.
    fn insert_conjuncts(&mut self, predicate: &'a Predicate) {
        match predicate {
            Predicate::And(conjuncts) => {
                for conjunct in conjuncts.iter() {
                    self.insert_conjuncts(conjunct);
                }
            }
            Predicate::True => {}
            predicate => self
                .by_key
                .entry(ShallowKey::of(predicate).0)
                .or_default()
                .push(predicate),
        }
    }

    fn contains(&self, predicate: &Predicate) -> bool {
        self.with_key(ShallowKey::of(predicate).0)
            .any(|known| known == predicate)
    }

    fn with_key(&self, key: u64) -> impl Iterator<Item = &'a Predicate> + '_ {
        self.by_key.get(&key).into_iter().flatten().copied()
    }

    fn iter(&self) -> impl Iterator<Item = &'a Predicate> + '_ {
        self.by_key.values().flatten().copied()
    }
}

/// The conjuncts of one conjunction simplification, found by their [`ShallowKey`] and confirmed
/// by `==`. Each conjunct has a slot of the assumption list (`TermAssumptions::predicates`, from
/// `offset` on) that holds its current value; a slot whose value is a conjunction is entered as
/// its conjuncts, kept here, and one of `\top` is not entered. A lookup skips the slot of the
/// conjunct being simplified by its position, before comparing anything.
struct LevelConjuncts {
    offset: usize,
    by_key: FxHashMap<u64, Vec<LevelEntry>>,
    slots: Vec<LevelSlot>,
    /// The number of entries of `by_key`.
    entries: usize,
}

/// The keys a slot is entered under, and its conjuncts when its value is a conjunction.
#[derive(Default)]
struct LevelSlot {
    keys: Vec<u64>,
    parts: Vec<Predicate>,
}

/// A slot's value (`part` is `None`), or one of the conjuncts of its value.
#[derive(Clone, Copy)]
struct LevelEntry {
    slot: usize,
    part: Option<usize>,
}

impl LevelConjuncts {
    fn new(offset: usize) -> Self {
        Self {
            offset,
            by_key: FxHashMap::default(),
            slots: Vec::new(),
            entries: 0,
        }
    }

    /// Add a slot holding `value`, the value of the assumption list at `offset` plus the
    /// returned slot.
    fn push(&mut self, value: &Predicate) -> usize {
        let slot = self.slots.len();
        self.slots.push(LevelSlot::default());
        self.enter(slot, value);
        slot
    }

    /// Enter `value` as the new value of `slot`, in place of its old one.
    fn replace(&mut self, slot: usize, value: &Predicate) {
        let keys = std::mem::take(&mut self.slots[slot].keys);
        self.entries -= keys.len();
        for key in keys {
            if let Some(entries) = self.by_key.get_mut(&key) {
                entries.retain(|entry| entry.slot != slot);
                if entries.is_empty() {
                    self.by_key.remove(&key);
                }
            }
        }
        self.slots[slot].parts.clear();
        self.enter(slot, value);
    }

    fn enter(&mut self, slot: usize, value: &Predicate) {
        let mut entries = Vec::new();
        match value {
            Predicate::True => {}
            Predicate::And(_) => {
                let mut parts = Vec::new();
                collect_conjunct_parts(value, &mut parts);
                for (index, part) in parts.iter().enumerate() {
                    entries.push((ShallowKey::of(part).0, Some(index)));
                }
                self.slots[slot].parts = parts;
            }
            value => entries.push((ShallowKey::of(value).0, None)),
        }
        self.entries += entries.len();
        for (key, part) in entries {
            self.by_key
                .entry(key)
                .or_default()
                .push(LevelEntry { slot, part });
            self.slots[slot].keys.push(key);
        }
    }

    /// Whether every entry is in the slot `excluded`.
    fn is_empty_outside(&self, excluded: Option<usize>) -> bool {
        self.entries == excluded.map_or(0, |slot| self.slots[slot].keys.len())
    }

    fn resolve<'s>(&'s self, entry: LevelEntry, values: &'s [Predicate]) -> &'s Predicate {
        match entry.part {
            None => &values[self.offset + entry.slot],
            Some(part) => &self.slots[entry.slot].parts[part],
        }
    }

    /// The conjuncts of key `key` outside the slot `excluded`, read from `values`, the
    /// assumption list.
    fn with_key<'s>(
        &'s self,
        key: u64,
        excluded: Option<usize>,
        values: &'s [Predicate],
    ) -> impl Iterator<Item = &'s Predicate> {
        self.by_key
            .get(&key)
            .into_iter()
            .flatten()
            .filter(move |entry| Some(entry.slot) != excluded)
            .map(move |entry| self.resolve(*entry, values))
    }

    /// The conjuncts outside the slot `excluded`, read from `values`.
    fn iter<'s>(
        &'s self,
        excluded: Option<usize>,
        values: &'s [Predicate],
    ) -> impl Iterator<Item = &'s Predicate> {
        self.by_key
            .values()
            .flatten()
            .filter(move |entry| Some(entry.slot) != excluded)
            .map(move |entry| self.resolve(*entry, values))
    }
}

/// Copy the conjuncts of `predicate` into `parts`: itself, or those of a nested `And`, without
/// `\top`.
fn collect_conjunct_parts(predicate: &Predicate, parts: &mut Vec<Predicate>) {
    match predicate {
        Predicate::And(conjuncts) => {
            for conjunct in conjuncts.iter() {
                collect_conjunct_parts(conjunct, parts);
            }
        }
        Predicate::True => {}
        predicate => parts.push(predicate.clone()),
    }
}

/// Whether `predicate` is `\equals(X, v)` or `\equals(v, X)` of an element variable `X` and a
/// domain value `v`: the substitution of `v` for `X`.
fn binds_variable_to_value(predicate: &Predicate) -> bool {
    let Predicate::Equals(left, right) = predicate else {
        return false;
    };
    let binds = |variable: &Term, value: &Term| {
        matches!(variable.kind(), TermKind::Variable(variable) if variable.kind == VariableKind::Element)
            && matches!(value.kind(), TermKind::DomainValue { .. })
    };
    binds(left, right) || binds(right, left)
}

thread_local! {
    /// The variables a rule's match left for its `requires` to bind, while that `requires` is
    /// simplified ([`MatchOpenScope`]); empty otherwise.
    static MATCH_OPEN: RefCell<BTreeSet<Variable>> = const { RefCell::new(BTreeSet::new()) };
}

/// While alive, the variables a rule's match left unbound, which its `requires` is there to
/// bind: an atom mentioning one is never discharged as implied by the facts in force
/// ([`Conjunction::implied_by_integer_facts`]). Such an atom is not a fact about the instance
/// but what completes it: the step reads its binding from the simplified `requires`
/// (`rewrite::apply::requires`), and with the atom gone the instance has no value for the
/// variable, so the rule could not be applied at all, though it applies wherever the facts hold.
/// Keeping a conjunct is sound wherever dropping it would be, so the scope reaching nested work
/// (an equation's condition over such a variable) only keeps what it could have dropped.
/// Scopes close innermost first, as local guards do; the guard is not `Send`.
#[must_use = "the variables are open only while the scope is alive"]
pub(crate) struct MatchOpenScope {
    replaced: BTreeSet<Variable>,
    /// Not `Send` or `Sync`: the scope restores this thread's set.
    _thread: std::marker::PhantomData<*const ()>,
}

impl MatchOpenScope {
    pub(crate) fn enter(open: BTreeSet<Variable>) -> Self {
        Self {
            replaced: MATCH_OPEN.replace(open),
            _thread: std::marker::PhantomData,
        }
    }
}

impl Drop for MatchOpenScope {
    fn drop(&mut self) {
        MATCH_OPEN.set(std::mem::take(&mut self.replaced));
    }
}

/// Whether `predicate` mentions a variable the open [`MatchOpenScope`] holds.
fn mentions_match_open(predicate: &Predicate) -> bool {
    MATCH_OPEN.with_borrow(|open| !open.is_empty() && mentions_any(predicate, open))
}

/// The assumptions that hold under a quantifier binding `variable`: those that do not
/// mention `variable` free. Facts about a free variable of the bound variable's name speak of
/// another variable.
struct UnshadowedAssumptions<'a> {
    predicates: Vec<Predicate>,
    path_condition: PathConditionReplacements,
    conjuncts: KnownConjuncts<'a>,
}

impl<'a> UnshadowedAssumptions<'a> {
    /// `None` when no assumption mentions `variable` free, so every one of them holds under
    /// the binder as it is.
    fn under_binder(variable: &Variable, assumptions: &PredicateAssumptions<'a>) -> Option<Self> {
        let holds = |predicate: &Predicate| !crate::rule::mentions_free(predicate, variable);
        // The conjunct being simplified (which holds this binder) is not an assumption, so
        // whether it mentions the variable does not matter.
        let shadowed =
            !assumptions.terms.predicates.iter().all(holds) || !assumptions.conjuncts().all(holds);
        if !shadowed {
            return None;
        }
        let predicates = assumptions
            .terms
            .predicates
            .iter()
            .filter(|predicate| holds(predicate))
            .cloned()
            .collect::<Vec<_>>();
        let path_condition = PathConditionReplacements::new(&predicates);
        let conjuncts =
            KnownConjuncts::of(assumptions.conjuncts().filter(|predicate| holds(predicate)));
        Some(Self {
            predicates,
            path_condition,
            conjuncts,
        })
    }

    fn view(&self) -> PredicateAssumptions<'_> {
        PredicateAssumptions::new(
            TermAssumptions {
                predicates: &self.predicates,
                path_condition: &self.path_condition,
            },
            &self.conjuncts,
            None,
        )
    }
}

fn simplify_predicates_with_budget(
    definition: &BackendDefinition,
    predicates: &[Predicate],
    known_predicates: &[Predicate],
    limit: usize,
    remaining: &mut usize,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
) -> SimplifyResult<Vec<Predicate>> {
    simplify_conjunction_with_budget(
        definition,
        predicates,
        known_predicates,
        limit,
        remaining,
        active_conditions,
        solver,
        None,
    )
}

/// [`simplify_predicates_with_budget`]; when `settled` is a definedness atom whose arm takes
/// this pass over the atom's expansion, the atom is kept as it is once it is alone beside the
/// known predicates.
#[allow(clippy::too_many_arguments)]
fn simplify_conjunction_with_budget(
    definition: &BackendDefinition,
    predicates: &[Predicate],
    known_predicates: &[Predicate],
    limit: usize,
    remaining: &mut usize,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
    settled: Option<&Predicate>,
) -> SimplifyResult<Vec<Predicate>> {
    let _apart = crate::rule::ApartScope::enter();
    let _domain = crate::term::domain::DomainScope::enter(definition);
    let _hook_values = crate::deferred::HookValueScope::enter(definition);
    let mut conjunction = Conjunction::new(predicates, known_predicates);
    for index in 0..conjunction.conjuncts.len() {
        let conjunct = conjunction.conjuncts[index];
        let result = match conjunction.kept(definition, index, known_predicates, settled) {
            Some(result) => result,
            // An integer atom the known predicates imply as written is `\top` where they hold,
            // decided before it is simplified: the integer readers ask nothing and record
            // nothing, while its simplification may take a reading this answer does not need.
            None if conjunction.implied_by_integer_facts(
                definition,
                conjunct,
                known_predicates,
            ) =>
            {
                Predicate::True
            }
            None => {
                let excluded_path_condition = conjunction.path_condition_excluding(index);
                let path_condition = match &excluded_path_condition {
                    Some(path_condition) => path_condition,
                    None => {
                        conjunction.build_full_path_condition();
                        conjunction
                            .full_path_condition
                            .as_ref()
                            .expect("the path condition was just built")
                    }
                };
                let assumptions = PredicateAssumptions::new(
                    TermAssumptions {
                        predicates: &conjunction.assumptions,
                        path_condition,
                    },
                    &conjunction.known_index,
                    Some((&conjunction.level, conjunction.slots[index])),
                );
                let mut predicate_remaining = *remaining;
                simplify_predicate_with_budget(
                    definition,
                    conjunction.conjuncts[index],
                    &assumptions,
                    limit,
                    &mut predicate_remaining,
                    active_conditions,
                    solver,
                )?
            }
        };
        // An atom that becomes integer-shaped, or implied, only once simplified: it is `\top`
        // where the known predicates hold. One left as written was asked about above.
        let result = if result != *conjunct
            && conjunction.implied_by_integer_facts(definition, &result, known_predicates)
        {
            Predicate::True
        } else {
            result
        };
        if conjunction.absorb(index, result) {
            return Ok(vec![Predicate::False]);
        }
    }
    let simplified = match conjunction.finish(definition, limit, remaining)? {
        ControlFlow::Break(simplified) => return Ok(simplified),
        ControlFlow::Continue(simplified) => simplified,
    };
    // Invariant: `remaining` was decremented in `finish`, so nesting depth <= the budget.
    simplify_conjunction_with_budget(
        definition,
        &simplified,
        known_predicates,
        limit,
        remaining,
        active_conditions,
        solver,
        settled,
    )
}

/// The state of one pass of [`simplify_conjunction_with_budget`] over its conjuncts, boxed, with
/// the work of the pass around the simplification of each conjunct out of line: the pass's
/// frame is part of every frame of a recursion through an equation's `requires`, which decides
/// a conjunction once per level, so only a pointer to the state and the conjunct's assumptions
/// are (`tests::recursion_stack`).
///
/// Each conjunct is simplified under the known predicates and the other conjuncts as they
/// stand when its turn comes: the earlier ones already simplified, the later ones as given.
/// A conjunct replaced by a form equivalent to it under the rest of the current conjunction
/// leaves the conjunction equivalent, so every round is. Simplifying each conjunct under the
/// others as given is not: in `X = 1 ∧ 1 = X` each equality is discharged by the other,
/// and `X = 1` is lost.
///
/// The assumption list holds the known predicates, without `\top`, which states nothing,
/// then one slot per conjunct that is not known, holding its current value; the conjunct
/// being simplified is not an assumption, so its slot holds `\top` meanwhile and the index
/// skips it by position.
struct Conjunction<'p> {
    /// The distinct conjuncts, nested `And`s flattened.
    conjuncts: Vec<&'p Predicate>,
    known_index: KnownConjuncts<'p>,
    /// The known predicates other than `\top`, then a slot per conjunct that is not known.
    assumptions: Vec<Predicate>,
    level: LevelConjuncts,
    /// Each conjunct's slot of `assumptions` from `level.offset` on, if it is not known.
    slots: Vec<Option<usize>>,
    known_equalities: Vec<(Term, Term)>,
    /// The equalities of each additional conjunct as it currently stands.
    conjunct_equalities: Vec<Vec<(Term, Term)>>,
    /// The path condition of every current equality, rebuilt only after one of them changed.
    full_path_condition: Option<PathConditionReplacements>,
    /// The terms the known predicates state defined, with their subterms, built at the first
    /// `\ceil` conjunct: such a conjunct over one of them holds (`known_defined_subterms`). The
    /// known predicates are kept by the caller, so the definedness stays stated by them.
    known_defined: Option<FxHashSet<Term>>,
    /// Whether some known predicate, nested `And`s flattened, is an integer comparison, found at
    /// the first conjunct that is built of integer comparisons alone: only then can the known
    /// predicates imply one ([`Conjunction::implied_by_integer_facts`]).
    integer_facts: Option<bool>,
    simplified: Vec<Predicate>,
}

impl<'p> Conjunction<'p> {
    #[inline(never)]
    fn new(predicates: &'p [Predicate], known_predicates: &'p [Predicate]) -> Box<Self> {
        let conjuncts = distinct_conjuncts(predicates);
        let known_index = KnownConjuncts::of(known_predicates);
        let mut assumptions = known_predicates
            .iter()
            .filter(|predicate| **predicate != Predicate::True)
            .cloned()
            .collect::<Vec<_>>();
        count_conjunction_inputs(&conjuncts, assumptions.len());
        let mut level = LevelConjuncts::new(assumptions.len());
        let slots = conjuncts
            .iter()
            .map(|&predicate| {
                if known_index.contains(predicate) {
                    None
                } else {
                    assumptions.push(predicate.clone());
                    Some(level.push(predicate))
                }
            })
            .collect::<Vec<_>>();
        let mut known_equalities = Vec::new();
        collect_conjunctive_equalities(known_predicates, &mut known_equalities);
        let known_equalities = owned_equalities(known_equalities);
        let conjunct_equalities = conjuncts
            .iter()
            .enumerate()
            .map(|(index, &predicate)| {
                if slots[index].is_none() {
                    return Vec::new();
                }
                let mut equalities = Vec::new();
                collect_conjunctive_equalities(std::slice::from_ref(predicate), &mut equalities);
                owned_equalities(equalities)
            })
            .collect::<Vec<_>>();
        let simplified = Vec::with_capacity(conjuncts.len());
        Box::new(Self {
            conjuncts,
            known_index,
            assumptions,
            level,
            slots,
            known_equalities,
            conjunct_equalities,
            full_path_condition: None,
            known_defined: None,
            integer_facts: None,
            simplified,
        })
    }

    /// Whether `result`, a conjunct as written or its simplified value, is built of integer
    /// comparisons alone
    /// and the known predicates imply it by the integer readers
    /// ([`crate::confluence::conditions::implied_by_integers`]), so that it holds on every
    /// instance this conjunction is simplified over and is `\top` here.
    ///
    /// The facts read are the known predicates of this conjunction alone, the facts in force
    /// where it stands: the caller's facts and, for a conjunction nested in a conjunct of an
    /// enclosing one (under a `\not`, an `\or`, an implication), that enclosing conjunction's
    /// other conjuncts as they stand, which [`other_predicate`] passes as known; under a binder,
    /// without the facts that mention its variable free ([`UnshadowedAssumptions`]). Never this
    /// conjunction's own other conjuncts, which a round may replace in turn (in
    /// `X <Int 5 ∧ X <=Int 4` each implies the other, and dropping both would lose the bound),
    /// and never another branch's facts, which this simplification does not receive. Under the
    /// facts an implied atom is true, so the conjunction with it replaced by `\top` is equivalent
    /// to it wherever they hold, as a conjunct the facts hold syntactically is
    /// ([`PredicateAssumptions::truth`]). The integer readers ask nothing
    /// and record nothing: the integer hooks they read are total and exact on `Int`, and they
    /// read a `\not` only of terms that denote one element asking nothing. So an atom whose
    /// implication would rest on a reading (a hook's carry, an open point's region) is never
    /// shown implied here and stays.
    ///
    /// An atom `\equals(X, v)` of an element variable and a domain value is never dropped, implied
    /// or not (a8 2026-12-04): it is kept as a conjunct, which states the substitution of `v` for
    /// `X` (the path condition of the later conjuncts, a rule's re-entry with its binding), so a
    /// result shows `done(2)` rather than `done(A)` beside `A +Int 1 = 3`. Keeping it is sound, as
    /// keeping any conjunct is; where the facts imply it, `X` is `v` wherever they hold.
    ///
    /// Nor is an atom mentioning a variable a rule's match left for its `requires` to bind
    /// ([`MatchOpenScope`]): that atom completes the match, and is no fact in force.
    #[inline(never)]
    fn implied_by_integer_facts(
        &mut self,
        definition: &BackendDefinition,
        result: &Predicate,
        known_predicates: &[Predicate],
    ) -> bool {
        if matches!(result, Predicate::True | Predicate::False)
            || binds_variable_to_value(result)
            || mentions_match_open(result)
            || !crate::confluence::conditions::integer_atoms_only(definition, result)
        {
            return false;
        }
        let integer_facts = *self.integer_facts.get_or_insert_with(|| {
            fn any_comparison(definition: &BackendDefinition, predicate: &Predicate) -> bool {
                match predicate {
                    Predicate::And(inner) => {
                        inner.iter().any(|inner| any_comparison(definition, inner))
                    }
                    predicate => {
                        crate::confluence::conditions::integer_atoms_only(definition, predicate)
                    }
                }
            }
            known_predicates
                .iter()
                .any(|predicate| any_comparison(definition, predicate))
        });
        integer_facts
            && crate::confluence::conditions::implied_by_integers(
                definition,
                known_predicates,
                result,
            )
    }

    /// The path condition of the known equalities and those of every conjunct but `excluded`.
    fn path_condition_without(&self, excluded: Option<usize>) -> PathConditionReplacements {
        PathConditionReplacements::from_equalities(
            self.known_equalities
                .iter()
                .chain(
                    self.conjunct_equalities
                        .iter()
                        .enumerate()
                        .filter(|(position, _)| Some(*position) != excluded)
                        .flat_map(|(_, equalities)| equalities.iter()),
                )
                .map(|(left, right)| (left, right)),
        )
    }

    /// The path condition conjunct `index` is simplified under, where it has equalities of its
    /// own: the others' without them.
    #[inline(never)]
    fn path_condition_excluding(&self, index: usize) -> Option<PathConditionReplacements> {
        (!self.conjunct_equalities[index].is_empty())
            .then(|| self.path_condition_without(Some(index)))
    }

    /// Build the path condition of every current equality, unless it stands.
    #[inline(never)]
    fn build_full_path_condition(&mut self) {
        if self.full_path_condition.is_none() {
            self.full_path_condition = Some(self.path_condition_without(None));
        }
    }

    /// Conjunct `index`, taken out of the assumptions of its own simplification, and its value
    /// where it is kept without one: `\top` where the known predicates state its subject
    /// defined, itself where it is `settled`'s atom alone beside the known predicates.
    ///
    /// A conjunct that is one of the known predicates is `\top` (it takes no slot, and the facts
    /// hold it syntactically, [`PredicateAssumptions::truth`]), also where it mentions a variable a
    /// rule's match left open ([`MatchOpenScope`]), as a `requires` conjunct that restates a match
    /// condition does. That is sound: under the match condition the conjunct is equivalent to
    /// `\top`, and the binding it would give stays with the match condition, which the re-entry
    /// (`rewrite::apply::requires`) reads together with the simplified `requires`.
    #[inline(never)]
    fn kept(
        &mut self,
        definition: &BackendDefinition,
        index: usize,
        known_predicates: &[Predicate],
        settled: Option<&Predicate>,
    ) -> Option<Predicate> {
        let predicate = self.conjuncts[index];
        let offset = self.level.offset;
        // The conjunct is not an assumption of its own simplification.
        if let Some(slot) = self.slots[index] {
            self.assumptions[offset + slot] = Predicate::True;
        }
        // A deferred atom over an impure application (never stated by `deferred_obligations`)
        // is not a fact to read off the known predicates: it goes to the atom's own arm, which
        // raises the unsupported-hook outcome.
        if let Predicate::Ceil(subject) | Predicate::Defined(subject) = predicate
            && self
                .known_defined
                .get_or_insert_with(|| known_defined_subterms(definition, known_predicates))
                .contains(subject)
            && !(matches!(predicate, Predicate::Defined(_))
                && crate::deferred::impure_outcome(definition, subject).is_some())
        {
            return Some(Predicate::True);
        }
        if settled.is_some_and(|atom| {
            // The pass of a definedness atom's arm (`settled`) is over the atom's expansion: `A`
            // and the members `M`, the conjunction that `ceil_term` states of `A`'s subject, which
            // is equivalent to `A`, so `A` implies every member. A round may discharge a member by
            // any route: the sibling `A` states its subject defined, a conditional ceil equation or
            // a predicate equation decides it under the known predicates, or `crate::deferred`
            // does. Once every other conjunct is `\top` or a known predicate, simplifying `A` here
            // would enter `A`'s arm under this pass's assumptions: the arm's own known list up to
            // `\top` and repeats of known predicates, so for a `\ceil` the same path condition.
            // Its expansion would be `M` again and its pass this one again, without end. So `A` stays
            // as it is, and no simplification of it is forgone. A `\ceil` precedes its members in
            // `ceil_term`'s order, so round 1 simplified it beside them under that path condition
            // and the stop fires only in a later round. An absence follows its members and may be
            // met alone in round 1, but its arm beside its members returns the atom itself. The
            // ceil and predicate theories still run on the pass's result.
            predicate == atom && only_true_or_known(&self.assumptions[offset..], &self.known_index)
        }) {
            return Some(predicate.clone());
        }
        None
    }

    /// Conjunct `index` simplified to `result`, which the later conjuncts are simplified under;
    /// whether the conjunction is false.
    #[inline(never)]
    fn absorb(&mut self, index: usize, result: Predicate) -> bool {
        // A false conjunct makes the conjunction false: the later conjuncts are not simplified.
        // A conditional's condition precedes its branch's equation in the conjunction that
        // states it (`implication::remainder_obligation`), so a branch the condition excludes
        // is never simplified, and an operand the conditional never evaluates stays unevaluated.
        if result == Predicate::False {
            return true;
        }
        if let Some(slot) = self.slots[index] {
            if result != *self.conjuncts[index] {
                let mut equalities = Vec::new();
                collect_conjunctive_equalities(std::slice::from_ref(&result), &mut equalities);
                let equalities = owned_equalities(equalities);
                if equalities != self.conjunct_equalities[index] {
                    self.conjunct_equalities[index] = equalities;
                    self.full_path_condition = None;
                }
                self.level.replace(slot, &result);
            }
            self.assumptions[self.level.offset + slot] = result.clone();
        }
        self.simplified.push(result);
        false
    }

    /// The end of the pass: its result where it is a fixed point (`Break`), else the conjunction
    /// it gave, for another pass charged to `remaining` (`Continue`).
    #[inline(never)]
    fn finish(
        self: Box<Self>,
        definition: &BackendDefinition,
        limit: usize,
        remaining: &mut usize,
    ) -> SimplifyResult<ControlFlow<Vec<Predicate>, Vec<Predicate>>> {
        let Self {
            conjuncts,
            simplified,
            ..
        } = *self;
        let mut simplified = if violates_finite_constructor_domain(definition, &simplified) {
            vec![Predicate::False]
        } else {
            simplified
        };
        if simplified.contains(&Predicate::False) {
            simplified = vec![Predicate::False];
        } else {
            simplified.retain(|predicate| predicate != &Predicate::True);
        }
        if simplified.iter().eq(conjuncts.iter().copied()) {
            return Ok(ControlFlow::Break(simplified));
        }
        if *remaining == 0 {
            return Err(SimplificationError::PredicateIterationLimit {
                limit,
                predicate: Predicate::And(simplified.into()),
            }
            .into());
        }
        *remaining -= 1;
        Ok(ControlFlow::Continue(simplified))
    }
}

/// Whether every conjunct of `predicates`, nested `And`s flattened, is `\top` or one of `known`,
/// stopping at the first that is neither.
fn only_true_or_known(predicates: &[Predicate], known: &KnownConjuncts<'_>) -> bool {
    predicates.iter().all(|predicate| match predicate {
        Predicate::True => true,
        Predicate::And(nested) => only_true_or_known(nested, known),
        other => known.contains(other),
    })
}

/// The conjuncts of `predicates`, nested `And`s flattened, each distinct one once, in order. A
/// repeated conjunct is found by its [`ShallowKey`] and confirmed by `==`, so a deep conjunct
/// is not hashed whole.
fn distinct_conjuncts(predicates: &[Predicate]) -> Vec<&Predicate> {
    let mut conjuncts = Vec::<&Predicate>::new();
    let mut by_key = FxHashMap::<u64, Vec<usize>>::default();
    let mut pending = predicates.iter().rev().collect::<Vec<_>>();
    while let Some(predicate) = pending.pop() {
        if let Predicate::And(nested) = predicate {
            pending.extend(nested.iter().rev());
            continue;
        }
        let positions = by_key.entry(ShallowKey::of(predicate).0).or_default();
        if positions
            .iter()
            .all(|&position| conjuncts[position] != predicate)
        {
            positions.push(conjuncts.len());
            conjuncts.push(predicate);
        }
    }
    conjuncts
}

/// Counts what one call of the conjunction fixpoint takes as input: the predicate nodes of its
/// conjuncts and the number of known predicates it copies into its own assumptions. Counting the
/// nodes walks the conjuncts, so it is done only where the work counters count.
fn count_conjunction_inputs(conjuncts: &[&Predicate], known: usize) {
    if measure::enabled() {
        let nodes = conjuncts
            .iter()
            .map(|conjunct| predicate_nodes_within(conjunct, usize::MAX).unwrap_or(usize::MAX))
            .fold(0usize, usize::saturating_add);
        measure::add(
            Counter::SimplifyConjunctNodes,
            u64::try_from(nodes).unwrap_or(u64::MAX),
        );
        measure::add(
            Counter::SimplifyKnownPredicates,
            u64::try_from(known).unwrap_or(u64::MAX),
        );
    }
}

/// Inlined: it is a frame of a recursion through an equation's `requires`, under
/// [`simplify_rule_predicates_or_keep`], and holds little across the conjunction's simplification.
#[inline]
fn simplify_rule_predicates(
    definition: &BackendDefinition,
    condition_key: (&str, &Term),
    predicates: &[Predicate],
    known_predicates: &[Predicate],
    options: SimplificationOptions,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
) -> SimplifyResult<Vec<Predicate>> {
    let key = (condition_key.0.to_owned(), condition_key.1.clone());
    let active = active_conditions.contains(&key);
    // An evaluation reused elsewhere must find the key as it found it here (`Reads`).
    UnspecifiedEvaluation::read_key(&key, active);
    if active {
        note_condition_reentry();
        return Ok(predicates.to_vec());
    }
    let active_conditions = active_conditions.with(key);
    let _budget = OwnBudget::enter();
    let mut remaining = options.max_iterations;
    simplify_predicates_with_budget(
        definition,
        predicates,
        known_predicates,
        options.max_iterations,
        &mut remaining,
        &active_conditions,
        solver,
    )
}

/// Simplify the side-condition predicates of an application attempt of `rule`, keeping them
/// unsimplified when simplification fails.
///
/// The unsimplified predicates are the same condition, so deciding them instead is sound; it
/// is only weaker, and may leave the condition undecided where the simplified form would have
/// been decided. Every weakening is recorded with its cause (`record_rule_condition_failure`),
/// because otherwise an equation left unapplied because simplifying its condition failed is
/// indistinguishable from one whose condition is open.
///
/// A stop is matched first and propagates; the fallback matches failures only (`Unwind::Fail`).
/// A failure is a fact about simplifying this condition (the budget is a bound the simplifier
/// chose, a hook or a solver query that cannot be evaluated is a limit of the backend), and a
/// weaker condition is a fit answer to it; a cancelled request, a passed deadline, a failed solver
/// prelude, or an exhausted stack says
/// nothing about the condition, and deciding the unsimplified predicates would leave the equation
/// blocked and report a silent `Stuck` one level up, a wrong answer in place of the stop.
///
/// The match is on the module's own result rather than on its layered form: this function is a
/// frame of the simplifier's recursion through equation conditions, and converting to the
/// layered form here would add its temporaries to that frame.
#[allow(clippy::too_many_arguments)]
fn simplify_rule_predicates_or_keep(
    definition: &BackendDefinition,
    rule: &RuleAttributes,
    anchor: &Term,
    predicates: Vec<Predicate>,
    known_predicates: &[Predicate],
    options: SimplificationOptions,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
) -> SimplifyResult<Vec<Predicate>> {
    match simplify_rule_predicates(
        definition,
        (&rule.unique_id, anchor),
        &predicates,
        known_predicates,
        options,
        active_conditions,
        solver,
    ) {
        Ok(simplified) => Ok(simplified),
        Err(Unwind::Stop(stop)) => Err(Unwind::Stop(stop)),
        // The work stopped at a step depending on a parameter, taking no reading of it
        // (`crate::open_point`): the condition's truth may differ between the readings, so the
        // attempt stops there too, never deciding on the unsimplified form as if the condition
        // were merely undecided.
        // So does an application whose `owise` premise is undecided (`scan`).
        //
        // over-stop: an equation's condition that is false in every reading of the point (`B
        // andBool false`, `B` reading it) stops the simplification all the same. A rewrite
        // rule's `requires` is refuted there (`rewrite::apply`'s
        // `requires_refuted_in_every_reading`); an equation's is not, as this frame of the
        // simplifier's recursion keeps no record of the stops to withdraw.
        Err(Unwind::Fail(failure))
            if matches!(
                *failure,
                SimplificationError::OpenPoint { .. }
                    | SimplificationError::UndecidedPremise { .. }
            ) =>
        {
            Err(Unwind::Fail(failure))
        }
        Err(Unwind::Fail(failure)) => {
            record_rule_condition_failure(rule, *failure);
            Ok(predicates)
        }
    }
}

/// Record why the side conditions of an application attempt of `rule` are kept unsimplified,
/// so that an equation left unapplied because of `failure` is distinguishable from one whose
/// condition is open.
///
/// Every failure is disposed of by name: the match is on the plain enum, where
/// `clippy::wildcard_enum_match_arm` sees a wildcard arm, so a new failure kind must be given its
/// diagnostic here instead of being absorbed silently.
///
/// - The iteration budget is a bound the simplifier chose: the budget exhaustion over
///   `Predicates` qualified by `RuleConditionUnsimplified`.
/// - An unsupported hook on constructor-like arguments is the hook left unevaluated, the
///   diagnostic the hook gets on symbolic arguments.
/// - Every other failure is a `RuleConditionFailed` carrying it.
#[deny(clippy::wildcard_enum_match_arm)]
#[cold]
#[inline(never)]
fn record_rule_condition_failure(rule: &RuleAttributes, failure: SimplificationError) {
    match failure {
        SimplificationError::IterationLimit { limit, .. }
        | SimplificationError::PredicateIterationLimit { limit, .. } => {
            diagnostic::emit_rule_condition_budget_exhausted(
                &rule.unique_id,
                rule.origins.first(),
                limit,
            );
        }
        SimplificationError::UnsupportedHook { hook, reason, .. } => {
            diagnostic::emit(BackendDiagnostic::UnsupportedHookUnevaluated { hook, reason });
        }
        failure @ (SimplificationError::Smt { .. }
        | SimplificationError::OpenPoint { .. }
        | SimplificationError::UndecidedPremise { .. }
        | SimplificationError::SmtPredicate { .. }
        | SimplificationError::Builtin(..)
        | SimplificationError::UnstatedDefinedness { .. }
        | SimplificationError::DisjunctiveResult { .. }
        | SimplificationError::EvaluationCycle { .. }
        | SimplificationError::InvalidBuiltinResultSymbol { .. }) => {
            diagnostic::emit(BackendDiagnostic::RuleConditionFailed {
                rule_id: rule.unique_id.clone(),
                origin: rule.origins.first().cloned(),
                failure,
            });
        }
    }
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum ConditionIndeterminacy {
    NoSolver,
    ImplicationIndeterminate,
    SmtUnknown(String),
    InconsistentPathCondition,
    /// The SMT encoding could not pose the query. The limit belongs to the encoding, not to
    /// the pattern: the predicates are still constraints, and the verdict is open.
    Untranslatable(TranslationError),
    /// The match binds an element variable to a pattern that contains a set variable, or to a
    /// pattern not known to denote at most one element that the instance uses twice or in a
    /// predicate, so the binding is not known to be functional and the equation's instance is
    /// not justified; see `binds_element_variable_to_set_pattern` and
    /// `matching::instance_missing_one_value`.
    NonFunctionalBinding,
    /// The equation's right-hand side or `ensures` has variables, named here as the definition
    /// spells them, that its left-hand side does not bind
    /// (`ComputedRuleAttributes::unbound_result_variables`), and its `requires` is not refuted.
    /// Matching fixes no value for them, so the instance is not a term of the request; see
    /// `evaluate_equation_condition`, which reports it as an `UndecidedCondition` diagnostic of
    /// the attempt.
    UnboundResultVariables(Vec<String>),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum RuleCondition {
    Satisfied,
    Refuted,
    Indeterminate(ConditionIndeterminacy),
}

thread_local! {
    /// The equation a tie check is trying as a sibling ([`TieSibling`]) and the application it
    /// is tried at, until its own `requires` there is first decided, with the held conjuncts of
    /// the equation that applied ([`AppliedHeld`]).
    static TIE_SIBLING: std::cell::RefCell<Option<TieMark>> =
        const { std::cell::RefCell::new(None) };
    /// The frames of [`AppliedHeld`], innermost last.
    static APPLIED_HELD: std::cell::RefCell<Vec<HeldFrame>> =
        const { std::cell::RefCell::new(Vec::new()) };
    /// The held conjuncts of the equation that last applied in a frame of [`AppliedHeld`], by
    /// its allocation and the application it applied at.
    static LAST_APPLIED_HELD: std::cell::RefCell<Option<AppliedAt>> =
        const { std::cell::RefCell::new(None) };
}

#[cfg(test)]
thread_local! {
    /// The work of [`refuted_by_a_conjunct`] on this thread: the conjuncts decided alone, and
    /// the `requires` refuted by the applied equation's held conjuncts.
    pub(super) static TIE_PRECHECKS: std::cell::Cell<(usize, usize)> =
        const { std::cell::Cell::new((0, 0)) };
}

/// An equation, by its allocation, the application it applied at, and the conjuncts its instance
/// held there ([`AppliedHeld::finish_applied`]).
type AppliedAt = (*const crate::rule::RewriteRule, Term, Arc<[Term]>);

/// The ground top-level conjuncts of an applied equation's `requires` instance, which held where
/// it applied ([`AppliedHeld`]), or `None` where they are not known.
pub(super) type HeldConjuncts = Option<Arc<[Term]>>;

/// The mark of a tie check's speculative attempt of a sibling equation (`scan::note_tie`): while
/// it is open, the first `requires` of that equation [`evaluate_equation_condition`] decides at
/// the tie's application, the sibling's own, may be refuted by one of its conjuncts
/// ([`refuted_by_a_conjunct`]). Taken at that first decision, so no other evaluation of the
/// equation (at another application, inside the sibling's right-hand side or later in the run)
/// is touched; restored on every exit.
pub(super) struct TieSibling(Option<TieMark>);

/// The slot of [`TieSibling`].
struct TieMark {
    rule_id: Box<str>,
    application: Term,
    held: HeldConjuncts,
    taken: bool,
}

impl TieSibling {
    /// Open the mark of the sibling `rule_id`, tried at `application` beside an equation whose
    /// instance held the conjuncts `held`.
    pub(super) fn enter(rule_id: &str, application: &Term, held: HeldConjuncts) -> Self {
        Self(TIE_SIBLING.with_borrow_mut(|slot| {
            slot.replace(TieMark {
                rule_id: rule_id.into(),
                application: application.clone(),
                held,
                taken: false,
            })
        }))
    }

    /// Whether `rule_id`'s decision at `anchor` is the marked sibling's, not taken yet; the mark
    /// is taken where it is. Out of line: only the flag is part of the decision's frame
    /// (`tests::recursion_stack`).
    #[inline(never)]
    fn take(rule_id: &str, anchor: &Term) -> bool {
        TIE_SIBLING.with_borrow_mut(|slot| match slot {
            Some(mark)
                if !mark.taken && &*mark.rule_id == rule_id && mark.application == *anchor =>
            {
                mark.taken = true;
                true
            }
            _ => false,
        })
    }

    /// The held conjuncts of the equation that applied beside the marked sibling.
    fn applied_held() -> HeldConjuncts {
        TIE_SIBLING.with_borrow(|slot| slot.as_ref().and_then(|mark| mark.held.clone()))
    }
}

impl Drop for TieSibling {
    fn drop(&mut self) {
        let outer = self.0.take();
        TIE_SIBLING.with_borrow_mut(|slot| *slot = outer);
    }
}

/// A frame of [`AppliedHeld`].
struct HeldFrame {
    rule_id: Box<str>,
    application: Term,
    /// Whether a decision of the equation's `requires` that claimed the frame is under way: one
    /// inside it (a recursion through the `requires`) is not the attempt's own.
    busy: bool,
    /// The attempt's own decisions that found the `requires` satisfied.
    satisfied: u32,
    /// The ground conjuncts of the instance of the decision under way, kept where it is
    /// satisfied.
    deciding: Vec<Term>,
    held: Vec<Term>,
}

/// The collection of the ground top-level conjuncts of an equation's `requires` instance, around
/// the scan's attempt of an equation whose tie check may follow (`scan::note_tie`): each held
/// where the equation applied, as the `requires` `c1 andBool ... andBool cn` is `true` only where
/// every `ci` is. Kept only where exactly one decision of the attempt's own found its `requires`
/// satisfied, the instance that applied: two (of two matches) leave nothing known. A decision
/// [`evaluate_equation_condition`] makes inside another of the same equation, or at another
/// application, is not the attempt's own.
pub(super) struct AppliedHeld(bool);

impl AppliedHeld {
    /// Open a frame for the attempt of `rule` at `application` where a tie check may follow its
    /// application (`scan::note_tie`): a ground application, and a later equation in the
    /// rule's `group`. Out of line: only the guard is part of the scan's frame
    /// (`tests::recursion_stack`).
    #[inline(never)]
    pub(super) fn enter_before_tie(
        application: &Term,
        group: &[Arc<crate::rule::RewriteRule>],
        rule: &Arc<crate::rule::RewriteRule>,
    ) -> Option<Self> {
        (application.attributes().variables.is_empty()
            && group.last().is_some_and(|last| !Arc::ptr_eq(last, rule)))
        .then(|| Self::enter(&rule.attributes.unique_id, application))
    }

    /// Close the frame of `rule`, which applied at `application`: its held conjuncts, if known,
    /// are kept for [`Self::applied`].
    #[inline(never)]
    pub(super) fn finish_applied(self, application: &Term, rule: &Arc<crate::rule::RewriteRule>) {
        let held = self.finish();
        LAST_APPLIED_HELD.with_borrow_mut(|last| {
            *last = held.map(|held| (Arc::as_ptr(rule), application.clone(), held));
        });
    }

    /// The held conjuncts of `rule`'s application at `application`, where the last that applied
    /// in a frame was that one ([`Self::finish_applied`]).
    pub(super) fn applied(
        application: &Term,
        rule: &Arc<crate::rule::RewriteRule>,
    ) -> HeldConjuncts {
        LAST_APPLIED_HELD.with_borrow(|last| {
            last.as_ref()
                .filter(|(at, term, _)| std::ptr::eq(*at, Arc::as_ptr(rule)) && term == application)
                .map(|(_, _, held)| Arc::clone(held))
        })
    }

    /// Open a frame for the attempt of the equation `rule_id` at `application`.
    fn enter(rule_id: &str, application: &Term) -> Self {
        APPLIED_HELD.with_borrow_mut(|frames| {
            frames.push(HeldFrame {
                rule_id: rule_id.into(),
                application: application.clone(),
                busy: false,
                satisfied: 0,
                deciding: Vec::new(),
                held: Vec::new(),
            });
        });
        Self(true)
    }

    /// Close the frame: the conjuncts held by the attempt's one satisfied instance, if one.
    fn finish(mut self) -> HeldConjuncts {
        self.0 = false;
        let frame = APPLIED_HELD.with_borrow_mut(Vec::pop)?;
        (frame.satisfied == 1).then(|| frame.held.into())
    }

    /// Whether this decision of `rule_id`'s `requires` instance `predicates` at `anchor` is the
    /// attempt's own: the innermost frame is the equation's at that application, and no decision
    /// of it is under way. The frame
    /// then holds the instance's ground conjuncts and is busy until [`Self::release`]. Out of
    /// line: only a flag is part of the decision's frame (`tests::recursion_stack`).
    #[inline(never)]
    fn claim(
        definition: &BackendDefinition,
        rule_id: &str,
        anchor: &Term,
        predicates: &[Predicate],
    ) -> bool {
        let claimed = APPLIED_HELD.with_borrow_mut(|frames| match frames.last_mut() {
            Some(frame)
                if !frame.busy && &*frame.rule_id == rule_id && frame.application == *anchor =>
            {
                frame.busy = true;
                true
            }
            _ => false,
        });
        if claimed {
            let deciding = ground_conjuncts(definition, predicates);
            APPLIED_HELD.with_borrow_mut(|frames| {
                if let Some(frame) = frames.last_mut() {
                    frame.deciding = deciding;
                }
            });
        }
        claimed
    }

    /// End the claimed decision, which found the `requires` `satisfied` or not.
    #[inline(never)]
    fn release(satisfied: bool) {
        APPLIED_HELD.with_borrow_mut(|frames| {
            if let Some(frame) = frames.last_mut() {
                frame.busy = false;
                let deciding = std::mem::take(&mut frame.deciding);
                if satisfied {
                    frame.satisfied += 1;
                    frame.held = deciding;
                }
            }
        });
    }
}

impl Drop for AppliedHeld {
    fn drop(&mut self) {
        if self.0 {
            APPLIED_HELD.with_borrow_mut(Vec::pop);
        }
    }
}

/// The ground terms among the top-level conjuncts of `predicates` ([`written_conjuncts`]).
fn ground_conjuncts(definition: &BackendDefinition, predicates: &[Predicate]) -> Vec<Term> {
    written_conjuncts(definition, predicates)
        .into_iter()
        .map(|(conjunct, _)| conjunct)
        .filter(|conjunct| conjunct.attributes().variables.is_empty())
        .collect()
}

/// Whether `term` is `notBool operand` (hook `BOOL.not`).
fn is_negation_of(term: &Term, operand: &Term) -> bool {
    matches!(
        term.kind(),
        TermKind::Application { symbol, arguments, .. }
            if arguments.len() == 1
                && symbol.attributes.hook.as_deref() == Some("BOOL.not")
                && arguments[0] == *operand
    )
}

/// Whether a tie check's sibling `requires` is refuted by one of its top-level conjuncts, decided
/// alone in written order (KPERF, a8 2026-12-11).
///
/// The argument. A `requires` written `c1 andBool ... andBool cn` is the predicate
/// `\equals(c1 andBool ... andBool cn, true)`. Where some `ci` is `false`, the conjunction is
/// `false` or `\bottom` (BOOL's `andBool` is `false` wherever an operand is `false` and defined;
/// an undefined operand leaves no element), and never `true`, so the predicate holds in no model
/// and the sibling's instance does not apply, whatever the other conjuncts are. A tie check
/// (`scan::note_tie`, kk:t836-written-facts-no-denotation (a)) reads only whether the sibling
/// applied, with which value: a sibling refuted here states no value, as one refuted by the whole
/// `requires` does, so no tie verdict changes. Each conjunct `ci` is decided as the whole
/// `requires` is ([`decide_equation_condition`]): simplified under the same known predicates,
/// binding definedness, options, solver and re-entry key `(rule_id, anchor)`
/// ([`simplify_rule_predicates`]), then decided ([`decide_rule_condition`]), so a conjunct shown
/// refuted is refuted under every assumption the whole decision makes.
///
/// What changes is only the work: the conjuncts after the first refuted one are not evaluated,
/// nor are their readings taken or their facts noted. The readings taken are those of the
/// conjuncts evaluated, the refuting one and the ones before it: a conservative over-report of
/// the refutation's basis, which is the refuting conjunct's readings alone (a8's ruling (i),
/// 2026-12-11; the interim it allows).
///
/// Nothing is decided early, and the whole `requires` is decided as before, where the `requires`
/// has fewer than two top-level conjuncts (nothing to save), where a conjunct before a refuted
/// one has a variable, or where a conjunct's simplification fails. A stop is returned.
///
/// Before any conjunct is decided, one is refuted by the equation that applied, with no
/// evaluation ([`TieSibling::applied_held`], [`AppliedHeld`]): its instance held those ground
/// conjuncts, each `true` there, as its `requires` `a1 andBool ... andBool am` is `true`
/// only where every `ai` is. Where a ground conjunct `c` of the sibling has `notBool c` among
/// them, `notBool c` is `true`, so `c` is defined (`notBool` is strict) and `false`; where `c` is
/// `notBool a` with `a` among them, `c` is `notBool true`, `false`. Either way the sibling's
/// `requires` has a `false` conjunct and is refuted, as above. The terms are compared after both
/// instantiations, structurally, at the one ground application both equations matched. No
/// reading is taken: the refutation rests on the applied equation's decision, whose readings the
/// run took already (a8's ruling (i): option 1' adds none).
#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn refuted_by_a_conjunct(
    definition: &BackendDefinition,
    rule: &RuleAttributes,
    rule_variables: &BTreeSet<Variable>,
    anchor: &Term,
    requires: &crate::condition::InstantiatedCondition,
    matched: &crate::condition::MatchedEquation,
    known_predicates: &[Predicate],
    options: SimplificationOptions,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
) -> SimplifyResult<bool> {
    let conjuncts = written_conjuncts(definition, requires.as_written());
    if let Some(applied_held) = TieSibling::applied_held()
        && conjuncts.iter().any(|(conjunct, _)| {
            conjunct.attributes().variables.is_empty()
                && applied_held
                    .iter()
                    .any(|held| is_negation_of(held, conjunct) || is_negation_of(conjunct, held))
        })
    {
        #[cfg(test)]
        TIE_PRECHECKS.with(|counts| counts.set((counts.get().0, counts.get().1 + 1)));
        return Ok(true);
    }
    if conjuncts.len() < 2 {
        return Ok(false);
    }
    let definedness_known = known_with_bindings(known_predicates, matched);
    let definedness_known = definedness_known.as_deref().unwrap_or(known_predicates);
    let rule_id = rule.unique_id.as_str();
    for (conjunct, truth) in &conjuncts {
        if !conjunct.attributes().variables.is_empty() {
            return Ok(false);
        }
        let conjunct = Predicate::Equals(conjunct.clone(), truth.clone());
        #[cfg(test)]
        TIE_PRECHECKS.with(|counts| counts.set((counts.get().0 + 1, counts.get().1)));
        let simplified = match simplify_rule_predicates(
            definition,
            (rule_id, anchor),
            std::slice::from_ref(&conjunct),
            definedness_known,
            options,
            active_conditions,
            solver,
        ) {
            Ok(simplified) => simplified,
            Err(Unwind::Stop(stop)) => return Err(Unwind::Stop(stop)),
            Err(Unwind::Fail(_)) => return Ok(false),
        };
        match decide_rule_condition(rule, &simplified, rule_variables, known_predicates, solver) {
            Ok(RuleCondition::Refuted) => return Ok(true),
            Ok(_) => {}
            Err(Unwind::Stop(stop)) => return Err(Unwind::Stop(stop)),
            Err(Unwind::Fail(_)) => return Ok(false),
        }
    }
    Ok(false)
}

/// The top-level conjuncts of a `requires` instance `predicates`, in written order: of each
/// predicate `\equals(c, true)` (either side), the operands of `c`'s nested `andBool`s (hook
/// `BOOL.and`), each with that `true`. Other predicates are left out.
fn written_conjuncts(
    definition: &BackendDefinition,
    predicates: &[Predicate],
) -> Vec<(Term, Term)> {
    fn operands(term: &Term, truth: &Term, out: &mut Vec<(Term, Term)>) {
        if let TermKind::Application {
            symbol, arguments, ..
        } = term.kind()
            && arguments.len() == 2
            && symbol.attributes.hook.as_deref() == Some("BOOL.and")
        {
            operands(&arguments[0], truth, out);
            operands(&arguments[1], truth, out);
            return;
        }
        out.push((term.clone(), truth.clone()));
    }
    let mut conjuncts = Vec::new();
    for predicate in predicates {
        match predicate {
            Predicate::Equals(left, right) if bool_value(definition, right) == Some(true) => {
                operands(left, right, &mut conjuncts);
            }
            Predicate::Equals(left, right) if bool_value(definition, left) == Some(true) => {
                operands(right, left, &mut conjuncts);
            }
            _ => {}
        }
    }
    conjuncts
}

/// The verdict on an equation instance's `requires`.
#[must_use]
enum EquationCondition {
    /// The `requires` holds; the instance, with its binding obligations still to decide.
    Satisfied(MatchedEquation),
    Refuted,
    Indeterminate(ConditionIndeterminacy),
}

/// Decide the `requires` of an equation `instance` under the path condition. It is simplified
/// first, keyed by `anchor` against re-entry, and a verdict the solver could not reach is
/// reported as a diagnostic of the equation `rule`; without an anchor the definedness of its
/// terms is stated and it is decided as it is.
///
/// An equation whose result has variables its left-hand side does not bind
/// (`unbound_result`, from `ComputedRuleAttributes::unbound_result_variables`) is satisfied by
/// no instance: the equation states `l = r` for every value of those variables that satisfies
/// the `requires`, and matching `l` fixes none of them, so the instance `r` has no witness among
/// the request's terms. Its `requires` is still decided, with those variables free: refuted, it
/// holds for no value of them and the equation says nothing about the subject, as for any
/// equation; otherwise the verdict is `Indeterminate(UnboundResultVariables)`, which keeps the
/// subject, and for a function blocks the lower-priority equations, as an open `requires` does.
/// That verdict is reported as an `UndecidedCondition` diagnostic of `rule` with the decided
/// `requires`. Every caller that uses an equation's result reaches it through `Satisfied`.
///
/// The diagnostics emitted here belong to the attempt: its caller buffers them and keeps them
/// only with an outcome that is kept (`scan::scan_group`, `matches_top_equation`).
///
/// `rule_variables` are the variables of the equation, as renamed apart for this attempt, that
/// its left-hand side does not bind (`ComputedRuleAttributes::unbound_variables`). Renaming
/// apart keeps them out of the subject and the path condition, so those free in the decided
/// `requires` are exactly the equation's own; a diagnostic names them as such.
///
/// `guard` is the equation's written `requires` and the conditions its match holds under, for the
/// guard outcomes a run collects (`coverage::guards`): the entry is folded before the memo probe,
/// so that a verdict the memo serves still counts its entry, and the verdict, served or decided,
/// is reported to it.
#[allow(clippy::too_many_arguments)]
fn evaluate_equation_condition(
    definition: &BackendDefinition,
    rule: &RuleAttributes,
    unbound_result: &[String],
    rule_variables: &BTreeSet<Variable>,
    anchor: Option<&Term>,
    instance: EquationInstance,
    guard: GuardSite<'_>,
    known_predicates: &[Predicate],
    options: SimplificationOptions,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
) -> SimplifyResult<EquationCondition> {
    let rule_id = rule.unique_id.as_str();
    // A `requires` is decided outside an `ensures`' equality, so that its memo holds no verdict
    // that depends on it ([`EnsuresPosition`]).
    let _outside = EnsuresPosition::suspend();
    crate::coverage::note_matched(rule_id);
    // The equations the decision applies are the children of this one, a memo's verdict
    // included (`coverage::RunCoverage::equation_edges`).
    let _parent = crate::coverage::EquationScope::open(rule_id);
    let (requires, matched) = instance.into_requires();
    let guard = if crate::coverage::records_guards() {
        crate::coverage::enter_equation_condition(
            definition,
            rule,
            guard.requires,
            matched.substitution(),
            known_predicates,
            guard.match_conditions,
            options,
        )
    } else {
        None
    };
    // Taken before the memo is probed, so that the mark is spent on the sibling's own
    // `requires` however its verdict is reached ([`TieSibling`]); and so the claim of an applied
    // equation's frame ([`AppliedHeld`]).
    let tie_sibling = anchor.is_some_and(|anchor| TieSibling::take(rule_id, anchor));
    let held = anchor.is_some_and(|anchor| {
        AppliedHeld::claim(definition, rule_id, anchor, requires.as_written())
    });
    let scope = ConditionMemo::enter(solver);
    let solver = scope.solver();
    let pending = match condition_memo_probe(
        definition,
        rule_id,
        anchor,
        &requires,
        &matched,
        known_predicates,
        options,
        active_conditions,
        solver,
        scope.nested,
    ) {
        ControlFlow::Break(outcome) => {
            if held {
                AppliedHeld::release(matches!(outcome, EquationCondition::Satisfied(_)));
            }
            if guard.is_some() {
                equation_guard_verdict(guard, Ok(&outcome));
            }
            return Ok(note_undecided_verdict(outcome));
        }
        ControlFlow::Continue(pending) => pending,
    };
    // A tie check's sibling's own verdict is not kept in the memo of verdicts: one refuted by a
    // conjunct ([`refuted_by_a_conjunct`]) did less work than the whole `requires` takes, which
    // a verdict served to work that is no tie attempt would replay.
    let pending = pending.filter(|_| !tie_sibling);
    let collected = diagnostic::collecting();
    let facts_from = crate::path_facts::marker();
    let answered_from = crate::open_point::answered();
    let undecided_from = crate::smt::undecided_on_thread();
    let verdicts_from = undecided_so_far();
    // The count and the buffer are guards, not closures around the decision, which would each
    // take a frame of their own on every level of a recursion through `requires`.
    let counting = stop::StackStopCount::start();
    let buffering = diagnostic::Buffering::start();
    let telemetry = crate::coverage::TelemetryCapture::start();
    let verdict = decide_equation_condition(
        definition,
        rule,
        unbound_result,
        rule_variables,
        anchor,
        requires,
        matched,
        tie_sibling,
        known_predicates,
        options,
        active_conditions,
        solver,
    );
    let telemetry = telemetry.finish();
    let emissions = buffering.finish();
    let stack_stops = counting.finish();
    let decided = condition_decided(
        pending,
        verdict,
        emissions,
        stack_stops,
        (undecided_from, verdicts_from),
        solver,
        facts_from,
        answered_from,
        collected,
        telemetry,
    );
    if held {
        AppliedHeld::release(matches!(decided, Ok(EquationCondition::Satisfied(_))));
    }
    if guard.is_some() {
        equation_guard_verdict(guard, decided.as_ref());
    }
    decided
}

/// The written `requires` of an equation whose condition [`evaluate_equation_condition`]
/// decides, and the conditions its match holds under (the equalities of the subject's variables
/// a set-aside instance matches under), for the run's guard outcomes (`coverage::guards`).
#[derive(Clone, Copy)]
struct GuardSite<'a> {
    requires: &'a [Predicate],
    match_conditions: &'a [Predicate],
}

impl<'a> GuardSite<'a> {
    /// The equation's own `requires`, matched with no further condition.
    fn written(requires: &'a crate::condition::Condition) -> Self {
        Self {
            requires: requires.conjuncts(),
            match_conditions: &[],
        }
    }
}

/// Report the verdict of [`evaluate_equation_condition`], served or decided, to the guard entry
/// `guard` (`coverage::guards`). Out of line, as the record of the verdict is.
#[inline(never)]
fn equation_guard_verdict(
    guard: Option<crate::coverage::GuardHandle>,
    verdict: Result<&EquationCondition, &Unwind<SimplificationError>>,
) {
    use crate::coverage::{AttemptCause, Decided};
    let decided = match verdict {
        Ok(EquationCondition::Satisfied(_)) => Decided::Held,
        Ok(EquationCondition::Refuted) => Decided::Refuted,
        Ok(EquationCondition::Indeterminate(indeterminacy)) => {
            Decided::Undecided(match indeterminacy {
                ConditionIndeterminacy::NoSolver => AttemptCause::NoSolver,
                ConditionIndeterminacy::SmtUnknown(_) => AttemptCause::SolverUnknown,
                ConditionIndeterminacy::Untranslatable(_) => AttemptCause::Untranslatable,
                ConditionIndeterminacy::InconsistentPathCondition => AttemptCause::InconsistentPath,
                ConditionIndeterminacy::ImplicationIndeterminate
                | ConditionIndeterminacy::NonFunctionalBinding
                | ConditionIndeterminacy::UnboundResultVariables(_) => AttemptCause::Open,
            })
        }
        Err(Unwind::Stop(_)) => Decided::Stopped,
        Err(Unwind::Fail(_)) => Decided::Undecided(AttemptCause::Simplification),
    };
    crate::coverage::guard_verdict(guard, decided);
}

/// The probe of [`evaluate_equation_condition`]'s condition in the memo of verdicts, where a
/// `nested` scope keeps them: the verdict served (`Break`), else what a verdict kept will be
/// recorded under, boxed (`Continue`). Out of line, as the record of the verdict is
/// ([`condition_decided`]): a recursion through an equation's `requires` passes through
/// `evaluate_equation_condition` once per level, so only what is live across the decision is
/// part of every frame of it (`tests::recursion_stack`).
#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn condition_memo_probe<'a>(
    definition: &BackendDefinition,
    rule_id: &'a str,
    anchor: Option<&'a Term>,
    requires: &crate::condition::InstantiatedCondition,
    matched: &crate::condition::MatchedEquation,
    known_predicates: &'a [Predicate],
    options: SimplificationOptions,
    active_conditions: &'a ActiveConditions,
    solver: &dyn SmtSolver,
    nested: bool,
) -> ControlFlow<EquationCondition, Option<Box<PendingKey<'a>>>> {
    // `R[t]` must hold on the element `t` denotes, and holds there only where its terms are
    // defined, so their definedness joins the requires. The definedness of the bound terms
    // themselves is the `\ceil(t)` factor, which is carried rather than decided, so it is taken
    // as known and not restated as a requires.
    let bound_definedness = matched.bindings().as_known();
    let probe = nested.then(|| {
        ConditionMemoProbe::new(
            definition,
            rule_id,
            anchor,
            requires.as_written(),
            bound_definedness,
            known_predicates,
            options,
            active_conditions,
            solver,
        )
    });
    let probe = probe.flatten();
    if let Some(probe) = &probe
        && let Some(outcome) = ConditionMemo::served(probe)
    {
        return ControlFlow::Break(outcome);
    }
    ControlFlow::Continue(probe.map(|probe| Box::new(probe.into_pending())))
}

/// The end of [`evaluate_equation_condition`] once its decision gave `verdict`, with its
/// diagnostics `emissions`, `stack_stops` stops for want of stack inside, and the solver's
/// undecided answers on this thread and the thread's undecided verdicts and attempts
/// ([`UNDECIDED`]) at `(undecided_from, verdicts_from)` before it: the diagnostics committed,
/// and the verdict kept under `pending` where it is a function of the key, with the undecided
/// verdicts and attempts its decision counted inside, which a serve counts again.
#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn condition_decided(
    pending: Option<Box<PendingKey<'_>>>,
    verdict: SimplifyResult<EquationCondition>,
    emissions: diagnostic::Buffered,
    stack_stops: usize,
    (undecided_from, verdicts_from): (usize, u64),
    solver: &dyn SmtSolver,
    facts_from: crate::path_facts::Marker,
    answered_from: u64,
    collected: bool,
    telemetry: (bool, Vec<String>, Vec<String>),
) -> SimplifyResult<EquationCondition> {
    emissions.commit_copy();
    // A refinement inside that ran out of native stack was dismissed, and its outcome kept
    // coarser than a decision with more stack left would reach; an undecided solver answer may
    // be a timeout, which another decision of the same query need not meet. Such a verdict is not
    // kept, unless the solver's undecided answers are a function of the query. Nor is one whose
    // decision answered an open point: a replay would neither take its readings in the scope it
    // serves nor stop where a strict one stops (`crate::open_point::answered`).
    let undecided = crate::smt::undecided_on_thread() != undecided_from
        && !solver.undecided_answers_reproducible();
    if let Some(pending) = pending
        && stack_stops == 0
        && !undecided
        && crate::open_point::answered() == answered_from
        && let Ok(verdict) = &verdict
    {
        let inside = undecided_so_far().wrapping_sub(verdicts_from);
        ConditionMemo::record(
            *pending, verdict, facts_from, emissions, collected, inside, telemetry,
        );
    }
    verdict.map(note_undecided_verdict)
}

thread_local! {
    /// Whether the predicate under simplification on this thread is in a positive position of
    /// an equation's `ensures` ([`EnsuresPosition`]).
    static ENSURES_POSITION: Cell<bool> = const { Cell::new(false) };
}

/// The simplification of an equation's `ensures` whose refutation gives the application no
/// value (`NoValueSource::EquationCondition`), at the positions where an equality's falsity
/// refutes it: the `ensures` itself, the conjuncts of a conjunction there and the disjuncts of a
/// disjunction (the faithful form of a possibly undefined equality is one,
/// `definedness::faithful_conditions`). An equality met there has its simplified sides compared
/// inside [`crate::term::head::EnsuresEquality`] ([`equality_of_sides`]), where a free
/// constructor's clash or decomposition no written sentence states rests on
/// kk:t396-ctor-attribute-alone's reading: the sentences state the `ensures` where the
/// application has a value, so a model that makes the two sides one element satisfies them under
/// `stated-laws-only`.
///
/// Every other work under it is left outside it ([`Self::suspend`]): a predicate whose operands'
/// separation makes it true rather than false, or mixes the two (`\not`, an implication, a
/// quantifier, `\ceil`), the simplification of a term (a side's own, with the equations it
/// applies), and the decision of an equation's `requires`. A separation that makes the
/// `ensures` true is one the sentence itself states, so it rests on no reading. And no memo of
/// a term's simplification or of a `requires`' verdict holds a result that depends on it.
struct EnsuresPosition(bool);

impl EnsuresPosition {
    /// Enter the position where `within` holds; the guard restores what held before.
    fn enter(within: bool) -> Self {
        Self(ENSURES_POSITION.replace(within))
    }

    /// Leave the position for the guard's life, where the work under way is in it.
    fn suspend() -> Option<Self> {
        ENSURES_POSITION.get().then(|| Self::enter(false))
    }

    /// Whether the work under way is in the position.
    fn within() -> bool {
        ENSURES_POSITION.get()
    }
}

impl Drop for EnsuresPosition {
    fn drop(&mut self) {
        ENSURES_POSITION.set(self.0);
    }
}

thread_local! {
    /// The equation-condition verdicts and equation attempts on this thread that were left
    /// undecided (an `Indeterminate` verdict, or an attempt that ended `Indeterminate` or
    /// `Recurred`), counted for [`simplify_ground_subterm`], which compares two readings.
    static UNDECIDED: Cell<u64> = const { Cell::new(0) };
}

/// Count `verdict` in [`UNDECIDED`] when it is `Indeterminate`.
fn note_undecided_verdict(verdict: EquationCondition) -> EquationCondition {
    if matches!(verdict, EquationCondition::Indeterminate(_)) {
        note_undecided();
    }
    verdict
}

/// Count one undecided verdict or attempt ([`UNDECIDED`]).
pub(super) fn note_undecided() {
    note_undecided_times(1);
}

/// Count `count` undecided verdicts or attempts ([`UNDECIDED`]), those of work whose result is
/// reused in place of doing it again (`normal_forms`).
fn note_undecided_times(count: u64) {
    UNDECIDED.set(UNDECIDED.get().wrapping_add(count));
}

/// The verdicts and attempts this thread has left undecided so far ([`UNDECIDED`]).
fn undecided_so_far() -> u64 {
    UNDECIDED.get()
}

thread_local! {
    /// The least iteration budget a charged root step of a term lineage read on this thread
    /// ([`Lineage::root_step`], which tests it against 0) since the innermost routed
    /// simplification (`normal_forms`) or budget of its own ([`OwnBudget`]) began, `None`
    /// where none was read (a reading of `usize::MAX`, an unbounded budget's, is a reading too). The term simplifier reads a lineage's budget nowhere else but to
    /// copy it to a child, to decrement it after that test, to compare two readings of one
    /// lineage (`Recurrence`), or to restore an earlier reading (an undone `Unspecified` step),
    /// so a simplification that read only values above 0 reads the same truth values from any
    /// budget its least reading stays above 0 under (`normal_forms::BudgetUse`).
    static BUDGET_LOW: Cell<Option<usize>> = const { Cell::new(None) };
}

/// Note a reading of a lineage's budget ([`BUDGET_LOW`]).
#[inline]
fn note_budget_reading(remaining: usize) {
    let low = BUDGET_LOW.get().map_or(remaining, |low| low.min(remaining));
    BUDGET_LOW.set(Some(low));
}

/// Start watching the readings of a routed simplification's budget ([`BUDGET_LOW`]): the
/// readings so far, which the caller restores with [`budget_readings_finish`].
fn budget_readings_start() -> Option<usize> {
    BUDGET_LOW.replace(None)
}

/// The least reading since [`budget_readings_start`] gave `before`; the readings around it
/// then include it, since the routed simplification ran on a copy of their budget.
fn budget_readings_finish(before: Option<usize>) -> Option<usize> {
    let low = BUDGET_LOW.get();
    BUDGET_LOW.set(match (before, low) {
        (Some(before), Some(low)) => Some(before.min(low)),
        (before, low) => before.or(low),
    });
    low
}

/// The least reading since [`budget_readings_start`] gave `before`, with the readings before
/// restored as they were: work whose readings the run does not make (`normal_forms`'s check of
/// a served simplification).
#[cfg(feature = "check-normal-forms")]
fn budget_readings_discard(before: Option<usize>) -> Option<usize> {
    BUDGET_LOW.replace(before)
}

/// A budget of its own, started from `options.max_iterations` and not from any lineage's
/// budget, open while it lives: its readings are kept from the readings around
/// ([`BUDGET_LOW`]), which are of another budget, and those are restored when it closes (also
/// on unwinding).
struct OwnBudget(Option<usize>);

impl OwnBudget {
    #[inline]
    fn enter() -> Self {
        Self(BUDGET_LOW.replace(None))
    }
}

impl Drop for OwnBudget {
    #[inline]
    fn drop(&mut self) {
        BUDGET_LOW.set(self.0);
    }
}

/// Run `action`, work whose result the run does not use, and restore [`UNDECIDED`] afterwards,
/// also when it unwinds: a reader comparing two readings around it reads what it would read
/// without it (`normal_forms`'s check of a served simplification).
#[cfg(feature = "check-normal-forms")]
fn with_undecided_restored<T>(action: impl FnOnce() -> T) -> T {
    struct Restore(u64);
    impl Drop for Restore {
        fn drop(&mut self) {
            UNDECIDED.set(self.0);
        }
    }
    let _restore = Restore(UNDECIDED.get());
    action()
}

/// [`undecided_so_far`], for a test that compares two readings.
#[cfg(test)]
pub(crate) fn undecided_count() -> u64 {
    undecided_so_far()
}

/// The equation-condition verdicts reached while a scope is open on this thread (the outermost
/// [`evaluate_equation_condition`], or a proof: [`condition_memo_scope`]), kept while it is
/// open so that a condition met again under the same inputs is not decided again; at the
/// outermost evaluation outside a proof nothing is kept, since nothing could be served.
///
/// Simplifying a rule condition simplifies its terms, which tries their equations and decides
/// their conditions; each such decision simplifies those conditions in turn, under the enclosing
/// conditions as known predicates, and the predicate simplifier revisits a conjunct in each of
/// its rounds and in each definedness obligation that names it. A nested condition is thus met
/// many times with the same inputs, and a condition left undecided at each level is decided again
/// at every one of those meetings: on a string an evaluation cannot read (KEVM's `#parseByteStack`
/// of a digest k-rust does not compute in a proof, or of any symbolic string), the work grows by
/// a factor at every level of nesting (`replaceAll`, `countAllOccurrences`, `#alignHexString`).
///
/// A verdict is a function of what its decision reads: the definition, the instance (the rule,
/// its anchor, the instantiated `requires` and the binding obligations), the known predicates,
/// the options, the rule conditions active against re-entry, the solver's answers, and the two
/// modes of this thread that change how a condition is simplified (the general condition path
/// and stated ceil conditions); [`ConditionMemoKey`] holds each of them but the answers, and
/// names the solver that gives them. A decided answer is a function of the query and the build,
/// so a verdict whose decision received only decided answers, met again under an equal key, is
/// the verdict a new decision would reach, and serving it changes no result. A verdict that rests
/// on an undecided answer (`Unknown`, which may be a timeout, met directly or by a nested
/// decision) is not kept, unless the solver's undecided answers are a function of the query
/// too (`SmtSolver::undecided_answers_reproducible`, Z3's clock-free mode): the outermost scope
/// counts them on its solver (`smt::UndecidedCounting`), through which every query of the work
/// inside it goes. Only `Refuted` and `Indeterminate` are kept: `Satisfied` holds the instance,
/// which the caller uses, and is cheap to reach again. A stop or a failure is never kept, nor a
/// verdict whose decision dismissed a stop for lack of native stack
/// (`stop::counting_stack_stops`), which depends on the depth it ran at.
///
/// Serving a verdict notes again the path facts its decision noted and emits again the
/// diagnostics it emitted, as a new decision would; those go only where a record or a collector
/// is open. So a verdict reached while no collector was open (a proof's state simplification and
/// implication check run without one) is not served where one is open (inside a rewrite step),
/// nor one reached while no fact record was open where one is: there it is decided again, and
/// the new verdict replaces it. A served verdict counts again the equation conditions and
/// attempts its decision left undecided inside ([`UNDECIDED`]), as many as that decision counted,
/// and its own verdict where that is `Indeterminate`: a reader compares two readings of that count
/// around work of its own (`simplify_ground_subterm`, and the records that replay what the work
/// counted, `normal_forms` and the sibling memo), and the work around a serve must read what it
/// would read around a new decision, whatever the memo held before it. (A refuted verdict whose
/// decision left a nested condition undecided would otherwise count nothing where served, and
/// something where decided.) A served verdict counts nothing else again: neither the uses of
/// the equations its decision applied (`RunCoverage::applied_counts`) nor, in the clock-free
/// mode, its undecided answers (`ExecutionResult::smt_unknowns`), run totals whose zero test is
/// unchanged, since a served verdict was counted when it was decided in the same scope.
///
/// Nothing is kept in an execution, nor in any run with a console (`console_attached`, a backend
/// execution with the default options included, which runs in `Proof`): such a run's evaluation
/// reads and advances its console, and which effects of a decided operand happen is noted
/// according to it (`note_effect_order`), while no key holds a console position. (An equation's
/// condition is itself decided without the console, so no verdict reads one; the guard does not
/// rest on that.) Nor is anything kept while an attempt on an `Unspecified` application is open
/// or a lineage on one is recording what its evaluation reads (`UnspecifiedEvaluation`,
/// `UnspecifiedValues`): what such a decision reads of the open attempts is not in the key. Work isolated from the run (`coverage::isolated`) sets
/// the memo aside ([`condition_memo_aside`]). The verdicts go when the outermost scope closes.
///
/// A lookup reads the decision's inputs where they are and allocates nothing
/// ([`ConditionMemoProbe`], [`KeyView`]). Every nested decision meets it, so it first asks
/// whether any key has the probe's own part, by that part's hash ([`ConditionMemo::heads`]):
/// where none has, nothing is kept under it whatever the known predicates, and those are not
/// read. Only then are the memo's copies of the known list and the active set found
/// ([`InternTable::find`]), and the key looked up and compared by content. A lookup that finds
/// no verdict copies the instance's predicates, which the decision consumes, for the key a kept
/// verdict will have ([`ConditionMemoProbe::into_pending`], [`ConditionMemo::record`]).
///
/// The memo holds each distinct known-predicate list, active-key set and rule id once
/// ([`ConditionMemo::knowns`], [`ConditionMemo::actives`], [`ConditionMemo::rule_ids`]), shared by
/// every key that names it; a kept verdict's diagnostics share their content with every other
/// copy of them, those its nested decisions' verdicts hold included (`diagnostic::Emission`). It
/// is bounded by an estimate of the bytes it holds in place ([`CONDITION_MEMO_BYTES`]) and by its
/// number of verdicts ([`CONDITION_MEMO_CAPACITY`]); reaching either clears it, and a cleared
/// memo decides again what it no longer holds. The estimate counts the memo's own allocations,
/// not the term nodes its keys share with the run, which a key keeps alive after the run drops
/// them, nor the index of where a list or set was last found, bounded by its number of entries
/// ([`INTERN_SEEN_CAPACITY`]). A bound below the verdicts one proof meets again brings back the
/// decisions the memo saves (KEVM's `keccak00` meets about 40,000).
#[derive(Default)]
struct ConditionMemo {
    depth: usize,
    verdicts: FxHashMap<ConditionMemoKey, MemoVerdict>,
    /// The [`ConditionMemoKey::head_hash`] of every key in `verdicts`: a probe whose head hash is
    /// not here has no verdict. Distinct heads may share a hash, so one that is here may have none.
    heads: FxHashSet<u64>,
    /// Every known-predicate list a key names, once.
    knowns: InternTable<[Predicate]>,
    /// Every set of active rule-condition keys a key names, once.
    actives: InternTable<ActiveConditions>,
    /// Every rule id a key names, once.
    rule_ids: FxHashSet<Arc<str>>,
    /// The estimate of the bytes held ([`CONDITION_MEMO_BYTES`]).
    retained: usize,
}

thread_local! {
    static CONDITION_MEMO: RefCell<ConditionMemo> = RefCell::new(ConditionMemo::default());
}

/// The most verdicts [`ConditionMemo`] holds at once; reaching it clears the memo.
const CONDITION_MEMO_CAPACITY: usize = 1 << 16;

/// The most bytes, by [`ConditionMemo`]'s estimate, it holds at once; reaching it clears the memo.
const CONDITION_MEMO_BYTES: usize = 64 << 20;

#[cfg(test)]
thread_local! {
    static CONDITION_MEMO_OFF: Cell<bool> = const { Cell::new(false) };
    /// The verdicts [`ConditionMemo`] served on this thread so far.
    static CONDITION_MEMO_SERVED: Cell<usize> = const { Cell::new(0) };
}

/// Run `action` with no verdict kept or served ([`ConditionMemo`]), for a test that probes the
/// solver queries a decision makes: a served verdict makes none.
#[cfg(test)]
pub(crate) fn without_condition_memo<T>(action: impl FnOnce() -> T) -> T {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            CONDITION_MEMO_OFF.set(self.0);
        }
    }
    let _restore = Restore(CONDITION_MEMO_OFF.replace(true));
    action()
}

/// Measure builds only: whether [`ConditionMemo`] keeps and serves no verdict in this process,
/// so that a run can be measured with the memo off (`krust` reads `KRUST_CONDITION_MEMO=off`).
/// A verdict the memo serves is the one a new decision gives, so turning it off changes the
/// work a run does and no output.
#[cfg(feature = "measure")]
static CONDITION_MEMO_OFF_IN_PROCESS: std::sync::atomic::AtomicBool =
    std::sync::atomic::AtomicBool::new(false);

/// Measure builds only: keep and serve no verdict of [`ConditionMemo`] in this process from now
/// on where `off` (`CONDITION_MEMO_OFF_IN_PROCESS`).
#[cfg(feature = "measure")]
pub fn set_condition_memo_off_for_measurement(off: bool) {
    CONDITION_MEMO_OFF_IN_PROCESS.store(off, std::sync::atomic::Ordering::Relaxed);
}

/// Run `action` with the thread's [`ConditionMemo`] set aside, and restore it afterwards, also
/// when `action` unwinds: work inside neither is served the verdicts kept so far nor keeps any
/// for the work after it (`coverage::isolated`).
pub(crate) fn condition_memo_aside<T>(action: impl FnOnce() -> T) -> T {
    struct Restore(Option<ConditionMemo>);
    impl Drop for Restore {
        fn drop(&mut self) {
            if let Some(memo) = self.0.take() {
                CONDITION_MEMO.set(memo);
            }
        }
    }
    let _restore = Restore(Some(CONDITION_MEMO.take()));
    action()
}

/// An open scope of the memo on this thread: an [`evaluate_equation_condition`], or a proof
/// ([`condition_memo_scope`]).
pub(crate) struct ConditionMemoScope<'a> {
    /// Whether another scope encloses this one.
    nested: bool,
    given: &'a dyn SmtSolver,
    /// At the outermost scope, `given` with its undecided answers counted on this thread
    /// (`smt::undecided_on_thread`), for the work inside, which queries through it.
    counting: Option<crate::smt::UndecidedCounting<'a>>,
}

impl ConditionMemoScope<'_> {
    /// The solver the work inside the scope queries.
    pub(crate) fn solver(&self) -> &dyn SmtSolver {
        match &self.counting {
            Some(counting) => counting,
            None => self.given,
        }
    }
}

/// Keep the verdicts of the equation conditions decided while the scope is open
/// ([`ConditionMemo`]): a proof opens one, so that a condition decided again under the same
/// inputs elsewhere in the proof (another step, state, rule condition, remainder or implication
/// check) is served too. Where the path condition differs, the known predicates do, and they are
/// in the key; a term carried unevaluated from step to step meets its conditions again under the
/// same ones at every step whose new constraints it is not under. The work inside queries
/// [`ConditionMemoScope::solver`], `solver` with its undecided answers counted.
pub(crate) fn condition_memo_scope(solver: &dyn SmtSolver) -> ConditionMemoScope<'_> {
    ConditionMemo::enter(solver)
}

impl Drop for ConditionMemoScope<'_> {
    fn drop(&mut self) {
        CONDITION_MEMO.with_borrow_mut(|memo| {
            memo.depth -= 1;
            if memo.depth == 0 {
                memo.clear();
            }
        });
    }
}

/// A kept verdict, with the path facts its decision noted and the diagnostics it emitted.
struct MemoVerdict {
    /// `None` for `Refuted`.
    indeterminate: Option<ConditionIndeterminacy>,
    facts: crate::path_facts::FactSet,
    emissions: diagnostic::Buffered,
    /// Whether a collector was open when it was decided, so that `emissions` holds what it
    /// emitted.
    collected: bool,
    /// Whether a fact record was open when it was decided, so that `facts` holds what it noted.
    facts_open: bool,
    /// The equation conditions and attempts its decision left undecided inside ([`UNDECIDED`]),
    /// the verdict itself not included: a serve counts as many again, so that a reader comparing
    /// two readings around it reads what it would read around a new decision.
    undecided_inside: u64,
    /// Whether a coverage collection was open when it was decided, so `tie_matched` and
    /// `definedness_trusted` hold everything its decision consulted.
    coverage_open: bool,
    tie_matched: Vec<String>,
    definedness_trusted: Vec<String>,
    /// Its share of [`ConditionMemo::retained`].
    bytes: usize,
}

impl MemoVerdict {
    /// Whether serving it now replays what a new decision would note and emit.
    fn replays_in_full(&self) -> bool {
        (self.collected || !diagnostic::collecting())
            && (self.facts_open || !crate::path_facts::is_open())
            && (self.coverage_open || !crate::coverage::collecting_telemetry())
    }
}

impl ConditionMemo {
    fn enter(solver: &dyn SmtSolver) -> ConditionMemoScope<'_> {
        let nested = CONDITION_MEMO.with_borrow_mut(|memo| {
            memo.depth += 1;
            memo.depth > 1
        });
        ConditionMemoScope {
            nested,
            given: solver,
            counting: (!nested).then(|| crate::smt::UndecidedCounting::new(solver)),
        }
    }

    fn clear(&mut self) {
        self.verdicts.clear();
        self.heads.clear();
        self.knowns.clear();
        self.actives.clear();
        self.rule_ids.clear();
        self.retained = 0;
    }

    /// The verdict kept under `probe`'s key, with its facts noted and its diagnostics emitted
    /// again; `None` when there is none, or none [`MemoVerdict::replays_in_full`].
    fn served(probe: &ConditionMemoProbe<'_, '_>) -> Option<EquationCondition> {
        let (known, active) = CONDITION_MEMO.with_borrow_mut(|memo| {
            // A head no key has is in no key, nor is a list or set no key names.
            if !memo.heads.contains(&probe.head_hash) {
                return None;
            }
            let known = held_address(memo.knowns.find(probe.known, slice_place(probe.known))?);
            let active = held_address(memo.actives.find(probe.active, set_place(probe.active))?);
            Some((known, active))
        })?;
        CONDITION_MEMO.with_borrow(|memo| {
            // `known` and `active` are the addresses of copies the memo still holds.
            let view = KeyView {
                head_hash: probe.head_hash,
                head: probe.head(),
                known,
                active,
            };
            let verdict = memo.verdicts.get(&view as &dyn ViewedKey)?;
            if !verdict.replays_in_full() {
                return None;
            }
            crate::path_facts::replay(&verdict.facts);
            verdict.emissions.replay();
            crate::coverage::note_tie_matched_many(&verdict.tie_matched);
            crate::coverage::note_definedness_trusted_many(&verdict.definedness_trusted);
            note_undecided_times(verdict.undecided_inside);
            #[cfg(test)]
            CONDITION_MEMO_SERVED.set(CONDITION_MEMO_SERVED.get() + 1);
            Some(match &verdict.indeterminate {
                None => EquationCondition::Refuted,
                Some(reason) => EquationCondition::Indeterminate(reason.clone()),
            })
        })
    }

    fn record(
        pending: PendingKey<'_>,
        verdict: &EquationCondition,
        facts_from: crate::path_facts::Marker,
        emissions: diagnostic::Buffered,
        collected: bool,
        undecided_inside: u64,
        (coverage_open, tie_matched, definedness_trusted): (bool, Vec<String>, Vec<String>),
    ) {
        let indeterminate = match verdict {
            EquationCondition::Satisfied(_) => return,
            EquationCondition::Refuted => None,
            EquationCondition::Indeterminate(reason) => Some(reason.clone()),
        };
        let facts = if crate::path_facts::noted_since(facts_from) {
            crate::path_facts::since(facts_from)
        } else {
            crate::path_facts::FactSet::new()
        };
        let bytes = std::mem::size_of::<(ConditionMemoKey, MemoVerdict)>()
            + 2 * std::mem::size_of::<u64>()
            + (pending.requires.len() + pending.bindings.len()) * std::mem::size_of::<Predicate>()
            + facts.len() * 2 * std::mem::size_of::<crate::path_facts::PathFact>()
            + emissions.retained_bytes()
            + (tie_matched.len() + definedness_trusted.len()) * std::mem::size_of::<String>();
        let verdict = MemoVerdict {
            indeterminate,
            facts,
            emissions,
            collected,
            facts_open: crate::path_facts::is_open(),
            undecided_inside,
            coverage_open,
            tie_matched,
            definedness_trusted,
            bytes,
        };
        CONDITION_MEMO.with_borrow_mut(|memo| {
            // A bound on the memory the verdicts hold, not on what is served: a cleared memo
            // decides again what it no longer holds.
            if memo.verdicts.len() >= CONDITION_MEMO_CAPACITY
                || memo.retained >= CONDITION_MEMO_BYTES
            {
                memo.clear();
            }
            let key = ConditionMemoKey {
                head_hash: pending.head_hash,
                head: ConditionMemoHead {
                    scalars: pending.scalars,
                    rule_id: memo.intern_rule_id(pending.rule_id),
                    anchor: pending.anchor.cloned(),
                    requires: pending.requires,
                    bindings: pending.bindings,
                },
                known: memo.intern_known(pending.known),
                active: memo.intern_active(pending.active),
            };
            debug_assert_eq!(key.head.view().hash_value(), key.head_hash);
            memo.retained += bytes;
            memo.heads.insert(key.head_hash);
            // A verdict decided again where the one kept did not replay in full replaces it.
            if let Some(replaced) = memo.verdicts.insert(key, verdict) {
                memo.retained -= replaced.bytes;
            }
        });
    }

    /// The one copy of `known` the memo holds, made now if there is none.
    fn intern_known(&mut self, known: &[Predicate]) -> Interned<[Predicate]> {
        let place = slice_place(known);
        if let Some(held) = self.knowns.find(known, place) {
            return Interned(Arc::clone(held));
        }
        self.retained += std::mem::size_of_val(known) + 2 * std::mem::size_of::<Arc<[Predicate]>>();
        Interned(self.knowns.insert(place, Arc::from(known)))
    }

    /// The one copy of `active` the memo holds, made now if there is none.
    fn intern_active(&mut self, active: &ActiveConditions) -> Interned<ActiveConditions> {
        let place = set_place(active);
        if let Some(held) = self.actives.find(active, place) {
            return Interned(Arc::clone(held));
        }
        self.retained += active.retained_bytes();
        Interned(self.actives.insert(place, Arc::new(active.clone())))
    }

    /// The one copy of `rule_id` the memo holds, made now if there is none.
    fn intern_rule_id(&mut self, rule_id: &str) -> Arc<str> {
        if let Some(held) = self.rule_ids.get(rule_id) {
            return Arc::clone(held);
        }
        let held: Arc<str> = Arc::from(rule_id);
        self.retained += rule_id.len() + 2 * std::mem::size_of::<Arc<str>>();
        self.rule_ids.insert(Arc::clone(&held));
        held
    }
}

/// The most places an [`InternTable`] notes at once; reaching it forgets them all.
const INTERN_SEEN_CAPACITY: usize = 1 << 12;

/// The lists or sets [`ConditionMemo`] holds, each once, found by content.
///
/// Finding a value by content hashes all of it. A caller passes the same list or set, where it
/// is, to many decisions in a row, so the table also notes the place (address and length) of the
/// caller's copy it last found each held value by, and a lookup at a noted place first compares
/// the value with the held one noted there. Equal content is that held value whatever the place
/// holds now, a freed and reused allocation included; unequal content falls back to the lookup
/// by content. The place only chooses which held value is compared, and the comparison decides.
struct InternTable<T: ?Sized> {
    held: FxHashSet<Arc<T>>,
    /// By the place of a caller's copy, the held value it was last found equal to; at most
    /// [`INTERN_SEEN_CAPACITY`] entries.
    seen: FxHashMap<(usize, usize), Arc<T>>,
}

impl<T: ?Sized> Default for InternTable<T> {
    fn default() -> Self {
        Self {
            held: FxHashSet::default(),
            seen: FxHashMap::default(),
        }
    }
}

impl<T: ?Sized + Eq + std::hash::Hash> InternTable<T> {
    /// The held value equal to `value`, whose copy is at `place`; `None` when none is held.
    fn find(&mut self, value: &T, place: (usize, usize)) -> Option<&Arc<T>> {
        if self.seen.get(&place).is_some_and(|held| **held == *value) {
            return self.seen.get(&place);
        }
        let held = self.held.get(value)?;
        Self::note(&mut self.seen, place, held);
        Some(held)
    }

    /// Hold `value`, whose copy is at `place` and which no held value equals.
    fn insert(&mut self, place: (usize, usize), value: Arc<T>) -> Arc<T> {
        self.held.insert(Arc::clone(&value));
        Self::note(&mut self.seen, place, &value);
        value
    }

    fn note(seen: &mut FxHashMap<(usize, usize), Arc<T>>, place: (usize, usize), held: &Arc<T>) {
        if seen.len() >= INTERN_SEEN_CAPACITY {
            seen.clear();
        }
        seen.insert(place, Arc::clone(held));
    }

    fn clear(&mut self) {
        self.held.clear();
        self.seen.clear();
    }
}

/// The place of a known-predicate list, for [`InternTable::find`].
fn slice_place(known: &[Predicate]) -> (usize, usize) {
    (known.as_ptr().addr(), known.len())
}

/// The place of an active-key set, for [`InternTable::find`].
fn set_place(active: &ActiveConditions) -> (usize, usize) {
    (active.address(), active.len())
}

/// The address of a value the memo holds ([`Interned`]).
fn held_address<T: ?Sized>(held: &Arc<T>) -> usize {
    Arc::as_ptr(held).cast::<()>().addr()
}

/// A list or set [`ConditionMemo`] holds once, named by its allocation: every key that names a
/// content holds the memo's one copy of it, so two keys, or a key and a lookup that found the
/// memo's copy, name the same content exactly when they name the same allocation. The key holds
/// that allocation, so no other value takes its address while the key exists.
struct Interned<T: ?Sized>(Arc<T>);

impl<T: ?Sized> Interned<T> {
    fn address(&self) -> usize {
        held_address(&self.0)
    }
}

/// Everything a nested equation-condition decision reads ([`ConditionMemo`]). It is hashed and
/// compared through its [`KeyView`].
struct ConditionMemoKey {
    /// The hash of `head` ([`HeadView::hash_value`]).
    head_hash: u64,
    head: ConditionMemoHead,
    known: Interned<[Predicate]>,
    active: Interned<ActiveConditions>,
}

/// What a [`ConditionMemoKey`] holds of its own.
struct ConditionMemoHead {
    scalars: HeadScalars,
    /// The memo's copy ([`ConditionMemo::rule_ids`]).
    rule_id: Arc<str>,
    anchor: Option<Term>,
    requires: Box<[Predicate]>,
    bindings: Box<[Predicate]>,
}

impl ConditionMemoHead {
    fn view(&self) -> HeadView<'_> {
        HeadView {
            scalars: self.scalars,
            rule_id: &self.rule_id,
            anchor: self.anchor.as_ref(),
            requires: &self.requires,
            bindings: &self.bindings,
        }
    }
}

/// The parts of a head that are plain values.
#[derive(Clone, Copy, Eq, Hash, PartialEq)]
struct HeadScalars {
    definition: usize,
    max_iterations: usize,
    keep_partial: bool,
    solver: usize,
    general_path: bool,
    stated_ceil_conditions: bool,
    /// How the decision reads a parameter of KCore's registry (`open_point::scope_key`): a
    /// verdict a default-mode run decided on a reading is no verdict for a nested evaluation that
    /// withholds it, nor one a withholding evaluation left undecided a run's; nor one taken under
    /// other named readings (`open_point::scope_key`).
    reading: Option<(crate::open_point::ReadingMode, bool, u64)>,
}

/// A head's content, borrowed from a kept key ([`ConditionMemoHead::view`]) or from a decision's
/// inputs ([`ConditionMemoProbe::head`]); equal content hashes equally whichever it is borrowed
/// from.
#[derive(Clone, Copy, Eq, Hash, PartialEq)]
struct HeadView<'a> {
    scalars: HeadScalars,
    rule_id: &'a str,
    anchor: Option<&'a Term>,
    requires: &'a [Predicate],
    bindings: &'a [Predicate],
}

impl HeadView<'_> {
    fn hash_value(&self) -> u64 {
        std::hash::BuildHasher::hash_one(&rustc_hash::FxBuildHasher, self)
    }
}

/// A key's content as [`ConditionMemo::verdicts`] hashes and compares it: its head, by content,
/// and the addresses of the memo's copies of its known list and active set ([`Interned`]).
#[derive(Clone, Copy)]
struct KeyView<'a> {
    head_hash: u64,
    head: HeadView<'a>,
    known: usize,
    active: usize,
}

/// What [`ConditionMemo::verdicts`] is looked up by, a kept key or a lookup's [`KeyView`]: the
/// map finds a key through a borrowed form, and this trait object is that form, with the hash and
/// equality of the key it views.
trait ViewedKey {
    fn key_view(&self) -> KeyView<'_>;
}

impl ViewedKey for KeyView<'_> {
    fn key_view(&self) -> KeyView<'_> {
        *self
    }
}

impl ViewedKey for ConditionMemoKey {
    fn key_view(&self) -> KeyView<'_> {
        KeyView {
            head_hash: self.head_hash,
            head: self.head.view(),
            known: self.known.address(),
            active: self.active.address(),
        }
    }
}

impl PartialEq for dyn ViewedKey + '_ {
    fn eq(&self, other: &Self) -> bool {
        let (left, right) = (self.key_view(), other.key_view());
        left.head_hash == right.head_hash
            && left.known == right.known
            && left.active == right.active
            && left.head == right.head
    }
}

impl Eq for dyn ViewedKey + '_ {}

impl std::hash::Hash for dyn ViewedKey + '_ {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        let view = self.key_view();
        state.write_u64(view.head_hash);
        state.write_usize(view.known);
        state.write_usize(view.active);
    }
}

impl<'a> std::borrow::Borrow<dyn ViewedKey + 'a> for ConditionMemoKey {
    fn borrow(&self) -> &(dyn ViewedKey + 'a) {
        self
    }
}

impl PartialEq for ConditionMemoKey {
    fn eq(&self, other: &Self) -> bool {
        (self as &dyn ViewedKey) == (other as &dyn ViewedKey)
    }
}

impl Eq for ConditionMemoKey {}

impl std::hash::Hash for ConditionMemoKey {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        (self as &dyn ViewedKey).hash(state);
    }
}

/// A decision's inputs as its [`ConditionMemoKey`] would hold them, borrowed where they are, for
/// a lookup ([`ConditionMemo::served`]): the known predicates and the active keys are the
/// caller's, and the instantiated `requires` and binding obligations (`'i`) the instance's.
struct ConditionMemoProbe<'a, 'i> {
    /// The hash of [`Self::head`].
    head_hash: u64,
    scalars: HeadScalars,
    rule_id: &'a str,
    anchor: Option<&'a Term>,
    requires: &'i [Predicate],
    bindings: &'i [Predicate],
    known: &'a [Predicate],
    active: &'a ActiveConditions,
}

impl<'a, 'i> ConditionMemoProbe<'a, 'i> {
    /// The probe of a decision now, or `None` where nothing is kept ([`ConditionMemo`]).
    #[allow(clippy::too_many_arguments)]
    fn new(
        definition: &BackendDefinition,
        rule_id: &'a str,
        anchor: Option<&'a Term>,
        requires: &'i [Predicate],
        bindings: &'i [Predicate],
        known: &'a [Predicate],
        options: SimplificationOptions,
        active: &'a ActiveConditions,
        solver: &dyn SmtSolver,
    ) -> Option<Self> {
        #[cfg(test)]
        if CONDITION_MEMO_OFF.get() {
            return None;
        }
        #[cfg(feature = "measure")]
        if CONDITION_MEMO_OFF_IN_PROCESS.load(std::sync::atomic::Ordering::Relaxed) {
            return None;
        }
        if crate::evaluation::current() == crate::evaluation::EvaluationMode::Execution
            || crate::evaluation::console_attached()
            || UnspecifiedEvaluation::any_open()
            || UNSPECIFIED_VALUES.with_borrow(|table| table.scopes > 0)
        {
            return None;
        }
        let mut probe = Self {
            head_hash: 0,
            scalars: HeadScalars {
                definition: std::ptr::from_ref(definition).addr(),
                max_iterations: options.max_iterations,
                keep_partial: options.budget == BudgetPolicy::KeepPartial,
                solver: solver_address(solver),
                general_path: crate::condition::on_general_condition_path(),
                stated_ceil_conditions: crate::definedness::ceil_conditions_stated(),
                reading: crate::open_point::scope_key(),
            },
            rule_id,
            anchor,
            requires,
            bindings,
            known,
            active,
        };
        probe.head_hash = probe.head().hash_value();
        Some(probe)
    }

    fn head(&self) -> HeadView<'_> {
        HeadView {
            scalars: self.scalars,
            rule_id: self.rule_id,
            anchor: self.anchor,
            requires: self.requires,
            bindings: self.bindings,
        }
    }

    /// The probe with its own copy of the instance's predicates, which the decision consumes, so
    /// that its verdict can be kept after it: a lookup that finds a verdict copies nothing.
    fn into_pending(self) -> PendingKey<'a> {
        PendingKey {
            head_hash: self.head_hash,
            scalars: self.scalars,
            rule_id: self.rule_id,
            anchor: self.anchor,
            requires: self.requires.into(),
            bindings: self.bindings.into(),
            known: self.known,
            active: self.active,
        }
    }
}

/// A [`ConditionMemoProbe`] that found no verdict, while its decision runs: what a kept verdict's
/// key will hold ([`ConditionMemo::record`]).
struct PendingKey<'a> {
    head_hash: u64,
    scalars: HeadScalars,
    rule_id: &'a str,
    anchor: Option<&'a Term>,
    requires: Box<[Predicate]>,
    bindings: Box<[Predicate]>,
    known: &'a [Predicate],
    active: &'a ActiveConditions,
}

/// [`evaluate_equation_condition`]'s decision itself.
#[allow(clippy::too_many_arguments)]
fn decide_equation_condition(
    definition: &BackendDefinition,
    rule: &RuleAttributes,
    unbound_result: &[String],
    rule_variables: &BTreeSet<Variable>,
    anchor: Option<&Term>,
    requires: crate::condition::InstantiatedCondition,
    matched: crate::condition::MatchedEquation,
    tie_sibling: bool,
    known_predicates: &[Predicate],
    options: SimplificationOptions,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
) -> SimplifyResult<EquationCondition> {
    let rule_id = rule.unique_id.as_str();
    if let Some(anchor) = anchor
        && tie_sibling
        && refuted_by_a_conjunct(
            definition,
            rule,
            rule_variables,
            anchor,
            &requires,
            &matched,
            known_predicates,
            options,
            active_conditions,
            solver,
        )?
    {
        return Ok(EquationCondition::Refuted);
    }
    let definedness_known = known_with_bindings(known_predicates, &matched);
    let definedness_known = definedness_known.as_deref().unwrap_or(known_predicates);
    let predicates = if let Some(anchor) = anchor {
        requires.simplify(
            definition,
            known_predicates,
            definedness_known,
            |predicates, known, first_attempt| {
                if first_attempt {
                    simplify_rule_predicates(
                        definition,
                        (rule_id, anchor),
                        &predicates,
                        known,
                        options,
                        active_conditions,
                        solver,
                    )
                    .layered()
                } else {
                    simplify_rule_predicates_or_keep(
                        definition,
                        rule,
                        anchor,
                        predicates,
                        known,
                        options,
                        active_conditions,
                        solver,
                    )
                    .layered()
                }
            },
        )??
    } else {
        unanchored_condition(definition, requires, definedness_known)?
    };
    condition_verdict(
        rule,
        unbound_result,
        rule_variables,
        predicates,
        matched,
        known_predicates,
        solver,
    )
}

/// The known predicates of [`decide_equation_condition`] with the definedness of the terms
/// `matched` binds, where it binds any. Out of line, as the verdict is ([`condition_verdict`]).
#[inline(never)]
fn known_with_bindings(
    known_predicates: &[Predicate],
    matched: &crate::condition::MatchedEquation,
) -> Option<Vec<Predicate>> {
    let bound_definedness = matched.bindings().as_known();
    if bound_definedness.is_empty() {
        None
    } else {
        let mut known = known_predicates.to_vec();
        known.extend(bound_definedness.iter().cloned());
        Some(known)
    }
}

/// The condition `requires` of [`decide_equation_condition`] with no anchor, its definedness
/// stated under `definedness_known` and nothing simplified. Out of line, as the verdict is
/// ([`condition_verdict`]).
#[inline(never)]
fn unanchored_condition(
    definition: &BackendDefinition,
    requires: crate::condition::InstantiatedCondition,
    definedness_known: &[Predicate],
) -> SimplifyResult<Vec<Predicate>> {
    requires
        .with_definedness(definition, definedness_known)
        .map_err(|failure| SimplificationError::from(failure).into())
}

/// The verdict of [`decide_equation_condition`] on its condition simplified to `predicates`.
/// Out of line: a recursion through an equation's `requires` passes through
/// `decide_equation_condition` once per level, so only what is live across the simplification of
/// the condition is part of every frame of it (`tests::recursion_stack`).
#[inline(never)]
fn condition_verdict(
    rule: &RuleAttributes,
    unbound_result: &[String],
    rule_variables: &BTreeSet<Variable>,
    predicates: Vec<Predicate>,
    matched: crate::condition::MatchedEquation,
    known_predicates: &[Predicate],
    solver: &dyn SmtSolver,
) -> SimplifyResult<EquationCondition> {
    let rule_id = rule.unique_id.as_str();
    Ok(
        match decide_rule_condition(rule, &predicates, rule_variables, known_predicates, solver)? {
            RuleCondition::Refuted => EquationCondition::Refuted,
            RuleCondition::Satisfied | RuleCondition::Indeterminate(_)
                if !unbound_result.is_empty() =>
            {
                let reason =
                    ConditionIndeterminacy::UnboundResultVariables(unbound_result.to_vec());
                diagnostic::emit(BackendDiagnostic::UndecidedCondition {
                    rule_id: rule_id.to_owned(),
                    origin: rule.origins.first().cloned(),
                    reason: reason.clone(),
                    rule_variables: condition_rule_variables(&predicates, rule_variables),
                    predicates,
                });
                EquationCondition::Indeterminate(reason)
            }
            RuleCondition::Satisfied => EquationCondition::Satisfied(matched),
            RuleCondition::Indeterminate(reason) => EquationCondition::Indeterminate(reason),
        },
    )
}

/// Decide already simplified condition predicates under the path condition, reporting a
/// verdict the solver could not reach as a diagnostic of the equation `rule` that lists those of
/// `rule_variables` free in `predicates` (see `evaluate_equation_condition`).
fn decide_rule_condition(
    rule: &RuleAttributes,
    predicates: &[Predicate],
    rule_variables: &BTreeSet<Variable>,
    known_predicates: &[Predicate],
    solver: &dyn SmtSolver,
) -> SimplifyResult<RuleCondition> {
    let condition = decide_condition(predicates, known_predicates, solver)?.map_err(|error| {
        SimplificationError::Smt {
            rule_id: rule.unique_id.clone(),
            error,
        }
    })?;
    if let RuleCondition::Indeterminate(reason) = &condition
        && solver_could_not_answer(reason)
    {
        diagnostic::emit(BackendDiagnostic::UndecidedCondition {
            rule_id: rule.unique_id.clone(),
            origin: rule.origins.first().cloned(),
            reason: reason.clone(),
            predicates: predicates.to_vec(),
            rule_variables: condition_rule_variables(predicates, rule_variables),
        });
    }
    Ok(condition)
}

/// The members of `rule_variables` free in `predicates`, in order.
fn condition_rule_variables(
    predicates: &[Predicate],
    rule_variables: &BTreeSet<Variable>,
) -> Vec<Variable> {
    if rule_variables.is_empty() {
        return Vec::new();
    }
    rule_variables
        .iter()
        .filter(|variable| {
            predicates
                .iter()
                .any(|predicate| mentions_free(predicate, variable))
        })
        .cloned()
        .collect()
}

/// Decide whether `predicates` hold under `known_predicates` and the definition's `smt-lemma`
/// axioms.
///
/// Syntactic truth and membership in `known_predicates` are decided without the solver. The
/// solver answers the rest within the timeout and retry bounds it was created with; the
/// `Indeterminate` verdict names why it did not decide, including a query the SMT encoding
/// could not pose, which leaves the predicates as open constraints. `Ok(Err)` reports a solver
/// failure other than those. `Err` is a stop the solver observed: no verdict exists, and none
/// of the others may stand in for it. The rewriter's `requires` check, standalone predicate
/// simplification, and the residual-constraint discharge of pattern simplification all share
/// this decision.
#[deny(clippy::wildcard_enum_match_arm)]
pub(crate) fn decide_condition(
    predicates: &[Predicate],
    known_predicates: &[Predicate],
    solver: &dyn SmtSolver,
) -> Stoppable<Result<RuleCondition, SmtError>> {
    match predicates_truth(predicates) {
        Truth::False => return Ok(Ok(RuleCondition::Refuted)),
        Truth::True => return Ok(Ok(RuleCondition::Satisfied)),
        Truth::Unknown => {}
    }
    if predicates
        .iter()
        .all(|predicate| known_predicates.contains(predicate))
    {
        return Ok(Ok(RuleCondition::Satisfied));
    }
    Ok(
        match solver.check_predicates(known_predicates, &Substitution::new(), predicates)? {
            Ok(validity) => Ok(match validity {
                Validity::Valid => RuleCondition::Satisfied,
                Validity::Refuted => RuleCondition::Refuted,
                Validity::Contingent => {
                    RuleCondition::Indeterminate(ConditionIndeterminacy::ImplicationIndeterminate)
                }
                Validity::InconsistentGroundTruth => {
                    RuleCondition::Indeterminate(ConditionIndeterminacy::InconsistentPathCondition)
                }
                Validity::Unknown(message) => {
                    RuleCondition::Indeterminate(ConditionIndeterminacy::SmtUnknown(message))
                }
            }),
            Err(SmtError::Unavailable) => Ok(RuleCondition::Indeterminate(
                ConditionIndeterminacy::NoSolver,
            )),
            Err(SmtError::Translation(error)) => Ok(RuleCondition::Indeterminate(
                ConditionIndeterminacy::Untranslatable(error),
            )),
            Err(error) => Err(error),
        },
    )
}

/// Whether an indeterminate verdict came from a solver that was asked and did not answer,
/// including a query its encoding could not pose, as opposed to a missing solver or an
/// implication that is genuinely open.
fn solver_could_not_answer(reason: &ConditionIndeterminacy) -> bool {
    matches!(
        reason,
        ConditionIndeterminacy::InconsistentPathCondition
            | ConditionIndeterminacy::SmtUnknown(_)
            | ConditionIndeterminacy::Untranslatable(_)
    )
}

fn report_undecided_predicate(predicate: &Predicate, reason: ConditionIndeterminacy) {
    if solver_could_not_answer(&reason) {
        diagnostic::emit(BackendDiagnostic::UndecidedPredicate {
            predicate: predicate.clone(),
            reason,
        });
    }
}

pub fn simplify_predicate_with_solver(
    definition: &BackendDefinition,
    predicate: &Predicate,
    known_predicates: &[Predicate],
    options: SimplificationOptions,
    solver: &dyn SmtSolver,
) -> Stoppable<Result<Predicate, SimplificationError>> {
    diagnostic::retract_dropped(
        || simplify_predicate(definition, predicate, known_predicates, options, solver),
        |result| {
            result
                .as_ref()
                .ok()
                .map(|simplified| Occurrences::of([], [simplified]))
        },
    )
    .layered()
}

fn simplify_predicate(
    definition: &BackendDefinition,
    predicate: &Predicate,
    known_predicates: &[Predicate],
    options: SimplificationOptions,
    solver: &dyn SmtSolver,
) -> SimplifyResult<Predicate> {
    let _budget = OwnBudget::enter();
    let mut remaining = options.max_iterations;
    let active_conditions = ActiveConditions::new();
    // The caller's Boolean comparison facts, read also as the (dis)equalities they state.
    let known_predicates = with_stated_comparisons(definition, known_predicates);
    let known_index = KnownConjuncts::of(known_predicates.iter());
    let path_condition = PathConditionReplacements::new(&known_predicates);
    let assumptions = PredicateAssumptions::new(
        TermAssumptions {
            predicates: &known_predicates,
            path_condition: &path_condition,
        },
        &known_index,
        None,
    );
    simplify_predicate_with_budget(
        definition,
        predicate,
        &assumptions,
        options.max_iterations,
        &mut remaining,
        &active_conditions,
        solver,
    )
}

/// Simplify a standalone predicate and ask SMT whether the residual is globally true or false.
pub fn simplify_and_decide_predicate_with_solver(
    definition: &BackendDefinition,
    predicate: &Predicate,
    known_predicates: &[Predicate],
    options: SimplificationOptions,
    solver: &dyn SmtSolver,
) -> Stoppable<Result<Predicate, SimplificationError>> {
    diagnostic::retract_dropped(
        || simplify_and_decide_predicate(definition, predicate, known_predicates, options, solver),
        |result| {
            result
                .as_ref()
                .ok()
                .map(|decided| Occurrences::of([], [decided]))
        },
    )
    .layered()
}

fn simplify_and_decide_predicate(
    definition: &BackendDefinition,
    predicate: &Predicate,
    known_predicates: &[Predicate],
    options: SimplificationOptions,
    solver: &dyn SmtSolver,
) -> SimplifyResult<Predicate> {
    let simplified = simplify_predicate(definition, predicate, known_predicates, options, solver)?;
    if matches!(simplified, Predicate::True | Predicate::False) {
        return Ok(simplified);
    }
    match decide_condition(std::slice::from_ref(&simplified), known_predicates, solver)? {
        Ok(RuleCondition::Satisfied) => Ok(Predicate::True),
        Ok(RuleCondition::Refuted) => Ok(Predicate::False),
        Ok(RuleCondition::Indeterminate(reason)) => {
            report_undecided_predicate(&simplified, reason);
            Ok(simplified)
        }
        Err(error) => Err(SimplificationError::SmtPredicate {
            predicate: Box::new(simplified),
            error,
        }
        .into()),
    }
}

/// Decompose equality of two applications of one free constructor, or one equation head
/// whose applications are certified normal forms and whose role excludes algebraic facts, with equal
/// sort arguments and arity, when unary or one side is provably defined.
/// With one side defined, the images are equal exactly when their argument patterns are;
/// a unary image also preserves emptiness. For an n-ary symbol with both sides possibly
/// empty this is inexact: `c(\bottom, 1) = c(\bottom, 2)` is true although `1 = 2` is false.
/// Flatten eligible nested applications before re-simplifying the leaf conjunction once.
/// A defined image has defined arguments on that same side; unary decomposition alone
/// does not establish definedness, so a nested n-ary pair still needs its own witness.
///
/// Two written ground lists of a library List sort and of one length
/// ([`crate::term::head::WrittenLists`]) decompose the same way, item by item: by
/// kk:t34-collection-values [ruling.kore] (2)(c) an element of both is one exactly where the
/// items at each position are equal, so with one side defined the lists are equal exactly when
/// their item patterns are, and a list of one item is `ListItem`'s image, total and one way.
/// Two such lists of different lengths are apart, which `terms_apart` decides before this.
/// The pairs [`decompose_free_application`] splits an equality into: the arguments of two
/// applications of one symbol, or the items of two written lists of one length.
#[derive(Clone, Copy)]
enum SamePairs<'t> {
    Arguments(crate::term::head::SameApplication<'t>),
    Items(crate::term::head::WrittenLists<'t>),
}

fn decompose_free_application(
    left: &Term,
    right: &Term,
    defined: impl Fn(&Term) -> bool,
) -> Option<Predicate> {
    let mut pending = vec![(left, right, false, false)];
    let mut equalities = Vec::new();
    let mut decomposed = false;
    while let Some((left, right, left_defined, right_defined)) = pending.pop() {
        let pairs = if let (Head::Fixed(left_head), Head::Fixed(right_head)) = (
            classify_value(left, &mut CertifiedOnly),
            classify_value(right, &mut CertifiedOnly),
        ) && let RootComparison::SameApplication(same) = compare_roots(left_head, right_head)
            // Equal applications of an overloaded production have equal arguments only by its
            // injectivity at uncovered arguments (kk:t407-overload-uncovered), which its
            // family's reading decides.
            && crate::open_point::separates_overloaded(left, right)
        {
            Some(SamePairs::Arguments(same))
        } else {
            crate::term::head::WrittenLists::of(left, right)
                .filter(|lists| lists.same_length())
                .map(SamePairs::Items)
        };
        if let Some(pairs) = pairs {
            let unary = match pairs {
                SamePairs::Arguments(same) => same.pairs().count() == 1,
                SamePairs::Items(lists) => lists.get(0).is_some() && lists.get(1).is_none(),
            };
            let left_defined = left_defined || (!unary && !right_defined && defined(left));
            let right_defined = right_defined || (!unary && !left_defined && defined(right));
            // Equal applications of a free constructor have equal arguments by its
            // injectivity: where only `constructor{}()` states it, no written sentence, the
            // step holds only under kk:t396-ctor-attribute-alone's `constructors-unless-equated`
            // (ruling a8), asked once the step is otherwise taken; where that default states
            // nothing of it (a constructor with `unit{}()`, ruling a8 2026-12-01) the step is
            // never taken, after the same ask (`ConstructorGround::decomposition_read`). Not
            // read, the pair is kept whole, which holds in every reading.
            let injectivity_read = || match (pairs, left.kind()) {
                (
                    SamePairs::Arguments(_),
                    TermKind::Application {
                        symbol, arguments, ..
                    },
                ) => crate::term::head::ConstructorGround::decomposition_read(symbol, arguments),
                _ => true,
            };
            if (unary || left_defined || right_defined) && injectivity_read() {
                decomposed = true;
                let start = pending.len();
                let differing = |(left, right): &(&Term, &Term)| left != right;
                let marked = |(left, right)| (left, right, left_defined, right_defined);
                match pairs {
                    SamePairs::Arguments(same) => {
                        pending.extend(same.pairs().filter(differing).map(marked));
                    }
                    SamePairs::Items(lists) => {
                        pending.extend(lists.pairs().filter(differing).map(marked));
                    }
                }
                // Visit arguments in their original order with the LIFO work list.
                pending[start..].reverse();
                continue;
            }
        }
        if !decomposed {
            return None;
        }
        equalities.push(Predicate::Equals(left.clone(), right.clone()));
    }
    Some(match equalities.len() {
        0 => Predicate::True,
        1 => equalities.pop().unwrap(),
        _ => Predicate::And(equalities.into()),
    })
}

/// [`simplify_predicate_on_stack`] with at least the red zone of native stack: the simplifier's
/// recursion passes through here and [`simplify_with_budget`] at each level, so a recursion deeper
/// than the thread's stack goes on on new segments, up to the thread's budget
/// (`stop::with_stack_headroom`).
fn simplify_predicate_with_budget(
    definition: &BackendDefinition,
    predicate: &Predicate,
    assumptions: &PredicateAssumptions<'_>,
    limit: usize,
    remaining: &mut usize,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
) -> SimplifyResult<Predicate> {
    stop::with_stack_headroom(|| {
        simplify_predicate_on_stack(
            definition,
            predicate,
            assumptions,
            limit,
            remaining,
            active_conditions,
            solver,
        )
    })
}

fn simplify_predicate_on_stack(
    definition: &BackendDefinition,
    predicate: &Predicate,
    assumptions: &PredicateAssumptions<'_>,
    limit: usize,
    remaining: &mut usize,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
) -> SimplifyResult<Predicate> {
    let _apart = crate::rule::ApartScope::enter();
    let _domain = crate::term::domain::DomainScope::enter(definition);
    let _hook_values = crate::deferred::HookValueScope::enter(definition);
    // Only an equality, a conjunction and a disjunction keep an `ensures`' positive position
    // ([`EnsuresPosition`]); the sides are terms, simplified outside it.
    let _outside = if matches!(
        predicate,
        Predicate::Equals(..) | Predicate::And(_) | Predicate::Or(_)
    ) {
        None
    } else {
        EnsuresPosition::suspend()
    };
    let _phase = stop::enter_phase(stop::StopPhase::Simplification);
    stop::check()?;
    // `deferred_obligations` never states an atom over an impure application; one built
    // otherwise (a library caller's predicate) is the unsupported-hook outcome before any known
    // fact can decide it.
    if let Predicate::Defined(subject) = predicate
        && let Some(failure) = impure_failure(definition, subject)
    {
        return Err(failure);
    }
    match assumptions.truth(predicate) {
        Some(true) => return Ok(Predicate::True),
        Some(false) => {
            // A deferred atom states the definedness of (part of) an operand a short-circuiting
            // reading skips (`crate::deferred`); a known fact refutes it.
            if let Predicate::Defined(subject) = predicate {
                crate::path_facts::note_short_circuit_reading(
                    None,
                    ReadingOutcome::Undefined,
                    subject,
                );
            }
            return Ok(Predicate::False);
        }
        None => {}
    }
    // Each arm ends the simplification out of line, the predicate theories included, so that
    // this frame holds only what is live across the simplification of an equality's sides or a
    // ceil's operand.
    match predicate {
        Predicate::Equals(left, right) => {
            // `C = true` is a Boolean term read as a predicate, as `Predicate::Term(C)` is: `C` is
            // the first link of its conjunct chain ([`ConjunctLink`]).
            let truth = |side: &Term| crate::deferred::bool_literal(definition, side) == Some(true);
            let simplified_left = {
                let _link = ConjunctLink::next(left, truth(right));
                predicate_operand(
                    definition,
                    left,
                    assumptions,
                    limit,
                    *remaining,
                    active_conditions,
                    solver,
                )?
            };
            let simplified_right = {
                let _link = ConjunctLink::next(right, truth(left));
                predicate_operand(
                    definition,
                    right,
                    assumptions,
                    limit,
                    *remaining,
                    active_conditions,
                    solver,
                )?
            };
            equality_of_sides(
                definition,
                predicate,
                (left, right),
                simplified_left,
                simplified_right,
                assumptions,
                limit,
                remaining,
                active_conditions,
                solver,
            )
        }
        Predicate::Ceil(term) => {
            if let Some(done) = ceil_of_term_conjunctions(
                definition,
                term,
                assumptions,
                limit,
                remaining,
                active_conditions,
                solver,
            ) {
                return done;
            }
            let simplified = predicate_operand(
                definition,
                term,
                assumptions,
                limit,
                *remaining,
                active_conditions,
                solver,
            );
            ceil_of_operand(
                definition,
                predicate,
                simplified,
                assumptions,
                limit,
                remaining,
                active_conditions,
                solver,
            )
        }
        Predicate::Not(inner) => negation(
            definition,
            predicate,
            inner,
            assumptions,
            limit,
            remaining,
            active_conditions,
            solver,
        ),
        Predicate::Or(inner) => disjunction(
            definition,
            predicate,
            inner,
            assumptions,
            limit,
            remaining,
            active_conditions,
            solver,
        ),
        predicate => other_predicate(
            definition,
            predicate,
            assumptions,
            limit,
            remaining,
            active_conditions,
            solver,
        ),
    }
}

/// The negation arm of [`simplify_predicate_on_stack`]: `predicate` is `\not` of `inner`,
/// simplified under its own copy of `remaining`. Out of line, as [`equality_of_sides`] is, and
/// apart from [`other_predicate`]: only this frame is part of a recursion through a negated
/// predicate (`tests::recursion_stack`).
#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn negation(
    definition: &BackendDefinition,
    predicate: &Predicate,
    inner: &Predicate,
    assumptions: &PredicateAssumptions<'_>,
    limit: usize,
    remaining: &mut usize,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
) -> SimplifyResult<Predicate> {
    let mut inner_remaining = *remaining;
    let inner = simplify_predicate_with_budget(
        definition,
        inner,
        assumptions,
        limit,
        &mut inner_remaining,
        active_conditions,
        solver,
    )?;
    predicate_theories(
        definition,
        predicate,
        Predicate::Not(Arc::new(inner)),
        assumptions,
        limit,
        remaining,
        active_conditions,
        solver,
    )
}

/// The disjunction arm of [`simplify_predicate_on_stack`]: `predicate` is `\or` of `inner`, each
/// simplified under its own copy of `remaining`. Out of line, as [`negation`] is: only this frame
/// is part of a recursion through a disjunct (`tests::recursion_stack`).
#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn disjunction(
    definition: &BackendDefinition,
    predicate: &Predicate,
    inner: &[Predicate],
    assumptions: &PredicateAssumptions<'_>,
    limit: usize,
    remaining: &mut usize,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
) -> SimplifyResult<Predicate> {
    let inner = inner
        .iter()
        .map(|predicate| {
            let mut predicate_remaining = *remaining;
            simplify_predicate_with_budget(
                definition,
                predicate,
                assumptions,
                limit,
                &mut predicate_remaining,
                active_conditions,
                solver,
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    predicate_theories(
        definition,
        predicate,
        Predicate::Or(inner.into()),
        assumptions,
        limit,
        remaining,
        active_conditions,
        solver,
    )
}

/// The simplification of `term`, an operand of a predicate's atom, under the predicate's
/// assumptions: its own copy of `remaining` as the term budget, which fails when spent, and no
/// execution's evaluation. Inlined, so that it adds no frame to a recursion through a predicate's
/// operand (`tests::recursion_stack`).
#[inline(always)]
fn predicate_operand(
    definition: &BackendDefinition,
    term: &Term,
    assumptions: &PredicateAssumptions<'_>,
    limit: usize,
    remaining: usize,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
) -> SimplifyResult<Simplification> {
    let mut term_remaining = remaining;
    simplify_with_budget(
        definition,
        term,
        &assumptions.terms,
        SimplificationOptions {
            max_iterations: limit,
            budget: BudgetPolicy::Fail,
        },
        &mut term_remaining,
        active_conditions,
        solver,
        None,
    )
}

/// [`simplify_predicate_on_stack`] of a predicate other than an equality, a `\ceil`, a negation
/// or a disjunction.
#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn other_predicate(
    definition: &BackendDefinition,
    predicate: &Predicate,
    assumptions: &PredicateAssumptions<'_>,
    limit: usize,
    remaining: &mut usize,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
) -> SimplifyResult<Predicate> {
    let simplify_term = |term: &Term| {
        predicate_operand(
            definition,
            term,
            assumptions,
            limit,
            *remaining,
            active_conditions,
            solver,
        )
    };
    let simplified = match predicate {
        Predicate::True => Predicate::True,
        Predicate::False => Predicate::False,
        Predicate::Equals(..) | Predicate::Ceil(..) | Predicate::Not(_) | Predicate::Or(_) => {
            unreachable!("the caller simplifies an equality, a ceil, a negation and a disjunction")
        }
        Predicate::Term(term) => {
            let simplified = {
                let _link = ConjunctLink::next(term, true);
                simplify_term(term)?.into_parts()
            };
            with_simplification_constraints(
                simplified.conditions.into_predicates(),
                Predicate::Term(simplified.term),
            )
        }
        // A deferred atom is decided only by the steps of `crate::deferred` (and by the known
        // facts and the solver): its subject is never given to the term simplifier, and no
        // ceil, simplification or predicate lemma is applied to it.
        Predicate::Defined(term) => {
            return defined_arm(
                definition,
                predicate,
                term,
                assumptions,
                limit,
                remaining,
                active_conditions,
                solver,
            );
        }
        Predicate::Floor(term) => {
            let simplified = simplify_term(term)?;
            // `\floor(C /\ t')` is `\not C \/ \floor(t')`, not `C /\ \floor(t')`, because
            // `\floor(\bottom)` is `\top`; a rewrite that carries constraints is not used.
            if simplified.is_unconditional() {
                Predicate::Floor(simplified.term)
            } else {
                Predicate::Floor(term.clone())
            }
        }
        Predicate::In(left, right) => {
            let left = simplify_term(left)?.into_parts();
            let right = simplify_term(right)?.into_parts();
            let mut constraints = left.conditions.into_predicates();
            constraints.extend(right.conditions);
            with_simplification_constraints(constraints, Predicate::In(left.term, right.term))
        }
        Predicate::Absent(absence) => {
            match absence_arm(
                definition,
                absence,
                assumptions,
                limit,
                remaining,
                active_conditions,
                solver,
            )? {
                AtomStep::Done(predicate) => return Ok(predicate),
                AtomStep::Simplified(predicate) => predicate,
            }
        }
        Predicate::And(inner) => {
            let mut inner_remaining = *remaining;
            let inner = simplify_conjunction_with_budget(
                definition,
                inner,
                assumptions.terms.predicates,
                limit,
                &mut inner_remaining,
                active_conditions,
                solver,
                assumptions.settled,
            )?;
            Predicate::And(inner.into())
        }
        Predicate::Implies(left, right) | Predicate::Iff(left, right) => {
            let mut left_remaining = *remaining;
            let left = simplify_predicate_with_budget(
                definition,
                left,
                assumptions,
                limit,
                &mut left_remaining,
                active_conditions,
                solver,
            )?;
            let mut right_remaining = *remaining;
            let right = simplify_predicate_with_budget(
                definition,
                right,
                assumptions,
                limit,
                &mut right_remaining,
                active_conditions,
                solver,
            )?;
            if matches!(predicate, Predicate::Implies(..)) {
                Predicate::Implies(Arc::new(left), Arc::new(right))
            } else {
                Predicate::Iff(Arc::new(left), Arc::new(right))
            }
        }
        Predicate::Exists(variable, inner) | Predicate::Forall(variable, inner) => {
            let mut inner_remaining = *remaining;
            // The quantifier shadows its variable: a fact about a free variable of the same
            // name is not a fact about the bound one, so the body is simplified without the
            // facts that mention that variable free. With the fact `X = a`, `\exists X.
            // \not(X = a)` would otherwise become `\bottom`.
            let unshadowed = UnshadowedAssumptions::under_binder(variable, assumptions);
            let unshadowed_view;
            let inner_assumptions = match &unshadowed {
                Some(unshadowed) => {
                    unshadowed_view = unshadowed.view();
                    &unshadowed_view
                }
                None => assumptions,
            };
            let inner = simplify_predicate_with_budget(
                definition,
                inner,
                inner_assumptions,
                limit,
                &mut inner_remaining,
                active_conditions,
                solver,
            )?;
            if matches!(predicate, Predicate::Exists(..)) {
                Predicate::Exists(variable.clone(), Arc::new(inner))
            } else {
                Predicate::Forall(variable.clone(), Arc::new(inner))
            }
        }
    };
    predicate_theories(
        definition,
        predicate,
        simplified,
        assumptions,
        limit,
        remaining,
        active_conditions,
        solver,
    )
}

/// The unsupported-hook failure of a deferred atom over an impure application
/// (`deferred::impure_outcome`), out of line ([`equality_of_sides`]).
#[inline(never)]
fn impure_failure(
    definition: &BackendDefinition,
    subject: &Term,
) -> Option<Unwind<SimplificationError>> {
    crate::deferred::impure_outcome(definition, subject)
        .map(|outcome| SimplificationError::from(outcome).into())
}

/// What an atom's arm of [`simplify_predicate_on_stack`], out of line, made of it.
enum AtomStep {
    /// The predicate's simplification, returned as it is.
    Done(Predicate),
    /// The atom with its terms simplified, which the predicate theories are tried on next
    /// ([`predicate_theories`]).
    Simplified(Predicate),
}

/// The `\equals` arm of [`simplify_predicate_on_stack`] on `predicate` once its sides `left` and
/// `right` were simplified to `simplified_left` and `simplified_right`, to the end of the
/// predicate's simplification. Out of line, as the other arms ([`other_predicate`]) and the
/// predicate theories ([`predicate_theories`]) are: a recursion through an equation's `requires`
/// passes through the simplification of the sides once per level, so only what is live across it
/// is part of every frame of it (`tests::recursion_stack`).
#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn equality_of_sides(
    definition: &BackendDefinition,
    predicate: &Predicate,
    (left, right): (&Term, &Term),
    simplified_left: Simplification,
    simplified_right: Simplification,
    assumptions: &PredicateAssumptions<'_>,
    limit: usize,
    remaining: &mut usize,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
) -> SimplifyResult<Predicate> {
    // A side rewritten to `C /\ l'` is used, with `C` conjoined, only when the other
    // side is provably defined: `\equals(C /\ l', r)` is `C /\ \equals(l', r)` when
    // `r` is not empty and `\not \ceil(r)` when `C` fails and `r` is empty, since
    // `\equals(\bottom, \bottom)` is `\top`. The other side is witnessed by its own
    // rewritten term when that carried no constraint (the two are equal) and by its
    // original term otherwise. A side that fails the check stays as it was.
    let provably_defined = |term: &Term| {
        term_is_provably_defined(definition, term, |obligation| {
            assumptions.contains(obligation)
        })
    };
    let witness = |original: &'_ Term, simplified: &'_ Simplification| -> Term {
        if simplified.is_unconditional() {
            simplified.term.clone()
        } else {
            original.clone()
        }
    };
    let use_left =
        simplified_left.is_unconditional() || provably_defined(&witness(right, &simplified_right));
    let use_right =
        simplified_right.is_unconditional() || provably_defined(&witness(left, &simplified_left));
    let mut constraints = Vec::new();
    let left = if use_left {
        let simplified_left = simplified_left.into_parts();
        constraints.extend(simplified_left.conditions);
        simplified_left.term
    } else {
        left.clone()
    };
    let right = if use_right {
        let simplified_right = simplified_right.into_parts();
        constraints.extend(simplified_right.conditions);
        simplified_right.term
    } else {
        right.clone()
    };
    let known = |obligation: &Predicate| assumptions.contains(obligation);
    let equality =
        normalize_hooked_boolean_predicate(definition, Predicate::Equals(left, right), &known);
    let equality = normalize_injection_equality(definition, equality, &known);
    let equality = match equality {
        Predicate::Equals(left, right) => {
            // A route that rests on a free constructor's no confusion that only
            // `constructor{}()` states (`ConstructorGround::AttributeOnly`) separates the terms
            // only under kk:t396's `constructors-unless-equated`: a default run records it, a
            // strict run stops there, and work no run answers with keeps the equality; one the
            // default states nothing of (`ConstructorGround::DefaultStatesNothing`) keeps it
            // after the same ask (`ConstructorGround::separates`). In an `ensures`' positive
            // position the sides are terms a sentence equates, so a free constructor's clash or
            // decomposition between them that no written sentence states rests on that reading
            // too (`term::head::EnsuresEquality`): only the comparison is inside it, never a
            // simplification.
            let in_ensures = EnsuresPosition::within();
            let apart = {
                let _equality = crate::term::head::EnsuresEquality::enter(in_ensures);
                terms_apart(Some(definition.sort_graph()), &left, &right).filter(|apart| {
                    crate::term::head::ConstructorGround::separates(apart.constructor_ground())
                })
            };
            let (equality, resimplify) = match apart {
                // R-eq: disjoint denotations are equal exactly where both are empty;
                // a provably defined side makes that condition false.
                Some(apart) => {
                    let equality = apart.equality(left, right, provably_defined);
                    let resimplify = matches!(equality, Predicate::And(_));
                    (equality, resimplify)
                }
                // Decomposition is an equivalence, so with the budget spent
                // the equality is kept as it is.
                None if *remaining > 0 => {
                    let decomposed = {
                        let _equality = crate::term::head::EnsuresEquality::enter(in_ensures);
                        decompose_free_application(&left, &right, provably_defined)
                    };
                    match decomposed {
                        Some(decomposed) => (decomposed, true),
                        None => (Predicate::Equals(left, right), false),
                    }
                }
                None => (Predicate::Equals(left, right), false),
            };
            if resimplify {
                // Re-enter under the same budget so negated ceils reach ceil theory
                // and argument equalities reach injection and path-condition theory.
                let conjunction = with_simplification_constraints(constraints, equality);
                if *remaining == 0 {
                    return Err(SimplificationError::PredicateIterationLimit {
                        limit,
                        predicate: conjunction,
                    }
                    .into());
                }
                *remaining -= 1;
                return simplify_predicate_with_budget(
                    definition,
                    &conjunction,
                    assumptions,
                    limit,
                    remaining,
                    active_conditions,
                    solver,
                );
            }
            equality
        }
        equality => equality,
    };
    predicate_theories(
        definition,
        predicate,
        with_simplification_constraints(constraints, equality),
        assumptions,
        limit,
        remaining,
        active_conditions,
        solver,
    )
}

/// The `\ceil` arm of [`simplify_predicate_on_stack`] on `\ceil(term)` before its operand is
/// simplified: the predicate's simplification when `term` holds a term-level conjunction, else
/// `None`. Out of line, as [`ceil_of_operand`] and [`equality_of_sides`] are: a recursion through
/// a `\ceil` atom of an equation's `requires` passes through the simplification of the operand
/// once per level, so only what is live across it is part of every frame of it
/// (`tests::recursion_stack`).
#[inline(never)]
fn ceil_of_term_conjunctions(
    definition: &BackendDefinition,
    term: &Term,
    assumptions: &PredicateAssumptions<'_>,
    limit: usize,
    remaining: &mut usize,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
) -> Option<SimplifyResult<Predicate>> {
    // `ceil_term` states only the operands' definedness of a term-level conjunction,
    // which is not all of it (`term_is_provably_defined`): the conjunctions are read
    // first, as equalities of their operands (`without_term_conjunctions`). They are
    // read in the operand as written, before simplification: a strict symbol that
    // discards an operand (`#if`, `andThenBool`, `orElseBool`) is still undefined where
    // the discarded operand is, and simplifying it would leave that operand's
    // conjunctions only as deferred definedness obligations.
    if contains_term_conjunction(term)
        && let Some((plain, equalities)) = without_term_conjunctions(term)
    {
        let mut constraints = vec![Predicate::Ceil(plain)];
        constraints.extend(equalities);
        let conjunction = Predicate::And(constraints.into());
        if *remaining == 0 {
            return Some(Err(SimplificationError::PredicateIterationLimit {
                limit,
                predicate: conjunction,
            }
            .into()));
        }
        *remaining -= 1;
        return Some(simplify_predicate_with_budget(
            definition,
            &conjunction,
            assumptions,
            limit,
            remaining,
            active_conditions,
            solver,
        ));
    }
    None
}

/// The `\ceil` arm of [`simplify_predicate_on_stack`] on `predicate`, a `\ceil`, once its operand
/// was simplified to `simplified`, to the end of the predicate's simplification
/// ([`ceil_of_term_conjunctions`]). The operand's failure or stop is returned here, so that the
/// recursive frame holds no slot of its own for the simplified operand.
#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn ceil_of_operand(
    definition: &BackendDefinition,
    predicate: &Predicate,
    simplified: SimplifyResult<Simplification>,
    assumptions: &PredicateAssumptions<'_>,
    limit: usize,
    remaining: &mut usize,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
) -> SimplifyResult<Predicate> {
    let simplified = simplified?.into_parts();
    let unchanged = Predicate::Ceil(simplified.term.clone());
    // A conjunction the simplification of the operand builds is read the same way.
    if contains_term_conjunction(&simplified.term) {
        let mut constraints = simplified.conditions.into_predicates();
        let Some((plain, equalities)) = without_term_conjunctions(&simplified.term) else {
            return Ok(with_simplification_constraints(constraints, unchanged));
        };
        constraints.push(Predicate::Ceil(plain));
        constraints.extend(equalities);
        let conjunction = Predicate::And(constraints.into());
        if *remaining == 0 {
            return Err(SimplificationError::PredicateIterationLimit {
                limit,
                predicate: conjunction,
            }
            .into());
        }
        *remaining -= 1;
        return simplify_predicate_with_budget(
            definition,
            &conjunction,
            assumptions,
            limit,
            remaining,
            active_conditions,
            solver,
        );
    }
    let mut expanded =
        ceil_term(definition, &simplified.term).map_err(SimplificationError::from)?;
    // An opaque parent ceil remains a conjunct after expansion. Do not repeatedly
    // add child ceils already supplied by the surrounding conjunction, nor those the
    // assumptions already state ([`expansion_obligations`]).
    if expansion_obligations(definition, &mut expanded, &unchanged, assumptions)? {
        return Ok(with_simplification_constraints(
            simplified.conditions.into_predicates(),
            Predicate::True,
        ));
    }
    let atom = if expanded.as_slice() == [unchanged.clone()] {
        // A listing only an execution evaluates (`crate::evaluation`) is defined exactly
        // when its collection is: a closed map with distinct constructor-like keys is
        // defined when its values are, and then has a listing. The collection's own
        // obligations are the other members of its `ceil_term`, here none or assumed. An
        // `outside-domain` application of a partial symbol is not known to be
        // defined (`ChosenValue::defined`). A hook whose text gives every argument of
        // its sorts a value is defined wherever its arguments are, at a partial symbol
        // too (`builtin::defined_on_every_argument`).
        let defined = defined_where_its_arguments_are(definition, &simplified.term)?;
        with_simplification_constraints(
            simplified.conditions.into_predicates(),
            if defined { Predicate::True } else { unchanged },
        )
    } else {
        // The expansion supplies the definedness of the subterms as sibling conjuncts,
        // and a conditional ceil equation on the parent is decided under them only by
        // a further pass over the conjunction. Take that pass here, so that an entry
        // without a surrounding conjunction fixed point reaches the equation too.
        let mut constraints = simplified.conditions.into_predicates();
        constraints.extend(expanded);
        let conjunction = Predicate::And(constraints.into());
        if *remaining == 0 {
            return Err(SimplificationError::PredicateIterationLimit {
                limit,
                predicate: conjunction,
            }
            .into());
        }
        *remaining -= 1;
        // The pass keeps the atom as it is once the atom is alone beside the known
        // predicates: this simplification of it is the one in progress
        // (`simplify_conjunction_with_budget`).
        return simplify_predicate_with_budget(
            definition,
            &conjunction,
            &assumptions.settling_at(&unchanged),
            limit,
            remaining,
            active_conditions,
            solver,
        );
    };
    predicate_theories(
        definition,
        predicate,
        atom,
        assumptions,
        limit,
        remaining,
        active_conditions,
        solver,
    )
}

/// The deferred-atom arm of [`simplify_predicate_on_stack`] ([`equality_of_sides`]): a deferred
/// atom is decided only by the steps of `crate::deferred` (and by the known facts and the
/// solver), and no ceil, simplification or predicate lemma is applied to it. Its subject is given
/// to the term simplifier only where those steps leave it open and it is ground, in an evaluation
/// isolated from the run and bounded on its own that can only establish it
/// ([`ground_value_defined`]).
#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn defined_arm(
    definition: &BackendDefinition,
    predicate: &Predicate,
    term: &Term,
    assumptions: &PredicateAssumptions<'_>,
    limit: usize,
    remaining: &mut usize,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
) -> SimplifyResult<Predicate> {
    if assumptions.contains(&Predicate::Ceil(term.clone())) {
        return Ok(Predicate::True);
    }
    // A symbolic application at an open point (`definedness::open_region`): its step depends
    // on the parameter only where the open region is feasible under the path condition.
    if let Some(region) = crate::definedness::open_region(definition, term) {
        let mut query = assumptions.terms.predicates.to_vec();
        query.push(region.open.clone());
        // Only `unsat` excludes the open region; `unknown`, a timeout or a failure leaves it
        // feasible.
        let excluded = matches!(
            solver.is_sat(&query, &crate::substitution::Substitution::new())?,
            Ok(crate::smt::Satisfiability::Unsat)
        );
        let decided = if excluded {
            // Outside the open region every reading gives the definedness: decided exactly,
            // with no reading taken.
            region.stated
        } else {
            match region.picked {
                // A default-mode run decides by the parameter's choice and records it.
                Some(picked)
                    if crate::open_point::decides_symbolically(region.point, &region.readings) =>
                {
                    picked
                }
                None if region.unstated => {
                    // The reading taken states nothing in the open region (`rest`): the
                    // condition left opaque is its answer, taken and recorded as default mode
                    // records a `rest`.
                    crate::open_point::decides_symbolically(region.point, &region.readings);
                    return Ok(predicate.clone());
                }
                _ => {
                    // The split holds under every reading: the opaque atom carries the condition.
                    return Ok(predicate.clone());
                }
            }
        };
        if *remaining == 0 {
            return Err(SimplificationError::PredicateIterationLimit {
                limit,
                predicate: decided,
            }
            .into());
        }
        *remaining -= 1;
        return simplify_predicate_with_budget(
            definition,
            &decided,
            assumptions,
            limit,
            remaining,
            active_conditions,
            solver,
        );
    }
    // Every deferred atom states the definedness of (part of) an operand a short-circuiting
    // reading skips (`crate::deferred`), and this arm is where one is decided: a refuted atom is
    // an undefined reading, an open one an undecided reading; an established one is none, and a
    // replaced one's atoms are decided here in turn.
    match crate::deferred::decide_defined(definition, term)? {
        Err(outcome) => Err(SimplificationError::from(outcome).into()),
        Ok(DeferredDecision::Established) => {
            establish_ground_defined(term);
            Ok(Predicate::True)
        }
        Ok(DeferredDecision::Refuted) => {
            crate::path_facts::note_short_circuit_reading(None, ReadingOutcome::Undefined, term);
            Ok(Predicate::False)
        }
        Ok(DeferredDecision::Open) => {
            if ground_value_defined(definition, term)? {
                establish_ground_defined(term);
                return Ok(Predicate::True);
            }
            crate::path_facts::note_short_circuit_reading_at(
                None,
                ReadingOutcome::Undecided,
                term,
                crate::path_facts::ReadingSite {
                    written: None,
                    open_atom: Some(term.clone()),
                    rests_on: None,
                },
            );
            Ok(predicate.clone())
        }
        Ok(DeferredDecision::Replaced(atoms)) => {
            let conjunction = Predicate::And(atoms.into());
            if *remaining == 0 {
                return Err(SimplificationError::PredicateIterationLimit {
                    limit,
                    predicate: conjunction,
                }
                .into());
            }
            *remaining -= 1;
            let decided = simplify_predicate_with_budget(
                definition,
                &conjunction,
                assumptions,
                limit,
                remaining,
                active_conditions,
                solver,
            )?;
            establish_by_replacement(term, &conjunction, &decided);
            Ok(decided)
        }
        Ok(DeferredDecision::Stepped(atoms)) => {
            let conjunction = Predicate::And(atoms.into());
            let decide = |remaining: &mut usize| {
                if *remaining == 0 || !StepChain::take() {
                    return Err(SimplificationError::PredicateIterationLimit {
                        limit,
                        predicate: conjunction.clone(),
                    }
                    .into());
                }
                *remaining -= 1;
                simplify_predicate_with_budget(
                    definition,
                    &conjunction,
                    assumptions,
                    limit,
                    remaining,
                    active_conditions,
                    solver,
                )
            };
            if StepChain::is_open() {
                // A link of an open chain: a spent budget gives the whole chain up.
                let decided = decide(remaining)?;
                establish_by_replacement(term, &conjunction, &decided);
                return Ok(decided);
            }
            let chain = StepChain::open(limit);
            let mut chain_remaining = *remaining;
            let decided = decide(&mut chain_remaining);
            drop(chain);
            match decided {
                Ok(decided) => {
                    *remaining = chain_remaining;
                    establish_by_replacement(term, &conjunction, &decided);
                    Ok(decided)
                }
                Err(Unwind::Fail(failure))
                    if matches!(
                        *failure,
                        SimplificationError::PredicateIterationLimit { .. }
                            | SimplificationError::IterationLimit { .. }
                    ) =>
                {
                    // The chain spent its budget: the atom stays as it was, open, unless its
                    // ground subject evaluates to a defined value ([`ground_value_defined`]).
                    *remaining = remaining.saturating_sub(1);
                    if ground_value_defined(definition, term)? {
                        establish_ground_defined(term);
                        return Ok(Predicate::True);
                    }
                    crate::path_facts::note_short_circuit_reading(
                        None,
                        ReadingOutcome::Undecided,
                        term,
                    );
                    Ok(predicate.clone())
                }
                Err(unwind) => Err(unwind),
            }
        }
    }
}

/// Record that the deferred atom `Defined(term)` was decided `\top` by steps that read no
/// assumption (`crate::deferred::decide_defined`, [`ground_value_defined`]), where `term` is
/// ground: its definedness is then the same on every path and valuation, so a short-circuit
/// reading that rests on it alone is withdrawn (`crate::path_facts::establish_defined`). A
/// decision through a replacement's or a step's atoms is recorded only where each of them was
/// so recorded ([`establish_by_replacement`]): one made under the path's assumptions holds on
/// that path only, and the record is the run's.
fn establish_ground_defined(term: &Term) {
    if term.attributes().variables.is_empty() {
        crate::path_facts::establish_defined(term);
    }
}

/// Where the deferred atom `Defined(term)` was replaced by the atoms `conjunction` conjoins (a
/// fold or one equation step of `crate::deferred::decide_defined`, which reads no assumption),
/// and those were `decided` `\top`: record the atom as decided with no assumption
/// ([`establish_ground_defined`]) where each of them is a deferred atom so recorded, which
/// shows `term` defined by assumption-free steps alone. An empty conjunction is such a case.
fn establish_by_replacement(term: &Term, conjunction: &Predicate, decided: &Predicate) {
    if *decided != Predicate::True || !crate::path_facts::is_open() {
        return;
    }
    let Predicate::And(atoms) = conjunction else {
        return;
    };
    if atoms.iter().all(|atom| {
        matches!(atom, Predicate::Defined(subject) if crate::path_facts::is_established(subject))
    }) {
        establish_ground_defined(term);
    }
}

/// Whether the deferred atom `Defined(term)`, which the bounded steps of `crate::deferred` left
/// open, holds because `term` is ground and evaluates to a defined value.
///
/// The argument. A ground term denotes the same set under every valuation and every path
/// condition. Where the simplifier, under no assumption, rewrites it by the definition's
/// equations to a term `v` with nothing conjoined, each step is an instance of an axiom, so
/// `term = v` holds in every model. Where `v` applies no function symbol and `ceil_term` derives
/// no obligation for it (constructors, injections, domain values, collections whose keys and
/// elements are shown apart), `v` is defined, so `\ceil(term)` holds: the value is the witness.
/// The evaluation is the simplifier's own: it reads the claims the definition states, as every
/// evaluation does, and needs none it does not state. So the decision stands where claims were
/// withdrawn (kink's claim-free mutants), resting on the equations alone, which is where the
/// bounded steps leave the most atoms open: the operand a short circuit discards applies a
/// function no longer declared `total`, and its definedness is part of the value
/// (`crate::deferred`).
///
/// The evaluation's value may carry conditions of its own: where it passes a short circuit
/// whose discarded operand applies a function not declared `total` (a recursion over a list,
/// `false andThenBool f(Rest)`), the value is the deciding operand's only where that operand is
/// defined, and the result conjoins the deferred atom `Defined(f(Rest))`. The evaluation does not
/// decide its result's conditions, so each one that is the definedness of a ground term is
/// decided the same way, by evaluating that term in turn ([`ground_subject_value`]); the value
/// then stands with nothing conjoined, `term = v` holds in every model, and `\ceil(term)` holds.
/// Each such evaluation is one more of the outermost one's count ([`GroundValueBudget::spend`]),
/// so a chain of them, a recursion as long as its list, ends at [`GroundValueBudget`]'s bound
/// whatever it meets. A condition proved is a proof, never an assumption: a subject whose
/// evaluation conjoins its own definedness again (a recursion that does not descend) is decided
/// only by evaluating it again, which spends the budget and leaves the atom open.
///
/// It decides only `true`, never `false`: a value of `\bottom`, a conjoined condition other than
/// the definedness of a ground term, or one such that is not decided in turn, a
/// failure, a result that still applies a function or owes an obligation, a value the
/// implementation chooses, and a spent bound all leave the atom open, as before. The operand is
/// one the short circuit did not take, which may diverge (a recursion the conditional guards),
/// so the evaluation is bounded and assumes no termination: by the simplifier's iteration budget
/// (`SimplificationOptions::default`, whatever the caller's), by the run's own bound of polls,
/// by a budget of [`GroundValueBudget::POLLS`] polls for each evaluation, and by
/// [`GroundValueBudget`], which bounds how many such evaluations nest and how many
/// one atom leads to. A stop inside it (a bound of polls spent, the stack) is dismissed and the
/// atom stays open; a spent bound of the run's polls and a cancellation stay raised and stop the
/// run at its next poll.
///
/// Its work is the run's: its polls count in the run's count of polls
/// (`coverage::isolated_counted`), which is a function of the run's work, so a run's cost
/// includes every evaluation it made, decided or not. Nothing else of the run changes when it
/// decides nothing (no coverage, diagnostic, path fact or memo entry, off the run's clock, so the
/// clock never decides what it finds; the undecided count restored), performs no effect (an
/// operand that may is not
/// evaluated, `deferred::holds_impure_application` and `holds_console_effect`, and it runs with no
/// execution context and no solver), and reads open parameters provisionally
/// (`open_point::provisionally`): where it decides, the run takes the readings the value rests
/// on, as it would had it evaluated the operand itself; where the run's scope takes not every
/// one (a strict run, a withholding scope), the atom stays open.
///
/// Where agreement pruning's telemetry is asked for, a decision marks it incomplete
/// (`coverage::note_telemetry_incomplete`): the isolated evaluation reports nothing it relied on,
/// so no prune rests on a record that omits what the decision relied on.
fn ground_value_defined(definition: &BackendDefinition, term: &Term) -> Stoppable<bool> {
    if !ground_evaluable(definition, term) {
        return Ok(false);
    }
    let Some(_budget) = GroundValueBudget::enter() else {
        return Ok(false);
    };
    // The subjects whose values are still to be shown defined: `term`, then the ground subjects of
    // the definedness conditions each value conjoins. The value of `term` rests on all of them,
    // and on every point each evaluation met, which are asked together or not at all.
    //
    // A subject is shown defined once its evaluation and those of all the subjects it conjoins,
    // in turn, are (`Shown`): a repeated subject shown so is not evaluated again (`shown`), and
    // spends no budget. A subject still being shown (one of its own conditions' ancestors) is
    // not in `shown`: a recursion that does not descend evaluates it again, as before, and so
    // never rests on itself.
    enum Subject {
        Evaluate(Term),
        Shown(Term),
    }
    let mut pending = crate::open_point::PendingReads::none();
    let mut subjects = vec![Subject::Evaluate(term.clone())];
    let mut shown = FxHashSet::default();
    let mut first = true;
    while let Some(subject) = subjects.pop() {
        let subject = match subject {
            Subject::Shown(subject) => {
                shown.insert(subject);
                continue;
            }
            Subject::Evaluate(subject) if shown.contains(&subject) => continue,
            Subject::Evaluate(subject) => subject,
        };
        if !std::mem::take(&mut first)
            && (!ground_evaluable(definition, &subject) || !GroundValueBudget::spend())
        {
            return Ok(false);
        }
        let Some((conditions, reads)) = ground_subject_value(definition, &subject) else {
            return Ok(false);
        };
        pending.absorb(reads);
        subjects.push(Subject::Shown(subject));
        subjects.extend(conditions.into_iter().map(Subject::Evaluate));
    }
    let decided = pending.is_empty() || pending.record();
    if decided {
        // The evaluation ran with no collection (`coverage::isolated_counted`), so what it relied on
        // (the equations it applied, the definedness it trusted) reaches no agreement-pruning
        // telemetry, where a run that evaluated the operand itself would have reported it: the
        // telemetry asked for here is incomplete, and no prune rests on it.
        crate::coverage::note_telemetry_incomplete();
    }
    Ok(decided)
}

/// Whether [`ground_value_defined`] may evaluate `term`: it is ground, and its evaluation performs
/// no effect.
fn ground_evaluable(definition: &BackendDefinition, term: &Term) -> bool {
    term.attributes().variables.is_empty()
        && !crate::deferred::holds_impure_application(definition, term)
        && !crate::deferred::holds_console_effect(definition, term)
}

/// One evaluation of [`ground_value_defined`]: where the ground `term` evaluates, under no
/// assumption, to a defined value `v` whose result conjoins nothing but the definedness of some
/// terms, those terms and the points the evaluation met, not yet asked. Then `term = v` holds in
/// every model where each of those terms is defined. `None` leaves the atom open: every other
/// result, and every stop, which is dismissed (a spent bound of the run's polls stays spent, so the
/// run's next poll stops it there).
fn ground_subject_value(
    definition: &BackendDefinition,
    term: &Term,
) -> Option<(Vec<Term>, crate::open_point::PendingReads)> {
    // The evaluation's own deferred atoms open chains of their own.
    let _chain = StepChain::aside();
    let undecided = UNDECIDED.get();
    let ((simplified, pending), read_chosen) =
        crate::coverage::isolated_counted(GroundValueBudget::POLLS, || {
            crate::open_point::provisionally(|| {
                simplify_with_solver(
                    definition,
                    term,
                    &[],
                    SimplificationOptions::default(),
                    &NoSolver,
                )
            })
        });
    // What the evaluation left undecided is its own, not the enclosing work's.
    UNDECIDED.set(undecided);
    let simplified = match simplified {
        Ok(simplified) => simplified,
        Err(stop) => {
            // The atom stays open, which is sound without the evaluation.
            stop.forgo_refinement();
            return None;
        }
    };
    let simplification = simplified.ok()?;
    if read_chosen || simplification.bottom.is_some() {
        return None;
    }
    let parts = simplification.into_parts();
    if !parts.effects.is_empty()
        || parts.exhausted.is_some()
        || parts.undefined_term.is_some()
        || parts.contradicted_total.is_some()
        || !parts.readings.is_empty()
    {
        return None;
    }
    let value = parts.term;
    let defined = value.attributes().variables.is_empty()
        && !contains_term_conjunction(&value)
        && !crate::deferred::has_function_application(&value)
        && ceil_term(definition, &value).is_ok_and(|obligations| obligations.is_empty());
    if !defined {
        return None;
    }
    let mut subjects = Vec::new();
    for condition in parts.conditions.as_slice() {
        let Predicate::Defined(subject) = condition else {
            return None;
        };
        subjects.push(subject.clone());
    }
    Some((subjects, pending))
}

/// The bound on the evaluations [`ground_value_defined`] makes: at most
/// [`Self::MAX_DEPTH`] nested one inside another (an evaluation's own deferred atoms are
/// decided by evaluations too), and at most [`Self::MAX_EVALUATIONS`] in all under the outermost
/// one, the evaluations of the conditions a value conjoins ([`Self::spend`]) included, after
/// which every further atom stays open. Counted, so the same work makes the same
/// decisions on every host.
struct GroundValueBudget;

thread_local! {
    /// `(depth, evaluations)` under the outermost open evaluation; `None` when none is open.
    static GROUND_VALUE: Cell<Option<(usize, usize)>> = const { Cell::new(None) };
}

impl GroundValueBudget {
    /// Most evaluations open one inside another.
    const MAX_DEPTH: usize = 8;
    /// Most evaluations under one outermost evaluation, itself included.
    const MAX_EVALUATIONS: usize = 256;
    /// The polls each evaluation may take (`coverage::isolated_counted`), counted in the run's
    /// polls besides.
    const POLLS: u64 = 1 << 16;

    /// Open one more evaluation, or `None` where the budget is spent.
    fn enter() -> Option<Self> {
        let (depth, evaluations) = GROUND_VALUE.get().unwrap_or((0, 0));
        if depth >= Self::MAX_DEPTH || evaluations >= Self::MAX_EVALUATIONS {
            return None;
        }
        GROUND_VALUE.set(Some((depth + 1, evaluations + 1)));
        Some(Self)
    }

    /// Count one more evaluation under the open outermost one, at the open depth: the evaluation
    /// of a subject whose definedness a finished evaluation's value conjoins, made after that
    /// evaluation returned ([`ground_value_defined`]). `false` where the count is spent.
    fn spend() -> bool {
        match GROUND_VALUE.get() {
            Some((depth, evaluations)) if evaluations < Self::MAX_EVALUATIONS => {
                GROUND_VALUE.set(Some((depth, evaluations + 1)));
                true
            }
            _ => false,
        }
    }
}

impl Drop for GroundValueBudget {
    fn drop(&mut self) {
        GROUND_VALUE.set(match GROUND_VALUE.get() {
            Some((1, _)) | None => None,
            Some((depth, evaluations)) => Some((depth - 1, evaluations)),
        });
    }
}

/// The chain of equation steps that decides one deferred atom ([`DeferredDecision::Stepped`]),
/// open while the first atom of the chain is decided.
///
/// An equation step states an atom's definedness by its instance's atoms, which may hold an
/// application the definition's equations reach again: a recursive function, or several
/// applications each leading to more (`fib(N -Int 1) +Int fib(N -Int 2)`). So the steps of one
/// chain share one budget, whatever the conjunctions they pass through (each conjunct of which
/// simplifies under a copy of its conjunction's iteration budget): at most
/// [`StepChain::LIMIT`] steps, and no more than the predicate simplifier's iteration budget. A
/// step past the budget fails the chain with the predicate budget's exhaustion, which the arm
/// that opened the chain answers by keeping its atom open, as it was before the chain: the
/// definedness the chain did not decide within its budget is undecided, which is sound, since
/// an open atom is a condition kept on the work. The bound holds in every evaluation mode,
/// [`SimplificationOptions::unbounded`] included: a deferred operand is one the evaluator must
/// not evaluate, since it may diverge (recursion guarded by the conditional that discards it),
/// so deciding its definedness must end whatever the caller's budget.
struct StepChain {
    previous: Option<usize>,
}

thread_local! {
    /// The steps left to the open chain ([`StepChain`]), `None` when no chain is open.
    static STEP_CHAIN: Cell<Option<usize>> = const { Cell::new(None) };
}

impl StepChain {
    /// Most equation steps one chain takes.
    const LIMIT: usize = DEFAULT_MAX_SIMPLIFICATION_ITERATIONS;

    /// Open a chain of at most `min(limit, LIMIT)` steps, `limit` being the predicate
    /// simplifier's iteration budget.
    fn open(limit: usize) -> Self {
        Self {
            previous: STEP_CHAIN.replace(Some(limit.min(Self::LIMIT))),
        }
    }

    fn is_open() -> bool {
        STEP_CHAIN.get().is_some()
    }

    /// Close the open chain, if any, until the guard drops: work that is not a link of it (the
    /// evaluation of [`ground_value_defined`]) opens chains of its own.
    fn aside() -> Self {
        Self {
            previous: STEP_CHAIN.replace(None),
        }
    }

    /// Take one step from the open chain's budget; `false` when it is spent.
    fn take() -> bool {
        match STEP_CHAIN.get() {
            Some(0) => false,
            Some(left) => {
                STEP_CHAIN.set(Some(left - 1));
                true
            }
            None => unreachable!("a step is taken only inside an open chain"),
        }
    }
}

impl Drop for StepChain {
    fn drop(&mut self) {
        STEP_CHAIN.set(self.previous);
    }
}

/// The absence arm of [`simplify_predicate_on_stack`] ([`equality_of_sides`]).
#[inline(never)]
fn absence_arm(
    definition: &BackendDefinition,
    absence: &Absence,
    assumptions: &PredicateAssumptions<'_>,
    limit: usize,
    remaining: &mut usize,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
) -> SimplifyResult<AtomStep> {
    let simplify_term = |term: &Term| {
        predicate_operand(
            definition,
            term,
            assumptions,
            limit,
            *remaining,
            active_conditions,
            solver,
        )
    };
    // The absence is the definedness of its joined collection, whose value, if any, is
    // a variable: `ceil_term` of it states the same fact through the key and the rest
    // alone. Over an opaque rest that is the atom again beside the key's and the rest's
    // own obligations; over a rest that has become a collection with entries it is the
    // key's disequalities from those entries and its absence from their rest.
    let key = simplify_term(absence.key())?.into_parts();
    let rest = simplify_term(absence.rest())?.into_parts();
    let mut constraints = key.conditions.into_predicates();
    constraints.extend(rest.conditions);
    let simplified = Absence::predicate(absence.collection(), key.term, rest.term);
    let joined = match &simplified {
        Predicate::Absent(absence) => absence.joined(),
        Predicate::Ceil(joined) => joined,
        _ => unreachable!("an absence is an atom or the ceil of its joined set"),
    };
    let mut expanded = ceil_term(definition, joined).map_err(SimplificationError::from)?;
    // As for `\ceil` above: an opaque atom remains a conjunct of its expansion. An
    // absence is no `\ceil` or definedness atom, so it never holds as a known-defined
    // term does, unless it became the `\ceil` of its joined collection, which holds
    // where the assumptions state that collection defined.
    if expansion_obligations(definition, &mut expanded, &simplified, assumptions)? {
        return Ok(AtomStep::Done(with_simplification_constraints(
            constraints,
            Predicate::True,
        )));
    }
    Ok(AtomStep::Simplified(
        if expanded.as_slice() == std::slice::from_ref(&simplified) {
            with_simplification_constraints(constraints, simplified)
        } else {
            constraints.extend(expanded);
            let conjunction = Predicate::And(constraints.into());
            if *remaining == 0 {
                return Err(SimplificationError::PredicateIterationLimit {
                    limit,
                    predicate: conjunction,
                }
                .into());
            }
            *remaining -= 1;
            // As for `\ceil` above, the pass keeps the atom once it is alone.
            return simplify_predicate_with_budget(
                definition,
                &conjunction,
                &assumptions.settling_at(&simplified),
                limit,
                remaining,
                active_conditions,
                solver,
            )
            .map(AtomStep::Done);
        },
    ))
}

/// The end of [`simplify_predicate_on_stack`] on `simplified`, the simplification of
/// `predicate`'s operands: normalized, then rewritten by the ceil and predicate theories.
#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn predicate_theories(
    definition: &BackendDefinition,
    predicate: &Predicate,
    simplified: Predicate,
    assumptions: &PredicateAssumptions<'_>,
    limit: usize,
    remaining: &mut usize,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
) -> SimplifyResult<Predicate> {
    // Every predicate this function returns is hereditarily normalized: a constant, a
    // recursive call's result, or the result below. A connective's operands were simplified
    // above, so they are such results, and one level of normalization over them equals
    // `normalize_predicate` (`normalize_root`). An atom's simplification may conjoin the
    // conditions its terms' simplification left unsimplified, so it is normalized throughout.
    // The normalization decides an equality of two separated terms (`predicate_truth`), so in
    // an `ensures`' position it compares them as [`equality_of_sides`] does
    // (`term::head::EnsuresEquality`); it simplifies nothing, and the theories below are
    // applied outside the comparison.
    let equality = crate::term::head::EnsuresEquality::enter(EnsuresPosition::within());
    let simplified = normalize_hooked_boolean_predicate(definition, simplified, &|obligation| {
        assumptions.contains(obligation)
    });
    let simplified = match predicate {
        Predicate::Not(_)
        | Predicate::And(_)
        | Predicate::Or(_)
        | Predicate::Implies(..)
        | Predicate::Iff(..)
        | Predicate::Exists(..)
        | Predicate::Forall(..) => normalize_root(simplified),
        Predicate::True
        | Predicate::False
        | Predicate::Term(_)
        | Predicate::Equals(..)
        | Predicate::Ceil(_)
        | Predicate::Defined(_)
        | Predicate::Floor(_)
        | Predicate::In(..)
        | Predicate::Absent(_) => normalize_hereditary(simplified),
    };
    let truth = assumptions.truth(&simplified);
    drop(equality);
    match truth {
        Some(true) => return Ok(Predicate::True),
        Some(false) => return Ok(Predicate::False),
        None => {}
    }
    // The diagnostics of the indeterminate ceil and predicate equation attempts, committed only
    // if neither theory rewrites the predicate.
    let mut indeterminate = IndeterminateAttempts::default();
    if let Some(simplified) = apply_ceil_theory(
        definition,
        &simplified,
        assumptions.terms.predicates,
        SimplificationOptions {
            max_iterations: limit,
            budget: BudgetPolicy::Fail,
        },
        active_conditions,
        solver,
        &mut indeterminate,
    )? {
        if *remaining == 0 {
            return Err(SimplificationError::PredicateIterationLimit {
                limit,
                predicate: simplified,
            }
            .into());
        }
        *remaining -= 1;
        // Invariant: `remaining` was decremented just above, so nesting depth <= the budget.
        return simplify_predicate_with_budget(
            definition,
            &simplified,
            assumptions,
            limit,
            remaining,
            active_conditions,
            solver,
        );
    }
    // A predicate equation `P = Q` is matched against the predicate as written, with the
    // definedness conjuncts that hoisting stated beside its atoms set aside
    // (`WrittenPredicate`): the subject equals its written form, those set aside on the whole
    // subject hold wherever the instance is used, and they are conjoined to the result unless
    // the result implies them.
    let written = written_predicate(definition, &simplified, assumptions.terms.predicates)
        .map_err(SimplificationError::from)?;
    let (subject, set_aside) = match &written {
        Some(written) => (&written.predicate, written.set_aside.as_slice()),
        None => (&simplified, &[][..]),
    };
    let extended_known;
    let known = if set_aside.is_empty() {
        assumptions.terms.predicates
    } else {
        extended_known = assumptions
            .terms
            .predicates
            .iter()
            .chain(set_aside)
            .cloned()
            .collect::<Vec<_>>();
        extended_known.as_slice()
    };
    let Some(rewritten) = apply_predicate_theory(
        definition,
        subject,
        known,
        SimplificationOptions {
            max_iterations: limit,
            budget: BudgetPolicy::Fail,
        },
        active_conditions,
        solver,
        &mut indeterminate,
    )?
    else {
        indeterminate.commit(|| Subject::Predicate(simplified.clone()));
        return Ok(simplified);
    };
    let simplified =
        reattach_set_aside(definition, set_aside, rewritten).map_err(SimplificationError::from)?;
    if *remaining == 0 {
        return Err(SimplificationError::PredicateIterationLimit {
            limit,
            predicate: simplified,
        }
        .into());
    }
    *remaining -= 1;
    // Invariant: `remaining` was decremented just above, so nesting depth <= the budget.
    simplify_predicate_with_budget(
        definition,
        &simplified,
        assumptions,
        limit,
        remaining,
        active_conditions,
        solver,
    )
}

fn normalize_injection_equality(
    definition: &BackendDefinition,
    predicate: Predicate,
    known: &dyn Fn(&Predicate) -> bool,
) -> Predicate {
    let Predicate::Equals(left, right) = predicate else {
        return predicate;
    };
    match match_injection_equality(Some(definition.sort_graph()), &left, &right) {
        Some(InjectionEquality::Direct(left, right) | InjectionEquality::Split(left, right)) => {
            normalize_hooked_boolean_predicate(definition, Predicate::Equals(left, right), known)
        }
        // Separated injections are apart; the caller reads that through `terms_apart`
        // (R-eq), which states the definedness a refutation requires.
        Some(
            InjectionEquality::Distinct | InjectionEquality::Unknown | InjectionEquality::Withheld,
        )
        | None => Predicate::Equals(left, right),
    }
}

/// Whether the backend leaves an application of the hooked `symbol` on constructor-like
/// arguments, which neither its evaluator nor an equation reduced, unevaluated with the
/// `UnsupportedHookUnevaluated` warning and refuses it only where a run uses its value
/// ([`refuse_uncomputed_applications`]), instead of failing with the unsupported-hook error at
/// once.
///
/// It does when the application is not an effect, that is the symbol is not declared `impure`
/// (K's mark of an effect) and its hook is not an `IO` operation (K's console and file
/// operations, which this backend performs as effects whatever the declaration says), and either:
///
/// - the symbol is `total`, whatever the `reason`: the application denotes a value on every
///   argument, which the backend does not compute, as a result above a size bound is; or
/// - the `reason` is `NotImplemented`: the hook has no evaluator and the symbol no equation, so
///   the application of a partial symbol is a term whose value *and* definedness the backend does
///   not compute. Its `\ceil` is unknown, never taken to hold ([`push_predicate_terms`]).
///
/// Leaving such an application unevaluated picks nothing: the term denotes whatever the
/// application denotes, value or `\bottom`. An error where the simplifier reaches it bottom-up
/// would instead fail a run, a proof, a load or a probe on a subterm the semantics never
/// consults (`false andBool B` is `false` for every defined `B`), so only a step whose outcome
/// depends on the application is refused: a run never decides a condition over one (its value,
/// or the `\ceil` of a partial one), never ends stuck or final on one, and never takes the
/// `\ceil` of a partial one as held. A discarded partial operand leaves its `\ceil` as an
/// obligation (`false andBool B` is `false` under `\ceil(B)`), which is correct; a step whose
/// decision rests on that obligation is a step that depends on the application.
///
/// A partial application whose evaluator exists but rejected its arguments
/// (`ArgumentOutOfRange`) or did not reduce them is still the error at once; this rule does not
/// cover it. An effect is the error at once: left unevaluated, later steps would run before it,
/// and a constraint must never hold one. (An operand that `#if`, `andThenBool` or `orElseBool`
/// discards is never simplified, so neither applies to it; `crate::deferred`.)
///
/// An argument of a sort that carries no hook the hook reads it by (`ArgumentSortUnhooked`) is
/// deferred as `NotImplemented` is: the hook's description states nothing there, neither a
/// value nor the application's definedness, so its `\ceil` at a partial symbol is unknown.
///
/// The symbol's one value is read at the application's instance (`sort_arguments`) and last:
/// where `reason` defers the application already, the answer does not depend on it, so a one
/// value that rests on `functional{}()` alone is not asked there (kk:t397; kk:t400's rule).
fn defers_uncomputed(
    definition: &BackendDefinition,
    symbol: &Symbol,
    sort_arguments: &[crate::term::Sort],
    hook: &str,
    reason: &UnsupportedHookReason,
) -> bool {
    !definition.is_impure(&symbol.name)
        && !hook.starts_with("IO.")
        && (matches!(
            reason,
            UnsupportedHookReason::NotImplemented
                | UnsupportedHookReason::ArgumentSortUnhooked { .. }
                | UnsupportedHookReason::ValueUncomputed { .. }
        ) || (symbol.attributes.is_computed()
            && symbol
                .attributes
                .has_one_value_at(crate::term::OneValue::Exactly, sort_arguments)
            && {
                symbol.note_definedness_trusted();
                true
            }))
}

/// Why a hooked application on constructor-like arguments that neither its evaluator (whose
/// `outcome` is `None` for `NotApplicable`) nor an equation reduced has a value this backend
/// does not compute: no evaluator and no equations (`NotImplemented`), an argument of a sort
/// without the hook's kind and no equations (`ArgumentSortUnhooked`), arguments the evaluator
/// does not support (`ArgumentOutOfRange`), an evaluator that did not reduce constructor-like
/// arguments, or a result above a size bound (`ResultTooLarge`). `None` when the definition
/// leaves the value open (`Unspecified`) or the symbol's equations define it (a hook whose
/// description states nothing at these arguments, but with equations, is an ordinary function
/// there).
fn uncomputed_reason(
    outcome: Option<UnsupportedHookReason>,
    has_equations: bool,
) -> Option<UnsupportedHookReason> {
    match outcome {
        Some(
            UnsupportedHookReason::NotImplemented
            | UnsupportedHookReason::ArgumentSortUnhooked { .. }
            | UnsupportedHookReason::ValueUncomputed { .. },
        ) if has_equations => None,
        Some(UnsupportedHookReason::Unspecified { .. }) => None,
        Some(reason) => Some(reason),
        None => Some(UnsupportedHookReason::ArgumentOutOfRange {
            detail: "the evaluator did not reduce constructor-like arguments".into(),
        }),
    }
}

/// Whether the definition has function or simplification equations for `term`'s head.
fn has_equations(definition: &BackendDefinition, term: &Term) -> bool {
    let index = term_index(term);
    let found = definition.function_theory().contains_key(&index)
        || definition.simplification_theory().contains_key(&index);
    // The answer rests on the head's equations being there: a run that collects agreement
    // pruning's telemetry notes one of them as consulted, so that an edit that removes them
    // all is seen (`coverage::RunCoverage::tie_matched`).
    if found && crate::coverage::collecting_telemetry() {
        for theory in [
            definition.function_theory(),
            definition.simplification_theory(),
        ] {
            if let Some(rule) = theory
                .get(&index)
                .and_then(|groups| groups.values().flatten().next())
            {
                crate::coverage::note_tie_matched(&rule.attributes.unique_id);
                break;
            }
        }
    }
    found
}

/// Whether a hook reads `argument` as a value: a constructor-like term, or a ground range map's
/// standing writing (`builtin::ground_range_map`), directly or under an injection. A range map
/// has no other term, so its writing is the value an observer hook reads, though it is never
/// constructor-like (two writings may denote one map). An application whose hook meets such
/// arguments and gives no value is uncomputed there, as on constructor-like arguments. `sorts` is
/// the graph of the definition the hooks read the argument in.
fn read_as_value(argument: &Term, sorts: &SortGraph) -> bool {
    argument.attributes().constructor_like || standing_range_map(argument, sorts)
}

/// A ground range map's standing writing, directly or under an injection, as the hooks of the
/// definition of `sorts` read it.
fn standing_range_map(term: &Term, sorts: &SortGraph) -> bool {
    match term.kind() {
        TermKind::Injection { term, .. } => crate::builtin::ground_range_map(term, Some(sorts)),
        _ => crate::builtin::ground_range_map(term, Some(sorts)),
    }
}

/// Whether `term` is concrete for [`uncomputed_refusal`]: concrete after normalization, or
/// ground and built of such terms and range maps' standing writings through free constructors
/// and injections (a range map inside a `K` sequence that `KEQUAL.eq` compares). Each part
/// denotes one element in a model, so the term does too.
fn read_as_concrete(term: &Term, sorts: &SortGraph) -> bool {
    if term.attributes().concrete_after_normalization {
        return true;
    }
    if !term.attributes().variables.is_empty() {
        return false;
    }
    if standing_range_map(term, sorts) {
        return true;
    }
    match term.kind() {
        TermKind::Injection { term, .. } => read_as_concrete(term, sorts),
        TermKind::Application {
            symbol, arguments, ..
        } => {
            symbol.attributes.head_role() == crate::term::HeadRole::FreeConstructor
                && arguments
                    .iter()
                    .all(|argument| read_as_concrete(argument, sorts))
        }
        _ => false,
    }
}

/// The reason to refuse `term`, a hooked application on concrete arguments that term
/// simplification left unevaluated because the backend does not compute it: a result above a
/// size bound, or an uncomputed application the backend defers ([`defers_uncomputed`]). `None`
/// for any other term.
///
/// Concrete arguments are variable-free trees of constructors, plain symbols and domain values
/// (`concrete_after_normalization`), the constructor-like ones among them. Each denotes one
/// element in a model, so the application denotes one value there too; where the evaluator could
/// not tell which (`KEQUAL.eq` of `kseq(a, dotk)` and `kseq(b, dotk)` when no written fact sets
/// `a` and `b` apart, true in some models and false in others), the value is no less uncomputed
/// than on constructor-like arguments, and a final or a condition holding it would read as the
/// semantics' answer. An application over a variable is not refused here: it is a symbolic
/// state's description, whatever the variable's value.
///
/// Off constructor-like arguments only that case is refused, an evaluator that met the arguments
/// and gave no value (`NotApplicable`). An evaluator's own reason there (no evaluator, an argument
/// sort it does not read, a value the definition leaves open) is not taken up: the other checks
/// of the run (an open point's halt among them) still answer such an application as before.
fn uncomputed_refusal(
    definition: &BackendDefinition,
    term: &Term,
) -> SimplifyResult<Option<UnsupportedHookReason>> {
    let TermKind::Application {
        symbol,
        sort_arguments,
        arguments,
    } = term.kind()
    else {
        return Ok(None);
    };
    let Some(hook) = symbol.attributes.hook.as_deref() else {
        return Ok(None);
    };
    let sorts = definition.sort_graph();
    if !arguments
        .iter()
        .all(|argument| read_as_concrete(argument, sorts))
    {
        return Ok(None);
    }
    let constructor_like = arguments
        .iter()
        .all(|argument| read_as_value(argument, sorts));
    let outcome =
        match evaluate_builtin(term, definition)?.map_err(SimplificationError::of_builtin)? {
            BuiltinResult::NotApplicable => None,
            BuiltinResult::Unsupported(_) if !constructor_like => return Ok(None),
            BuiltinResult::Unsupported(reason) => Some(reason),
            // The application is the normal form that denotes its value: nothing uncomputed.
            BuiltinResult::Value(_)
            | BuiltinResult::Bottom(_)
            | BuiltinResult::Effect(_)
            | BuiltinResult::Stands => {
                return Ok(None);
            }
        };
    Ok(
        match uncomputed_reason(outcome, has_equations(definition, term)) {
            Some(reason @ UnsupportedHookReason::ResultTooLarge { .. }) => Some(reason),
            Some(reason)
                if defers_uncomputed(definition, symbol, sort_arguments, hook, &reason) =>
            {
                Some(reason)
            }
            _ => None,
        },
    )
}

/// Whether the `\ceil` of `term`, an application [`uncomputed_refusal`] refuses for `reason`,
/// holds although the backend did not compute it: the application is one of a `total` symbol, or
/// its evaluator reported a result above a size bound, or a value the reading taken at a
/// registry row states (`ValueUncomputed`), each of which it does only where the hook is
/// defined (`builtin::evaluated_definedness`). The `\ceil` of a partial application with no
/// evaluator and no equation (`NotImplemented`) is unknown.
fn uncomputed_ceil_holds(term: &Term, reason: &UnsupportedHookReason) -> bool {
    if matches!(
        reason,
        UnsupportedHookReason::ResultTooLarge { .. }
            | UnsupportedHookReason::ValueUncomputed { .. }
    ) {
        return true;
    }
    match term.kind() {
        TermKind::Application {
            symbol,
            sort_arguments,
            ..
        } if symbol.attributes.is_computed()
            && symbol
                .attributes
                .has_one_value_at(crate::term::OneValue::Exactly, sort_arguments) =>
        {
            symbol.note_definedness_trusted();
            true
        }
        _ => false,
    }
}

/// What a run reads of a term that a condition or a state carries: its value, or only its
/// definedness (the subject of a deferred `Predicate::Defined` atom).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum CarriedRead {
    Value,
    Definedness,
}

/// Fail with the unsupported-hook error of the first application in `term` or `predicates` that
/// a run would read although the backend did not compute it ([`uncomputed_refusal`]): a result
/// above a result size bound ([`UnsupportedHookReason::ResultTooLarge`]), an application of a
/// `total` pure hook that neither an evaluator nor an equation reduced, or an application of a
/// partial pure hook with no evaluator and no equation (`NotImplemented`; [`defers_uncomputed`]).
///
/// Term simplification leaves such an application unevaluated without an error, so that a
/// subterm the simplification discards (`false andBool B`) neither costs nor fails anything,
/// and a state may carry one through steps that do not depend on it. Leaving it unevaluated
/// picks nothing, but a run that branched or ended on it would: a rule condition over it that
/// the solver cannot decide would let rules fire whose conditions are false (a branch the
/// semantics does not have), and a final configuration holding it would read as the semantics'
/// answer. A rule attempt checks the conditions it would carry (`rewrite::apply`), a
/// search-pattern match the condition it would report (`search`), and a step that finds the
/// state stuck checks the state (`rewrite::stuck`); each halts the state with the error, which
/// names the hook. A condition the solver decided is not carried and so never reaches this
/// check.
///
/// What a condition reads of a term decides whether it uses such an application:
///
/// - The `\ceil` of an application whose `\ceil` holds ([`uncomputed_ceil_holds`]: a `total`
///   symbol, or a result above a size bound, which an evaluator reports only where the hook is
///   defined) is not a use of it, and term simplification leaves it as the obligation of a
///   discarded partial subterm (`false andBool (2 ^Int N >Int 0)` is `false` under
///   `\ceil(2 ^Int N)`). That `\ceil` still reads its arguments' definedness, which is
///   scanned as a deferred atom's subject is (`\ceil(lengthBytes(M))` rests on `\ceil(M)`).
/// - The `\ceil` of a partial application with no evaluator and no equation is unknown, and
///   never taken to hold: a carried `\ceil` (or its negation, the remainder of a split on it) is
///   a decision resting on what the backend did not compute, and is refused. So is a deferred
///   `Predicate::Defined` atom whose subject holds one: every application is strict, so the
///   atom's truth rests on that application's `\ceil`. The atom reads nothing else of its
///   subject, so an application whose `\ceil` holds is not refused there.
/// - Every other term a condition or a state holds is read for its value.
///
/// Only subterms that are not `evaluated` are visited: an `evaluated` term is built from
/// constructors and domain values, or is certified a normal form, and neither holds such an
/// application. A state that is a value costs one look at its root.
pub(crate) fn refuse_uncomputed_applications(
    definition: &BackendDefinition,
    term: Option<&Term>,
    predicates: &[Predicate],
) -> Stoppable<Result<(), SimplificationError>> {
    let scan = || -> SimplifyResult<()> {
        let mut pending = term
            .into_iter()
            .map(|term| (term.clone(), CarriedRead::Value))
            .collect::<Vec<_>>();
        for predicate in predicates {
            push_predicate_terms(definition, predicate, &mut pending)?;
        }
        while let Some((term, read)) = pending.pop() {
            if term.attributes().evaluated {
                continue;
            }
            // A term read for its definedness alone is evaluated so (`path_facts::suspend`): what
            // is refused there rests on its `\ceil` only, so the evaluation reads no value, takes
            // no reading at a point where every reading gives the application one, and marks no
            // chosen value (the rule of every discarded operand, `builtin::at_open_point`).
            let refusal = if read == CarriedRead::Definedness {
                crate::path_facts::suspend(|| uncomputed_refusal(definition, &term))?
            } else {
                uncomputed_refusal(definition, &term)?
            };
            if let Some(reason) = refusal
                && (read == CarriedRead::Value || !uncomputed_ceil_holds(&term, &reason))
            {
                let TermKind::Application { symbol, .. } = term.kind() else {
                    unreachable!("only a hooked application is refused");
                };
                let hook = symbol
                    .attributes
                    .hook
                    .as_deref()
                    .expect("a hooked application");
                crate::path_facts::note_unevaluated_hook(hook, &reason, false);
                return Err(SimplificationError::UnsupportedHook {
                    hook: hook.to_owned(),
                    reason,
                    term: term.clone(),
                }
                .into());
            }
            // An `evaluated` child is skipped as its parent is: a collection's are passed over
            // through its trees' summaries. Every application is strict, so a child of a term
            // read for its definedness is read for its definedness too.
            pending.extend(
                crate::term::children_lacking(term.kind(), crate::term::Flag::Evaluated)
                    .into_iter()
                    .map(|child| (child.clone(), read)),
            );
        }
        Ok(())
    };
    scan().layered()
}

/// Push the terms `predicate` carries onto `pending`, with what the predicate reads of each
/// ([`refuse_uncomputed_applications`]): every term for its value, except two read for their
/// definedness alone: the term of a `\ceil` that is itself an application whose `\ceil` holds
/// wherever its arguments are defined (one above a result size bound, one of a `total` symbol,
/// or a hook the evaluator defines there), and the subject of a deferred atom.
fn push_predicate_terms(
    definition: &BackendDefinition,
    predicate: &Predicate,
    pending: &mut Vec<(Term, CarriedRead)>,
) -> SimplifyResult<()> {
    match predicate {
        Predicate::Ceil(term) => {
            let total = match term.kind() {
                TermKind::Application {
                    symbol,
                    sort_arguments,
                    ..
                } if symbol.attributes.is_computed()
                    && symbol
                        .attributes
                        .has_one_value_at(crate::term::OneValue::Exactly, sort_arguments) =>
                {
                    symbol.note_definedness_trusted();
                    true
                }
                _ => false,
            };
            if !total
                && crate::builtin::evaluated_definedness(definition, term)?
                    .map_err(SimplificationError::of_builtin)?
                    != HookDefinedness::Defined
            {
                pending.push((term.clone(), CarriedRead::Value));
            } else {
                // The application's own `\ceil` holds where its arguments are defined, and every
                // application is strict: the `\ceil` still reads its arguments' definedness.
                pending.push((term.clone(), CarriedRead::Definedness));
            }
        }
        Predicate::Not(inner) | Predicate::Exists(_, inner) | Predicate::Forall(_, inner) => {
            push_predicate_terms(definition, inner, pending)?;
        }
        Predicate::And(inner) | Predicate::Or(inner) => {
            for predicate in inner.iter() {
                push_predicate_terms(definition, predicate, pending)?;
            }
        }
        Predicate::Implies(left, right) | Predicate::Iff(left, right) => {
            push_predicate_terms(definition, left, pending)?;
            push_predicate_terms(definition, right, pending)?;
        }
        // A deferred atom states only the definedness of an operand that is not evaluated: no
        // value of any part of it is used, but its truth rests on the `\ceil` of every
        // application in it.
        Predicate::Defined(term) => pending.push((term.clone(), CarriedRead::Definedness)),
        Predicate::True
        | Predicate::False
        | Predicate::Term(_)
        | Predicate::Equals(..)
        | Predicate::Floor(_)
        | Predicate::In(..)
        | Predicate::Absent(_) => {
            predicate.visit_terms(&mut |term| pending.push((term.clone(), CarriedRead::Value)));
        }
    }
    Ok(())
}

/// Push the immediate subterms of `term` onto `pending`.
fn push_children(term: &Term, pending: &mut Vec<Term>) {
    match term.kind() {
        TermKind::Application { arguments, .. } => pending.extend(arguments.iter().cloned()),
        TermKind::And(left, right) => pending.extend([left.clone(), right.clone()]),
        TermKind::Injection { term, .. } => pending.push(term.clone()),
        TermKind::Map { entries, rest, .. } => {
            for (key, value) in entries {
                pending.extend([key.clone(), value.clone()]);
            }
            pending.extend(rest.iter().cloned());
        }
        TermKind::List { heads, rest, .. } => {
            pending.extend(heads.iter().cloned());
            if let Some((middle, tails)) = rest {
                pending.push(middle.clone());
                pending.extend(tails.iter().cloned());
            }
        }
        TermKind::Set { elements, rest, .. } => {
            pending.extend(elements.iter().cloned());
            pending.extend(rest.iter().cloned());
        }
        TermKind::DomainValue { .. } | TermKind::Variable(_) => {}
    }
}

/// Conjoin the constraints `C` a term simplification `t = C /\ t'` carried to the predicate
/// `p[t']` built from its rewritten term. The result equals `p[t]` only when `p` is strict in
/// that operand (`p[\bottom]` is `\bottom`), so that `p[C /\ t']` is `C /\ p[t']`: the `Term`,
/// `\ceil`, and `\in` arms of `simplify_predicate_with_budget` are strict and call this
/// unconditionally; the `\equals` arm calls it only for a side whose other side is provably
/// defined (`term_is_provably_defined`), and the `\floor` arm never does.
fn with_simplification_constraints(
    mut constraints: Vec<Predicate>,
    predicate: Predicate,
) -> Predicate {
    if constraints.is_empty() {
        predicate
    } else {
        constraints.push(predicate);
        Predicate::And(constraints.into())
    }
}

/// Rewrite `\ceil(t)` by the first ceil equation that applies, in priority order; `None` when
/// none does. The diagnostics of the indeterminate attempts are held in `indeterminate`, which
/// the caller commits if the predicate is kept.
#[allow(clippy::too_many_arguments)]
fn apply_ceil_theory(
    definition: &BackendDefinition,
    predicate: &Predicate,
    known_predicates: &[Predicate],
    options: SimplificationOptions,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
    indeterminate: &mut IndeterminateAttempts,
) -> SimplifyResult<Option<Predicate>> {
    let Predicate::Ceil(term) = predicate else {
        return Ok(None);
    };
    // A symbolic power whose ceil equations are k-rust's own alone, at an exponent that may be
    // negative: its `\ceil` is what every reading gives, whose open part the deferred atom's arm
    // decides with the path condition (`definedness::power_domain_in_every_reading`,
    // `defined_arm`). A ground power goes on to the ceil equations, read where the scope takes
    // the point's reading (`builtin::ceil_equation_may_state`), as `open_region` leaves it.
    if let Some(domain) = crate::definedness::power_domain_in_every_reading(definition, term) {
        return Ok(Some(Predicate::And(domain.into())));
    }
    let groups = applicable_groups(definition.ceil_theory(), &term_index(term));
    // The scan stops at the group that applies or blocks: the ceil equations it never tries
    // are offered (`crate::coverage::Selection`).
    let selection = Selection::new(
        by_priority(&groups),
        every,
        scan::equation_probe(definition, term),
    );
    for (_, rules) in selection.groups() {
        match scan_group(rules, indeterminate, |rule| {
            // A withheld ceil claim (`definedness::ceil_claim_gate`: a claim at an unhooked head,
            // or at a hooked head no row decides) is no sentence of the theory: it does not apply,
            // and the rows below are read as without it. It is set aside before anything of it is
            // read, so a literal it holds opens no point (kk:t217-simp-ens). A validated claim
            // applies as an axiom does, where the scope takes what its induction rests on
            // (`CeilClaimGate::withheld_in_scope`).
            if crate::definedness::ceil_claim_gate(definition, rule).withheld_in_scope() {
                return Ok(EquationAttempt::NotApplicable(()));
            }
            // A ceil equation holding an out-of-range machine-integer literal
            // (`crate::literal::answer_where`): refuted by its left-hand side as any other, taken
            // with the reading `residue` in a default-mode run, `open(mint-literal-out-of-range)`
            // in a strict one, undecided in work no run answers with.
            // A refuted one goes on to its attempt, whose match fails as written.
            match crate::literal::answer_where(definition, rule, term, || None) {
                None
                | Some(crate::literal::Attempt::Read | crate::literal::Attempt::Refuted(_)) => {}
                Some(crate::literal::Attempt::Withheld) => {
                    crate::coverage::note_tie_matched(&rule.attributes.unique_id);
                    return Ok(EquationAttempt::Indeterminate(
                        ConditionIndeterminacy::ImplicationIndeterminate,
                    ));
                }
                Some(crate::literal::Attempt::Open) => {
                    crate::coverage::note_tie_matched(&rule.attributes.unique_id);
                    return Err(crate::literal::open_point_failure(term).into());
                }
            }
            // k-rust's own ceil equation of a power beside a definition's own: read only where
            // the scope takes its reading (`builtin::ceil_equation_may_state`).
            if !crate::builtin::ceil_equation_may_state(definition, rule, term) {
                crate::coverage::note_tie_matched(&rule.attributes.unique_id);
                return Ok(EquationAttempt::Indeterminate(
                    ConditionIndeterminacy::ImplicationIndeterminate,
                ));
            }
            let outcome = apply_ceil_equation(
                definition,
                rule,
                term,
                known_predicates,
                options,
                active_conditions,
                solver,
            );
            if !matches!(
                outcome,
                Ok(EquationAttempt::NotApplicable(_) | EquationAttempt::Applied(_))
            ) {
                crate::coverage::note_tie_matched(&rule.attributes.unique_id);
            }
            outcome
        })? {
            GroupScan::Applied(result) => return Ok(Some(result)),
            GroupScan::Blocked { .. } => return Ok(None),
            GroupScan::NotCacheable | GroupScan::Unused | GroupScan::NotApplicable => {}
        }
    }
    // No ceil equation states it: a backend hook's row does (`builtin::HOST_HOOK_DOMAINS`), each
    // application at defined arguments, which `ceil_term` states beside it. A row that states the
    // whole domain is an equivalence, so the `\ceil` is its condition
    // (`definedness::exact_hook_domain`, the walk's form). A row that states part of it is read one
    // way only: where the known predicates imply its condition the application has a value, and
    // elsewhere the `\ceil` stays as it is, never replaced by a condition that is only sufficient.
    if let Some(condition) = crate::definedness::exact_hook_domain(definition, term) {
        return Ok(Some(match condition.len() {
            0 => Predicate::True,
            1 => condition.into_iter().next().expect("one condition"),
            _ => Predicate::And(condition.into()),
        }));
    }
    if let Some(crate::builtin::TableDomain::Includes(condition)) =
        crate::builtin::host_hook_domain(definition, term)
        && condition.iter().all(|atom| {
            known_predicates.contains(atom)
                || crate::confluence::conditions::implied_by_integers(
                    definition,
                    known_predicates,
                    atom,
                )
        })
    {
        return Ok(Some(Predicate::True));
    }
    Ok(None)
}

fn apply_ceil_equation(
    definition: &BackendDefinition,
    rule: &RewriteRule,
    term: &Term,
    known_predicates: &[Predicate],
    options: SimplificationOptions,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
) -> SimplifyResult<EquationAttempt<Predicate, ()>> {
    let (rule, instances) = equation_instances(definition, rule, term, known_predicates);
    let instances = match instances {
        EquationInstances::NotMatched(_) => return Ok(EquationAttempt::NotApplicable(())),
        EquationInstances::Undecided | EquationInstances::LiteralCandidate(_) => {
            // The matching is undecided: the equation competed here (`crate::coverage`).
            crate::coverage::note_offered(&rule.attributes.unique_id);
            return Ok(EquationAttempt::Indeterminate(
                ConditionIndeterminacy::ImplicationIndeterminate,
            ));
        }
        EquationInstances::Matched(instances) => instances,
    };
    // The left-hand side matched: whatever the attempt then decides, the equation competed at
    // this subject (`crate::coverage`).
    crate::coverage::note_offered(&rule.attributes.unique_id);
    scan_instances(instances, |instance| {
        instance.attempt(|substitution| {
            apply_ceil_equation_instance(
                definition,
                &rule,
                term,
                substitution,
                known_predicates,
                options,
                active_conditions,
                solver,
            )
        })
    })
}

/// Apply the instance of the ceil equation `rule` under `substitution`, one matching of its
/// left-hand side against `term` that the evaluator may use ([`Instance::Usable`]).
#[allow(clippy::too_many_arguments)]
fn apply_ceil_equation_instance(
    definition: &BackendDefinition,
    rule: &RewriteRule,
    term: &Term,
    substitution: Substitution,
    known_predicates: &[Predicate],
    options: SimplificationOptions,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
) -> SimplifyResult<EquationAttempt<Predicate, ()>> {
    // A ceil claim at a hooked symbol is used only at an instance binding each set variable to
    // at most one element (`definedness::check_ceil_claim_instance`), and the instance is
    // recorded where it applies. An instance not admitted is not applied, as a withheld claim is
    // not: the `\ceil` is then the row's (`builtin::HOST_HOOK_DOMAINS`, read after the scan) or
    // stays as it is. Blocking the group instead would skip a decision the row makes.
    let claim = crate::definedness::check_ceil_claim_instance(rule, &substitution);
    if matches!(claim, crate::definedness::ClaimInstanceCheck::NotAdmitted) {
        return Ok(EquationAttempt::NotApplicable(()));
    }
    let consumed = ConsumedDefinedness::of_arguments(definition, &rule.lhs, term)
        .map_err(SimplificationError::from)?;
    let instance = EquationInstance::new(definition, &rule.requires, substitution, consumed)
        .map_err(SimplificationError::from)?;
    let verdict = evaluate_equation_condition(
        definition,
        &rule.attributes,
        &rule.computed_attributes.unbound_result_variables,
        &rule.computed_attributes.unbound_variables,
        Some(term),
        instance,
        GuardSite::written(&rule.requires),
        known_predicates,
        options,
        active_conditions,
        solver,
    )?;
    let matched = match requires_reading_verdict(rule, term, verdict)? {
        EquationCondition::Satisfied(matched) => matched,
        EquationCondition::Refuted => return Ok(EquationAttempt::NotApplicable(())),
        EquationCondition::Indeterminate(reason) => {
            return Ok(EquationAttempt::Indeterminate(reason));
        }
    };

    let RuleRhs::Predicates(rhs) = &rule.rhs else {
        return Ok(EquationAttempt::NotApplicable(()));
    };
    // The subject `\ceil(f(t))` is strict in every term `t` bound to an element variable:
    // `\ceil(\bottom)` is `\bottom`. So `\ceil(f(t)) = \ceil(t) /\ q[t]` under the equation
    // `\ceil(f(X)) = q[X]`, an open obligation is conjoined to the result and a refuted one
    // makes the subject `\bottom`.
    let defined = match decide_equation_bindings(
        definition,
        &rule.attributes,
        Some(term),
        matched,
        known_predicates,
        options,
        active_conditions,
        solver,
    )? {
        DecidedEquation::Defined(defined) => defined,
        DecidedEquation::Refuted(_) => {
            claim.note();
            crate::coverage::note_applied(&rule.attributes.unique_id);
            return Ok(EquationAttempt::Applied(Predicate::False));
        }
    };
    claim.note();
    crate::coverage::note_applied(&rule.attributes.unique_id);
    Ok(EquationAttempt::Applied(normalize_predicate(
        Predicate::And(defined.into_result(rhs).into()),
    )))
}

/// A predicate as its author wrote it, beside the definedness conjuncts that hoisting stated
/// (`definedness::condition_definedness`).
///
/// Hoisting conjoins to an atom `a` the obligations of the operand it asserts equal to a value
/// defined under the known predicates, `\ceil(b) /\ a`, which equals `a` wherever the known
/// predicates hold, because `a` is empty wherever `b` is (`definedness::atom_definedness`). A
/// predicate equation `P = Q` states that `P` and `Q` are equal predicates, and is applied to a
/// subject only where the known predicates hold, so its left-hand side is matched against the
/// atoms without those conjuncts. Each definedness conjunct that an atom of the same conjunction
/// implies is set aside, whether hoisting stated it or the author wrote it:
/// - in a conjunction, it is removed, and it is a conjunct of the whole conjunction;
/// - in a disjunction, each disjunct equals its own written form, and the conjuncts set aside
///   from every disjunct are conjuncts of the whole disjunction;
/// - below a negation, an implication, an equivalence or a quantifier, the operand equals its
///   written form, and nothing set aside there is a conjunct of the whole.
///
/// Only a conjunct that is not itself such an atom is set aside (a `\ceil`, a deferred
/// definedness atom, a membership, an absence or a negation), so no two conjuncts are set aside
/// for implying each other.
struct WrittenPredicate {
    /// The written form, equal to the subject as a predicate.
    predicate: Predicate,
    /// The conjuncts set aside that are conjuncts of the whole subject: the subject is their
    /// conjunction with `predicate`.
    set_aside: Vec<Predicate>,
}

/// The written form of `predicate` ([`WrittenPredicate`]), or `None` when nothing is set aside or
/// the definition has no predicate equation of its top connective.
///
/// An equation's left-hand side is matched only as deep as its connectives reach, so the walk
/// stops at the depth of the deepest left-hand side of the predicate's top connective: below it a
/// conjunct set aside could change no match. Each sub-predicate the simplifier visits is thus
/// walked to a depth bounded by the definition's equations, not to its own height.
fn written_predicate(
    definition: &BackendDefinition,
    predicate: &Predicate,
    known: &[Predicate],
) -> Result<Option<WrittenPredicate>, DeferredOutcome> {
    let Some(theory) = definition.predicate_equations_for(predicate) else {
        return Ok(None);
    };
    let depth = theory
        .values()
        .flatten()
        .map(|rule| connective_depth(&rule.lhs))
        .max()
        .unwrap_or(0);
    Ok(
        set_aside_definedness(definition, predicate, known, depth)?.map(
            |(predicate, set_aside)| WrittenPredicate {
                predicate,
                set_aside,
            },
        ),
    )
}

/// The written form of a predicate equation's left-hand side ([`WrittenPredicate`]), with no known
/// predicates, against which subjects are matched in their own written form.
///
/// A conjunct set aside from the left-hand side `P` is implied by the written form `W`, so `P`,
/// which is `W` conjoined with what was set aside on the whole of it, is `W`: the equation
/// `W = Q` is the equation `P = Q`. Unchanged when a definedness question has no answer.
pub(crate) fn written_lemma_left_side(definition: &BackendDefinition, lhs: Predicate) -> Predicate {
    match set_aside_definedness(definition, &lhs, &[], usize::MAX) {
        Ok(Some((written, _implied))) => written,
        Ok(None) | Err(_) => lhs,
    }
}

/// The number of predicate nodes on the longest path from the root of `predicate` to an atom.
fn connective_depth(predicate: &Predicate) -> usize {
    1 + match predicate {
        Predicate::And(inner) | Predicate::Or(inner) => {
            inner.iter().map(connective_depth).max().unwrap_or(0)
        }
        Predicate::Not(inner) | Predicate::Exists(_, inner) | Predicate::Forall(_, inner) => {
            connective_depth(inner)
        }
        Predicate::Implies(left, right) | Predicate::Iff(left, right) => {
            connective_depth(left).max(connective_depth(right))
        }
        Predicate::True
        | Predicate::False
        | Predicate::Term(_)
        | Predicate::Equals(..)
        | Predicate::Ceil(_)
        | Predicate::Defined(_)
        | Predicate::Floor(_)
        | Predicate::In(..)
        | Predicate::Absent(_) => 0,
    }
}

/// The written form of `predicate` and the conjuncts set aside on the whole of it
/// ([`WrittenPredicate`]), walking `depth` predicate nodes deep, with the atoms decided under
/// `known` (below a quantifier, only those that do not mention its variable); `None` when nothing
/// is set aside.
fn set_aside_definedness(
    definition: &BackendDefinition,
    predicate: &Predicate,
    known: &[Predicate],
    depth: usize,
) -> Result<Option<(Predicate, Vec<Predicate>)>, DeferredOutcome> {
    if depth == 0 {
        return Ok(None);
    }
    let below = depth - 1;
    let operand = |inner: &Predicate| -> Result<Option<Arc<Predicate>>, DeferredOutcome> {
        Ok(set_aside_definedness(definition, inner, known, below)?
            .map(|(written, _)| Arc::new(written)))
    };
    let under_binder = |variable: &Variable,
                        inner: &Predicate|
     -> Result<Option<Arc<Predicate>>, DeferredOutcome> {
        let holds = |fact: &Predicate| !mentions_free(fact, variable);
        if known.iter().all(holds) {
            return operand(inner);
        }
        let unshadowed = known
            .iter()
            .filter(|fact| holds(fact))
            .cloned()
            .collect::<Vec<_>>();
        Ok(
            set_aside_definedness(definition, inner, &unshadowed, below)?
                .map(|(written, _)| Arc::new(written)),
        )
    };
    Ok(match predicate {
        Predicate::And(conjuncts) => {
            let candidate = |conjunct: &Predicate| {
                matches!(
                    conjunct,
                    Predicate::Ceil(_)
                        | Predicate::Defined(_)
                        | Predicate::In(..)
                        | Predicate::Absent(_)
                        | Predicate::Not(_)
                )
            };
            let mut implied = Vec::new();
            if conjuncts.iter().any(candidate) {
                for conjunct in conjuncts.iter() {
                    implied.extend(crate::definedness::atom_definedness(
                        definition, conjunct, known,
                    )?);
                }
            }
            let mut changed = false;
            let mut kept = Vec::with_capacity(conjuncts.len());
            let mut set_aside: Vec<Predicate> = Vec::new();
            for conjunct in conjuncts.iter() {
                if candidate(conjunct) && implied.contains(conjunct) {
                    changed = true;
                    if !set_aside.contains(conjunct) {
                        set_aside.push(conjunct.clone());
                    }
                    continue;
                }
                match set_aside_definedness(definition, conjunct, known, below)? {
                    Some((written, inner)) => {
                        changed = true;
                        kept.push(written);
                        for predicate in inner {
                            if !set_aside.contains(&predicate) {
                                set_aside.push(predicate);
                            }
                        }
                    }
                    None => kept.push(conjunct.clone()),
                }
            }
            if !changed {
                return Ok(None);
            }
            let written = if kept.len() == 1 {
                kept.pop().expect("one conjunct is kept")
            } else {
                Predicate::And(kept.into())
            };
            Some((written, set_aside))
        }
        Predicate::Or(disjuncts) => {
            let mut changed = false;
            let mut written = Vec::with_capacity(disjuncts.len());
            let mut common: Option<Vec<Predicate>> = None;
            for disjunct in disjuncts.iter() {
                let (disjunct, set_aside) =
                    match set_aside_definedness(definition, disjunct, known, below)? {
                        Some(parts) => {
                            changed = true;
                            parts
                        }
                        None => (disjunct.clone(), Vec::new()),
                    };
                written.push(disjunct);
                common = Some(match common {
                    None => set_aside,
                    Some(common) => common
                        .into_iter()
                        .filter(|predicate| set_aside.contains(predicate))
                        .collect(),
                });
            }
            if !changed {
                return Ok(None);
            }
            Some((Predicate::Or(written.into()), common.unwrap_or_default()))
        }
        Predicate::Not(inner) => operand(inner)?.map(|inner| (Predicate::Not(inner), Vec::new())),
        Predicate::Implies(left, right) | Predicate::Iff(left, right) => {
            let (new_left, new_right) = (operand(left)?, operand(right)?);
            if new_left.is_none() && new_right.is_none() {
                return Ok(None);
            }
            let left = new_left.unwrap_or_else(|| left.clone());
            let right = new_right.unwrap_or_else(|| right.clone());
            Some((
                if matches!(predicate, Predicate::Implies(..)) {
                    Predicate::Implies(left, right)
                } else {
                    Predicate::Iff(left, right)
                },
                Vec::new(),
            ))
        }
        Predicate::Exists(variable, inner) => under_binder(variable, inner)?
            .map(|inner| (Predicate::Exists(variable.clone(), inner), Vec::new())),
        Predicate::Forall(variable, inner) => under_binder(variable, inner)?
            .map(|inner| (Predicate::Forall(variable.clone(), inner), Vec::new())),
        Predicate::True
        | Predicate::False
        | Predicate::Term(_)
        | Predicate::Equals(..)
        | Predicate::Ceil(_)
        | Predicate::Defined(_)
        | Predicate::Floor(_)
        | Predicate::In(..)
        | Predicate::Absent(_) => None,
    })
}

/// `result`, the rewritten written form, conjoined with the conjuncts set aside on the whole
/// subject ([`WrittenPredicate`]), except those `result` implies: `\ceil(t) /\ φ` is `φ` when `φ`
/// is `\bottom`, has `\ceil(t)` as a conjunct, or has a conjunct atom that implies it (`t = c`
/// with `c` defined, `definedness::atom_definedness`).
fn reattach_set_aside(
    definition: &BackendDefinition,
    set_aside: &[Predicate],
    result: Predicate,
) -> Result<Predicate, DeferredOutcome> {
    if set_aside.is_empty() || result == Predicate::False {
        return Ok(result);
    }
    let conjuncts = match &result {
        Predicate::And(conjuncts) => conjuncts.to_vec(),
        other => vec![other.clone()],
    };
    let mut implied = conjuncts.clone();
    for conjunct in &conjuncts {
        implied.extend(crate::definedness::atom_definedness(
            definition,
            conjunct,
            &[],
        )?);
    }
    let mut reattached = set_aside
        .iter()
        .filter(|predicate| !implied.contains(predicate))
        .cloned()
        .collect::<Vec<_>>();
    if reattached.is_empty() {
        return Ok(result);
    }
    reattached.push(result);
    Ok(normalize_predicate(Predicate::And(reattached.into())))
}

/// The first term `predicate` holds, depth first: the term an open answer at a predicate names
/// (`SimplificationError::OpenPoint`); `None` for a predicate of no term (`\top`, `\bottom`, an
/// absence).
fn predicate_subject_term(predicate: &Predicate) -> Option<&Term> {
    match predicate {
        Predicate::True | Predicate::False | Predicate::Absent(_) => None,
        Predicate::Term(term)
        | Predicate::Equals(term, _)
        | Predicate::Ceil(term)
        | Predicate::Floor(term)
        | Predicate::In(term, _)
        | Predicate::Defined(term) => Some(term),
        Predicate::Not(inner) | Predicate::Exists(_, inner) | Predicate::Forall(_, inner) => {
            predicate_subject_term(inner)
        }
        Predicate::And(parts) | Predicate::Or(parts) => {
            parts.iter().find_map(predicate_subject_term)
        }
        Predicate::Implies(left, right) | Predicate::Iff(left, right) => {
            predicate_subject_term(left).or_else(|| predicate_subject_term(right))
        }
    }
}

/// Rewrite `predicate` by the first predicate equation that applies, in priority order; `None`
/// when none does. The diagnostics of the indeterminate attempts are held in `indeterminate`,
/// which the caller commits if the predicate is kept.
#[allow(clippy::too_many_arguments)]
fn apply_predicate_theory(
    definition: &BackendDefinition,
    predicate: &Predicate,
    known_predicates: &[Predicate],
    options: SimplificationOptions,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
    indeterminate: &mut IndeterminateAttempts,
) -> SimplifyResult<Option<Predicate>> {
    // An equation of another top connective does not match `predicate`, so only the equations
    // of its own are tried; each priority group keeps its order, and an equation that does not
    // match adds nothing to a group's scan.
    let Some(theory) = definition.predicate_equations_for(predicate) else {
        return Ok(None);
    };
    // The scan stops at the group that applies or blocks: the predicate equations it never
    // tries are offered (`crate::coverage::Selection`).
    let selection = Selection::new(
        by_priority(theory),
        every,
        predicate_equation_probe(definition, predicate, known_predicates),
    );
    for (_, rules) in selection.groups() {
        match scan_group(rules, indeterminate, |rule| {
            // A predicate equation holding an out-of-range machine-integer literal
            // (`crate::literal`): taken with the reading `residue` in a default-mode run. A
            // strict run stops at every attempt, taking no reading of it, since
            // whether it applies, and what it rewrites the predicate to, may differ between the
            // readings; a path whose condition kept the predicate as written could otherwise
            // reach a leaf only another reading excludes. (No generalized match of a predicate
            // equation's left-hand side is made, so this over-approximates: an attempt whose
            // left-hand side matches under no reading stops too.) Every evaluation
            // outside a run leaves it undecided, the predicate staying as written.
            match crate::literal::answer(&rule.open_literals) {
                None | Some(crate::open_point::Answer::Read) => {}
                Some(crate::open_point::Answer::Open) => {
                    crate::coverage::note_tie_matched(&rule.attributes.unique_id);
                    if let Some(term) = predicate_subject_term(predicate) {
                        return Err(crate::literal::open_point_failure(term).into());
                    }
                    return Ok(EquationAttempt::Indeterminate(
                        ConditionIndeterminacy::ImplicationIndeterminate,
                    ));
                }
                Some(crate::open_point::Answer::Withhold) => {
                    crate::coverage::note_tie_matched(&rule.attributes.unique_id);
                    return Ok(EquationAttempt::Indeterminate(
                        ConditionIndeterminacy::ImplicationIndeterminate,
                    ));
                }
            }
            let outcome = apply_predicate_equation(
                definition,
                rule,
                predicate,
                known_predicates,
                options,
                active_conditions,
                solver,
            );
            if !matches!(
                outcome,
                Ok(EquationAttempt::NotApplicable(_) | EquationAttempt::Applied(_))
            ) {
                crate::coverage::note_tie_matched(&rule.attributes.unique_id);
            }
            outcome
        })? {
            GroupScan::Applied(result) => return Ok(Some(result)),
            GroupScan::Blocked { .. } => return Ok(None),
            GroupScan::NotCacheable | GroupScan::Unused | GroupScan::NotApplicable => {}
        }
    }
    Ok(None)
}

/// The probe of a predicate equation the predicate scan selected for `predicate` and never tried
/// (`crate::coverage::Selection`): whether its left-hand side matches `predicate` or its matching
/// is undecided, renamed apart from the predicate and the path where their names can meet, as an
/// attempt matches it ([`apply_predicate_equation`]).
fn predicate_equation_probe<'a>(
    definition: &'a BackendDefinition,
    predicate: &'a Predicate,
    known_predicates: &'a [Predicate],
) -> impl FnMut(&PredicateRewriteRule) -> bool + 'a {
    move |rule| {
        let matched = match match_predicate(definition, &rule.lhs, predicate) {
            PredicateMatch::Failed => return false,
            matched => match rename_predicate_rule_apart(rule, predicate, known_predicates) {
                Some((renamed, _)) => match_predicate(definition, &renamed.lhs, predicate),
                None => matched,
            },
        };
        !matches!(matched, PredicateMatch::Failed)
    }
}

fn apply_predicate_equation(
    definition: &BackendDefinition,
    rule: &PredicateRewriteRule,
    predicate: &Predicate,
    known_predicates: &[Predicate],
    options: SimplificationOptions,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
) -> SimplifyResult<EquationAttempt<Predicate, ()>> {
    debug_assert!(
        same_connective(&rule.lhs, predicate),
        "only an equation of the predicate's top connective is tried"
    );
    // The equation is matched as loaded, and renamed apart from the subject and the path only
    // when its names can matter. Matching binds the equation's variables to the subject's terms,
    // which it never substitutes into, so the names of the equation's variables decide nothing
    // where the subject has no variable of the same name: a match that fails without meeting a
    // shared name (`PredicateMatch::Failed`) fails renamed too, as the renamed problem has the
    // same pairs up to the renaming and possibly more. Otherwise the
    // clash is checked, once per equation that matched or could, not per equation tried, and on
    // one the attempt is made renamed (`rename_predicate_rule_apart`), as before; the renaming
    // also keeps the variables the left-hand side does not bind apart from the path, which
    // matching does not read.
    let matched = match_predicate(definition, &rule.lhs, predicate);
    if !matches!(matched, PredicateMatch::Failed)
        && let Some((renamed, _)) = rename_predicate_rule_apart(rule, predicate, known_predicates)
    {
        return apply_predicate_equation(
            definition,
            &renamed,
            predicate,
            known_predicates,
            options,
            active_conditions,
            solver,
        );
    }
    let substitution = match matched {
        PredicateMatch::Failed => return Ok(EquationAttempt::NotApplicable(())),
        // A shared name the renaming did not remove, or a question matching does not answer:
        // neither refutes the equation.
        PredicateMatch::SharedNames | PredicateMatch::Indeterminate => {
            // The matching is undecided: the equation competed here (`crate::coverage`).
            crate::coverage::note_offered(&rule.attributes.unique_id);
            return Ok(EquationAttempt::Indeterminate(
                ConditionIndeterminacy::ImplicationIndeterminate,
            ));
        }
        PredicateMatch::Success(substitution) => substitution,
    };
    // The left-hand side matched: whatever the attempt then decides, the equation competed at
    // this predicate (`crate::coverage`).
    crate::coverage::note_offered(&rule.attributes.unique_id);
    if binds_element_variable_to_set_pattern(&substitution) {
        return Ok(EquationAttempt::Indeterminate(
            ConditionIndeterminacy::NonFunctionalBinding,
        ));
    }
    // The predicate's term operands are consumed by its connectives: the instance exists only
    // where each operand is defined (`ConsumedDefinedness`). An operand's obligation that no
    // bound term already states is used, when open or refuted, only where the predicate is
    // strict in that operand, as a bound term's is below; one under a quantifier of the
    // left-hand side may mention the bound variable, so it cannot be stated outside it.
    let Some(consumed) = PredicateOperands::of(
        definition,
        &rule.lhs,
        predicate,
        &substitution,
        known_predicates,
    ) else {
        return Ok(EquationAttempt::Indeterminate(
            ConditionIndeterminacy::ImplicationIndeterminate,
        ));
    };
    let consumed_strict = consumed.strict;
    let deferred = consumed.deferred;
    let instance = EquationInstance::new(
        definition,
        &rule.requires,
        substitution,
        ConsumedDefinedness::stated(consumed.obligations, deferred.clone()),
    )
    .map_err(SimplificationError::from)?;
    let verdict = evaluate_equation_condition(
        definition,
        &rule.attributes,
        &rule.unbound_result_variables,
        &rule.variables.unbound,
        first_predicate_term(predicate),
        instance,
        GuardSite::written(&rule.requires),
        known_predicates,
        options,
        active_conditions,
        solver,
    )?;
    // The `requires` is the condition slot a term equation's is, and its verdict rests on the
    // rows it reads alike: where it holds, and, for an encoding in a position that is not
    // positive, where it is refuted, which lets a lower-priority equation apply
    // ([`reads_verdict`]).
    // Where it holds, the instance is what the axiom states only under the readings it rests on,
    // asked as a term equation's application asks them ([`axiom_readings_verdict`]).
    let verdict = reads_verdict(
        rule.requires_reads,
        first_predicate_term(predicate),
        verdict,
    )?;
    let matched =
        match axiom_readings_verdict(&rule.attributes, first_predicate_term(predicate), verdict)? {
            EquationCondition::Satisfied(matched) => matched,
            EquationCondition::Refuted => return Ok(EquationAttempt::NotApplicable(())),
            EquationCondition::Indeterminate(reason) => {
                return Ok(EquationAttempt::Indeterminate(reason));
            }
        };
    // The equation `p[X] = q[X] requires R[X]` is an axiom over every element `X`, and the
    // subject `p[t]` equals `\ceil(t) /\ q[t]` only when `p` is strict in `X`, that is
    // `p[\bottom]` is `\bottom`: a functional `t` is either empty, where the strict `p[t]` and
    // `\ceil(t)` are both `\bottom`, or one element, where the axiom applies. A predicate is
    // not strict in general: `\equals(\bottom, \bottom)`, `\floor(\bottom)`, and
    // `\not(\bottom)` are `\top`, so `{f(X) #Equals g(X)} = \top` on `{f(t) #Equals g(t)}`
    // with `t` empty has the subject `\top` where the conjoined form would be `\bottom`. An
    // open or refuted obligation is therefore used only when `p` is strict in every element
    // variable whose binding raised it (`strict_variables`); otherwise the attempt stays
    // indeterminate on an open obligation and does not apply on a refuted one.
    let obligated = obligated_variables(
        definition,
        matched.substitution(),
        matched.bindings().as_known(),
        &deferred,
    );
    match decide_equation_bindings(
        definition,
        &rule.attributes,
        first_predicate_term(predicate),
        matched,
        known_predicates,
        options,
        active_conditions,
        solver,
    )? {
        DecidedEquation::Defined(defined) => {
            if !defined.is_discharged() {
                let strict = strict_variables(
                    definition,
                    &rule.lhs,
                    defined.substitution(),
                    known_predicates,
                );
                if !obligated.is_subset(&strict) || !consumed_strict {
                    return Ok(EquationAttempt::Indeterminate(
                        ConditionIndeterminacy::ImplicationIndeterminate,
                    ));
                }
            }
            crate::coverage::note_applied(&rule.attributes.unique_id);
            Ok(EquationAttempt::Applied(normalize_predicate(
                Predicate::And(defined.into_result(&rule.rhs).into()),
            )))
        }
        DecidedEquation::Refuted(substitution) => {
            let strict = strict_variables(definition, &rule.lhs, &substitution, known_predicates);
            if !obligated.is_subset(&strict) || !consumed_strict {
                return Ok(EquationAttempt::NotApplicable(()));
            }
            crate::coverage::note_applied(&rule.attributes.unique_id);
            Ok(EquationAttempt::Applied(Predicate::False))
        }
    }
}

/// What a predicate equation's left-hand side consumes of its subject's term operands
/// ([`ConsumedDefinedness`]): the obligations of each operand that the match does not bind whole
/// to a variable, minus those of the terms it binds and those the path states, whether the
/// left-hand side is strict in every operand that has such an obligation, and the variables the
/// match binds only inside an operand of a conditional that is not evaluated, whose bound terms
/// state their definedness as deferred atoms ([`DeferredVariables`]).
struct PredicateOperands {
    obligations: Vec<Predicate>,
    strict: bool,
    deferred: DeferredVariables,
}

impl PredicateOperands {
    /// `None` when an operand under a quantifier of `pattern` has an obligation, which may
    /// mention the quantified variable.
    fn of(
        definition: &BackendDefinition,
        pattern: &Predicate,
        subject: &Predicate,
        substitution: &Substitution,
        known_predicates: &[Predicate],
    ) -> Option<Self> {
        let mut operands = Vec::new();
        collect_predicate_operands(
            definition,
            pattern,
            subject,
            Operand::STRICT,
            known_predicates,
            &mut operands,
        );
        // The reading of each binding is the one `EquationInstance::new` states it by, so that
        // an operand's obligation a bound term already states is recognised below.
        let deferred = DeferredVariables::of(
            definition,
            operands
                .iter()
                .map(|(pattern, subject, _)| (*pattern, *subject)),
        );
        let mut bound = Vec::new();
        for (variable, value) in substitution {
            if variable.kind == VariableKind::Element && !value.ceil_free() {
                bound.extend(
                    deferred
                        .binding_definedness(definition, variable, value)
                        .ok()?,
                );
            }
        }
        let mut consumed = Self {
            obligations: Vec::new(),
            strict: true,
            deferred,
        };
        for (pattern, subject, operand) in operands {
            // A variable binds its operand whole: an element variable's binding obligation is
            // the operand's own, and a set variable ranges over the undefined pattern too.
            if subject.ceil_free() || matches!(pattern.kind(), TermKind::Variable(_)) {
                continue;
            }
            // An obligation the path already states holds wherever the instance is used, so it
            // neither conditions the instance nor needs the predicate strict in its operand.
            let own = ceil_term(definition, subject)
                .ok()?
                .into_iter()
                .filter(|predicate| {
                    !bound.contains(predicate) && !known_predicates.contains(predicate)
                })
                .collect::<Vec<_>>();
            if own.is_empty() {
                continue;
            }
            if operand.quantified {
                return None;
            }
            consumed.strict &= operand.strict;
            for predicate in own {
                if !consumed.obligations.contains(&predicate) {
                    consumed.obligations.push(predicate);
                }
            }
        }
        Some(consumed)
    }
}

/// Where a term operand of a predicate stands.
#[derive(Clone, Copy)]
struct Operand {
    /// The predicate is `\bottom` wherever the operand is (`strict_variables`).
    strict: bool,
    /// The operand is under a quantifier.
    quantified: bool,
}

impl Operand {
    const STRICT: Self = Self {
        strict: true,
        quantified: false,
    };

    fn lenient(self) -> Self {
        Self {
            strict: false,
            ..self
        }
    }
}

/// The term operands of `pattern` paired with `subject`'s, which has its shape (the match
/// succeeded), with where each stands: the pairs of `collect_predicate_term_pairs`, and the
/// strictness `strict_variables` reads, per operand.
fn collect_predicate_operands<'a>(
    definition: &BackendDefinition,
    pattern: &'a Predicate,
    subject: &'a Predicate,
    at: Operand,
    known_predicates: &[Predicate],
    into: &mut Vec<(&'a Term, &'a Term, Operand)>,
) {
    let provably_defined = |term: &Term| {
        term_is_provably_defined(definition, term, |obligation| {
            known_predicates.contains(obligation)
        })
    };
    match (pattern, subject) {
        (Predicate::Ceil(left), Predicate::Ceil(right)) => into.push((left, right, at)),
        (Predicate::Term(left), Predicate::Term(right))
        | (Predicate::Floor(left), Predicate::Floor(right)) => {
            into.push((left, right, at.lenient()));
        }
        (Predicate::In(left_a, left_b), Predicate::In(right_a, right_b)) => {
            into.push((left_a, right_a, at));
            into.push((left_b, right_b, at));
        }
        (Predicate::Absent(left), Predicate::Absent(right)) => {
            into.push((left.key(), right.key(), at));
            into.push((left.rest(), right.rest(), at));
        }
        (Predicate::Equals(left_a, left_b), Predicate::Equals(right_a, right_b)) => {
            // `\equals(\bottom, r)` is `\bottom` exactly when `r` is not empty.
            let first = if provably_defined(right_b) {
                at
            } else {
                at.lenient()
            };
            let second = if provably_defined(right_a) {
                at
            } else {
                at.lenient()
            };
            into.push((left_a, right_a, first));
            into.push((left_b, right_b, second));
        }
        (Predicate::And(left), Predicate::And(right)) => {
            for (left, right) in left.iter().zip(right.iter()) {
                collect_predicate_operands(definition, left, right, at, known_predicates, into);
            }
        }
        (Predicate::Or(left), Predicate::Or(right)) => {
            // A disjunction is strict only in what every disjunct is strict in; an operand
            // stands in one disjunct.
            let at = if left.len() == 1 { at } else { at.lenient() };
            for (left, right) in left.iter().zip(right.iter()) {
                collect_predicate_operands(definition, left, right, at, known_predicates, into);
            }
        }
        (Predicate::Not(left), Predicate::Not(right)) => {
            collect_predicate_operands(
                definition,
                left,
                right,
                at.lenient(),
                known_predicates,
                into,
            );
        }
        (Predicate::Implies(left_a, left_b), Predicate::Implies(right_a, right_b))
        | (Predicate::Iff(left_a, left_b), Predicate::Iff(right_a, right_b)) => {
            for (left, right) in [(left_a, right_a), (left_b, right_b)] {
                collect_predicate_operands(
                    definition,
                    left,
                    right,
                    at.lenient(),
                    known_predicates,
                    into,
                );
            }
        }
        (Predicate::Exists(_, left), Predicate::Exists(_, right))
        | (Predicate::Forall(_, left), Predicate::Forall(_, right)) => {
            let at = Operand {
                strict: false,
                quantified: true,
            };
            collect_predicate_operands(definition, left, right, at, known_predicates, into);
        }
        _ => {}
    }
}

/// The element variables of `substitution` whose binding raised one of the obligations in
/// `definedness` (`BindingDefinedness::as_known`): those bound to a term that may be empty
/// under the path condition. Each binding is read as the instance stated it (`deferred`).
fn obligated_variables(
    definition: &BackendDefinition,
    substitution: &Substitution,
    definedness: &[Predicate],
    deferred: &DeferredVariables,
) -> BTreeSet<Variable> {
    substitution
        .iter()
        .filter(|(variable, value)| {
            variable.kind == VariableKind::Element
                && deferred
                    .binding_definedness(definition, variable, value)
                    .is_ok_and(|obligations| {
                        obligations
                            .iter()
                            .any(|obligation| definedness.contains(obligation))
                    })
        })
        .map(|(variable, _)| variable.clone())
        .collect()
}

/// The variables of a predicate-equation left-hand side `lhs` in which `lhs` is strict under
/// the match `substitution`: those `X` with `lhs[X := \bottom]` equal to `\bottom`.
///
/// The set is a conservative under-approximation. A term is strict in every variable it
/// contains (applications, injections, collections, and `\and` are strict), so `\ceil` and
/// `\in` are strict in the variables of their operands, and `\equals(l, r)` is strict in the
/// variables of `l` when the instantiated `r` is provably defined, because
/// `\equals(\bottom, r)` is `\bottom` exactly when `r` is not empty, and symmetrically. A
/// conjunction is strict in the variables of any conjunct, a disjunction in the variables of
/// every disjunct. Every other shape is taken as strict in nothing: `\not`, `\floor`, and the
/// implications are not strict, and a term used as a predicate is left out for conservatism.
fn strict_variables(
    definition: &BackendDefinition,
    lhs: &Predicate,
    substitution: &Substitution,
    known_predicates: &[Predicate],
) -> BTreeSet<Variable> {
    let provably_defined = |side: &Term| {
        term_is_provably_defined(definition, &substitute(side, substitution), |obligation| {
            known_predicates.contains(obligation)
        })
    };
    match lhs {
        Predicate::Ceil(term) | Predicate::Defined(term) => {
            term.attributes().variables.to_btree_set()
        }
        Predicate::In(left, right) => left
            .attributes()
            .variables
            .iter()
            .chain(&right.attributes().variables)
            .cloned()
            .collect(),
        // The absence of an undefined key, or from an undefined rest, is false.
        Predicate::Absent(absence) => absence
            .key()
            .attributes()
            .variables
            .iter()
            .chain(&absence.rest().attributes().variables)
            .cloned()
            .collect(),
        Predicate::Equals(left, right) => {
            let mut strict = BTreeSet::new();
            if provably_defined(right) {
                strict.extend(left.attributes().variables.iter().cloned());
            }
            if provably_defined(left) {
                strict.extend(right.attributes().variables.iter().cloned());
            }
            strict
        }
        Predicate::And(inner) => inner
            .iter()
            .flat_map(|predicate| {
                strict_variables(definition, predicate, substitution, known_predicates)
            })
            .collect(),
        Predicate::Or(inner) => {
            let mut strict = inner
                .iter()
                .map(|predicate| {
                    strict_variables(definition, predicate, substitution, known_predicates)
                })
                .collect::<Vec<_>>();
            let Some(mut intersection) = strict.pop() else {
                return BTreeSet::new();
            };
            for other in strict {
                intersection = intersection.intersection(&other).cloned().collect();
            }
            intersection
        }
        Predicate::True
        | Predicate::False
        | Predicate::Term(_)
        | Predicate::Floor(_)
        | Predicate::Not(_)
        | Predicate::Implies(..)
        | Predicate::Iff(..)
        | Predicate::Exists(..)
        | Predicate::Forall(..) => BTreeSet::new(),
    }
}

/// Whether `term` is provably defined under the path condition: every obligation `ceil_term`
/// derives for it is `known`. `ceil_term` derives nothing for a term built from constructors,
/// total symbols, domain values, and element variables. A term-level `\and` is the
/// intersection of its operands (`Y /\ Z` over two element variables is empty unless `Y = Z`);
/// `ceil_term` states it as the equality of its operands' first conjuncts
/// (`definedness::and_side`), but a term that contains one anywhere is still never provably
/// defined here.
pub(crate) fn term_is_provably_defined(
    definition: &BackendDefinition,
    term: &Term,
    known: impl Fn(&Predicate) -> bool,
) -> bool {
    !contains_term_conjunction(term)
        && ceil_term(definition, term).is_ok_and(|obligations| obligations.iter().all(known))
}

/// Whether `term` contains a term-level `\and` anywhere.
pub(crate) fn contains_term_conjunction(term: &Term) -> bool {
    match term.kind() {
        TermKind::And(..) => true,
        TermKind::Application { arguments, .. } => arguments.iter().any(contains_term_conjunction),
        TermKind::Injection { term, .. } => contains_term_conjunction(term),
        TermKind::Map { entries, rest, .. } => {
            entries.iter().any(|(key, value)| {
                contains_term_conjunction(key) || contains_term_conjunction(value)
            }) || rest.as_ref().is_some_and(contains_term_conjunction)
        }
        TermKind::List { heads, rest, .. } => {
            heads.iter().any(contains_term_conjunction)
                || rest.as_ref().is_some_and(|(middle, tails)| {
                    contains_term_conjunction(middle) || tails.iter().any(contains_term_conjunction)
                })
        }
        TermKind::Set { elements, rest, .. } => {
            elements.iter().any(contains_term_conjunction)
                || rest.as_ref().is_some_and(contains_term_conjunction)
        }
        TermKind::DomainValue { .. } | TermKind::Variable(_) => false,
    }
}

/// `term` with each term-level conjunction `t1 /\ t2` in it replaced by `t1`, and the equalities
/// `t1 = t2` of those conjunctions, innermost first; `None` when `term` holds a set variable.
///
/// A term without a set variable denotes at most one value: a variable or a domain value one,
/// an application of a constructor or a function one or none (its arguments' values, if any,
/// determine it), and a conjunction of two such terms the value they share, if they share one.
/// So `t1 /\ t2` is `t1` where `t1 = t2` and empty elsewhere. Every term constructor (an
/// application, an injection, a collection) is strict, empty where an argument is, so a term
/// `C[t1 /\ t2]` is `C[t1]` where `t1 = t2` and empty elsewhere, and `⌈C[t1 /\ t2]⌉` is
/// `⌈C[t1]⌉ /\ t1 = t2`. A conjunction nested in an operand is read first, so each equality is
/// over terms without one: a conjunction becomes its first conjunct ([`Term::first_conjunct`])
/// with its own conjunctions replaced, and its equality relates its sides' first conjuncts so
/// replaced, as `definedness::and_side` states it. A set variable may denote several values,
/// and the intersection of such a term with another is not an equality; a term that holds one
/// is not read here.
pub(crate) fn without_term_conjunctions(term: &Term) -> Option<(Term, Vec<Predicate>)> {
    // `try_map_children` keeps a term whose children are unchanged, so a subterm without a
    // conjunction is returned as it is.
    fn strip(term: &Term, equalities: &mut Vec<Predicate>) -> Term {
        match term.kind() {
            TermKind::And(left, right) => {
                let left = strip(left, equalities);
                let right = strip(right, equalities);
                equalities.push(Predicate::Equals(left.clone(), right));
                left
            }
            TermKind::Application { .. }
            | TermKind::Injection { .. }
            | TermKind::Map { .. }
            | TermKind::List { .. }
            | TermKind::Set { .. } => {
                let mapped = term.try_map_children(|child| {
                    Ok::<_, std::convert::Infallible>(strip(child, equalities))
                });
                match mapped {
                    Ok(mapped) => mapped,
                    Err(never) => match never {},
                }
            }
            TermKind::DomainValue { .. } | TermKind::Variable(_) => term.clone(),
        }
    }
    if term
        .attributes()
        .variables
        .last()
        .is_some_and(|greatest| greatest.kind == VariableKind::Set)
    {
        return None;
    }
    let mut equalities = Vec::new();
    let plain = strip(term, &mut equalities);
    Some((plain, equalities))
}

enum PredicateMatch {
    Success(Substitution),
    /// No match: the predicates' shapes differ, or their terms are refuted, whatever the names.
    Failed,
    /// The term matcher refused because a variable of the pattern and one of the subject have
    /// one name ([`UndecidedReason::SharedVariables`]). That is no refutation: renamed apart,
    /// the pattern has the same instances and may match.
    SharedNames,
    Indeterminate,
}

/// Match a predicate equation's left-hand side against a predicate.
///
/// The two predicates must have one logical shape; their terms are matched as one problem.
/// Quantifiers are matched by scope. When the pattern has one (and the shapes agree), first
/// every quantifier of either side gets its own fresh variable (`rename_binders_apart`),
/// distinct from every other variable of both sides, so a bound variable shares its name with no
/// free variable and no other binder, and an occurrence of it is exactly an occurrence under its
/// quantifier. Corresponding quantifiers relate their variables: the rule's is matched as a
/// pattern variable and must be bound to the subject's exactly, and a binding of a free rule
/// variable may not mention a subject quantifier's variable, which would move that variable out
/// of its scope. The quantifier variables' bindings are not part of the result.
fn match_predicate(
    definition: &BackendDefinition,
    pattern: &Predicate,
    subject: &Predicate,
) -> PredicateMatch {
    let mut pairs = Vec::new();
    let mut binders = Vec::new();
    // The shapes are compared first, on the predicates as written: the comparison reads no
    // name, and walks the subject only as deep as the pattern, so a pattern of another shape
    // costs nothing more. Without a quantifier in the pattern, a subject quantifier is in no
    // pair (its connective meets another of the pattern's), so nothing needs renaming.
    if !collect_predicate_term_pairs(pattern, subject, &mut pairs, &mut binders) {
        return PredicateMatch::Failed;
    }
    let renamed;
    if has_quantifier(pattern) {
        // The shapes agree, so the subject's quantifiers are those the pattern pairs with.
        let mut variables = BTreeSet::new();
        crate::rule::collect_all_variables(&[pattern.clone(), subject.clone()], &mut variables);
        let mut avoid = variables
            .into_iter()
            .map(|variable| variable.name)
            .collect::<BTreeSet<_>>();
        let mut counter = 0;
        renamed = (
            rename_binders_apart(pattern, &mut avoid, &mut counter, &mut Vec::new()),
            rename_binders_apart(subject, &mut avoid, &mut counter, &mut Vec::new()),
        );
        pairs.clear();
        binders.clear();
        let paired = collect_predicate_term_pairs(&renamed.0, &renamed.1, &mut pairs, &mut binders);
        debug_assert!(paired, "renaming binders keeps the shapes");
    }
    match match_term_pairs_in_definition(
        MatchMode::Evaluate,
        definition,
        pairs
            .into_iter()
            .map(|(pattern, subject)| (pattern.clone(), subject.clone())),
    ) {
        MatchResult::Success(mut substitution) => {
            for (pattern_bound, subject_bound) in &binders {
                match substitution.remove(*pattern_bound) {
                    None => {}
                    Some(bound) if bound == Term::variable((*subject_bound).clone()) => {}
                    Some(_) => {
                        return PredicateMatch::Failed;
                    }
                }
            }
            if substitution.values().any(|value| {
                binders
                    .iter()
                    .any(|(_, bound)| value.attributes().variables.contains(bound))
            }) {
                return PredicateMatch::Failed;
            }
            PredicateMatch::Success(substitution)
        }
        MatchResult::Failed(_) => PredicateMatch::Failed,
        MatchResult::Undecided(UndecidedReason::SharedVariables(_)) => PredicateMatch::SharedNames,
        MatchResult::Undecided(
            UndecidedReason::Subsorting(_)
            | UndecidedReason::OpenSorts(..)
            | UndecidedReason::HooklessLiteral
            | UndecidedReason::ReadingPair(_)
            | UndecidedReason::ConstructorAttribute
            | UndecidedReason::UnstatedApartness
            | UndecidedReason::RangeMapWriting(..)
            | UndecidedReason::UnstatedFact(_),
        )
        | MatchResult::Indeterminate { .. } => PredicateMatch::Indeterminate,
    }
}

/// Whether `predicate` has a quantifier.
pub(crate) fn has_quantifier(predicate: &Predicate) -> bool {
    match predicate {
        Predicate::Exists(..) | Predicate::Forall(..) => true,
        Predicate::Not(inner) => has_quantifier(inner),
        Predicate::And(inner) | Predicate::Or(inner) => inner.iter().any(has_quantifier),
        Predicate::Implies(left, right) | Predicate::Iff(left, right) => {
            has_quantifier(left) || has_quantifier(right)
        }
        Predicate::True
        | Predicate::False
        | Predicate::Term(_)
        | Predicate::Equals(..)
        | Predicate::Ceil(_)
        | Predicate::Defined(_)
        | Predicate::Floor(_)
        | Predicate::In(..)
        | Predicate::Absent(_) => false,
    }
}

/// `predicate` with each quantifier's variable renamed to `{name}!binder{counter}`, a name not
/// in `avoid` (which receives it), at the quantifier and at the occurrences it binds; `scope`
/// holds the renamings of the enclosing quantifiers, innermost last.
#[deny(
    clippy::wildcard_enum_match_arm,
    clippy::match_wildcard_for_single_variants
)]
fn rename_binders_apart(
    predicate: &Predicate,
    avoid: &mut BTreeSet<crate::term::Name>,
    counter: &mut u64,
    scope: &mut Vec<(Variable, Variable)>,
) -> Predicate {
    let term = |term: &Term, scope: &[(Variable, Variable)]| {
        if scope.is_empty() {
            return term.clone();
        }
        let renaming = scope
            .iter()
            .map(|(bound, fresh)| (bound.clone(), Term::variable(fresh.clone())))
            .collect::<Substitution>();
        substitute(term, &renaming)
    };
    let mut recurse = |inner: &Predicate, scope: &mut Vec<(Variable, Variable)>| {
        rename_binders_apart(inner, avoid, counter, scope)
    };
    measure::bump(Counter::SimplifyPredicateNodesVisited);
    match predicate {
        Predicate::True => Predicate::True,
        Predicate::False => Predicate::False,
        Predicate::Term(inner) => Predicate::Term(term(inner, scope)),
        Predicate::Ceil(inner) => Predicate::Ceil(term(inner, scope)),
        Predicate::Defined(inner) => Predicate::Defined(term(inner, scope)),
        Predicate::Floor(inner) => Predicate::Floor(term(inner, scope)),
        Predicate::Equals(left, right) => Predicate::Equals(term(left, scope), term(right, scope)),
        Predicate::In(left, right) => Predicate::In(term(left, scope), term(right, scope)),
        Predicate::Absent(absence) => absence.map_terms(|inner| term(inner, scope)),
        Predicate::Not(inner) => Predicate::Not(Arc::new(recurse(inner, scope))),
        Predicate::And(inner) => {
            Predicate::And(inner.iter().map(|inner| recurse(inner, scope)).collect())
        }
        Predicate::Or(inner) => {
            Predicate::Or(inner.iter().map(|inner| recurse(inner, scope)).collect())
        }
        Predicate::Implies(left, right) => Predicate::Implies(
            Arc::new(recurse(left, scope)),
            Arc::new(recurse(right, scope)),
        ),
        Predicate::Iff(left, right) => Predicate::Iff(
            Arc::new(recurse(left, scope)),
            Arc::new(recurse(right, scope)),
        ),
        Predicate::Exists(bound, inner) | Predicate::Forall(bound, inner) => {
            // Invariant: `counter` only grows, so at most |avoid| + 1 names are tried.
            let name = loop {
                let name = crate::term::names::with_fresh_marker(
                    &bound.name,
                    crate::term::names::FreshMarker::Binder,
                    *counter,
                );
                *counter += 1;
                if avoid.insert(name.as_str().into()) {
                    break name;
                }
            };
            let fresh = bound.with_name(name);
            // The innermost binding of a name wins: `term` collects `scope` in order, so a
            // shadowing quantifier's entry overrides an enclosing one for its body only.
            scope.push((bound.clone(), fresh.clone()));
            let body = Arc::new(rename_binders_apart(inner, avoid, counter, scope));
            scope.pop();
            if matches!(predicate, Predicate::Exists(..)) {
                Predicate::Exists(fresh, body)
            } else {
                Predicate::Forall(fresh, body)
            }
        }
    }
}

fn collect_predicate_term_pairs<'a>(
    pattern: &'a Predicate,
    subject: &'a Predicate,
    pairs: &mut Vec<(&'a Term, &'a Term)>,
    binders: &mut Vec<(&'a Variable, &'a Variable)>,
) -> bool {
    measure::bump(Counter::SimplifyPredicateNodesVisited);
    match (pattern, subject) {
        (Predicate::True, Predicate::True) | (Predicate::False, Predicate::False) => true,
        (Predicate::Term(left), Predicate::Term(right))
        | (Predicate::Ceil(left), Predicate::Ceil(right))
        | (Predicate::Floor(left), Predicate::Floor(right)) => {
            pairs.push((left, right));
            true
        }
        (Predicate::Equals(left_a, left_b), Predicate::Equals(right_a, right_b))
        | (Predicate::In(left_a, left_b), Predicate::In(right_a, right_b)) => {
            pairs.push((left_a, right_a));
            pairs.push((left_b, right_b));
            true
        }
        (Predicate::Absent(left), Predicate::Absent(right))
            if left.collection() == right.collection() =>
        {
            pairs.push((left.key(), right.key()));
            pairs.push((left.rest(), right.rest()));
            true
        }
        (Predicate::Not(left), Predicate::Not(right)) => {
            collect_predicate_term_pairs(left, right, pairs, binders)
        }
        (Predicate::And(left), Predicate::And(right))
        | (Predicate::Or(left), Predicate::Or(right))
            if left.len() == right.len() =>
        {
            left.iter()
                .zip(right.iter())
                .all(|(left, right)| collect_predicate_term_pairs(left, right, pairs, binders))
        }
        (Predicate::Implies(left_a, left_b), Predicate::Implies(right_a, right_b))
        | (Predicate::Iff(left_a, left_b), Predicate::Iff(right_a, right_b)) => {
            collect_predicate_term_pairs(left_a, right_a, pairs, binders)
                && collect_predicate_term_pairs(left_b, right_b, pairs, binders)
        }
        (Predicate::Exists(left_var, left), Predicate::Exists(right_var, right))
        | (Predicate::Forall(left_var, left), Predicate::Forall(right_var, right))
            if left_var.kind == right_var.kind && left_var.sort == right_var.sort =>
        {
            binders.push((left_var, right_var));
            collect_predicate_term_pairs(left, right, pairs, binders)
        }
        _ => false,
    }
}

/// Whether `pattern` and `subject` have one top-level connective, the first thing
/// `collect_predicate_term_pairs` requires of them.
fn same_connective(pattern: &Predicate, subject: &Predicate) -> bool {
    std::mem::discriminant(pattern) == std::mem::discriminant(subject)
}

fn first_predicate_term(predicate: &Predicate) -> Option<&Term> {
    match predicate {
        Predicate::True | Predicate::False => None,
        Predicate::Term(term)
        | Predicate::Ceil(term)
        | Predicate::Defined(term)
        | Predicate::Floor(term) => Some(term),
        Predicate::Equals(left, _) | Predicate::In(left, _) => Some(left),
        Predicate::Absent(absence) => Some(absence.key()),
        Predicate::Not(inner) | Predicate::Exists(_, inner) | Predicate::Forall(_, inner) => {
            first_predicate_term(inner)
        }
        Predicate::And(inner) | Predicate::Or(inner) => inner.iter().find_map(first_predicate_term),
        Predicate::Implies(left, right) | Predicate::Iff(left, right) => {
            first_predicate_term(left).or_else(|| first_predicate_term(right))
        }
    }
}

/// Apply symbolic BOOL and `K-EQUAL-KORE` equations directly to predicate IR.
///
/// The frontend represents K operands as singleton K sequences, while collection definedness
/// compares their underlying KItems. Lowering both to the item makes those logically identical
/// conditions share one internal representation.
///
/// Every rewrite is an equivalence, on every instance, including those where an operand is
/// undefined. Each symbol application is strict (an undefined argument makes it undefined), and
/// `\equals(t, v)` with `v` a value is false where `t` is undefined, so the input equation states
/// the definedness of `t`; the output states it too wherever its own atoms do not imply it:
///
/// - `t = true` stays the atom `t`, which means that equation: no obligation is added.
/// - `t = false` becomes `\ceil(t) /\ \not(t)`: `\not(t)` alone also holds where `t` is
///   undefined.
/// - `(a andBool b) = true` and `(a orBool b) = false` become the conjunction of the operands'
///   equations, and `notBool a = v` becomes `a = not v`; each operand's equation states its own
///   definedness, so no obligation is added.
/// - `(a andThenBool b) = true` and `(a orElseBool b) = false` become the same conjunctions,
///   `a`'s equation first. `a andThenBool b` is `true` exactly where `a` is `true` and `b` is
///   `true`: a `false` `a` gives `false`, or `\bottom` where the operand it discards is read
///   strictly, neither of which is `true`, and an undefined `a` gives `\bottom`; dually for
///   `orElseBool`. The equivalence therefore holds whatever the definedness of the discarded
///   operand, and adds no obligation. It is an equivalence of the asserted equation, not an
///   evaluation of the connective: a conjunction is simplified in order and stops at a false
///   conjunct, so `b` is simplified only under `a`'s equation and never where it is refuted.
///   `(a andThenBool b) = false` and `(a orElseBool b) = true` are left as they are: whether a
///   deciding `a` suffices there depends on the discarded operand's definedness.
/// - `(a andBool b) = false` and `(a orBool b) = true` become a disjunction of the operands'
///   equations conjoined with `\ceil(a) /\ \ceil(b)`: one disjunct holding says nothing of the
///   other operand, which the strict connective requires defined.
/// - A K or integer equality becomes the equation or disequation of its operands conjoined with
///   both operands' obligations, since `\equals(\bottom, \bottom)` is `\top`. A `KEQUAL`
///   comparison is pointwise, so this holds only where its operands denote one element each
///   enough ([`kequal_reads_one_element`]); where that rests on a reading not taken, the
///   equation is returned as it is.
///
/// Each obligation is the operand's `ceil_term`, which is empty for a `ceil_free` operand, so a
/// predicate over defined-by-construction terms keeps its plain form. Where `ceil_term` cannot
/// state the obligation (it depends on an impure application in an operand a conditional never
/// evaluates, `crate::deferred`), the equation is returned as it is. The result is a fixed point,
/// so a predicate the simplifier normalizes again gains nothing more: an obligation is added only
/// where an equation of a term with `false` (or of a connective with the value one operand
/// decides) is rewritten away, and an equation left in the result is one returned as it is.
///
/// `known` tells whether the context already states an obligation (a known fact, or a sibling
/// conjunct as it currently stands). The obligations the `t = false` rewrite and the rewrite of
/// a connective decided by one operand add are left out where known: the context conjoins them,
/// so what is left is equivalent to the equation there, and simplifying the result again under
/// the same context gains nothing. A disjunct of a connective decided by one operand never
/// restates an obligation its disjunction is conjoined with, since that conjunction holds
/// wherever the disjunct is read.
fn normalize_hooked_boolean_predicate(
    definition: &BackendDefinition,
    predicate: Predicate,
    known: &dyn Fn(&Predicate) -> bool,
) -> Predicate {
    if let Predicate::Term(term) = &predicate {
        // The Boolean `true` is a value of the definition's Booleans only where its `SortBool`
        // carries the hook `BOOL.Bool` (kk:t405-hook-attribute D).
        if !definition.reads_as(&term.sort(), DomainKind::Bool) {
            return predicate;
        }
        let normalized = normalize_hooked_boolean_predicate(
            definition,
            Predicate::Equals(term.clone(), Term::bool(true)),
            known,
        );
        return match &normalized {
            Predicate::Equals(left, right)
                if left == term && bool_value(definition, right) == Some(true) =>
            {
                Predicate::Term(term.clone())
            }
            _ => normalized,
        };
    }
    let Predicate::Equals(left, right) = predicate else {
        return predicate;
    };
    let (application, value) = if let Some(value) = bool_value(definition, &right) {
        (&left, value)
    } else if let Some(value) = bool_value(definition, &left) {
        (&right, value)
    } else {
        return Predicate::Equals(left, right);
    };
    let TermKind::Application {
        symbol, arguments, ..
    } = application.kind()
    else {
        return boolean_literal_equality(definition, application, value, known)
            .unwrap_or(Predicate::Equals(left, right));
    };
    if let Some(operator) = symbol.attributes.hook.as_deref() {
        let bool_operand = |term: &Term, value| {
            normalize_hooked_boolean_predicate(
                definition,
                Predicate::Equals(term.clone(), Term::bool(value)),
                known,
            )
        };
        // The connective's value decided by one operand's equation (`false` for a conjunction,
        // `true` for a disjunction): a disjunction of the operands' equations, which states
        // neither operand's definedness beside the one whose equation holds. Each disjunct is
        // read where both operands' obligations hold, so a disjunct's conjunct among them is
        // `\top` there and is left out: `O /\ ((O1 /\ E) \/ F)` is `O /\ (E \/ F)` when `O1` is
        // a member of `O`.
        let decided_by_one = |first: &Term, second: &Term, value| {
            let (Ok(mut obligations), Ok(second_obligations)) =
                (ceil_term(definition, first), ceil_term(definition, second))
            else {
                return None;
            };
            // On the disjunct where `first` decides the value, the strict connective still
            // requires `second` defined, which a short-circuiting reading skips there: its
            // obligations that neither the context nor `first`'s own (which both readings owe,
            // since both evaluate `first`) state are left open.
            if second_obligations
                .iter()
                .any(|obligation| !known(obligation) && !obligations.contains(obligation))
            {
                crate::path_facts::note_short_circuit_reading(
                    symbol.attributes.hook.as_deref(),
                    ReadingOutcome::Undecided,
                    second,
                );
            }
            obligations.extend(second_obligations);
            let disjunct = |term: &Term| without_conjuncts(bool_operand(term, value), &obligations);
            let disjunction = Predicate::Or(vec![disjunct(first), disjunct(second)].into());
            let mut predicates = obligations
                .iter()
                .filter(|obligation| !known(obligation))
                .cloned()
                .collect::<Vec<_>>();
            predicates.push(disjunction);
            Some(normalize_predicate(Predicate::And(predicates.into())))
        };
        match (operator, arguments.as_slice()) {
            ("BOOL.and", [first, second]) => {
                if !value {
                    return decided_by_one(first, second, value)
                        .unwrap_or(Predicate::Equals(left, right));
                }
                let operands = vec![bool_operand(first, value), bool_operand(second, value)];
                return normalize_predicate(Predicate::And(operands.into()));
            }
            ("BOOL.or", [first, second]) => {
                if value {
                    return decided_by_one(first, second, value)
                        .unwrap_or(Predicate::Equals(left, right));
                }
                let operands = vec![bool_operand(first, value), bool_operand(second, value)];
                return normalize_predicate(Predicate::And(operands.into()));
            }
            ("BOOL.andThen", [first, second]) if value => {
                let operands = vec![bool_operand(first, value), bool_operand(second, value)];
                return normalize_predicate(Predicate::And(operands.into()));
            }
            ("BOOL.orElse", [first, second]) if !value => {
                let operands = vec![bool_operand(first, value), bool_operand(second, value)];
                return normalize_predicate(Predicate::And(operands.into()));
            }
            ("BOOL.not", [operand]) => return bool_operand(operand, !value),
            ("SET.in", [element, set]) => {
                if let Some(membership) =
                    set_membership_equations(definition, element, set, value, known)
                {
                    return membership;
                }
            }
            _ => {}
        }
    }
    // The goal side rewrites the comparisons `equation_comparison` reads, of operands
    // `OperandReading::SequenceItems` reads.
    let Some((hook, equal_when_true)) = symbol
        .attributes
        .hook
        .as_deref()
        .and_then(|hook| Some((hook, equation_comparison(hook)?)))
    else {
        return boolean_literal_equality(definition, application, value, known)
            .unwrap_or(Predicate::Equals(left, right));
    };
    let negate = value != equal_when_true;
    let Some((left_operand, right_operand)) = comparison_operands(
        definition.sort_graph(),
        hook,
        arguments,
        OperandReading::SequenceItems,
    ) else {
        return Predicate::Equals(left, right);
    };
    let equality = Predicate::Equals(left_operand.clone(), right_operand.clone());
    let condition = if negate {
        Predicate::Not(Arc::new(equality))
    } else {
        equality
    };
    let (Ok(mut predicates), Ok(right_obligations)) = (
        ceil_term(definition, &left_operand),
        ceil_term(definition, &right_operand),
    ) else {
        return Predicate::Equals(left, right);
    };
    // Asked last, where the rewrite is otherwise made: a rewrite left undone for another cause
    // rests on no reading.
    if matches!(hook, "KEQUAL.eq" | "KEQUAL.ne")
        && !kequal_reads_one_element(&left_operand, &right_operand, negate)
    {
        return Predicate::Equals(left, right);
    }
    predicates.extend(right_obligations);
    predicates.push(condition);
    normalize_predicate(Predicate::And(predicates.into()))
}

/// Whether a `KEQUAL` comparison of `left` and `right` stated `true` (`negate` false) or `false`
/// (`negate` true) is the equation (the disequation) of its operands, asking the reading that
/// rests on where it does.
///
/// `==K` applies pointwise (kk:t32-keq-ite: element equality), so on operands denoting the
/// sets `A` and `B`, `A ==K B = true` holds exactly where both are nonempty and every element
/// of `A` equals every element of `B`, that is `A = B = {v}`; and `A ==K B = false` exactly
/// where both are nonempty and disjoint. The equation `\equals(A, B)` with both obligations is
/// the first wherever one operand denotes at most one element; the disequation
/// `\not(\equals(A, B))` with both obligations is the second only where both do (`{x}` and
/// `{x, y}` differ, and are not disjoint). An operand denotes at most one element where it holds
/// no constructor whose at most one value rests on kk:t400-ctor-functional's reading
/// (`Term::constructor_resting_on_one_value`) and no hookless literal, whose at most one element
/// is kk:t440-hookless-token-dv's sentence (b) (`crate::hookless`); elsewhere only under those
/// readings, asked here (`Term::at_most_one_element_read`): a default-mode scope takes them and
/// records them, a strict one stops at their point, and work in no scope leaves the comparison as
/// it is, as the hook leaves the application (`builtin::evaluate_equality`,
/// `evaluate_hookless_equality`; a8 2026-12-02 KEQUAL). The equation asks `left`'s alone where
/// both operands hold one: one operand of one element is enough there.
fn kequal_reads_one_element(left: &Term, right: &Term, negate: bool) -> bool {
    let rests = |term: &Term| {
        term.holds_hookless_literal() || term.constructor_resting_on_one_value().is_some()
    };
    if negate {
        left.at_most_one_element_read() && right.at_most_one_element_read()
    } else {
        !rests(left) || !rests(right) || left.at_most_one_element_read()
    }
}

/// Whether the Boolean `hook` denotes the equality (`Some(true)`) or the disequality
/// (`Some(false)`) of its two operands' values as `\equals` reads them, on every pair of
/// defined operands; `None` for any other hook.
///
/// A hook qualifies when it is total on its operand sort and its value on two defined operands
/// is `true` exactly when they are the same element of that sort (or exactly when they are not).
/// Then `h(a, b) = v`, for `v` a Boolean literal, states that `a` and `b` are defined (the
/// application is strict, and `\equals(\bottom, v)` is false) and that `\equals(a, b)` holds or
/// fails as `v` and the hook's polarity say, whatever `a` and `b` are, symbolic ones included:
///
/// - `INT.eq`, `INT.ne` (`==Int`, `=/=Int`): total on `Int`, and true exactly when the two
///   integers are the same (or differ). `Int`'s elements are the integers, so two defined `Int`
///   terms are `\equals` exactly when they denote the same integer.
/// - `BOOL.eq`, `BOOL.ne` (`==Bool`, `=/=Bool`): the same on `Bool`, whose elements are the two
///   truth values.
/// - `STRING.eq`, `STRING.ne` (`==String`, `=/=String`): total on `String`, and true exactly
///   when the two strings are the same sequence of characters, which is what makes two
///   `String` elements one.
/// - `KEQUAL.eq`, `KEQUAL.ne` (`==K`, `=/=K`): total on `K`, and true exactly when the two
///   operands are the same element of `K`, however they are written, which is element equality
///   and not a comparison of spellings: the settled ruling kk:t32-keq-ite
///   (krs/semantics/kore/texts/t32-keq-ite/entry.toml:12-15; its own point:
///   `(1 |-> 2) (3 |-> 4) ==K (3 |-> 4) (1 |-> 2)` is `true`). [`comparison_operands`] says
///   which operands are read, and as which terms.
///
/// Left out:
///
/// - `FLOAT.eq` (`==Float`): IEEE 754 comparison, not total, under which `-0.0 ==Float 0.0` is
///   `true` though the two are different `Float` elements, and `NaN ==Float NaN` is `false`
///   though `\equals(NaN, NaN)` holds. Neither of its values states a (dis)equality of its
///   operands.
/// - `Bytes`: K's `BYTES` module has no comparison hook of its own; two `Bytes` are compared
///   with `==K`, which the `KEQUAL` entry reads.
/// - `MINT.eq`, `MINT.ne` (`==MInt`, `=/=MInt`): excluded because the entry that would rule
///   what an `MInt{W}` domain value denotes, kk:t427-mint-literal-width
///   (krs/semantics/kore/texts/t427-mint-literal-width/entry.toml), is unsettled (:11). Its
///   reason (1) (:14) leaves open whether `MInt{W}` has an element besides the machine
///   integers of `W` bits and whether the literal sentences hold at an `MInt` sort, as the
///   ruling on hooked sorts leaves `MINT.MInt` out (kk:t405-hook-attribute,
///   krs/semantics/kore/texts/t405-hook-attribute/entry.toml:65). With no ruled denotation of
///   an `MInt` value, no (dis)equality of the operands can be read from these hooks' value.
///   They come back with the cite of kk:t427 if it settles that.
///
/// This is the one table of the hooks that state a (dis)equality of their operands: the known
/// facts read all of it (`with_stated_comparisons`), and the goal side and substitution
/// extraction read the part [`equation_comparison`] keeps.
///
/// No other hook is read.
pub(crate) fn value_comparison(hook: &str) -> Option<bool> {
    match hook {
        "INT.eq" | "BOOL.eq" | "STRING.eq" | "KEQUAL.eq" => Some(true),
        "INT.ne" | "BOOL.ne" | "STRING.ne" | "KEQUAL.ne" => Some(false),
        _ => None,
    }
}

/// [`value_comparison`] of the `INT` and `KEQUAL` comparisons, `None` for the others: the
/// comparisons that the goal side rewrites into the (dis)equation of their operands
/// (`normalize_hooked_boolean_predicate`) and that substitution extraction reads as an equation
/// (`crate::substitution`).
///
/// Reading the `BOOL` and `STRING` comparisons there too would be sound (each states the same
/// (dis)equality as the `INT` ones), but it would change what those uses produce wherever such a
/// comparison occurs, not only where a fact states one: on the goal side, the predicates the
/// simplifier hands the solver; in extraction, the state term and the substitution that a
/// rewrite step, a response, a claim's witness and an implication's carry. The known facts read
/// every comparison of the table (`with_stated_comparisons`), which only adds consequences. One
/// filter serves both uses, so a comparison is read as an equation by both or by neither.
pub(crate) fn equation_comparison(hook: &str) -> Option<bool> {
    if !matches!(hook, "INT.eq" | "INT.ne" | "KEQUAL.eq" | "KEQUAL.ne") {
        return None;
    }
    value_comparison(hook)
}

/// Which operands of a `KEQUAL` comparison [`comparison_operands`] reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum OperandReading {
    /// Only two one-item K sequences of injected items, as the injected terms: the goal side and
    /// the known facts.
    SequenceItems,
    /// Two one-item K sequences as their elements, the injected term or an item of sort `KItem`
    /// itself, and two operands neither of which is a one-item sequence as they are: substitution
    /// extraction.
    SequenceItemsOrTerms,
}

/// The operands of an application of the comparison `hook` ([`value_comparison`]) to
/// `arguments`, as the two terms whose `\equals` it states, at their common sort (the one of
/// the smaller sort injected into the larger), or `None` when they are not read.
///
/// A `KEQUAL` comparison of two one-item K sequences is read as their elements
/// ([`crate::builtin::k_sequence_element`]): the item, or the term an injected item injects.
/// `kseq` is a free constructor and injections are injective, so two such sequences are equal
/// exactly when their elements are. Every such reading is sound; the two modes differ in which
/// pairs they read:
///
/// - [`OperandReading::SequenceItems`], the goal side's and the known facts': only sequences
///   whose items are injections, as the injected terms. The goal side rewrites what it reads
///   into an equation wherever the comparison occurs, which changes the predicates it hands the
///   solver; it reads no more than these. The known facts read what the goal side reads, so
///   that the lookups find what it produces.
/// - [`OperandReading::SequenceItemsOrTerms`], extraction's: also an item of sort `KItem` as
///   itself, and two operands neither of which is a one-item sequence (variables of `K`, longer
///   sequences, the operands of a function hooked `KEQUAL` on another sort) as they are:
///   `KEQUAL` is element equality at its operands' sort (`value_comparison`), so its value
///   states the `\equals` of the two terms themselves. Extraction binds only where one operand
///   is a variable, and the binding is equivalent to the equation.
///
/// A pair of one one-item sequence and a term that is none is not read under either. Where the
/// other term is of `K`, the comparison states the equation of the two whole terms, which would
/// bind a variable of `K` to a one-item sequence; extraction has not read that pair, and this
/// reading does not add it. Where the other term is of another sort (a function hooked `KEQUAL`
/// on `KItem` and `K`), the two operands are not of one sort, and no `\equals` of terms of one
/// sort is stated. A pair whose sorts are unrelated is not read either. Every other
/// comparison's operands are of its one declared sort and are read as they are.
pub(crate) fn comparison_operands(
    sorts: &SortGraph,
    hook: &str,
    arguments: &[Term],
    reading: OperandReading,
) -> Option<(Term, Term)> {
    let [left, right] = arguments else {
        return None;
    };
    if !matches!(hook, "KEQUAL.eq" | "KEQUAL.ne") {
        return Some((left.clone(), right.clone()));
    }
    let element = match reading {
        OperandReading::SequenceItems => k_sequence_item,
        OperandReading::SequenceItemsOrTerms => k_sequence_element,
    };
    match (element(left), element(right)) {
        (Some(left), Some(right)) => align_subsort_operands(sorts, left, right),
        (None, None) if reading == OperandReading::SequenceItemsOrTerms => {
            align_subsort_operands(sorts, left, right)
        }
        _ => None,
    }
}

/// `known` with, after its own predicates, the equality or disequality that each Boolean fact
/// among its conjuncts states of a comparison's operands, where one does and it is not already
/// there; `known` itself, borrowed, where none does.
///
/// A Boolean fact is `t`, which means `t = true`, or `t = v` with `v` a Boolean literal on
/// either side, where `t` is an application of a comparison hook that [`value_comparison`]
/// reads, under any number of `BOOL.not` (`notBool c = v` is `c = not v`: `BOOL.not` is total
/// on `Bool` and strict). The fact implies the (dis)equality it states (`value_comparison`), so
/// conjoining it leaves the known conjunction equivalent; the fact itself is kept, for the
/// lookups that read it as it is. `neInt(X, Y)` and `eqInt(X, Y) = false` state
/// `\not(\equals(X, Y))`, and `eqInt(X, Y)` states `\equals(X, Y)`, which the path condition
/// then uses as it uses any known equality. A stated equality of a Boolean term with a literal
/// (from a `BOOL.eq` or `KEQUAL.eq` fact) is a Boolean fact itself, and is read in turn.
///
/// `\not(t)` is not read: it also holds where `t` is undefined, and there `\equals(a, b)` of
/// two undefined operands holds, so it states no disequality of operands not known defined.
/// A stated equality of two injections into one sort is stated of their injected terms where
/// the injections are equal exactly when those are, as the predicate simplifier states the same
/// comparison, so that the lookups find what it produces.
///
/// A known `\ceil(t)` conjunct, `t` an application of a backend hook whose row states its whole
/// domain (`builtin::HOST_HOOK_DOMAINS`, `TableDomain::Exactly`), states that row's condition too,
/// in the form the definedness walk states it as `t`'s obligation
/// (`definedness::exact_hook_domain`): `t` has a value exactly where the condition holds, so the
/// known `\ceil(t)` implies it, and the obligation the walk states of `t` is then known
/// (`\ceil(X /Int Y)` known states `Y =/=Int 0`, kk:t31-int-division). A row that states only
/// part of the domain (`TableDomain::Includes`) states nothing here: a known `\ceil` does not
/// imply a condition that is only sufficient.
///
/// One walk of the known predicates' conjunctions reads each conjunct's top node and, where it
/// is a Boolean fact, its comparison's root; nothing is allocated where no conjunct states a
/// (dis)equality, which is the common case.
fn with_stated_comparisons<'k>(
    definition: &BackendDefinition,
    known: &'k [Predicate],
) -> Cow<'k, [Predicate]> {
    let mut stated = Vec::new();
    for predicate in known {
        collect_stated_comparisons(definition, predicate, &mut stated);
    }
    stated.retain(|predicate| !known.contains(predicate));
    if stated.is_empty() {
        return Cow::Borrowed(known);
    }
    let mut extended = known.to_vec();
    for predicate in stated {
        if !extended.contains(&predicate) {
            extended.push(predicate);
        }
    }
    Cow::Owned(extended)
}

/// The (dis)equalities the Boolean facts among the conjuncts of `predicate` state
/// ([`with_stated_comparisons`]), added to `stated`.
fn collect_stated_comparisons(
    definition: &BackendDefinition,
    predicate: &Predicate,
    stated: &mut Vec<Predicate>,
) {
    let (term, value) = match predicate {
        Predicate::And(conjuncts) => {
            for conjunct in conjuncts.iter() {
                collect_stated_comparisons(definition, conjunct, stated);
            }
            return;
        }
        Predicate::Ceil(term) => {
            if let Some(condition) = crate::definedness::exact_hook_domain(definition, term) {
                stated.extend(condition);
            }
            return;
        }
        Predicate::Term(term) => (term, true),
        Predicate::Equals(left, right) => {
            match (bool_value(definition, left), bool_value(definition, right)) {
                (None, Some(value)) => (left, value),
                (Some(value), None) => (right, value),
                _ => return,
            }
        }
        _ => return,
    };
    let Some(comparison) = stated_comparison(definition, term, value) else {
        return;
    };
    // An equality of a Boolean term with a literal is a Boolean fact of its own.
    if matches!(comparison, Predicate::Equals(..)) {
        collect_stated_comparisons(definition, &comparison, stated);
    }
    // `\equals` is symmetric, so the fact states the converse too. The lookups of a known
    // (dis)equality compare it as it is written, and a goal states it in either order, so both
    // are added. The stated form comes first: the path condition reads a variable or a scalar
    // value on either side of an equality and keeps the first binding of a variable, so the
    // converse binds nothing the stated form did not already bind.
    let converse = converse_comparison(&comparison);
    stated.push(comparison);
    stated.extend(converse);
}

/// The (dis)equality `comparison` with its two sides exchanged, where they differ: `b = a` of
/// `a = b`, and `\not(b = a)` of `\not(a = b)`; `None` for any other predicate.
fn converse_comparison(comparison: &Predicate) -> Option<Predicate> {
    match comparison {
        Predicate::Equals(left, right) if left != right => {
            Some(Predicate::Equals(right.clone(), left.clone()))
        }
        Predicate::Not(inner) => match &**inner {
            Predicate::Equals(left, right) if left != right => Some(Predicate::Not(Arc::new(
                Predicate::Equals(right.clone(), left.clone()),
            ))),
            _ => None,
        },
        _ => None,
    }
}

/// The (dis)equality that `term = value` states of the operands of the comparison under
/// `term`'s `BOOL.not`s, or `None` where `term` is no such comparison
/// ([`with_stated_comparisons`]).
fn stated_comparison(
    definition: &BackendDefinition,
    term: &Term,
    value: bool,
) -> Option<Predicate> {
    let mut term = term;
    let mut value = value;
    loop {
        let TermKind::Application {
            symbol, arguments, ..
        } = term.kind()
        else {
            return None;
        };
        let hook = symbol.attributes.hook.as_deref()?;
        if hook == "BOOL.not" {
            let [operand] = arguments.as_slice() else {
                return None;
            };
            term = operand;
            value = !value;
            continue;
        }
        let equal_when_true = value_comparison(hook)?;
        let (left, right) = comparison_operands(
            definition.sort_graph(),
            hook,
            arguments,
            OperandReading::SequenceItems,
        )?;
        let equality = match match_injection_equality(Some(definition.sort_graph()), &left, &right)
        {
            Some(
                InjectionEquality::Direct(injected_left, injected_right)
                | InjectionEquality::Split(injected_left, injected_right),
            ) => Predicate::Equals(injected_left, injected_right),
            Some(
                InjectionEquality::Distinct
                | InjectionEquality::Unknown
                | InjectionEquality::Withheld,
            )
            | None => Predicate::Equals(left, right),
        };
        return Some(if value == equal_when_true {
            equality
        } else {
            Predicate::Not(Arc::new(equality))
        });
    }
}

/// `Set:in(element, set) = value` as equations, where `set` is a set whose elements are all
/// written (it has no part of its own), or `None` for another `set` or an element that no
/// equation compares with the set's elements.
///
/// A set with no part holds exactly the values of its elements, so `element` is in it exactly
/// when it equals one of them: `Set:in` is `true` there exactly when `element` and `set` are
/// defined and some equation `element = e` holds, and `false` exactly when both are defined and
/// none does. The equations are atoms the solver reads (an equation of integers is an integer
/// equality), where the membership itself is an opaque Boolean to it, so a path condition whose
/// membership contradicts the other constraints on the elements is refuted.
///
/// An element identical to `element` makes the one equation that of `element` with itself.
/// Otherwise, a constructor-like element and a different constructor-like element are different
/// values, so where `element` is constructor-like only the elements that are not have an
/// equation that can hold, and the others are left out (an empty disjunction is false).
fn set_membership_equations(
    definition: &BackendDefinition,
    element: &Term,
    set: &Term,
    value: bool,
    known: &dyn Fn(&Predicate) -> bool,
) -> Option<Predicate> {
    let TermKind::Set {
        elements,
        rest: None,
        ..
    } = set.kind()
    else {
        return None;
    };
    // `Term::set` keeps the elements in the order of `Term`, under which equal means identical.
    let identical = elements.search_by(|existing| existing.cmp(element)).is_ok();
    // A constructor-like element holding a domain value whose separation rests on a reading
    // (`head::ReadingPair`: a hookless literal under sentence (a) of kk:t440-hookless-token-dv,
    // a Float zero token under `written-sign`) may be one of the set's constructor-like elements
    // under another reading: every element is a candidate then, and the equations decide it.
    let candidates: Vec<&Term> = if identical {
        vec![element]
    } else if element.attributes().constructor_like
        && !(element.holds_reading_pair_value()
            && elements.summary().extra.holds_reading_pair_key())
    {
        elements.symbolic_keyed().collect()
    } else {
        elements.iter().collect()
    };
    let mut equations = Vec::with_capacity(candidates.len());
    for existing in candidates {
        let (left, right) = align_subsort_operands(definition.sort_graph(), element, existing)?;
        let equality =
            normalize_injection_equality(definition, Predicate::Equals(left, right), known);
        equations.push(if value {
            equality
        } else {
            Predicate::Not(Arc::new(equality))
        });
    }
    let mut predicates = ceil_term(definition, element).ok()?;
    predicates.extend(ceil_term(definition, set).ok()?);
    predicates.push(if value {
        Predicate::Or(equations.into())
    } else {
        Predicate::And(equations.into())
    });
    Some(normalize_predicate(Predicate::And(predicates.into())))
}

/// `term = value` for a Boolean `term` that no other arm of
/// [`normalize_hooked_boolean_predicate`] decomposes, or `None` when `term` is not Boolean, is
/// a literal, or (for `false`) has a definedness `ceil_term` cannot state.
///
/// `term = true` is the atom `term`. `term = false` holds exactly where `term` is defined and
/// not `true`, so it is `\ceil(term) /\ \not(term)`: the negated atom alone also holds where
/// `term` is undefined, since `\equals(\bottom, true)` is false. The obligation is
/// `ceil_term(term)`, empty for a `ceil_free` term, less its members the context states
/// (`known`), where the negated atom alone is equivalent to the equation.
fn boolean_literal_equality(
    definition: &BackendDefinition,
    term: &Term,
    value: bool,
    known: &dyn Fn(&Predicate) -> bool,
) -> Option<Predicate> {
    if !definition.reads_as(&term.sort(), DomainKind::Bool)
        || bool_value(definition, term).is_some()
    {
        return None;
    }
    if value {
        return Some(Predicate::Term(term.clone()));
    }
    let negation = Predicate::Not(Arc::new(Predicate::Term(term.clone())));
    let mut predicates = ceil_term(definition, term).ok()?;
    predicates.retain(|obligation| !known(obligation));
    if predicates.is_empty() {
        return Some(negation);
    }
    predicates.push(negation);
    Some(normalize_predicate(Predicate::And(predicates.into())))
}

/// `predicate` read where every member of `stated` holds: a conjunct of it among `stated` is
/// `\top` there and is left out, and so is `predicate` itself when it is one.
fn without_conjuncts(predicate: Predicate, stated: &[Predicate]) -> Predicate {
    match predicate {
        Predicate::And(conjuncts) => normalize_predicate(Predicate::And(
            conjuncts
                .iter()
                .filter(|conjunct| !stated.contains(conjunct))
                .cloned()
                .collect(),
        )),
        predicate if stated.contains(&predicate) => Predicate::True,
        predicate => predicate,
    }
}

/// `left` and `right` at their common sort: as they are where their sorts are one, else the one
/// whose sort the order states below the other's injected into it; `None` where neither is
/// stated below the other.
fn align_subsort_operands(sorts: &SortGraph, left: &Term, right: &Term) -> Option<(Term, Term)> {
    let left_sort = left.sort();
    let right_sort = right.sort();
    if left_sort == right_sort {
        return Some((left.clone(), right.clone()));
    }
    // A direction the order cannot answer (an unknown sort, a sort variable) is no subsort, and
    // the other direction is still asked.
    if sorts
        .check_subsort(&left_sort, &right_sort)
        .unwrap_or(false)
    {
        return Some((
            Term::injection(left_sort, right_sort, left.clone()),
            right.clone(),
        ));
    }
    if sorts
        .check_subsort(&right_sort, &left_sort)
        .unwrap_or(false)
    {
        return Some((
            left.clone(),
            Term::injection(right_sort, left_sort, right.clone()),
        ));
    }
    None
}

/// The Boolean a domain value denotes: `true` or `false` of a sort the definition gives the
/// Booleans' kind by its hook ([`BackendDefinition::reads_as`]). The same texts at a sort without
/// the hook `BOOL.Bool`, whatever its name, are no Booleans (kk:t405-hook-attribute D).
fn bool_value(definition: &BackendDefinition, term: &Term) -> Option<bool> {
    let TermKind::DomainValue { sort, value } = term.kind() else {
        return None;
    };
    if !definition.reads_as(sort, DomainKind::Bool) {
        return None;
    }
    match value.as_utf8().ok()? {
        "true" => Some(true),
        "false" => Some(false),
        _ => None,
    }
}

/// Folds `\top` and `\bottom` through the predicate, flattens nested conjunctions and
/// disjunctions, removes double negations and repeated conjuncts, and pushes a negation through
/// a disjunction; every rewrite is an equivalence. The children are normalized first and an
/// operand's truth is read from the whole operand, so the predicate may be arbitrary.
pub(crate) fn normalize_predicate(predicate: Predicate) -> Predicate {
    normalize_level(predicate, Children::Arbitrary)
}

/// One level of [`normalize_predicate`], for a predicate whose children are hereditarily
/// normalized: each child and each of its sub-predicates is a fixed point of
/// [`normalize_predicate`]. On such a predicate the two are equal and the result is
/// hereditarily normalized too, while this one reads only the top node and the top nodes of
/// the children (and, through a flattened conjunction, compares conjuncts).
///
/// Why they are equal. A hereditarily normalized predicate that is not a constant has truth
/// `Unknown`: an atom that is a fixed point left the atom rules undecided; a fixed-point
/// conjunction or disjunction has no constant operand and combines `Unknown`s; a fixed-point
/// implication or equivalence kept both operands only with both `Unknown`; a negation's
/// operand is itself hereditarily normalized and not a constant; a quantifier is `Unknown`.
/// So an operand's truth read from its top node ([`predicate_root_truth`]) is its truth, and a
/// child that is a fixed point is returned unchanged by the recursive normalization.
///
/// Why the result is hereditarily normalized. A double negation, an implication from `\top`
/// and an equivalence with a constant return a sub-predicate of a hereditarily normalized
/// child; a negated conjunction keeps its normalized conjunction; a flattened conjunction holds
/// distinct, normalized, non-constant operands that are not conjunctions, and a flattened
/// disjunction normalized, non-constant operands that are not disjunctions, which is a fixed
/// point; a negated disjunction normalizes each negation it builds before conjoining them; any
/// other arm returns a constant or the predicate itself.
fn normalize_root(predicate: Predicate) -> Predicate {
    normalize_level(predicate, Children::Normalized)
}

/// [`normalize_predicate`] in time linear in the size of the predicate, apart from the
/// comparisons that remove repeated conjuncts, with a hereditarily normalized result: the
/// children are normalized by this function, bottom-up, then the predicate by
/// [`normalize_root`]. It agrees with [`normalize_predicate`] wherever the children of
/// `predicate` are already hereditarily normalized; elsewhere it may go further, since
/// [`normalize_predicate`] does not enter every operand (it keeps `\not \and(\top, P)` as it
/// is) and so may leave a reducible pattern below its result.
fn normalize_hereditary(predicate: Predicate) -> Predicate {
    fn boxed(predicate: Arc<Predicate>) -> Arc<Predicate> {
        Arc::new(normalize_hereditary(Arc::unwrap_or_clone(predicate)))
    }
    let predicate = match predicate {
        Predicate::Not(inner) => Predicate::Not(boxed(inner)),
        Predicate::And(inner) => {
            Predicate::And(inner.iter().cloned().map(normalize_hereditary).collect())
        }
        Predicate::Or(inner) => {
            Predicate::Or(inner.iter().cloned().map(normalize_hereditary).collect())
        }
        Predicate::Implies(left, right) => Predicate::Implies(boxed(left), boxed(right)),
        Predicate::Iff(left, right) => Predicate::Iff(boxed(left), boxed(right)),
        Predicate::Exists(variable, inner) => Predicate::Exists(variable, boxed(inner)),
        Predicate::Forall(variable, inner) => Predicate::Forall(variable, boxed(inner)),
        atom @ (Predicate::True
        | Predicate::False
        | Predicate::Term(_)
        | Predicate::Equals(..)
        | Predicate::Ceil(_)
        | Predicate::Defined(_)
        | Predicate::Floor(_)
        | Predicate::In(..)
        | Predicate::Absent(_)) => atom,
    };
    normalize_root(predicate)
}

/// What one level of normalization may assume of the children of the predicate it normalizes.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Children {
    /// Any children: each is normalized before it is used, and an operand's truth is read from
    /// the whole operand ([`normalize_predicate`]).
    Arbitrary,
    /// Hereditarily normalized children: each is used as it is, and an operand's truth is read
    /// from its top node ([`normalize_root`]).
    Normalized,
}

impl Children {
    fn child(self, predicate: Predicate) -> Predicate {
        match self {
            Children::Arbitrary => normalize_predicate(predicate),
            Children::Normalized => predicate,
        }
    }

    fn truth(self, predicate: &Predicate) -> Truth {
        match self {
            Children::Arbitrary => predicate_truth(predicate),
            Children::Normalized => predicate_root_truth(predicate),
        }
    }
}

fn normalize_level(predicate: Predicate, children: Children) -> Predicate {
    measure::bump(Counter::SimplifyPredicateNodesVisited);
    match predicate {
        Predicate::Not(inner) => match Arc::unwrap_or_clone(inner) {
            Predicate::True => Predicate::False,
            Predicate::False => Predicate::True,
            Predicate::Not(inner) => Arc::unwrap_or_clone(inner),
            Predicate::And(inner) => Predicate::Not(Arc::new(Predicate::And(inner))),
            Predicate::Or(inner) => {
                let negated = inner
                    .iter()
                    .cloned()
                    .map(|predicate| Predicate::Not(Arc::new(predicate)));
                // With arbitrary children the conjunction's arm normalizes each negation; with
                // normalized ones each negation is normalized here, from its normalized operand.
                let negated = match children {
                    Children::Arbitrary => negated.collect(),
                    Children::Normalized => negated.map(normalize_root).collect(),
                };
                normalize_level(Predicate::And(negated), children)
            }
            inner => match children.truth(&inner) {
                Truth::True => Predicate::False,
                Truth::False => Predicate::True,
                Truth::Unknown => Predicate::Not(Arc::new(inner)),
            },
        },
        Predicate::And(inner) => {
            let mut normalized = Vec::new();
            for predicate in inner.iter().cloned() {
                match children.child(predicate) {
                    Predicate::True => {}
                    Predicate::False => return Predicate::False,
                    Predicate::And(nested) => {
                        for predicate in nested.iter().cloned() {
                            if !normalized.contains(&predicate) {
                                normalized.push(predicate);
                            }
                        }
                    }
                    predicate if !normalized.contains(&predicate) => normalized.push(predicate),
                    _ => {}
                }
            }
            match normalized.len() {
                0 => Predicate::True,
                1 => normalized.pop().unwrap(),
                _ => Predicate::And(normalized.into()),
            }
        }
        // A disjunct that repeats an earlier one is dropped, as a repeated conjunct is: `A ∨ A`
        // is `A`. Disjuncts simplified apart may meet in one form (the two sides of a span's
        // complement, each read as the negated span).
        Predicate::Or(inner) => {
            let mut normalized = Vec::new();
            for predicate in inner.iter().cloned() {
                match children.child(predicate) {
                    Predicate::False => {}
                    Predicate::True => return Predicate::True,
                    Predicate::Or(nested) => {
                        for predicate in nested.iter().cloned() {
                            if !normalized.contains(&predicate) {
                                normalized.push(predicate);
                            }
                        }
                    }
                    predicate if !normalized.contains(&predicate) => normalized.push(predicate),
                    _ => {}
                }
            }
            match normalized.len() {
                0 => Predicate::False,
                1 => normalized.pop().unwrap(),
                _ => Predicate::Or(normalized.into()),
            }
        }
        Predicate::Implies(left, right) => match (children.truth(&left), children.truth(&right)) {
            (Truth::False, _) | (_, Truth::True) => Predicate::True,
            (Truth::True, Truth::False) => Predicate::False,
            (Truth::True, Truth::Unknown) => Arc::unwrap_or_clone(right),
            (Truth::Unknown, Truth::False) => normalize_level(Predicate::Not(left), children),
            _ => Predicate::Implies(left, right),
        },
        Predicate::Iff(left, right) => match (children.truth(&left), children.truth(&right)) {
            (Truth::True, Truth::True) | (Truth::False, Truth::False) => Predicate::True,
            (Truth::True, Truth::False) | (Truth::False, Truth::True) => Predicate::False,
            (Truth::True, Truth::Unknown) => Arc::unwrap_or_clone(right),
            (Truth::Unknown, Truth::True) => Arc::unwrap_or_clone(left),
            (Truth::False, Truth::Unknown) => normalize_level(Predicate::Not(right), children),
            (Truth::Unknown, Truth::False) => normalize_level(Predicate::Not(left), children),
            _ => Predicate::Iff(left, right),
        },
        Predicate::Exists(_, ref inner) | Predicate::Forall(_, ref inner)
            if children.truth(inner) == Truth::True =>
        {
            Predicate::True
        }
        Predicate::Exists(_, ref inner) | Predicate::Forall(_, ref inner)
            if children.truth(inner) == Truth::False =>
        {
            Predicate::False
        }
        predicate => match children.truth(&predicate) {
            Truth::True => Predicate::True,
            Truth::False => Predicate::False,
            Truth::Unknown => predicate,
        },
    }
}

/// [`simplify_on_stack`] with at least the red zone of native stack, as
/// [`simplify_predicate_with_budget`] provides it.
#[allow(clippy::too_many_arguments)]
fn simplify_with_budget(
    definition: &BackendDefinition,
    term: &Term,
    assumptions: &TermAssumptions<'_>,
    options: SimplificationOptions,
    remaining: &mut usize,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
    execution: Option<&mut ExecutionEvaluationContext>,
) -> SimplifyResult<Simplification> {
    // A term is simplified outside an `ensures`' equality, so that the normal forms and the
    // evaluated marks hold no result that depends on it ([`EnsuresPosition`]).
    let _outside = EnsuresPosition::suspend();
    stop::with_stack_headroom(|| {
        simplify_on_stack(
            definition,
            term,
            assumptions,
            options,
            remaining,
            active_conditions,
            solver,
            execution,
        )
    })
}

/// One level of the term simplifier: inside a proof's record of normal forms
/// (`normal_forms`), a non-ground compound term is routed through it
/// ([`simplify_through_record`]); every other term is simplified as a lineage
/// ([`simplify_lineage`]).
#[allow(clippy::too_many_arguments)]
fn simplify_on_stack(
    definition: &BackendDefinition,
    term: &Term,
    assumptions: &TermAssumptions<'_>,
    options: SimplificationOptions,
    remaining: &mut usize,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
    execution: Option<&mut ExecutionEvaluationContext>,
) -> SimplifyResult<Simplification> {
    // A ground term is left to the evaluated mark (ground-only, since a symbolic normal form
    // depends on the path condition). A variable is not routed, to spare a lookup at each
    // occurrence: no equation applies to it, and the children of its path condition's
    // replacement are each routed at their own level. The rule conditions active against
    // re-entry are part of the key: a simplification reads them only by membership tests (a
    // condition met again is kept as it is written, `simplify_rule_predicates`).
    // A link of a predicate's conjunct chain notes no reading there, so it is neither served
    // nor recorded ([`ConjunctLink`]).
    if normal_forms::open()
        && !term.attributes().variables.is_empty()
        && !matches!(term.kind(), TermKind::Variable(_))
        && !CONJUNCT_LINK.get()
    {
        return simplify_through_record(
            definition,
            term,
            assumptions,
            options,
            remaining,
            active_conditions,
            solver,
            execution,
        );
    }
    simplify_lineage(
        definition,
        term,
        assumptions,
        options,
        remaining,
        active_conditions,
        solver,
        execution,
    )
}

/// [`simplify_lineage`] of a non-ground subterm, through the proof's record of normal forms:
/// looked up ([`subterm_lookup`]), served where an equal key was recorded from a budget it
/// serves, and recorded where its simplification was clean (`normal_forms::subterm_recorded`).
/// Its own frame, out of line so that an unrouted level's does not grow, holds only the boxed
/// state a miss carries to the record and the lineage's result; the lookup and the record are
/// out of line too, so that a routed level takes about the native stack an unrouted one takes
/// (`tests::recursion_stack`).
#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn simplify_through_record(
    definition: &BackendDefinition,
    term: &Term,
    assumptions: &TermAssumptions<'_>,
    options: SimplificationOptions,
    remaining: &mut usize,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
    execution: Option<&mut ExecutionEvaluationContext>,
) -> SimplifyResult<Simplification> {
    let pending = match subterm_lookup(
        definition,
        term,
        assumptions,
        options,
        remaining,
        active_conditions,
        solver,
        execution.is_some(),
    ) {
        normal_forms::Lookup::Served(simplification) => return Ok(*simplification),
        normal_forms::Lookup::Missed(pending) => Some(pending),
        normal_forms::Lookup::Unrecorded => None,
    };
    let simplified = simplify_lineage(
        definition,
        term,
        assumptions,
        options,
        remaining,
        active_conditions,
        solver,
        execution,
    );
    if let Some(pending) = pending {
        normal_forms::subterm_recorded(pending, &simplified, *remaining);
    }
    simplified
}

/// The record's lookup of a non-ground subterm (`normal_forms::subterm_lookup`). The key's
/// subject is `term` as it is entered, before its path condition is applied, since the lineage
/// reads that form too (the operands a short-circuit hook evaluated,
/// `hook_argument_definedness`); the path condition is part of the key, so the term it gives is
/// a function of the key, and so are the rule conditions active against re-entry. A served
/// simplification is checked against a new one (`check-normal-forms`) only where no execution
/// runs, since an execution is refused.
#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn subterm_lookup<'a>(
    definition: &BackendDefinition,
    term: &'a Term,
    assumptions: &TermAssumptions<'a>,
    options: SimplificationOptions,
    remaining: &mut usize,
    active_conditions: &'a ActiveConditions,
    solver: &dyn SmtSolver,
    in_execution: bool,
) -> normal_forms::Lookup<'a> {
    normal_forms::subterm_lookup(
        definition,
        term,
        assumptions,
        options,
        solver,
        remaining,
        active_conditions,
        in_execution,
        |remaining| {
            simplify_lineage(
                definition,
                term,
                assumptions,
                options,
                remaining,
                active_conditions,
                solver,
                None,
            )
            .layered()
        },
    )
}

/// A lineage of the term simplifier: rounds on `term` to a fixed point ([`Lineage`]).
#[allow(clippy::too_many_arguments)]
fn simplify_lineage(
    definition: &BackendDefinition,
    term: &Term,
    assumptions: &TermAssumptions<'_>,
    options: SimplificationOptions,
    remaining: &mut usize,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
    mut execution: Option<&mut ExecutionEvaluationContext>,
) -> SimplifyResult<Simplification> {
    let phase = stop::enter_phase(stop::StopPhase::Simplification);
    let mut term = term.clone();
    let mut lineage = Lineage {
        _phase: phase,
        parent: None,
        values: None,
        retry: None,
        frames: Vec::new(),
        checks: claims_checked_in(definition),
        total_step: None,
        ceil_steps: Vec::new(),
        accumulated: Accumulated::default(),
        recurrence: Recurrence::default(),
    };
    // Each round simplifies the children then the root; the rounds end on a fixed point, an
    // `evaluated` term, an exhausted budget, or a child's exhaustion; `remaining` grows only when
    // a failed attempt is undone. Invariant: `term` equals the input modulo `applied_rules` under
    // the accumulated conditions.
    loop {
        let end = 'rounds: loop {
            measure::bump(Counter::SimplifyRounds);
            // Neither the request's cancellation nor the step's deadline is bounded by the
            // iteration budget, which counts rewrites of one lineage rather than time, so every
            // round polls.
            stop::check()?;
            // A retried application is the subject of the step that failed: its children were
            // simplified in that round, and only its root is tried again.
            let retried = lineage.retry.take();
            // The application before its children were simplified: the operands a short-circuit
            // hook evaluated, whose definedness its result entails (`hook_argument_definedness`).
            let before_children = retried.is_none().then(|| term.clone());
            let children = if retried.is_some() {
                Simplification::irreducible(term.clone())
            } else {
                if term.attributes().evaluated && !assumptions.path_condition.can_change(&term) {
                    measure::bump(Counter::SimplifyNodesSkippedEvaluated);
                    break 'rounds term;
                }
                term = assumptions.path_condition.apply(&term);
                if term.attributes().evaluated {
                    measure::bump(Counter::SimplifyNodesSkippedEvaluated);
                    break 'rounds term;
                }
                simplify_children(
                    definition,
                    &term,
                    assumptions,
                    options,
                    remaining,
                    active_conditions,
                    solver,
                    execution.as_deref_mut(),
                )?
            };
            match lineage.root_step(
                definition,
                children,
                before_children,
                retried,
                assumptions,
                options,
                remaining,
                active_conditions,
                solver,
                execution.as_deref_mut(),
            )? {
                ControlFlow::Continue(next) => term = next,
                ControlFlow::Break(end) => break 'rounds end,
            }
        };
        match lineage.end(
            end,
            assumptions,
            options,
            remaining,
            active_conditions,
            solver,
            execution.as_deref_mut(),
        ) {
            ControlFlow::Break(simplification) => return Ok(simplification),
            ControlFlow::Continue(application) => term = application,
        }
    }
}

/// What a lineage of [`simplify_on_stack`] keeps from round to round, besides its term.
///
/// A nested evaluation recurses through `simplify_on_stack` once per level, and only what is
/// live across its children step is part of every frame of that recursion. The work of a round
/// after that step ([`Lineage::root_step`]) and the end of the lineage ([`Lineage::end`]) run in
/// functions of their own, not inlined, so that their temporaries are not.
///
/// The fields are declared in the reverse of the order in which the lineage creates them, so
/// they are dropped in the order locals created in that order are: newest first. Dropping
/// `values` and each frame's `evaluation` leaves thread-local stacks (`UnspecifiedValues`,
/// `UnspecifiedEvaluation`).
struct Lineage {
    /// From the first round whose root step applied an equation on, the scope of the last such
    /// equation, whose result the rounds after it simplify (`coverage::EquationScope::follow`).
    parent: Option<crate::coverage::EquationScope>,
    /// The values this lineage's nested lineages computed for `Unspecified` applications, open
    /// from the first such step on (`UnspecifiedValues`).
    values: Option<UnspecifiedValues>,
    /// After an `Unspecified` step failed, the equations its application is retried without
    /// (boxed: a retry is rare, and the lineage is part of every frame of a nested evaluation).
    retry: Option<Box<UnspecifiedRetry>>,
    /// The function-equation steps this lineage took on `Unspecified` applications, oldest first,
    /// each an attempt that lasts to the end of the lineage (`UnspecifiedFrame`).
    frames: Vec<UnspecifiedFrame>,
    /// Whether a contradicted claim found here would be noted, so that the work done only to
    /// find one is worth doing (`claims_checked_in`).
    checks: bool,
    /// The last equation applied in this lineage to an application of a `total` symbol, before
    /// any undefined term appeared: an undefined term reached afterwards lies in that equation's
    /// result, whose arguments were defined when it fired (`ContradictedTotal`).
    total_step: Option<TotalStep>,
    /// The applications this lineage applied an equation to that a ceil equation may state
    /// defined (`BackendDefinition::may_state_defined`), before anything in the lineage was
    /// `\bottom`, oldest first, kept only while claims are checked: a `\bottom` reached afterwards
    /// lies in their equations' results (`crate::path_facts::ContradictedCeilEquation`). An
    /// application a builtin's own evaluation finds `\bottom` is noted in its round and never
    /// kept here (`Lineage::ceil_step`).
    ceil_steps: Vec<CeilStep>,
    accumulated: Accumulated,
    /// The determined steps of this lineage, watched for a term they reach twice.
    recurrence: Recurrence,
    /// Marks the lineage's work as simplification for the stop diagnostics
    /// (`stop::StopPhase`), restoring the enclosing phase when the lineage is dropped. A field,
    /// not a local of its own: it then takes no slot apart from the lineage's in every frame of
    /// a nested evaluation (`tests::recursion_stack`).
    _phase: stop::PhaseGuard,
}

/// Brent's cycle detection over the terms a lineage's determined root steps give.
///
/// A determined step ([`RootStep::DeterminedFunctionStep`]) rewrites a ground application by an
/// unconditional equation and charges no budget, so where neither an `Unspecified` attempt nor a
/// retry is open, and nothing is read from or written to the console or the log, a round is a
/// function of its term: the same term gives the same next term. A lineage that reaches a term
/// it reached before, with the budget, the console and the log where they were, then repeats
/// those rounds without end. The detection keeps one such state and compares each new one with
/// it, saving the new one after 1, 2, 4, .. steps, so it finds any recurrence within twice its
/// length after it is entered, at the cost of one term comparison per step. Any other round
/// starts the watch over.
///
/// A recurrence of one step is a fixed point, not a cycle: the round's root step gave back the
/// term the round started from, whose children evaluate to the round's subject, so the
/// equation's instance at the subject is an instance `t = t` up to the evaluation of its
/// arguments, which gives `t` no other value, and the subject is the value (as where the result
/// is the subject itself). A recurrence of two or more steps has no term the steps leave in
/// place, so no value to give: `EvaluationCycle`.
///
/// A log write is output, as a console write is: a recurrence that writes either on each lap
/// differs in what it has written, and is not one ([`Reached`]). Rounds after an `Unspecified`
/// step stay unwatched while its frame is open, so a recurrence there runs until a deadline.
#[derive(Default)]
struct Recurrence {
    /// The state saved.
    saved: Option<Reached>,
    /// The steps since `saved` was saved.
    steps: usize,
    /// The steps after which the next term is saved instead of `saved`.
    power: usize,
}

/// What a determined round of a lineage reached: its term, the budget left, the console's
/// position and the number of log writes of the lineage after it ([`Recurrence`]).
struct Reached {
    term: Term,
    remaining: usize,
    output: Output,
}

/// What a lineage has read and written: the console's position (input read, output written),
/// where there is a console, and the log writes ([`Accumulated::logged`]). Each only grows while a
/// recurrence is watched, so equal positions mean nothing was read or written between.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Output {
    console: Option<(usize, usize)>,
    logged: usize,
}

impl Recurrence {
    /// Records `term`, the result of a determined round, with the budget left and what the
    /// lineage has read and written after it: the number of steps since it was last reached, if
    /// this lineage reached it before in the watch.
    fn reached(&mut self, term: &Term, remaining: usize, output: Output) -> Option<usize> {
        self.steps += 1;
        if let Some(saved) = &self.saved
            && saved.remaining == remaining
            && saved.output == output
            && (saved.term.ptr_eq(term) || saved.term == *term)
        {
            return Some(self.steps);
        }
        if self.saved.is_none() || self.steps == self.power {
            self.saved = Some(Reached {
                term: term.clone(),
                remaining,
                output,
            });
            self.power = self.power.max(1) * 2;
            self.steps = 0;
        }
        None
    }

    /// A round that is not a function of its term alone: the watch starts over.
    fn restart(&mut self) {
        self.saved = None;
        self.steps = 0;
        self.power = 0;
    }
}

impl Lineage {
    /// The rest of a round once its children step gave `children`: the root step, and what the
    /// lineage keeps of both. `Continue` holds the term of the next round, `Break` the lineage's
    /// outcome.
    #[allow(clippy::too_many_arguments)]
    #[inline(never)]
    fn root_step(
        &mut self,
        definition: &BackendDefinition,
        children: Simplification,
        before_children: Option<Term>,
        retried: Option<Box<UnspecifiedRetry>>,
        assumptions: &TermAssumptions<'_>,
        options: SimplificationOptions,
        remaining: &mut usize,
        active_conditions: &ActiveConditions,
        solver: &dyn SmtSolver,
        mut execution: Option<&mut ExecutionEvaluationContext>,
    ) -> SimplifyResult<ControlFlow<Term, Term>> {
        // Where the root step's work begins: a record of the claim of a `total` application
        // the step applies an equation to asks what the work from here on depended on
        // (`asked_claim`).
        let before_root = if self.checks {
            crate::path_facts::marker()
        } else {
            crate::path_facts::Marker::default()
        };
        let retrying = retried.is_some();
        // The root step's result is unwrapped by `after_root`: one slot of this frame holds it.
        let root = simplify_root(
            definition,
            &children.term,
            before_children.as_ref(),
            assumptions,
            options,
            active_conditions,
            solver,
            execution.as_deref_mut(),
            retried,
        );
        self.after_root(
            definition,
            children,
            root,
            before_root,
            retrying,
            assumptions,
            options,
            remaining,
            execution,
        )
    }

    /// What the lineage keeps of a round's children step and its root step `root`, which
    /// [`Lineage::root_step`] took from `before_root` (`retrying` an `Unspecified` application
    /// or not). Out of line: a recursion through an equation's `requires` passes through
    /// `simplify_root` once per level, so only what is live across that call is part of every
    /// frame of it (`tests::recursion_stack`).
    #[allow(clippy::too_many_arguments)]
    #[inline(never)]
    fn after_root(
        &mut self,
        definition: &BackendDefinition,
        children: Simplification,
        root: SimplifyResult<RootResult>,
        before_root: crate::path_facts::Marker,
        retrying: bool,
        assumptions: &TermAssumptions<'_>,
        options: SimplificationOptions,
        remaining: &mut usize,
        execution: Option<&mut ExecutionEvaluationContext>,
    ) -> SimplifyResult<ControlFlow<Term, Term>> {
        let (root, root_step, root_equation, unspecified) = root?;
        // The rounds after this one simplify the result of the equation it applied.
        if let Some(rule) = &root_equation {
            crate::coverage::EquationScope::follow(&mut self.parent, &rule.attributes.unique_id);
        }
        // Nothing in the lineage was `\bottom` before this round: the ceil equations of the
        // applications it rewrote are refuted if this round finds it (`CeilStep`).
        let defined_before =
            self.accumulated.undefined_term.is_none() && self.accumulated.bottom.is_none();
        let children = self.accumulated.absorb(children);
        let children_defined = children.undefined_term.is_none() && children.bottom.is_none();
        let opened = unspecified.is_some();
        let mut before_step = unspecified.as_ref().map(|_| self.accumulated.mark());
        // The root step's own result conjoins `\bottom` and nothing says where: an applied
        // equation's `#Bottom` right-hand side or refuted `ensures` (`FoundBottom`).
        // Only the claim check reads where (`crate::path_facts::claims_checked`).
        let root_bottom = root.undefined_term.is_none()
            && root.bottom.is_none()
            && self.checks
            && root.conjoins_bottom();
        // The root step itself reported its application undefined: with no equation applied,
        // only a hook that gives it no value or a repeated collection reports one, and names the
        // application itself (`ceil_step`). Neither `root.bottom`, which only an equation's
        // result sets, nor `root_bottom` counts: without an equation the latter comes from the
        // definedness of a hook's arguments (an undefined operand a short-circuiting hook
        // discards), where an argument is `\bottom` and no ceil equation's instance is stated.
        let root_undefined = root_equation.is_none() && root.undefined_term.is_some();
        let mut root = self.accumulated.absorb(root);
        // The root step's hook stated its `total` application undefined
        // (`ContradictingAxiom::Hook`): a contradiction where the arguments are defined.
        let hook_contradicted = root
            .contradicted_total
            .take()
            .filter(|_| root_undefined && children_defined);
        if self.accumulated.undefined_term.is_none() {
            // A child's own report comes first: it names the innermost equation or hook.
            // Otherwise the undefined term arose in this lineage: at this round's hook, when it
            // contradicts its own `total` declaration, which is then innermost, else after the
            // last `total` step if there was one. The root step of this round is not that
            // step's cause: an equation's result carries no undefined term, so a root report
            // comes from a builtin or a repeated collection.
            let (undefined, contradicted) = match children.undefined_term {
                Some(term) => (Some(term), children.contradicted_total),
                None => {
                    // Observed here, as an equation's record is below.
                    let contradicted = match hook_contradicted {
                        // An earlier step's stated claim is contradicted in every reading: it is
                        // named below instead (`TotalStep::stated`).
                        Some(contradicted)
                            if contradicted.rests_on_functional_attribute()
                                && TotalStep::stated(self.total_step.as_ref()) =>
                        {
                            None
                        }
                        Some(contradicted) => asked_claim(contradicted, before_root, assumptions)?,
                        None => None,
                    };
                    (root.undefined_term, contradicted)
                }
            };
            if let Some(undefined) = &undefined {
                self.accumulated.contradicted_total = match (contradicted, &self.total_step) {
                    (Some(contradicted), _) => Some(contradicted),
                    // Observed here, whatever becomes of this lineage's result: the paths whose
                    // decisions rest on it carry the record (`crate::path_facts`).
                    (None, Some(step)) => asked_claim(
                        ContradictedTotal::new(
                            step.application.clone(),
                            &step.rule,
                            undefined.clone(),
                            NoValueSource::ReachedUndefined,
                        ),
                        step.from,
                        assumptions,
                    )?,
                    (None, None) => None,
                };
            }
            self.accumulated.undefined_term = undefined;
        }
        // `\bottom` found below this lineage's root, other than as an undefined term, is where
        // the result of the last `total` step reached it, as an undefined term is above.
        if self.accumulated.undefined_term.is_none()
            && self.accumulated.bottom.is_none()
            && let Some(found) = &children.bottom
        {
            self.accumulated.bottom =
                Some(found_bottom(found, self.total_step.as_ref(), assumptions)?);
        }
        if let (Some(step), Some(mut before)) = (unspecified, before_step.take()) {
            // The step's own result carries no report, so the reports now are those of the
            // state the step was taken from.
            before.refresh_reports(&self.accumulated);
            let rule = root_equation
                .clone()
                .expect("an Unspecified step applies an equation");
            self.values.get_or_insert_with(UnspecifiedValues::open);
            self.frames.push(UnspecifiedFrame {
                evaluation: step.evaluation,
                application: children.term.clone(),
                rule,
                history: step.history,
                before: LineageState {
                    accumulated: before,
                    total_step: self.total_step.clone(),
                    ceil_steps: self.ceil_steps.len(),
                    remaining: *remaining,
                    io: execution
                        .as_deref()
                        .map(ExecutionEvaluationContext::snapshot),
                    diagnostics: step.diagnostics,
                },
            });
        }
        // The root step's own `\bottom`, after the reports of the state it was taken from
        // (an undone `Unspecified` step takes it back with the step).
        if self.accumulated.undefined_term.is_none() && self.accumulated.bottom.is_none() {
            if let Some(found) = &root.bottom {
                self.accumulated.bottom =
                    Some(found_bottom(found, self.total_step.as_ref(), assumptions)?);
            } else if root_bottom {
                self.accumulated.bottom = Some(found_root_bottom(
                    &children.term,
                    root_equation.as_deref(),
                    before_root,
                    self.total_step.as_ref(),
                    assumptions,
                )?);
            }
        }
        if self.checks && defined_before {
            self.ceil_step(
                definition,
                &children.term,
                (root_equation.is_some() || root_undefined) && children_defined,
                before_root,
                assumptions,
            );
        }
        // The step is a candidate, its claim asked only where a record of it is made
        // (`asked_claim`). One whose one value rests on `functional{}()` alone does not displace
        // an earlier step whose claim is stated: `\bottom` found after both contradicts the
        // earlier claim in every reading of kk:t397-functional-attribute-alone, so the record
        // rests on none.
        if self.accumulated.undefined_term.is_none()
            && let Some(rule) = root_equation
            && may_claim_one_value(&children.term)
            && !(rests_on_functional_attribute(&children.term)
                && TotalStep::stated(self.total_step.as_ref()))
        {
            self.total_step = Some(TotalStep {
                application: children.term.clone(),
                rule,
                from: before_root,
            });
        }
        if root.term.ptr_eq(&children.term)
            || root.term == children.term
            || root.term.attributes().evaluated
        {
            return Ok(ControlFlow::Break(root.term));
        }
        // A determined function step is the definition's own computation, not a rewrite the
        // simplifier chose, so it neither needs nor consumes budget (`RootStep`).
        let charged = root_step != RootStep::DeterminedFunctionStep;
        if charged {
            note_budget_reading(*remaining);
        }
        if charged && *remaining == 0 {
            match options.budget {
                BudgetPolicy::Fail => {
                    return Err(SimplificationError::IterationLimit {
                        limit: options.max_iterations,
                        term: root.term,
                    }
                    .into());
                }
                BudgetPolicy::KeepPartial => {
                    self.accumulated.exhausted = Some(BudgetExhaustion {
                        limit: options.max_iterations,
                        subject: BudgetSubject::Term,
                    });
                    return Ok(ControlFlow::Break(root.term));
                }
            }
        }
        if self.accumulated.exhausted.is_some() {
            return Ok(ControlFlow::Break(root.term));
        }
        if charged {
            *remaining -= 1;
        }
        if charged || opened || retrying || !self.frames.is_empty() {
            self.recurrence.restart();
        } else if let Some(steps) = self.recurrence.reached(
            &root.term,
            *remaining,
            Output {
                console: execution
                    .as_deref()
                    .map(ExecutionEvaluationContext::observable_position),
                logged: self.accumulated.logged(),
            },
        ) {
            // One step back to the term the round started from: the round's subject is the
            // value (`Recurrence`).
            if steps == 1 {
                return Ok(ControlFlow::Break(children.term));
            }
            return Err(SimplificationError::EvaluationCycle {
                steps,
                term: root.term,
            }
            .into());
        }
        Ok(ControlFlow::Continue(root.term))
    }

    /// What a round whose root step was taken on `application`, with nothing in the lineage
    /// `\bottom` before it, keeps for the ceil-equation claims (`CeilStep`): when the round found
    /// `\bottom`, it notes every ceil equation that states one of the lineage's rewritten
    /// applications defined, and `application` too when the round's root step was taken on it
    /// on arguments not `\bottom` and is where the round's result comes from (`rewritten_here`):
    /// an equation applied to it, whose own result is then `\bottom`, or, with no equation
    /// applied, the root step's own report of `application` as undefined (a hook that gives it
    /// no value, or a repeated collection), which is then `\bottom` by the hook's semantics (an
    /// axiom of the definition as its equations are); otherwise, when an equation was so
    /// applied, it keeps `application` if a ceil equation may state it defined. Out of line, as
    /// `after_root` is, and run only while claims are checked.
    #[inline(never)]
    fn ceil_step(
        &mut self,
        definition: &BackendDefinition,
        application: &Term,
        rewritten_here: bool,
        before_root: crate::path_facts::Marker,
        assumptions: &TermAssumptions<'_>,
    ) {
        let found = self.accumulated.undefined_term.clone().or_else(|| {
            self.accumulated
                .bottom
                .as_ref()
                .map(|found| found.term.clone())
        });
        let own = (rewritten_here && definition.may_state_defined(application)).then(|| CeilStep {
            application: application.clone(),
            from: before_root,
        });
        let Some(found) = found else {
            self.ceil_steps.extend(own);
            return;
        };
        for step in self.ceil_steps.iter().chain(own.as_ref()) {
            for ceil in
                crate::definedness::ceil_equations_stating_defined(definition, &step.application)
            {
                crate::path_facts::note_contradicted_ceil_equation(
                    crate::path_facts::ContradictedCeilEquation::new(
                        definition,
                        &ceil,
                        step.application.clone(),
                        found.clone(),
                    ),
                    assumptions.unconditional(),
                    step.from,
                );
            }
        }
    }

    /// The end of the lineage, whose rounds ended on `end`: each of its `Unspecified` steps is
    /// decided on it, the latest first. A failed one is undone, and `Continue` holds its
    /// application, tried again without it; otherwise `Break` holds the lineage's result.
    #[allow(clippy::too_many_arguments)]
    #[inline(never)]
    fn end(
        &mut self,
        end: Term,
        assumptions: &TermAssumptions<'_>,
        options: SimplificationOptions,
        remaining: &mut usize,
        active_conditions: &ActiveConditions,
        solver: &dyn SmtSolver,
        execution: Option<&mut ExecutionEvaluationContext>,
    ) -> ControlFlow<Simplification, Term> {
        let Some(failed) = failed_unspecified_frame(&self.frames, &end, &self.accumulated) else {
            if let Some(values) = &self.values
                && let Some(first) = self.frames.first()
            {
                values.record_in_enclosing(
                    first,
                    &self.ceil_steps[..first.before.ceil_steps],
                    &end,
                    &self.accumulated,
                    execution.as_deref(),
                    &EvaluationGiven {
                        assumptions,
                        options,
                        active: active_conditions,
                        // Effect-free: the console is where it was when the evaluation began.
                        console: execution.as_deref().map(ExecutionEvaluationContext::cursor),
                        solver,
                    },
                );
            }
            return ControlFlow::Break(std::mem::take(&mut self.accumulated).finish(end));
        };
        self.frames.truncate(failed.index + 1);
        let frame = self
            .frames
            .pop()
            .expect("the failed frame is the last one kept");
        let UnspecifiedFrame {
            evaluation,
            application,
            rule,
            mut history,
            before,
        } = frame;
        // What the failed attempt reached and whether its lineage ran out of budget stay facts
        // of the application's evaluation after the attempt is undone.
        history.reads.merge(&evaluation.reads_below(), usize::MAX);
        history.exhausted |= self.accumulated.exhausted.is_some();
        drop(evaluation);
        self.accumulated.rewind(&before.accumulated);
        self.total_step = before.total_step;
        self.ceil_steps.truncate(before.ceil_steps);
        *remaining = before.remaining;
        if let (Some(execution), Some(io)) = (execution, before.io) {
            execution.restore(io);
        }
        diagnostic::discard_since(before.diagnostics);
        history.excluded.push(rule);
        history.contingent = min_depth(history.contingent, failed.contingent);
        self.retry = Some(Box::new(history));
        ControlFlow::Continue(application)
    }
}

/// Where a lineage first found `\bottom` (`found`), with no undefined term reported: a child's
/// report, or a root step's subject whose bindings were empty. When an equation applied earlier
/// in the lineage to an application of a `total` symbol (`total_step`), before anything in the
/// lineage was `\bottom`, that equation's result reached `found`: the claim is contradicted, as
/// when the result reaches an undefined term, unless an inner equation's record already names
/// `found`. Whether the record is ground is asked of the work from the step on and of the
/// lineage's `assumptions`, before the step's claim is ([`asked_claim`]); where the work
/// withholds the reading the claim rests on, nothing is named.
#[inline(never)]
fn found_bottom(
    found: &FoundBottom,
    total_step: Option<&TotalStep>,
    assumptions: &TermAssumptions<'_>,
) -> SimplifyResult<Box<FoundBottom>> {
    let mut found = Box::new(found.clone());
    if found.named.is_empty()
        && let Some(step) = total_step
        && asked_claim(
            ContradictedTotal::new(
                step.application.clone(),
                &step.rule,
                found.term.clone(),
                NoValueSource::ReachedUndefined,
            ),
            step.from,
            assumptions,
        )?
        .is_some()
    {
        found.named.push(step.application.clone());
    }
    Ok(found)
}

/// The root step on `subject` gave a result with `\bottom` conjoined, nothing in the lineage
/// being `\bottom` before it: `subject` is where. When the step applied an equation of a `total`
/// symbol (`equation`), whose arguments are not `\bottom`, the equation's own result is `\bottom`
/// (a `#Bottom` right-hand side, a refuted `ensures`), which contradicts the claim, and the
/// record names `subject` as the undefined term (for a refuted `ensures` the term the equation
/// built is not undefined); otherwise the last `total` step's result reached it
/// ([`found_bottom`]). The step's work began at `before_root`, and an `ensures` is refuted
/// under the lineage's `assumptions`: the record's groundness is asked of both, before the
/// claim's own value count is ([`claimed_one_value`]), so that a reading the one value rests on
/// is recorded on the path and the record holds under it.
///
/// Where that one value rests on `functional{}()` alone and the run stops at
/// kk:t397-functional-attribute-alone (a strict run), the point is raised: under the reading
/// `functional-axiom` the text has no model, under the other the application is only empty, so
/// the end rests on the point, though the `\bottom` itself holds in every reading.
#[inline(never)]
fn found_root_bottom(
    subject: &Term,
    equation: Option<&RewriteRule>,
    before_root: crate::path_facts::Marker,
    total_step: Option<&TotalStep>,
    assumptions: &TermAssumptions<'_>,
) -> SimplifyResult<Box<FoundBottom>> {
    let found = FoundBottom {
        term: subject.clone(),
        named: Vec::new(),
    };
    let Some(rule) = equation else {
        return found_bottom(&found, total_step, assumptions);
    };
    // An earlier step's stated claim is contradicted in every reading, and is named instead
    // (`TotalStep::stated`).
    if rests_on_functional_attribute(subject) && TotalStep::stated(total_step) {
        return found_bottom(&found, total_step, assumptions);
    }
    // A refuted `ensures` is the no-value half of the contradiction. Where its refutation rests
    // on a clash or a decomposition only `constructor{}()` states (kk:t396-ctor-attribute-alone's
    // default `constructors-unless-equated`, at a constructor the `ensures` itself equates,
    // `definition::ensures_side_heads`), that reading is the record's own ingredient, as the
    // apartness is a tie's (`path_facts::note_equation_tie`): recorded on the path, the no model
    // holds under it. Any other dependence keeps the record from being ground.
    let source = NoValueSource::own_result(rule);
    let depends = if source == NoValueSource::EquationCondition {
        crate::path_facts::depends_since_beside(
            before_root,
            crate::open_point::OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING,
        )
    } else {
        crate::path_facts::depends_since(before_root)
    };
    if !claimed_one_value(subject)? {
        return found_bottom(&found, total_step, assumptions);
    }
    crate::path_facts::note_contradicted_total_depending(
        &ContradictedTotal::new(subject.clone(), rule, subject.clone(), source),
        assumptions.unconditional(),
        depends,
    );
    Ok(Box::new(FoundBottom {
        named: vec![subject.clone()],
        ..found
    }))
}

/// A candidate record of a claim of one value found contradicted: a root step's hook stated
/// `contradicted.application` empty at defined arguments ([`may_claim_one_value`]), the result
/// of an equation a lineage applied to it ([`TotalStep`]) reached `\bottom`, or a set or map
/// holds an element or key twice against a written one-value sentence of its concatenation
/// ([`ContradictedTotal::repeated_collection`]). What the work from `from` depended on is read
/// first, then the application's claim is asked ([`claimed_one_value`]), so that a reading the
/// one value rests on is recorded on the path and the record holds under it, as at
/// [`found_root_bottom`]. The record is noted and kept where the claim is made, and dropped
/// where the work withholds the reading: then the `\bottom` contradicts no claim.
fn asked_claim(
    contradicted: Box<ContradictedTotal>,
    from: crate::path_facts::Marker,
    assumptions: &TermAssumptions<'_>,
) -> SimplifyResult<Option<Box<ContradictedTotal>>> {
    // Read only where a note would be kept (`note_contradicted_total_depending`). A hook's no
    // value may be the one a reading of its own open point states, taken in the work read here:
    // the record holds under that reading, recorded on the path, and it is no dependence.
    let depends = crate::path_facts::checking_claims()
        && if matches!(contradicted.axiom, ContradictingAxiom::Hook(_)) {
            crate::path_facts::depends_since_beside_stating_readings(from)
        } else {
            crate::path_facts::depends_since(from)
        };
    if matches!(
        contradicted.application.kind(),
        TermKind::Application { .. }
    ) && !claimed_one_value(&contradicted.application)?
    {
        return Ok(None);
    }
    crate::path_facts::note_contradicted_total_depending(
        &contradicted,
        assumptions.unconditional(),
        depends,
    );
    Ok(Some(contradicted))
}

/// Whether `term` is an application of a computed symbol whose attributes or written sentences
/// state exactly one value at its instance, or whose one value rests on `functional{}()` alone
/// (`builtin::Totality::of`), asking no reading: where a step finds such an application empty,
/// its record is a candidate, whose claim [`claimed_one_value`] asks once the step's dependence
/// is read.
fn may_claim_one_value(term: &Term) -> bool {
    matches!(
        term.kind(),
        TermKind::Application { symbol, sort_arguments, .. }
            if crate::builtin::Totality::of_symbol(symbol, sort_arguments)
                != crate::builtin::Totality::Stated(false)
    )
}

/// Whether `term` is an application whose one value rests on `functional{}()` alone at its
/// instance (`builtin::Totality::RestsOnFunctionalAttribute`), asking no reading.
fn rests_on_functional_attribute(term: &Term) -> bool {
    matches!(
        term.kind(),
        TermKind::Application { symbol, sort_arguments, .. }
            if crate::builtin::Totality::of_symbol(symbol, sort_arguments)
                == crate::builtin::Totality::RestsOnFunctionalAttribute
    )
}

/// [`is_total_application`], where a step finds the application's own value empty: where the
/// one value rests on `functional{}()` alone (kk:t397-functional-attribute-alone) and the run
/// stops at that point (`open_point::functional_axiom_answer`), the point is raised rather than
/// answered no, since a stop recorded inside work that refutes would be withdrawn
/// (`open_point::polled`) and leave the end's kind decided silently.
fn claimed_one_value(term: &Term) -> SimplifyResult<bool> {
    let TermKind::Application {
        symbol,
        sort_arguments,
        ..
    } = term.kind()
    else {
        return Ok(false);
    };
    if !symbol.attributes.is_computed()
        || !symbol
            .attributes
            .one_value_rests_on_functional_axiom_at(sort_arguments)
    {
        return Ok(is_total_application(term));
    }
    match crate::open_point::functional_axiom_answer() {
        crate::open_point::Answer::Read => {
            symbol.note_definedness_trusted();
            Ok(true)
        }
        crate::open_point::Answer::Withhold => Ok(false),
        crate::open_point::Answer::Open => Err(SimplificationError::OpenPoint {
            points: crate::open_point::OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING.into(),
            term: term.clone(),
        }
        .into()),
    }
}

/// The last equation a lineage applied to an application of a `total` symbol (or one whose one
/// value rests on `functional{}()` alone, [`may_claim_one_value`], unless such a step would
/// displace one whose claim is stated), before any undefined term appeared, and the point at
/// which that step's work began, just before the equation was selected: a record of the claim
/// asks what the work from there on depended on, then the claim itself ([`asked_claim`]).
#[derive(Clone)]
struct TotalStep {
    application: Term,
    rule: Arc<RewriteRule>,
    from: crate::path_facts::Marker,
}

impl TotalStep {
    /// Whether `step` is a step whose claim of one value is stated (a `total` declaration or a
    /// written sentence), not resting on `functional{}()` alone. `\bottom` found after it
    /// contradicts that claim in every reading of kk:t397-functional-attribute-alone, so an
    /// inner application whose one value rests on that reading is not named in its place: the
    /// record then rests on no reading.
    fn stated(step: Option<&Self>) -> bool {
        step.is_some_and(|step| !rests_on_functional_attribute(&step.application))
    }
}

/// An application a lineage applied an equation to, before anything in the lineage was
/// `\bottom`, that a ceil equation may state defined (`BackendDefinition::may_state_defined`),
/// and the point at which that step's work began, just before the equation was selected. The
/// equation is an equality of the definition, so the application equals its result and every
/// later term of the lineage; a `\bottom` the lineage reaches afterwards shows the application
/// `\bottom`, which contradicts a ceil equation that states it defined
/// (`crate::path_facts::note_contradicted_ceil_equation`, whose ground test asks what the work
/// from `from` on depended on). Unlike a `total` step, every such application is kept, not only
/// the last: each is equal to the `\bottom` the lineage reaches. A round whose root step, with
/// no equation applied, itself finds its application `\bottom` (a builtin's evaluation at
/// arguments not `\bottom`) makes one too, only for that round's notes (`Lineage::ceil_step`):
/// the hook's semantics, an axiom of the definition as an equation is, make it `\bottom`.
struct CeilStep {
    application: Term,
    from: crate::path_facts::Marker,
}

/// Whether a contradicted claim a simplification over `definition` finds is noted
/// (`crate::path_facts::checking_claims`), and the definition makes a claim one can refute
/// (`BackendDefinition::declares_claims`): only then is the work done that serves the check
/// alone (`FoundBottom`, and asking where a root step's result found `\bottom`). A claim-free
/// definition, and every simplification outside a collection (a simplify, implies or get-model
/// request, a proof's own), does none of it; a proof's rewrite step opens a candidate-owned
/// collection for each right-hand-side alternative of a rule it applies
/// (`crate::path_facts::owned` in `rewrite::apply`), and the work inside it does it as a run's
/// does. Within one outermost simplification the
/// answer does not change, so a reused `Unspecified` evaluation carries what one made now
/// would.
fn claims_checked_in(definition: &BackendDefinition) -> bool {
    definition.declares_claims() && crate::path_facts::checking_claims()
}

/// Compared and hashed by content, for a key of `normal_forms` (a subterm's normal form is one
/// under the path condition it was simplified under).
#[derive(Clone, PartialEq, Eq, Hash)]
struct PathConditionReplacements {
    substitution: Substitution,
    replacements: Vec<(Term, Term)>,
}

impl PathConditionReplacements {
    fn new(predicates: &[Predicate]) -> Self {
        let mut equalities = Vec::new();
        collect_conjunctive_equalities(predicates, &mut equalities);
        Self::from_equalities(equalities)
    }

    fn from_equalities<'a>(equalities: impl IntoIterator<Item = (&'a Term, &'a Term)>) -> Self {
        let mut substitution = Substitution::new();
        let mut replacements = Vec::new();
        for (left, right) in equalities {
            let binding = match (left.kind(), right.kind()) {
                (TermKind::Variable(variable), _) => Some((variable, right)),
                (_, TermKind::Variable(variable)) => Some((variable, left)),
                _ => None,
            };
            if let Some((variable, replacement)) = binding {
                let replacement = substitute(replacement, &substitution);
                if !replacement.attributes().variables.contains(variable) {
                    let binding = Substitution::from([(variable.clone(), replacement)]);
                    substitution = compose(&binding, &substitution);
                }
            } else if is_scalar_domain_value(left) {
                replacements.push((right.clone(), left.clone()));
            } else if is_scalar_domain_value(right) {
                replacements.push((left.clone(), right.clone()));
            }
        }
        let replacements = replacements
            .into_iter()
            .map(|(original, replacement)| {
                (
                    substitute(&original, &substitution),
                    substitute(&replacement, &substitution),
                )
            })
            .collect::<Vec<_>>();
        Self {
            substitution,
            replacements,
        }
    }

    /// Whether the path condition replaces nothing.
    fn is_empty(&self) -> bool {
        self.substitution.is_empty() && self.replacements.is_empty()
    }

    fn apply(&self, term: &Term) -> Term {
        if self.is_empty() {
            return term.clone();
        }
        let term = substitute(term, &self.substitution);
        if self.replacements.is_empty() {
            return term;
        }
        replace_terms_bottom_up(&term, &self.replacements)
    }

    /// Whether applying the path condition may change `term`: it mentions a variable the
    /// substitution binds, which the smaller of its variables and the substitution's domain
    /// decides by lookups in the other (`Variables::is_disjoint`), or it may hold a replaced term.
    fn can_change(&self, term: &Term) -> bool {
        !term.attributes().variables.is_disjoint(&self.substitution)
            || (!self.replacements.is_empty()
                && term_contains_replacement_original(term, &self.replacements))
    }
}

fn owned_equalities(equalities: Vec<(&Term, &Term)>) -> Vec<(Term, Term)> {
    equalities
        .into_iter()
        .map(|(left, right)| (left.clone(), right.clone()))
        .collect()
}

fn collect_conjunctive_equalities<'a>(
    predicates: &'a [Predicate],
    equalities: &mut Vec<(&'a Term, &'a Term)>,
) {
    for predicate in predicates {
        match predicate {
            Predicate::Equals(left, right) => equalities.push((left, right)),
            Predicate::And(inner) => collect_conjunctive_equalities(inner, equalities),
            _ => {}
        }
    }
}

fn is_scalar_domain_value(term: &Term) -> bool {
    matches!(
        term.kind(),
        TermKind::DomainValue { sort, .. }
            if sort.is_builtin(BuiltinSort::Int)
                || sort.is_builtin(BuiltinSort::Bool)
    )
}

/// `term` with each subterm equal to an original of `replacements` replaced, children first: a
/// subterm equal to several originals takes the replacement listed first.
///
/// The walk keeps its pending work on the heap: the terms the simplifier builds can be deeper
/// than the native stack (a ground chain of a function whose evaluation does not end grows one
/// level per step), and the stack guard bounds only the simplifier's own recursion.
///
/// A node is rebuilt once, however many times `term` holds it: the rebuilt node is kept by the
/// node's identity, and a later occurrence takes it. So the work is bounded by the number of
/// distinct nodes of `term` (its DAG size), not by its occurrences, which a term with shared
/// subterms can hold exponentially many of, and the result shares what `term` shares.
///
/// The walk does not poll; it charges the nodes it enters, each once, to the poll budget in
/// force, if any (`stop::charge`). A round of a term's simplification polls once and walks the
/// whole term, so without the charge the rounds of a term that grows per round would do work
/// quadratic in the polls they spend.
fn replace_terms_bottom_up(term: &Term, replacements: &[(Term, Term)]) -> Term {
    let mut replacement_of = FxHashMap::<&Term, &Term>::default();
    for (original, replacement) in replacements {
        replacement_of.entry(original).or_insert(replacement);
    }
    // The rebuilt node of each node entered, by the node's address: every node is a subterm of
    // `term`, which the caller holds for the walk, so no address is reused while the map lives.
    let mut rebuilt_nodes = FxHashMap::<usize, Term>::default();
    let address = |term: &Term| std::ptr::from_ref(term.kind()) as usize;
    // `None`: the term is still to be entered; `Some(count)`: its `count` children are rebuilt
    // on top of `rebuilt`.
    let mut pending = vec![(term.clone(), None::<usize>)];
    let mut rebuilt = Vec::<Term>::new();
    let mut entered = 0_u64;
    // Invariant: `rebuilt` holds, in order, the rebuilt children of every exit frame on
    // `pending` that has finished entering them; each distinct node is entered and exited once.
    // A node popped to be entered again was exited before: its exit frame would otherwise still
    // be on `pending` below it, and every frame above that exit frame is a descendant's, so the
    // node would be its own descendant.
    while let Some((current, state)) = pending.pop() {
        match state {
            None => {
                if let Some(node) = rebuilt_nodes.get(&address(&current)) {
                    rebuilt.push(node.clone());
                    continue;
                }
                entered += 1;
                let mut children = Vec::new();
                let _ = current.try_map_children(|child| {
                    children.push(child.clone());
                    Ok::<_, std::convert::Infallible>(child.clone())
                });
                pending.push((current, Some(children.len())));
                pending.extend(children.into_iter().rev().map(|child| (child, None)));
            }
            Some(count) => {
                let mut children = rebuilt.split_off(rebuilt.len() - count).into_iter();
                let term = current
                    .try_map_children(|_| {
                        Ok::<_, std::convert::Infallible>(
                            children.next().expect("one rebuilt child per child"),
                        )
                    })
                    .expect("an infallible term transformation cannot fail");
                let node = replacement_of
                    .get(&term)
                    .map_or(term, |&replacement| replacement.clone());
                rebuilt_nodes.insert(address(&current), node.clone());
                rebuilt.push(node);
            }
        }
    }
    stop::charge(entered);
    rebuilt.pop().expect("the walk rebuilds the root")
}

/// Whether some subterm of `term` equals an original of `replacements`. Each distinct node of
/// `term` is examined once, however many times `term` holds it, so the work is bounded by its
/// DAG size; like [`replace_terms_bottom_up`], the walk charges the nodes it examines to the
/// poll budget in force, if any (`stop::charge`).
fn term_contains_replacement_original(term: &Term, replacements: &[(Term, Term)]) -> bool {
    let originals = replacements
        .iter()
        .map(|(original, _)| original)
        .collect::<FxHashSet<_>>();
    // The nodes examined, by address: every node is a subterm of `term`, which the caller holds
    // for the walk, so no address is reused while the set lives.
    let mut examined_nodes = FxHashSet::<usize>::default();
    let mut pending = vec![term];
    let mut examined = 0_u64;
    // Invariant: no examined node equals an original in `replacements`, and the children of
    // every examined node are on `pending` or examined. A node met again was examined, so it is
    // skipped: its subterms are covered already.
    while let Some(term) = pending.pop() {
        if !examined_nodes.insert(std::ptr::from_ref(term.kind()) as usize) {
            continue;
        }
        examined += 1;
        if originals.contains(term) {
            stop::charge(examined);
            return true;
        }
        match term.kind() {
            TermKind::And(left, right) => pending.extend([left, right]),
            TermKind::Application { arguments, .. } => pending.extend(arguments),
            TermKind::Injection { term, .. } => pending.push(term),
            TermKind::Map { entries, rest, .. } => {
                pending.extend(entries.iter().flat_map(|(key, value)| [key, value]));
                pending.extend(rest);
            }
            TermKind::List { heads, rest, .. } => {
                pending.extend(heads);
                if let Some((middle, tails)) = rest {
                    pending.push(middle);
                    pending.extend(tails);
                }
            }
            TermKind::Set { elements, rest, .. } => {
                pending.extend(elements);
                pending.extend(rest);
            }
            TermKind::DomainValue { .. } | TermKind::Variable(_) => {}
        }
    }
    stop::charge(examined);
    false
}

/// The first `\top` lemma, in priority order, that applies to `term`, an operand of a term-level
/// conjunction: its id and the constraints the conjunction keeps from the instance that applied.
/// An equation applies when one of its instances does ([`scan_instances`]).
fn matches_top_equation(
    definition: &BackendDefinition,
    term: &Term,
    known_predicates: &[Predicate],
    options: SimplificationOptions,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
) -> SimplifyResult<Option<(String, Vec<Predicate>)>> {
    let groups = applicable_groups(definition.simplification_theory(), &term_index(term));
    // The first `\top` lemma that applies ends the selection: the `\top` lemmas after it are
    // offered (`crate::coverage::Selection`).
    let selection = Selection::new(
        by_priority(&groups),
        |rule: &RewriteRule| matches!(rule.rhs, RuleRhs::Top),
        scan::equation_probe(definition, term),
    );
    for (_, rules) in selection.groups() {
        for rule in rules {
            // A lemma holding an out-of-range machine-integer literal
            // (`crate::literal::answer_where`): refuted by its left-hand side as any other, taken
            // with the reading `residue` in a default-mode run, `open(mint-literal-out-of-range)`
            // in a strict one, and not used in work no run answers with (a lemma not used leaves
            // the operand as it is).
            match crate::literal::answer_where(definition, rule, term, || None) {
                None | Some(crate::literal::Attempt::Read) => {}
                Some(crate::literal::Attempt::Refuted(_) | crate::literal::Attempt::Withheld) => {
                    continue;
                }
                Some(crate::literal::Attempt::Open) => {
                    return Err(crate::literal::open_point_failure(term).into());
                }
            }
            let (rule, instances) = equation_instances(definition, rule, term, known_predicates);
            let instances = match instances {
                EquationInstances::NotMatched(_) => continue,
                EquationInstances::Undecided | EquationInstances::LiteralCandidate(_) => {
                    // The matching is undecided: the lemma competed here (`crate::coverage`).
                    crate::coverage::note_offered(&rule.attributes.unique_id);
                    continue;
                }
                EquationInstances::Matched(instances) => instances,
            };
            // The left-hand side matched: whatever the attempt then decides, the lemma competed
            // at this operand (`crate::coverage`).
            crate::coverage::note_offered(&rule.attributes.unique_id);
            // The attempt is speculative: its diagnostics are kept only if the equation is used.
            // An equation not used here is attempted again when the conjunct is simplified as a
            // child, and that attempt's diagnostics follow the child's own scan.
            let attempt = diagnostic::attempt(
                || {
                    scan_instances(instances, |instance| {
                        instance.attempt(|substitution| {
                            top_equation_instance(
                                definition,
                                &rule,
                                term,
                                substitution,
                                known_predicates,
                                options,
                                active_conditions,
                                solver,
                            )
                        })
                    })
                },
                |attempt| matches!(attempt, Ok(EquationAttempt::Applied(_)) | Err(_)),
            )?;
            if let EquationAttempt::Applied(constraints) = attempt {
                return Ok(Some((rule.attributes.unique_id.clone(), constraints)));
            }
        }
    }
    Ok(None)
}

/// Apply the instance of the `\top` lemma `rule` under `substitution` to `term`, an operand of a
/// term-level conjunction: the constraints the conjunction keeps when the operand is dropped.
#[allow(clippy::too_many_arguments)]
fn top_equation_instance(
    definition: &BackendDefinition,
    rule: &RewriteRule,
    term: &Term,
    substitution: Substitution,
    known_predicates: &[Predicate],
    options: SimplificationOptions,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
) -> SimplifyResult<EquationAttempt<Vec<Predicate>, ()>> {
    let consumed = ConsumedDefinedness::of_arguments(definition, &rule.lhs, term)
        .map_err(SimplificationError::from)?;
    let instance = EquationInstance::new(definition, &rule.requires, substitution, consumed)
        .map_err(SimplificationError::from)?;
    let verdict = evaluate_equation_condition(
        definition,
        &rule.attributes,
        &rule.computed_attributes.unbound_result_variables,
        &rule.computed_attributes.unbound_variables,
        Some(term),
        instance,
        GuardSite::written(&rule.requires),
        known_predicates,
        options,
        active_conditions,
        solver,
    )?;
    let matched = match requires_reading_verdict(rule, term, verdict)? {
        EquationCondition::Satisfied(matched) => matched,
        EquationCondition::Refuted => return Ok(EquationAttempt::ContextDependent),
        EquationCondition::Indeterminate(reason) => {
            return Ok(EquationAttempt::Indeterminate(reason));
        }
    };
    // The operand `f(t)` of a term-level `\and` is strict in every `t` bound to an element
    // variable, so `u /\ f(t) = u /\ \ceil(t)` under `f(X) = \top`: an open obligation becomes a
    // constraint of the conjunction and a refuted one makes it `\bottom`.
    Ok(EquationAttempt::Applied(
        match decide_equation_bindings(
            definition,
            &rule.attributes,
            Some(term),
            matched,
            known_predicates,
            options,
            active_conditions,
            solver,
        )? {
            DecidedEquation::Defined(defined) => defined.into_carried().into_predicates(),
            DecidedEquation::Refuted(_) => vec![Predicate::False],
        },
    ))
}

/// Note that the path met an effect order the definition leaves open
/// ([`crate::builtin::ChosenClass::EffectOrder`]): a console effect of an operand that a decided
/// `andBool`, `orBool` or `impliesBool` (`hook`) made irrelevant was performed, or one that such
/// a connective or a decided `#if` (`KEQUAL.ite`) left unevaluated was not, in a run with a
/// console ([`crate::evaluation::console_attached`]).
fn note_effect_order(hook: &str) {
    crate::path_facts::note(crate::path_facts::PathFact::ChosenValue(
        crate::builtin::ChosenValue::new(Arc::from(hook), crate::builtin::ChosenClass::EffectOrder),
    ));
}

/// The children step of a round of [`simplify_on_stack`]: each child simplified as a lineage of
/// its own ([`simplify_child`]), and the term rebuilt from the results if any changed.
///
/// A nested evaluation recurses through this step once per level, nearly always through an
/// application or an injection with no operand order of its own, so those take a small function
/// of their own ([`simplify_plain_children`]) and the other shapes one that is not inlined
/// ([`simplify_other_children`]): its arms' temporaries are then not part of every frame of that
/// recursion.
#[allow(clippy::too_many_arguments)]
fn simplify_children(
    definition: &BackendDefinition,
    term: &Term,
    assumptions: &TermAssumptions<'_>,
    options: SimplificationOptions,
    remaining: &mut usize,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
    execution: Option<&mut ExecutionEvaluationContext>,
) -> SimplifyResult<Simplification> {
    let plain = match term.kind() {
        TermKind::Application {
            symbol, arguments, ..
        } => {
            ShortCircuit::of(term).is_none()
                && !(arguments.len() == 2
                    && matches!(
                        symbol.attributes.hook.as_deref(),
                        Some("BOOL.and" | "BOOL.or" | "BOOL.implies")
                    ))
        }
        TermKind::Injection { .. } => true,
        _ => false,
    };
    if plain {
        // No link: only a conjunction is one ([`ConjunctLink`]).
        take_conjunct_link();
        simplify_plain_children(
            definition,
            term,
            assumptions,
            options,
            remaining,
            active_conditions,
            solver,
            execution,
        )
    } else {
        simplify_other_children(
            definition,
            term,
            assumptions,
            options,
            remaining,
            active_conditions,
            solver,
            execution,
        )
    }
}

/// The definedness atoms the result of one child leaves open (`simplify_child`), read by the
/// arms that note a short-circuit reading of the child (`note_strict_connective_reading`).
#[derive(Default)]
struct ChildOpenAtoms {
    /// The subject of the first `\ceil` or deferred `Defined` condition the result conjoins.
    first: Cell<Option<Term>>,
    /// The subjects of every condition the result conjoins, where each is a deferred `Defined`
    /// atom; `None` where the result conjoins nothing or some other condition.
    deferred: Cell<Option<Vec<Term>>>,
}

/// What the simplification of one child found of the child's definedness, as its result shows
/// it (`simplify_child`): read by the arms whose operands a short-circuiting reading may skip
/// (`note_short_circuit_reading`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ChildDefinedness {
    /// The result is `\bottom`: it reported an undefined term or a found `\bottom`, or its
    /// conditions conjoin `\bottom`.
    Bottom,
    /// The result conjoins conditions to its term.
    Conditioned,
    /// The result conjoins nothing: the child is its term, whose own definedness is that of its
    /// applications (`ceil_term`).
    Plain,
}

/// Simplify `term`, one child of a children step, as a lineage of its own, with a copy of the
/// step's budget `remaining`, and fold its result's conditions and reports into the step's
/// `accumulated`. `unchanged` is cleared if the child changed; `moved_console` says whether its
/// simplification changed the console as a process observes it (for the effect order of
/// `andBool`, `orBool` and `impliesBool`, `note_effect_order`); `definedness`, where the caller
/// reads it, is set to what its result shows of its definedness.
#[allow(clippy::too_many_arguments)]
fn simplify_child(
    definition: &BackendDefinition,
    term: &Term,
    assumptions: &TermAssumptions<'_>,
    options: SimplificationOptions,
    remaining: usize,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
    mut execution: Option<&mut ExecutionEvaluationContext>,
    accumulated: &mut Accumulated,
    unchanged: &Cell<bool>,
    moved_console: &Cell<bool>,
    definedness: Option<(&Cell<ChildDefinedness>, &ChildOpenAtoms)>,
) -> SimplifyResult<Term> {
    moved_console.set(false);
    let open_atoms = definedness.map(|(_, open)| open);
    if let Some(open) = open_atoms {
        open.first.set(None);
        open.deferred.set(None);
    }
    let definedness = |found: ChildDefinedness| {
        if let Some((cell, _)) = definedness {
            cell.set(found);
        }
    };
    definedness(ChildDefinedness::Plain);
    if term.attributes().evaluated && !assumptions.path_condition.can_change(term) {
        measure::bump(Counter::SimplifyNodesSkippedEvaluated);
        return Ok(term.clone());
    }
    let console_before = execution
        .as_deref()
        .map(ExecutionEvaluationContext::observable_position);
    // The iteration limit bounds one fixed-point lineage, not the total amount of productive
    // work in an entire term. Siblings receive independent copies of the current budget, while
    // descendants produced by a rewrite inherit that rewrite's reduced budget. This permits
    // wide finite constructor trees without allowing an expanding equation to reset its cap.
    let mut child_remaining = remaining;
    let result = simplify_with_budget(
        definition,
        term,
        assumptions,
        options,
        &mut child_remaining,
        active_conditions,
        solver,
        execution.as_deref_mut(),
    );
    moved_console.set(
        execution
            .as_deref()
            .map(ExecutionEvaluationContext::observable_position)
            != console_before,
    );
    let result = result?;
    definedness(
        if result.undefined_term.is_some() || result.bottom.is_some() || result.conjoins_bottom() {
            ChildDefinedness::Bottom
        } else if result.is_unconditional() {
            ChildDefinedness::Plain
        } else {
            ChildDefinedness::Conditioned
        },
    );
    // The first definedness atom the result leaves open, which a short-circuit reading of this
    // child names (`crate::path_facts::ShortCircuitReading::open_atom`), and the subjects of its
    // conditions where each is a deferred atom (`ShortCircuitReading::rests_on`).
    if let Some(open) = open_atoms {
        open.first.set(result.conjoined().find_map(|conjunct| match conjunct {
            Predicate::Ceil(subject) | Predicate::Defined(subject) => Some(subject.clone()),
            _ => None,
        }));
        if !result.is_unconditional() && crate::path_facts::is_open() {
            open.deferred.set(
                result
                    .conjoined()
                    .map(|conjunct| match conjunct {
                        Predicate::Defined(subject) => Some(subject.clone()),
                        _ => None,
                    })
                    .collect(),
            );
        }
    }
    let result = accumulated.absorb(result);
    if accumulated.undefined_term.is_none() {
        accumulated.undefined_term = result.undefined_term;
        accumulated.contradicted_total = result.contradicted_total;
    }
    if accumulated.bottom.is_none() {
        accumulated.bottom = result.bottom;
    }
    unchanged.set(unchanged.get() && term.ptr_eq(&result.term));
    Ok(result.term)
}

/// [`simplify_children`] of an application with no short-circuit and no `BOOL` connective hook,
/// or of an injection: the children in order, the first failure ending the step.
#[allow(clippy::too_many_arguments)]
fn simplify_plain_children(
    definition: &BackendDefinition,
    term: &Term,
    assumptions: &TermAssumptions<'_>,
    options: SimplificationOptions,
    remaining: &mut usize,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
    mut execution: Option<&mut ExecutionEvaluationContext>,
) -> SimplifyResult<Simplification> {
    let mut accumulated = Accumulated::default();
    let unchanged = Cell::new(true);
    let moved_console = Cell::new(false);
    let mut child = |child: &Term| {
        simplify_child(
            definition,
            child,
            assumptions,
            options,
            *remaining,
            active_conditions,
            solver,
            execution.as_deref_mut(),
            &mut accumulated,
            &unchanged,
            &moved_console,
            None,
        )
    };
    let rebuilt = match term.kind() {
        TermKind::Application {
            symbol,
            sort_arguments,
            arguments,
        } => {
            let symbol = symbol.clone();
            let sort_arguments = *sort_arguments;
            let mut simplified = Vec::new();
            for argument in arguments.iter() {
                simplified.push(child(argument)?);
            }
            Term::application(symbol, sort_arguments, simplified)
        }
        TermKind::Injection {
            source,
            target,
            term,
        } => Term::injection(*source, *target, child(term)?),
        _ => unreachable!("only an application or an injection has plain children"),
    };
    let term = if unchanged.get() {
        term.clone()
    } else {
        rebuilt
    };
    Ok(accumulated.finish(term))
}

/// [`simplify_children`] of every shape but those of [`simplify_plain_children`].
#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn simplify_other_children(
    definition: &BackendDefinition,
    term: &Term,
    assumptions: &TermAssumptions<'_>,
    options: SimplificationOptions,
    remaining: &mut usize,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
    mut execution: Option<&mut ExecutionEvaluationContext>,
) -> SimplifyResult<Simplification> {
    // Whether this step is a link of a predicate's conjunct chain ([`ConjunctLink`]).
    let link = take_conjunct_link();
    let mut accumulated = Accumulated::default();
    let children_unchanged = Cell::new(true);
    // The refutation of a discarded short-circuit operand that builtin hooks show undefined,
    // absorbed once `child` is no longer borrowed.
    let mut discarded_bottom = None;
    // Whether the latest `child` call changed the console as a process observes it (for the
    // effect order of `andBool`, `orBool` and `impliesBool`, `note_effect_order`).
    let child_moved_console = Cell::new(false);
    // What the latest `child` call's result shows of that child's definedness (for the
    // short-circuit readings, `crate::path_facts::ShortCircuitReading`).
    let child_definedness = Cell::new(ChildDefinedness::Plain);
    // The definedness atoms the latest `child` call's result leaves open.
    let child_open_atoms = ChildOpenAtoms::default();
    let mut child = |term: &Term| {
        simplify_child(
            definition,
            term,
            assumptions,
            options,
            *remaining,
            active_conditions,
            solver,
            execution.as_deref_mut(),
            &mut accumulated,
            &children_unchanged,
            &child_moved_console,
            Some((&child_definedness, &child_open_atoms)),
        )
    };
    let rebuilt = match term.kind() {
        TermKind::And(left, right) => {
            // `\top /\ v = v`: an operand a `\top` lemma applies to is dropped, and the
            // conjunction keeps the constraints of the instance that applied. When the lemmas
            // apply to both operands, the right one is kept: it equals `\top` there, so keeping
            // it is sound, as not applying an equation always is.
            let top = |operand| {
                matches_top_equation(
                    definition,
                    operand,
                    assumptions.predicates,
                    options,
                    active_conditions,
                    solver,
                )
            };
            let dropped = match top(left)? {
                Some(applied) => Some((applied, right)),
                None => top(right)?.map(|applied| (applied, left)),
            };
            match dropped {
                Some(((rule_id, obligations), retained)) => {
                    children_unchanged.set(false);
                    let retained = child(retained)?;
                    accumulated.top_equation(rule_id, obligations);
                    retained
                }
                None => {
                    // Matching-logic intersection is idempotent. Normalize both operands
                    // first: their evaluation and accumulated definedness obligations must
                    // survive even when the resulting patterns coincide (as for an alias
                    // substituted with the very literal it matches).
                    let left = child(left)?;
                    let right = child(right)?;
                    if left == right {
                        children_unchanged.set(false);
                        left
                    } else {
                        Term::and(left, right)
                    }
                }
            }
        }
        // `KEQUAL.ite`, `BOOL.andThen` and `BOOL.orElse`: the deciding operand first, then only
        // the operand it selects. The discarded operand is folded by builtin hooks on literals
        // and nothing else; the hook states its definedness as deferred atoms
        // (`hook_argument_definedness`). While the deciding operand is not a literal, no other
        // operand is simplified.
        TermKind::Application {
            symbol,
            sort_arguments,
            arguments,
        } if let Some((kind, _)) = ShortCircuit::of(term) => {
            let deciding = operand_of(&arguments[0], link, || child(&arguments[0]))?;
            let deciding_bottom = child_definedness.get() == ChildDefinedness::Bottom;
            let operator = symbol.attributes.hook.as_deref();
            // A link of a predicate's positive conjunct chain notes nothing
            // ([`ConjunctLink`]).
            let chained = link;
            let mut operands = Vec::with_capacity(arguments.len());
            operands.push(deciding.clone());
            match bool_literal(definition, &deciding) {
                Some(value) => {
                    let (selected, discarded) = kind.select(value);
                    for (position, operand) in arguments.iter().enumerate().skip(1) {
                        if Some(position) == selected {
                            operands.push(operand_of(operand, link, || child(operand))?);
                        } else if Some(position) == discarded {
                            // A decided `#if` does not perform the console effects of the operand
                            // it discards, which the contract leaves to the backend in a run with
                            // a console, also where this simplification has none (a function
                            // equation's condition); the short-circuit of `andThenBool` and
                            // `orElseBool` is specified.
                            if kind == ShortCircuit::Ite
                                && crate::evaluation::console_attached()
                                && crate::deferred::holds_console_effect(definition, operand)
                            {
                                note_effect_order("KEQUAL.ite");
                            }
                            // Only its definedness is read (`crate::deferred`).
                            match crate::deferred::fold_hooks_for_definedness(definition, operand)?
                            {
                                Folded::Term(folded) => {
                                    if !folded.ptr_eq(operand) {
                                        children_unchanged.set(false);
                                    }
                                    operands.push(folded);
                                }
                                Folded::Bottom(undefined) => {
                                    // The strict application is `\bottom` by this operand alone,
                                    // which a short-circuiting reading skips.
                                    if !chained {
                                        crate::path_facts::note_short_circuit_reading(
                                            operator,
                                            ReadingOutcome::Undefined,
                                            operand,
                                        );
                                    }
                                    discarded_bottom = Some(undefined);
                                    operands.push(operand.clone());
                                }
                            }
                        } else {
                            operands.push(operand.clone());
                        }
                    }
                }
                None => {
                    // The operands stay unsimplified. One whose definedness depends on an impure
                    // application is the outcome now, before any state holds it.
                    //
                    // The application stays as written, strict in every operand: on an instance
                    // where the deciding operand decides, the operand it discards is one a
                    // short-circuiting reading skips, and its definedness, unless its atoms are
                    // all known, is left open by the application itself. A deciding operand that
                    // is `\bottom` makes the application `\bottom` in both readings.
                    for operand in &arguments[1..] {
                        let atoms = deferred_obligations(definition, operand)
                            .map_err(SimplificationError::from)?;
                        if !deciding_bottom
                            && !chained
                            && let Some(open_atom) =
                                first_unknown_atom(&atoms, assumptions.predicates)
                        {
                            crate::path_facts::note_short_circuit_reading_at(
                                operator,
                                ReadingOutcome::Undecided,
                                operand,
                                crate::path_facts::ReadingSite {
                                    written: None,
                                    open_atom: Some(open_atom),
                                    rests_on: None,
                                },
                            );
                        }
                        operands.push(operand.clone());
                    }
                }
            }
            Term::application(symbol.clone(), *sort_arguments, operands)
        }
        // `andBool`, `orBool` and `impliesBool` simplify both operands, left first, with their
        // effects. Where the left one decides the value (`false andBool B`, `true orBool B`,
        // `false impliesBool B`, which is `notBool false orBool B`), whether `B`'s console effects
        // happen is left to the backend, so a path rests on that choice when they changed the
        // console, or when the run has a console and `B` still holds an effect k-rust did not
        // perform (this simplification has no console, as in a function equation's condition).
        // Only a deciding left operand matters: every admitted order evaluates the left operand,
        // since short-circuiting skips only the right one, so `B andBool false` is determined.
        TermKind::Application {
            symbol,
            sort_arguments,
            arguments,
        } if arguments.len() == 2
            && let Some(hook @ ("BOOL.and" | "BOOL.or" | "BOOL.implies")) =
                symbol.attributes.hook.as_deref() =>
        {
            let left = operand_of(&arguments[0], link, || child(&arguments[0]))?;
            let left_definedness = child_definedness.get();
            let right = operand_of(&arguments[1], link, || child(&arguments[1]));
            let right_definedness = child_definedness.get();
            let right_open_atom = child_open_atoms.first.take();
            let right_deferred_atoms = child_open_atoms.deferred.take();
            // A right operand whose simplification failed, as a console hook does where this
            // simplification has no console, performed nothing; the solver may still decide the
            // connective from the left operand alone.
            if bool_literal(definition, &left) == Some(hook == "BOOL.or")
                && (child_moved_console.get()
                    || (crate::evaluation::console_attached()
                        && crate::deferred::holds_console_effect(
                            definition,
                            right.as_ref().unwrap_or(&arguments[1]),
                        )))
            {
                note_effect_order(hook);
            }
            let right = right?;
            if !link {
                note_strict_connective_reading(
                    definition,
                    hook,
                    (&left, left_definedness),
                    (&right, right_definedness),
                    (&arguments[1], right_open_atom, right_deferred_atoms),
                    assumptions.predicates,
                );
            }
            Term::application(symbol.clone(), *sort_arguments, vec![left, right])
        }
        TermKind::Application { .. } | TermKind::Injection { .. } => {
            unreachable!("simplify_plain_children takes the other applications and injections")
        }
        // Only the entries `child` may change are visited: the tree is entered where a subtree
        // holds an entry that is not evaluated or mentions a variable the path condition binds
        // (its summary), or everywhere when the path condition replaces terms, which no summary
        // locates. An unchanged entry is not copied, and an entry whose key changes is moved to
        // its place (`Items::rebuild_where`).
        TermKind::Map {
            definition,
            entries,
            rest,
        } => {
            let path_condition = &assumptions.path_condition;
            let mut failed = None;
            let entries = entries.rebuild_where(
                |summary| {
                    !summary.extra.holds(crate::term::items::Flag::Evaluated)
                        || !path_condition.replacements.is_empty()
                        || !crate::term::variables::disjoint(
                            &summary.group,
                            &path_condition.substitution,
                        )
                },
                // Within an admitted subtree, `child` itself returns an entry's terms that need no
                // work at once.
                |_| true,
                |(key, value)| {
                    if failed.is_some() {
                        return None;
                    }
                    match (|| Ok::<_, Unwind<SimplificationError>>((child(key)?, child(value)?)))()
                    {
                        Ok((new_key, new_value)) => (!new_key.ptr_eq(key)
                            || !new_value.ptr_eq(value))
                        .then_some((new_key, new_value)),
                        Err(error) => {
                            failed = Some(error);
                            None
                        }
                    }
                },
            );
            if let Some(error) = failed {
                return Err(error);
            }
            Term::map_of_items(
                definition.clone(),
                entries,
                rest.as_ref().map(&mut child).transpose()?,
            )
        }
        // As for a map, but by position: only the items `child` may change are visited, in
        // order (heads, middle, tails), and each changed one is replaced where it stands
        // (`Items::map_where`).
        TermKind::List {
            definition,
            heads,
            rest,
        } => {
            let path_condition = &assumptions.path_condition;
            let items =
                |items: &crate::term::Items<Term>,
                 child: &mut dyn FnMut(&Term) -> SimplifyResult<Term>| {
                    let mut failed = None;
                    let items = items.map_where(
                        |summary| {
                            !summary.extra.holds(crate::term::items::Flag::Evaluated)
                                || !path_condition.replacements.is_empty()
                                || !crate::term::variables::disjoint(
                                    &summary.group,
                                    &path_condition.substitution,
                                )
                        },
                        |_| true,
                        |item| {
                            if failed.is_some() {
                                return None;
                            }
                            match child(item) {
                                Ok(new_item) => (!new_item.ptr_eq(item)).then_some(new_item),
                                Err(error) => {
                                    failed = Some(error);
                                    None
                                }
                            }
                        },
                    );
                    failed.map_or(Ok(items), Err)
                };
            let heads = items(heads, &mut child)?;
            let rest = match rest {
                Some((middle, tails)) => {
                    let middle = child(middle)?;
                    Some((middle, items(tails, &mut child)?))
                }
                None => None,
            };
            Term::list_of_items(definition.clone(), heads, rest)
        }
        // As for a map: only the elements `child` may change are visited.
        TermKind::Set {
            definition,
            elements,
            rest,
        } => {
            let path_condition = &assumptions.path_condition;
            let mut failed = None;
            let elements = elements.rebuild_where(
                |summary| {
                    !summary.extra.holds(crate::term::items::Flag::Evaluated)
                        || !path_condition.replacements.is_empty()
                        || !crate::term::variables::disjoint(
                            &summary.group,
                            &path_condition.substitution,
                        )
                },
                |_| true,
                |element| {
                    if failed.is_some() {
                        return None;
                    }
                    match child(element) {
                        Ok(new_element) => (!new_element.ptr_eq(element)).then_some(new_element),
                        Err(error) => {
                            failed = Some(error);
                            None
                        }
                    }
                },
            );
            if let Some(error) = failed {
                return Err(error);
            }
            Term::set_of_items(
                definition.clone(),
                elements,
                rest.as_ref().map(&mut child).transpose()?,
            )
        }
        TermKind::DomainValue { .. } | TermKind::Variable(_) => term.clone(),
    };
    if let Some(undefined) = discarded_bottom {
        // The discarded operand is undefined, so the application is (every hook is strict): the
        // refutation names the hooked application undefined on its literal arguments.
        let TermKind::Application { symbol, .. } = undefined.kind() else {
            unreachable!("only a hooked application folds to \\bottom");
        };
        let hook = symbol
            .attributes
            .hook
            .as_deref()
            .unwrap_or_default()
            .to_owned();
        let result = accumulated.absorb(
            Simplification::hook(
                definition,
                &undefined,
                None,
                HookOutcome::Bottom,
                &hook,
                assumptions.predicates,
            )
            .map_err(SimplificationError::from)?,
        );
        if accumulated.undefined_term.is_none() {
            accumulated.undefined_term = result.undefined_term;
            accumulated.contradicted_total = result.contradicted_total;
        }
        children_unchanged.set(false);
    }
    let term = if children_unchanged.get() {
        term.clone()
    } else {
        rebuilt
    };
    Ok(accumulated.finish(term))
}

thread_local! {
    /// Whether the next children step on this thread is a link's ([`ConjunctLink`]).
    static CONJUNCT_LINK: Cell<bool> = const { Cell::new(false) };
}

/// The positive conjunct chain of a Boolean term `C` read as a predicate (`Predicate::Term`,
/// which states `C = true`, or that equality written, `Predicate::Equals(C, true)`, the form of
/// a frontend's `requires`): `C` itself when it is an `andBool` or `andThenBool` application,
/// and, recursively, each operand of a link that is one too. While `C` is simplified, a link
/// notes no short-circuit reading (`crate::path_facts::ShortCircuitReading`), as the
/// predicate's truth does not rest on any.
///
/// The predicate holds in either reading exactly where every leaf of the chain (an operand of a
/// link that is no link itself) is `true`. Strictly, an `andBool` is `true` exactly where both
/// operands are, and is otherwise `false` or `\bottom`, neither of which is `true` (a condition
/// holds where it evaluates to `true`, kk:t01-rule-applies; one that denotes nothing is not
/// `{true}` and does not hold, kk:t236-cond-and-under-app reason (3)). The
/// short-circuiting reading skips the right operand only where the left one is `false`, which
/// makes the link `false`, so it too is `true` exactly where both operands are, the right one
/// evaluated. So the predicate has the same truth value in both readings, at any polarity it
/// stands at (under `\not`, in an `owise` equation's guard, as a rule's or an equation's
/// `requires`), whatever the definedness of a skipped operand: the reading skips nothing the
/// predicate's truth rests on, and the strict definedness k-rust reads there is no place where
/// the readings part.
///
/// This holds only along the chain, where a link's value is read by `= true` alone. A link
/// under `notBool`, an `orBool` or any other operator, or inside a leaf's own evaluation (a
/// function's equation, its right-hand side), is read for its value, where `false` and
/// `\bottom` differ; and `orBool`, `impliesBool` and `#if` are no links: `true orBool B` is
/// `true` where `B` is skipped and `\bottom` where it is undefined.
///
/// So a link is known by the descent alone, not by the term: the predicate's simplification
/// marks its term as the next link ([`ConjunctLink::next`]), the next children step on the
/// thread (`simplify_children`) takes the mark, whatever term it is on, and a link marks each of
/// its operands that is itself a conjunction as it simplifies it, and no other. Every other
/// children step, the leaves' and all the work under them, finds no mark and notes as it does
/// anywhere; a term rewritten at the root (a later round of its lineage) is no link either. A
/// marked term is not served from or kept in the record of normal forms, whose entries a
/// simplification outside the chain would be served. The mark is one flag on the thread, so a
/// level of a recursion through a predicate's term takes no stack for it
/// (`tests::recursion_stack`).
struct ConjunctLink(bool);

impl ConjunctLink {
    /// Mark `term`, whose simplification follows in the scope of the guard, as a link where
    /// `link` holds and `term` is an `andBool` or `andThenBool` application; the mark before is
    /// the mark again on drop, so an operand whose simplification takes no children step leaves
    /// none behind.
    fn next(term: &Term, link: bool) -> Self {
        let link = link
            && matches!(
                term.kind(),
                TermKind::Application { symbol, arguments, .. }
                    if arguments.len() == 2
                        && matches!(
                            symbol.attributes.hook.as_deref(),
                            Some("BOOL.and" | "BOOL.andThen")
                        )
            );
        Self(CONJUNCT_LINK.replace(link))
    }
}

impl Drop for ConjunctLink {
    fn drop(&mut self) {
        CONJUNCT_LINK.set(self.0);
    }
}

/// Whether the children step about to run is a link's ([`ConjunctLink`]), the mark taken.
fn take_conjunct_link() -> bool {
    CONJUNCT_LINK.replace(false)
}

/// `simplify`, the simplification of `operand`, an operand of a connective whose step is a link
/// where `link` holds: the operand is marked as the next link where it is a conjunction there
/// ([`ConjunctLink::next`]), and nothing is marked otherwise.
fn operand_of<T>(operand: &Term, link: bool, simplify: impl FnOnce() -> T) -> T {
    let _link = ConjunctLink::next(operand, link);
    simplify()
}

/// Note the short-circuit reading of a simplified `andBool`, `orBool` or `impliesBool`
/// application (`hook`), whose children's results were `left` and `right` with what each
/// showed of its definedness.
///
/// A short-circuiting reading evaluates the left operand and skips the right one once the left
/// one is the absorbing value (`false` for `andBool` and `impliesBool`, `true` for `orBool`).
/// k-rust evaluates both, strictly, so the readings can differ only where the left operand can be
/// absorbing and the right one is not defined. So nothing is noted where the left operand is the
/// other literal (both readings evaluate the right one) or is `\bottom` (both readings give
/// `\bottom`). Otherwise, where the left operand is the absorbing literal or a term that may be
/// absorbing on some instance, the right operand is `undefined` when its result is `\bottom`,
/// and `undecided` when its result conjoins conditions or its term holds a partial application
/// whose definedness `known` does not state ([`atoms_known`]): the hook's value then carries that
/// obligation (`hook_argument_definedness`), or the application left as written does.
///
/// The test is a walk of the term ([`deferred_obligations`]), not `ceil_term` or a deferred
/// atom's decision: those apply ceil and function equations, which a run collecting coverage
/// reports, and fold hooks, which can mark the path, so a check made only to note a reading would
/// change the run's outputs. An operand defined on every instance whose definedness only such a
/// step shows (`X /Int 2` beside a symbolic left operand) is so listed `undecided`.
///
/// An `undecided` reading of an operand whose result conjoins deferred `Defined` atoms and
/// nothing else rests on those atoms (`ShortCircuitReading::rests_on`): the predicate simplifier
/// decides them later, where the result's conditions reach it, and a decision of `\top` with no
/// assumption withdraws the reading there (`crate::path_facts::establish_defined`). Nothing is
/// decided here. The result's conditions are not all the ways the operand can be undefined: its
/// term may still hold a partial application (`p(false)`, where `false andThenBool g(c)` became
/// `false` under `Defined(g(c))`). So the reading rests on atoms only where the term's own
/// definedness is atoms too ([`conditioned_rests_on`]); it is pinned otherwise.
fn note_strict_connective_reading(
    definition: &BackendDefinition,
    hook: &str,
    (left, left_definedness): (&Term, ChildDefinedness),
    (right, right_definedness): (&Term, ChildDefinedness),
    (written, open_atom, deferred_atoms): (&Term, Option<Term>, Option<Vec<Term>>),
    known: &[Predicate],
) {
    if !crate::path_facts::is_open() {
        return;
    }
    let absorbing = hook == "BOOL.or";
    if left_definedness == ChildDefinedness::Bottom
        || bool_literal(definition, left) == Some(!absorbing)
    {
        return;
    }
    let (outcome, open_atom, rests_on) = match right_definedness {
        ChildDefinedness::Bottom => (ReadingOutcome::Undefined, None, None),
        ChildDefinedness::Conditioned => (
            ReadingOutcome::Undecided,
            open_atom,
            deferred_atoms.and_then(|atoms| conditioned_rests_on(definition, right, atoms)),
        ),
        ChildDefinedness::Plain => {
            if right.ceil_free() {
                return;
            }
            let open = match deferred_obligations(definition, right) {
                Ok(atoms) => match first_unknown_atom(&atoms, known) {
                    None => return,
                    open => open,
                },
                Err(_) => None,
            };
            (ReadingOutcome::Undecided, open, None)
        }
    };
    crate::path_facts::note_short_circuit_reading_at(
        Some(hook),
        outcome,
        right,
        crate::path_facts::ReadingSite {
            written: Some(written.clone()),
            open_atom,
            rests_on,
        },
    );
}

/// The atoms an `undecided` reading of `right`, a strict connective's operand whose result
/// conjoined the deferred `Defined` atoms of subjects `conditions` and nothing else, rests on
/// (`ShortCircuitReading::rests_on`): `conditions`, then the subjects of `right`'s own
/// [`deferred_obligations`], each a `Defined` atom. The operand is defined where its conditions
/// hold and its term is defined, and the term is defined where each application it leaves as
/// written is ([`deferred_obligations`]), so once every listed atom is decided `\top` with no
/// assumption the operand is defined. `None`, so the reading is pinned, where the walk fails or
/// gives anything other than a `Defined` atom: some way the operand may be undefined would then
/// not be listed. An atom `known` states is still listed, since `known` is an assumption.
fn conditioned_rests_on(
    definition: &BackendDefinition,
    right: &Term,
    mut conditions: Vec<Term>,
) -> Option<Vec<Term>> {
    if right.ceil_free() {
        return Some(conditions);
    }
    for obligation in deferred_obligations(definition, right).ok()? {
        match obligation {
            Predicate::Defined(subject) => {
                if !conditions.contains(&subject) {
                    conditions.push(subject);
                }
            }
            _ => return None,
        }
    }
    Some(conditions)
}

/// The subject of the first of `atoms` that `known` does not state ([`atoms_known`]); `None`
/// where it states them all.
fn first_unknown_atom(atoms: &[Predicate], known: &[Predicate]) -> Option<Term> {
    atoms.iter().find_map(|atom| match atom {
        Predicate::Defined(subject) if !atoms_known(std::slice::from_ref(atom), known) => {
            Some(subject.clone())
        }
        _ => None,
    })
}

/// Whether `known` states every one of `atoms`, the [`deferred_obligations`] of an operand: each
/// atom `Defined(t)` as itself or as `\ceil(t)`, which states the same definedness. Nothing is
/// decided here; a short-circuit reading is noted where this does not hold
/// (`crate::path_facts::ShortCircuitReading`).
fn atoms_known(atoms: &[Predicate], known: &[Predicate]) -> bool {
    atoms.iter().all(|atom| {
        known.contains(atom)
            || matches!(atom, Predicate::Defined(subject)
                if known.contains(&Predicate::Ceil(subject.clone())))
    })
}

/// What produced the result of `simplify_root`, as far as the iteration budget is concerned.
///
/// The budget bounds the simplifier's own fixed point: which simplification rules it orients
/// and applies, and how far it unfolds a function over a symbolic argument. Whether that
/// rewriting terminates is a property of the simplifier's strategy, and cutting it leaves a term
/// equal to the input, a sound weaker result.
/// A function equation applied to a variable-free redex whose conditions were decided and whose
/// result carries no constraint (no open definedness or `ensures` obligation, no `\bottom`) is
/// instead a step of the definition's own computation with a determined value. Cutting it can
/// only leave the application unevaluated, which makes conditions over it undecidable and
/// execution stop at a configuration the definition does not produce. Such a step is exempt from
/// the budget; if the computation diverges, it ends through the caller's interrupt
/// (cancellation or step deadline, checked at every round) or through the stack guard's
/// `StackExhausted` error, as divergence of the definition's rewrite rules does.
#[derive(Clone, Copy, Eq, PartialEq)]
enum RootStep {
    /// A determined function-theory step on a ground redex.
    DeterminedFunctionStep,
    /// Any other result: a builtin, a simplification rule, a function step on a symbolic redex
    /// or with residual constraints, or no rewrite.
    Other,
}

/// What `simplify_root` made of a root: the result, what produced it, the equation it applied,
/// and, for a function equation applied to an `Unspecified` application, the attempt the lineage
/// keeps open until it ends (`UnspecifiedFrame`), boxed: such a step is rare, and the result is
/// part of every frame of a recursion through an equation's `requires` (`Lineage::root_step`).
type RootResult = (
    Simplification,
    RootStep,
    Option<Arc<RewriteRule>>,
    Option<Box<UnspecifiedStep>>,
);

/// One root step: a builtin hook, else the function theory, else the simplification theory.
///
/// A hooked symbol is a function symbol, and a KORE application is strict: `f(t1, .., tn)` is
/// `\bottom` wherever some `ti` is. When the hook evaluates the application to `v`, the exact
/// result is therefore `\ceil(t1) /\ .. /\ \ceil(tn) /\ v`, not `v`: a hook that returns
/// `v` without inspecting a symbolic argument (`t ==Int t`, `true orBool b`, `#if true #then a
/// #else b #fi`, `M <=Map M`) would otherwise yield a value defined on instances where the
/// application is not. A hook returns a value only where its own domain condition holds on the
/// arguments it was given; what it cannot establish without inspecting an argument is that
/// argument's definedness. That definedness is returned as obligations of the result
/// (`Simplification::hook`, which states them through `ResultConditions::hook_arguments`), which
/// every caller conjoins as it conjoins the open definedness obligations of a function equation.
///
/// Every hook is strict in every argument, `BOOL.andThen`, `BOOL.orElse` and `KEQUAL.ite`
/// included, on ground and symbolic arguments alike. Those three are the exception to the order:
/// `simplify_children` simplifies their deciding operand first and only the operand it selects,
/// and the hook states the definedness of the operand it discards as deferred atoms
/// (`hook_argument_definedness`, `crate::deferred`), which no evaluation decides.
///
/// Its one caller, [`Lineage::root_step`], is out of line from the lineage, whose frame a nested
/// evaluation recurses through once per level by `simplify_children`, so this function's locals
/// are no part of those frames; it is inlined there, since a recursion through an equation's
/// `requires` passes through both once per level. Its work other than the theories' scans is out
/// of line ([`root_builtin`], [`unspecified_function_scan`], [`root_unrewritten`]).
#[allow(clippy::too_many_arguments)]
#[inline]
fn simplify_root(
    definition: &BackendDefinition,
    term: &Term,
    before_children: Option<&Term>,
    assumptions: &TermAssumptions<'_>,
    options: SimplificationOptions,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
    mut execution: Option<&mut ExecutionEvaluationContext>,
    retry: Option<Box<UnspecifiedRetry>>,
) -> SimplifyResult<RootResult> {
    let known_predicates = assumptions.predicates;
    let (unsupported, stands) = match root_builtin(
        definition,
        term,
        before_children,
        known_predicates,
        execution.as_deref_mut(),
    )? {
        ControlFlow::Break(result) => return Ok(result),
        ControlFlow::Continue(left) => left,
    };
    // The diagnostics of the indeterminate equation attempts of either theory, committed only if
    // neither theory rewrites the term.
    let mut indeterminate = IndeterminateAttempts::default();
    // An `Unspecified` verdict comes from the builtin documentation alone; the definition's
    // function equations are axioms about the symbol and give the application the value they
    // state. An equation is tried as an attempt that lasts from its `requires` to the end of the
    // lineage that takes its step (`UnspecifiedFrame`); one whose outcome still needs the
    // application's value gives none (`countAllOccurrences(S, "") = 1 +Int
    // countAllOccurrences(S, "")`) and is undone, and the others are still tried. The
    // application stays unevaluated, as the verdict leaves it, only if none gives a value.
    let unspecified = matches!(unsupported, Some(UnsupportedHookReason::Unspecified { .. }));
    // The lowest depth of the evaluation stack that this application is left unevaluated for
    // want of (`UnspecifiedEvaluation`): a failed attempt on it was contingent on an enclosing
    // attempt, or an undecided condition of one of its equations reached an occurrence cut for an
    // open attempt. Handed on if the application stays unevaluated.
    let mut contingent = None;
    // Whether this occurrence was cut: an attempt on the same application is open, which reports
    // the application if it stays unevaluated, while this occurrence only holds its place.
    let mut cut = false;
    let function_scan = if !unspecified {
        apply_theory_noting_cuts::<FunctionTheory>(
            definition,
            term,
            assumptions,
            options,
            active_conditions,
            solver,
            &mut indeterminate,
            &mut contingent,
        )?
    } else if UnspecifiedEvaluation::reenter(term) {
        cut = true;
        TheoryScan::NotCacheable
    } else {
        match unspecified_function_scan(
            definition,
            term,
            assumptions,
            options,
            active_conditions,
            solver,
            execution.as_deref(),
            retry,
            &mut indeterminate,
            &mut contingent,
        )? {
            ControlFlow::Break(result) => return Ok(result),
            ControlFlow::Continue(scan) => scan,
        }
    };
    if let TheoryScan::Applied(result, rule) = function_scan {
        let step = if term.attributes().variables.is_empty() && result.is_unconditional() {
            RootStep::DeterminedFunctionStep
        } else {
            RootStep::Other
        };
        return Ok((*result, step, Some(rule), None));
    }
    let simplification_scan = match apply_theory_noting_cuts::<SimplificationTheory>(
        definition,
        term,
        assumptions,
        options,
        active_conditions,
        solver,
        &mut indeterminate,
        &mut contingent,
    )? {
        TheoryScan::Applied(result, rule) => {
            return Ok((*result, RootStep::Other, Some(rule), None));
        }
        scan => scan,
    };
    root_unrewritten(
        definition,
        term,
        unsupported,
        stands,
        unspecified,
        cut,
        contingent,
        indeterminate,
        function_scan,
        simplification_scan,
    )
}

/// The builtin step of [`simplify_root`]: a repeated collection's `\bottom`, or a hook's
/// evaluation (`Break`), else why the hook gave no value, if it has one, and whether the
/// application stands as the normal form that denotes its value ([`BuiltinResult::Stands`])
/// (`Continue`). An application that stands is still handed to the theories' scans, as one
/// whose hook gives no value is: an equation of the definition at its symbol is an axiom about
/// the value it denotes, and rewrites it where it applies. Out of
/// line, as the other parts of `simplify_root` that do not call the theories are: a recursion
/// through an equation's `requires` passes through `simplify_root` once per level, so only what
/// is live across the theories' scans is part of every frame of it (`tests::recursion_stack`).
#[inline(never)]
fn root_builtin(
    definition: &BackendDefinition,
    term: &Term,
    before_children: Option<&Term>,
    known_predicates: &[Predicate],
    execution: Option<&mut ExecutionEvaluationContext>,
) -> SimplifyResult<ControlFlow<RootResult, (Option<UnsupportedHookReason>, bool)>> {
    // A set holding an element twice, or a map binding a key twice (with the same value or
    // not), is `\bottom`: concatenation of sets and of maps is defined only on disjoint
    // elements and keys, and syntactically equal terms denote the same element on every
    // instance. The constructors keep the repeat (`Term::set`, `Term::map`) and leave such a
    // node unevaluated, so it reaches this root step wherever it was built (a rule's
    // right-hand side, a function equation's result, a substitution), and it is reported here
    // as `\bottom`, the way a builtin's undefined result is below. Elements that are not
    // syntactically equal may still denote one element; that stays the definedness condition
    // `ceil_term` states for the node. A `ceil_free` collection has pairwise distinct
    // elements and keys, so only other collections are scanned.
    if !term.ceil_free()
        && let Some(repeated) = term.repeated_collection_key()
    {
        // At a `SET.Set` sort other than the library's, whether the repeat has no value is the
        // open point hook-at-declared-sort (`SetSortKind`), answered as every point is
        // (`open_point::answer_readings`). A default-mode run takes the parameter's reading;
        // under `hook-carries` the hook is the library's operation at this sort too, so the
        // set is `\bottom` as below, and the reading is recorded. Elsewhere the evaluation
        // stops there, naming the point: a strict run's halt, or work that takes no reading,
        // which reads the stop as an undecided outcome. Under `rest`, taken as `hook-carries` is
        // and recorded, the set's value is "an element of the declared sort the interpretation
        // chooses, or nothing" (kk:t207-hook-result-sort): the set left unevaluated, its
        // definedness the opaque `\ceil` the definedness walk leaves under `rest`, states only
        // what holds under every interpretation, which is `rest`'s answer.
        if let TermKind::Set { definition, .. } = term.kind()
            && let Some(point) = definition.set_kind.repeat_open_point()
        {
            let reading = crate::open_point::chosen_reading(point, false);
            let read = crate::open_point::answer_readings(point, &[reading])
                == crate::open_point::Answer::Read;
            if read && reading == Some(crate::open_point::REST) {
                return Ok(ControlFlow::Continue((None, false)));
            }
            let carries = reading == Some(crate::open_point::HOOK_CARRIES);
            if !(read && carries) {
                return Err(SimplificationError::OpenPoint {
                    points: point.into(),
                    term: term.clone(),
                }
                .into());
            }
        }
        // A repeated key holding a hookless literal makes the collection `\bottom` only where
        // the literal denotes at most one element (kk:t440-hookless-token-dv, sentence (b)):
        // under a reading with two, the two bindings are of two elements.
        if repeated.holds_hookless_literal() {
            match crate::hookless::answer() {
                crate::open_point::Answer::Read => {}
                crate::open_point::Answer::Open => {
                    return Err(SimplificationError::OpenPoint {
                        points: crate::open_point::OpenPoint::HOOKLESS_TOKEN_LITERAL.into(),
                        term: term.clone(),
                    }
                    .into());
                }
                crate::open_point::Answer::Withhold => {
                    return Ok(ControlFlow::Continue((None, false)));
                }
            }
        }
        // So does one holding a constructor no written sentence states one value of, only under
        // kk:t400-ctor-functional's `one-value` (`Term::constructor_resting_on_one_value`).
        if let Some(symbol) = repeated.constructor_resting_on_one_value() {
            match symbol.attributes.constructor_one_value_answer() {
                crate::open_point::Answer::Read => {}
                crate::open_point::Answer::Open => {
                    return Err(SimplificationError::OpenPoint {
                        points: symbol.attributes.constructor_count_point(),
                        term: term.clone(),
                    }
                    .into());
                }
                crate::open_point::Answer::Withhold => {
                    return Ok(ControlFlow::Continue((None, false)));
                }
            }
        }
        let mut simplification = Simplification::repeated_collection(term);
        // The concatenation's one value, stated by the text, against the hook's no value here:
        // noted, or not, by the lineage that took the step, as a hook's record is below.
        simplification.contradicted_total =
            ContradictedTotal::repeated_collection(definition, term);
        return Ok(ControlFlow::Break((
            simplification,
            RootStep::Other,
            None,
            None,
        )));
    }
    // A console hook reads the console when there is one, so an evaluation that reaches one
    // depends on whether it runs with it (`Reads`).
    if let TermKind::Application { symbol, .. } = term.kind()
        && let Some(hook) = symbol.attributes.hook.as_deref()
        && hook.starts_with("IO.")
        && matches!(hook, "IO.getc" | "IO.read" | "IO.putc" | "IO.write")
    {
        UnspecifiedEvaluation::read_console();
    }
    let builtin = match execution {
        Some(execution) => evaluate_builtin_in_execution(term, definition, execution),
        None => evaluate_builtin(term, definition),
    }?
    .map_err(SimplificationError::of_builtin)?;
    // Concrete domain/resource decisions take precedence. These symbolic identities use the
    // same hook result path, including the definedness of every original strict argument.
    let builtin = if builtin == BuiltinResult::NotApplicable {
        crate::builtin::reduce_symbolic(definition, term, known_predicates)
    } else {
        builtin
    };
    // Outside an execution the entry leaves a value the definition leaves to the
    // implementation unevaluated, as `Unsupported`, so that no normal-form certificate is
    // recorded for it below (`builtin::evaluate_declared`).
    let left = match builtin {
        BuiltinResult::NotApplicable => (None, false),
        BuiltinResult::Stands => (None, true),
        BuiltinResult::Unsupported(reason) => (Some(reason), false),
        builtin => {
            measure::bump(Counter::SimplifyBuiltinEvaluations);
            let TermKind::Application { symbol, .. } = term.kind() else {
                unreachable!("only applications have builtin hooks")
            };
            // The text states the application undefined in every model, and the symbol is
            // declared `total`: two axioms of the definition contradict each other here
            // (`ContradictingAxiom::Hook`). An `Undescribed` `\bottom` never reaches a `total`
            // symbol (`builtin::evaluate_declared` leaves it unevaluated), nor does a reading's
            // no value beside a `total{}()` or a written one-value sentence, which is withheld
            // (`builtin::at_open_point`); beside `functional{}()` alone it does. Where the one
            // value rests on `functional{}()` alone the record is a candidate: the lineage asks
            // the reading after reading what the step's work depended on (`asked_claim`).
            let stated_at_total = builtin
                == BuiltinResult::Bottom(crate::builtin::Undefinedness::Stated)
                && may_claim_one_value(term);
            let outcome = match builtin {
                BuiltinResult::Value(result) => HookOutcome::Value(result),
                BuiltinResult::Bottom(_) => HookOutcome::Bottom,
                BuiltinResult::Effect(effect) => {
                    HookOutcome::Effect(builtin_effect_result(definition, term, &effect)?, effect)
                }
                BuiltinResult::NotApplicable
                | BuiltinResult::Stands
                | BuiltinResult::Unsupported(_) => unreachable!(),
            };
            let hook = symbol
                .attributes
                .hook
                .as_deref()
                .expect("evaluated builtin has a hook");
            let mut simplification = Simplification::hook(
                definition,
                term,
                before_children,
                outcome,
                hook,
                known_predicates,
            )
            .map_err(SimplificationError::from)?;
            if stated_at_total {
                // Noted, or not, by the lineage that took the step (`Lineage::after_root`),
                // which knows whether the arguments were defined.
                simplification.contradicted_total =
                    Some(ContradictedTotal::hook(term.clone(), hook));
            }
            return Ok(ControlFlow::Break((
                simplification,
                RootStep::Other,
                None,
                None,
            )));
        }
    };
    Ok(ControlFlow::Continue(left))
}

/// The function-theory scan of [`simplify_root`] on an `Unspecified` application, each equation
/// an attempt that lasts to the end of the lineage that takes its step: a value recorded or found
/// (`Break`), else the scan, with `contingent` set to the depth the application is left
/// unevaluated for want of (`Continue`).
#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn unspecified_function_scan(
    definition: &BackendDefinition,
    term: &Term,
    assumptions: &TermAssumptions<'_>,
    options: SimplificationOptions,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
    execution: Option<&ExecutionEvaluationContext>,
    retry: Option<Box<UnspecifiedRetry>>,
    indeterminate: &mut IndeterminateAttempts,
    contingent: &mut Option<usize>,
) -> SimplifyResult<ControlFlow<RootResult, TheoryScan<FunctionTheory>>> {
    let known_predicates = assumptions.predicates;
    // The console the evaluation would read: its position, when there is one. A failed
    // attempt's reads are undone, so an evaluation that ends unevaluated ends where it began.
    let given = EvaluationGiven {
        assumptions,
        options,
        active: active_conditions,
        console: execution.map(ExecutionEvaluationContext::cursor),
        solver,
    };
    let recorded = UnspecifiedValues::recorded(term, &given);
    // A recorded value is the value an evaluation now would give; a recorded failure is where
    // its evaluation would end, so only its last scan is repeated (`UnspecifiedValues`). A
    // retry continues the application's evaluation.
    let mut history = match (retry, recorded) {
        (Some(history), _) => *history,
        (
            None,
            Some((
                RecordedOutcome::Value(result, rule, facts),
                reads,
                tie_matched,
                definedness_trusted,
            )),
        ) => {
            UnspecifiedEvaluation::reach(&reads);
            crate::path_facts::replay(&facts);
            crate::coverage::note_tie_matched_many(&tie_matched);
            crate::coverage::note_definedness_trusted_many(&definedness_trusted);
            // The served application is the work of the scope open here, which the record's key
            // does not hold (`coverage::RunCoverage::equation_edges`).
            crate::coverage::note_served(&rule.attributes.unique_id);
            let step = if term.attributes().variables.is_empty() && result.is_unconditional() {
                RootStep::DeterminedFunctionStep
            } else {
                RootStep::Other
            };
            return Ok(ControlFlow::Break((result, step, Some(rule), None)));
        }
        (
            None,
            Some((
                RecordedOutcome::Failed {
                    excluded,
                    contingent,
                    facts,
                },
                reads,
                tie_matched,
                definedness_trusted,
            )),
        ) => {
            UnspecifiedEvaluation::reach(&reads);
            let facts_from = crate::path_facts::marker();
            let telemetry_from = crate::coverage::telemetry_marker();
            crate::path_facts::replay(&facts);
            crate::coverage::note_tie_matched_many(&tie_matched);
            crate::coverage::note_definedness_trusted_many(&definedness_trusted);
            UnspecifiedRetry {
                excluded,
                contingent,
                reads,
                exhausted: false,
                facts_from,
                telemetry_from,
            }
        }
        (None, None) => UnspecifiedRetry {
            facts_from: crate::path_facts::marker(),
            telemetry_from: crate::coverage::telemetry_marker(),
            ..UnspecifiedRetry::default()
        },
    };
    let diagnostics = diagnostic::mark();
    // The evaluation of the attempt that applied with a result other than the subject.
    let mut opened = None;
    // Whether an attempt of the scan applied. The scan ends with the equation that applied, but
    // may first try other equations at the application, each a probe for a decision about it
    // only: whether a non-executable sibling may apply, the readings of the order, a tie
    // (`scan::note_tie`). A probe is nested in the attempt that applied, which is still open,
    // and is removed when it returns, what it read read by that attempt
    // (`UnspecifiedEvaluation`); it gives an applied result nothing and leaves the evaluation's
    // history as it was. Its `requires` is decided without the console, as every attempt's is,
    // and it has no lineage, so it has no console effect to undo.
    let mut applied = false;
    // What the probes that did not apply read, and the lowest depth below them an undecided
    // one was contingent on, as the history notes an attempt's. A probe can keep the scan from
    // ending applied (a non-executable sibling that may apply blocks it, as may the readings
    // of the order): the application is then left unevaluated on the probes' outcomes, so
    // these are added to the history it rests on. Where the scan ends applied they are
    // dropped: the value rests on the equation that applied, not on a probe.
    let mut probed = Reads::default();
    let mut probed_contingent = None;
    // The equation whose attempt applied, not as a probe.
    let mut applied_rule: Option<Arc<RewriteRule>> = None;
    // The equations this scan does not try, read before the scan adds to them: those it adds
    // are tried in it.
    let excluded = if crate::coverage::records_guards() {
        history.excluded.as_slice().into()
    } else {
        Box::default()
    };
    let untried = UntriedGuards {
        known_predicates,
        options,
        excluded: &excluded,
        path_condition_empty: assumptions.path_condition.is_empty(),
        active_conditions,
    };
    let mut scan = scan_term_theory::<FunctionTheory>(
        definition,
        term,
        indeterminate,
        &untried,
        |rule, set_aside, applied_instance| {
            // An equation whose attempt failed on this application is not tried again; it was
            // not refuted, so it keeps lower-priority equations from applying in its place.
            if history
                .excluded
                .iter()
                .any(|failed| Arc::ptr_eq(failed, rule))
            {
                return Ok(EquationAttempt::Recurred);
            }
            let probe = applied;
            let evaluation = UnspecifiedEvaluation::enter(term);
            let attempt = apply_equation(
                definition,
                rule,
                term,
                known_predicates,
                options,
                active_conditions,
                solver,
                set_aside,
                applied_instance,
            )?;
            if probe {
                return Ok(match attempt {
                    // The application itself, not stated empty: no value, as below.
                    EquationAttempt::Applied(result)
                        if result.term == *term
                            && !result
                                .conjoined()
                                .any(|predicate| *predicate == Predicate::False) =>
                    {
                        probed.merge(&evaluation.reads_below(), usize::MAX);
                        EquationAttempt::Recurred
                    }
                    EquationAttempt::Applied(result) => EquationAttempt::Applied(result),
                    EquationAttempt::Indeterminate(reason) => {
                        probed_contingent =
                            min_depth(probed_contingent, evaluation.contingent_cut());
                        probed.merge(&evaluation.reads_below(), usize::MAX);
                        EquationAttempt::Indeterminate(reason)
                    }
                    attempt => {
                        probed.merge(&evaluation.reads_below(), usize::MAX);
                        attempt
                    }
                });
            }
            match attempt {
                // The `requires` holds, with whatever it reached left as it is, so it holds for
                // every value of what it reached; the attempt goes on in the lineage, which
                // decides it on its outcome, the conditions its `ensures` left open included.
                // A result that keeps the subject (`Simplification::bottom_subject`) states it
                // empty and has no lineage.
                EquationAttempt::Applied(result) => {
                    if result.term != *term {
                        opened = Some(evaluation);
                    } else if !result
                        .conjoined()
                        .any(|predicate| *predicate == Predicate::False)
                    {
                        // The equation's result is the application itself (`A = A`): it
                        // states the application through itself and gives no value, as a
                        // result that still holds it after more steps does.
                        history.reads.merge(&evaluation.reads_below(), usize::MAX);
                        history.excluded.push(Arc::clone(rule));
                        return Ok(EquationAttempt::Recurred);
                    }
                    applied = true;
                    applied_rule = Some(Arc::clone(rule));
                    Ok(EquationAttempt::Applied(result))
                }
                // An undecided `requires` keeps the application unevaluated; if what it reached
                // was an application below this one on the stack, that is contingent on the
                // attempt that application is in.
                EquationAttempt::Indeterminate(reason) => {
                    history.contingent = min_depth(history.contingent, evaluation.contingent_cut());
                    history.reads.merge(&evaluation.reads_below(), usize::MAX);
                    Ok(EquationAttempt::Indeterminate(reason))
                }
                // A refuted `requires` was refuted with whatever it reached left as it is, so it
                // is refuted for every value of it.
                attempt => {
                    history.reads.merge(&evaluation.reads_below(), usize::MAX);
                    Ok(attempt)
                }
            }
        },
    )?;
    // A value the scan took from a probe (a non-executable sibling that applies beside the owise
    // equation under kk:t214-eq-nonexec-owise's `in-order`, `scan::scan_term_theory`) is no
    // attempt of this evaluation's: the probe's attempt was removed when it returned, and the
    // open evaluation is the owise equation's, which states nothing there. So the application
    // is left unevaluated on the probes' outcomes, as where the sibling only may apply: sound,
    // and weaker than the sibling's value (an evaluation that would carry the sibling's attempt
    // is not built here).
    if let TheoryScan::Applied(_, rule) = &scan
        && !applied_rule
            .as_ref()
            .is_some_and(|applied| Arc::ptr_eq(applied, rule))
    {
        scan = TheoryScan::Blocked;
    }
    if let TheoryScan::Applied(result, rule) = scan {
        let step = if term.attributes().variables.is_empty() && result.is_unconditional() {
            RootStep::DeterminedFunctionStep
        } else {
            RootStep::Other
        };
        let unspecified = opened.map(|evaluation| {
            Box::new(UnspecifiedStep {
                evaluation,
                history,
                diagnostics,
            })
        });
        return Ok(ControlFlow::Break((*result, step, Some(rule), unspecified)));
    }
    history.reads.merge(&probed, usize::MAX);
    history.contingent = min_depth(history.contingent, probed_contingent);
    // The evaluation ends with the application unevaluated. If an attempt failed in it, it is
    // recorded with what it read, for later evaluations that would read the same.
    if !history.excluded.is_empty() && !history.exhausted {
        UnspecifiedValues::record_failed(term, &history, &given);
    }
    *contingent = history.contingent;
    Ok(ControlFlow::Continue(scan))
}

/// The end of [`simplify_root`] when neither theory rewrote `term`: the indeterminate attempts
/// committed, an uncomputed hook reported, and the term kept, with its fixed point recorded where
/// both scans are `NotApplicable`.
///
/// An application that `stands` ([`BuiltinResult::Stands`]) is the normal form that denotes its
/// value, defined: kept with no report, since nothing is left uncomputed. Its fixed point is not
/// recorded: the mark would certify the writing as a value distinct from every other normal form
/// (`TermAttributes::value_claimed`), and two writings may denote one value.
#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn root_unrewritten(
    definition: &BackendDefinition,
    term: &Term,
    unsupported: Option<UnsupportedHookReason>,
    stands: bool,
    unspecified: bool,
    cut: bool,
    contingent: Option<usize>,
    indeterminate: IndeterminateAttempts,
    function_scan: TheoryScan<FunctionTheory>,
    simplification_scan: TheoryScan<SimplificationTheory>,
) -> SimplifyResult<RootResult> {
    // No equation rewrote the term, which is kept: the indeterminate attempts explain why.
    indeterminate.commit(|| Subject::Term(term.clone()));
    // Kept only for want of a value an open attempt is computing, it is an occurrence cut for the
    // attempt that holds it (`UnspecifiedEvaluation`), and like a reentered occurrence it only
    // holds the place of an application reported where it stays unevaluated.
    if let Some(depth) = contingent {
        UnspecifiedEvaluation::cut(term, depth);
    }
    let placeholder = cut || (unspecified && contingent.is_some());
    let TermKind::Application {
        symbol,
        sort_arguments,
        arguments,
    } = term.kind()
    else {
        debug_assert!(unsupported.is_none() && !stands);
        return Ok((
            Simplification::irreducible(term.clone()),
            RootStep::Other,
            None,
            None,
        ));
    };
    if stands {
        debug_assert!(unsupported.is_none());
        return Ok((
            Simplification::irreducible(term.clone()),
            RootStep::Other,
            None,
            None,
        ));
    }
    let mut builtin_supported = unsupported.is_none();
    if let Some(hook) = symbol.attributes.hook.as_deref() {
        // A range map's standing writing is read as a value here, as a constructor-like
        // argument is (`read_as_value`): an observer that meets one and gives no value is
        // uncomputed, not a symbolic description.
        if arguments
            .iter()
            .all(|argument| read_as_value(argument, definition.sort_graph()))
        {
            let has_equations = has_equations(definition, term);
            // The backend does not compute the application, which stays as that unevaluated
            // application, with a warning: a value the definition leaves open (no implementation
            // could compute it), one above a result size bound (a resource limit, not a gap to
            // fix), one of a `total` pure hook neither an evaluator nor an equation reduced, or a
            // partial pure hook's with no evaluator and no equation, whose definedness is unknown
            // too (`defers_uncomputed`). Arguments are simplified bottom-up whether or not their
            // values are used, so an error here would fail a run, a proof, a load or a probe on a
            // subterm the semantics never consults (`false andBool B` is `false` for every
            // defined `B`). A run never decides a condition over the last three kinds (a partial
            // one's `\ceil` included), nor ends stuck on them; see
            // `refuse_uncomputed_applications`. Any other uncomputed application is the error.
            let unevaluated = |reason| {
                diagnostic::emit(BackendDiagnostic::UnsupportedHookUnevaluated {
                    hook: hook.to_owned(),
                    reason,
                });
                None
            };
            let reason = match unsupported {
                Some(UnsupportedHookReason::Unspecified { .. }) if placeholder => None,
                // A value only an execution chooses, or one at an open point that every
                // remaining reading defines, is left unevaluated by design, which
                // docs/compatibility.md states; a warning at every occurrence would report
                // nothing the user can act on. The outcome says so whatever the arguments
                // (`defined_at_defined_arguments`): an argument that may denote nothing leaves
                // the application's definedness unknown (`defined: false`), which is that
                // argument's and no gap of the hook. Nor is an outcome at a parameter the run
                // answered by a reading ([`read_at_a_point`]), whatever its definedness, nor one
                // held at a silence of the text with no reading (`at_a_silence`), which denotes
                // what the application denotes in each model and leaves nothing to compute. An
                // outcome whose definedness is unknown even at defined arguments, at no parameter
                // or at one left undecided, is still warned.
                Some(
                    UnsupportedHookReason::Unspecified {
                        defined_at_defined_arguments: true,
                        ..
                    }
                    | UnsupportedHookReason::Unspecified {
                        at_a_silence: true, ..
                    },
                ) => None,
                Some(reason) if read_at_a_point(&reason) => None,
                Some(reason @ UnsupportedHookReason::Unspecified { .. }) => unevaluated(reason),
                outcome => match uncomputed_reason(outcome, has_equations) {
                    Some(reason @ UnsupportedHookReason::ResultTooLarge { .. }) => {
                        unevaluated(reason)
                    }
                    Some(reason)
                        if defers_uncomputed(definition, symbol, sort_arguments, hook, &reason) =>
                    {
                        builtin_supported = false;
                        unevaluated(reason)
                    }
                    reason => reason,
                },
            };
            if let Some(reason) = reason {
                crate::path_facts::note_unevaluated_hook(hook, &reason, false);
                return Err(SimplificationError::UnsupportedHook {
                    hook: hook.to_owned(),
                    reason,
                    term: term.clone(),
                }
                .into());
            }
        } else if let Some(reason) = unsupported
            && !placeholder
            && !matches!(
                reason,
                UnsupportedHookReason::Unspecified {
                    defined_at_defined_arguments: true,
                    ..
                } | UnsupportedHookReason::Unspecified {
                    at_a_silence: true,
                    ..
                }
            )
            && !read_at_a_point(&reason)
        {
            diagnostic::emit(BackendDiagnostic::UnsupportedHookUnevaluated {
                hook: hook.to_owned(),
                reason,
            });
        }
    }
    // The fixed point is recorded only when both scans are `NotApplicable`, in a definition
    // whose equation selection reaches every term equation: every equation of the definition
    // failed to match the term, which holds on every path (`Term::with_evaluated_cache`).
    let term = if let TheoryScan::NotApplicable(function_scan) = function_scan
        && let TheoryScan::NotApplicable(simplification_scan) = simplification_scan
        && builtin_supported
        && cacheable_equation_head(definition, term)
        && let Some(selection) = definition.equation_selection_complete()
    {
        term.with_evaluated_cache(
            definition,
            NormalFormCertificate::new(
                selection,
                function_scan,
                simplification_scan,
                definition.value_claims().admit_at(
                    definition,
                    &term_index(term),
                    crate::confluence::GateSite::Certificate,
                ),
            ),
        )
    } else {
        term.clone()
    };
    Ok((
        Simplification::irreducible(term),
        RootStep::Other,
        None,
        None,
    ))
}

/// Whether `reason`, an outcome that leaves a hooked application unevaluated, is the answer of a
/// reading the work took at a parameter of the registry: an `Unspecified` at a `point`, met where
/// every point is answered by a reading or a stop ([`crate::open_point::answers_every_point`]).
/// The definition leaves the value open there, and the reading taken says what the application
/// is; under `rest` (kk:t468-rand-uuid-results's default among others) it is the application
/// itself, one value or none per interpretation, whose `\ceil` a step that rests on it carries
/// as its condition. The run records that reading, so leaving the application unevaluated is no
/// gap of the hook, whatever its definedness, and the run record lists no unsupported hook for it
/// (`path_facts::note_unevaluated_hook`). With no scope, or in a withholding one, the point is
/// left undecided and the application's definedness unknown, which is still warned.
fn read_at_a_point(reason: &UnsupportedHookReason) -> bool {
    matches!(
        reason,
        UnsupportedHookReason::Unspecified { point: Some(_), .. }
    ) && crate::open_point::answers_every_point()
}

/// A function equation applied to an `Unspecified` application by `simplify_root`, with what the
/// lineage needs to keep it as an [`UnspecifiedFrame`]: the application's entry on the
/// evaluation stack, the application's evaluation so far ([`UnspecifiedRetry`]), and the extent
/// of the diagnostics before the attempt.
struct UnspecifiedStep {
    evaluation: UnspecifiedEvaluation,
    history: UnspecifiedRetry,
    diagnostics: diagnostic::EmissionMark,
}

/// The evaluation of an `Unspecified` application so far, from its first scan: what a retry
/// after a failed attempt continues from, and what a failed evaluation leaves recorded
/// ([`UnspecifiedValues::record_failed`]).
///
/// `excluded` are the equations whose attempts failed, `contingent` the lowest stack depth any
/// failure, or any undecided `requires`, was contingent on, `reads` what its attempts read of
/// their surroundings ([`Reads`]), and `exhausted` whether an attempt's lineage ran out of
/// iteration budget, in which case its failure may be the budget's and it is not recorded.
///
/// `facts_from` is where the application's evaluation began among the path facts noted
/// (`crate::path_facts`): what was noted since then is the evaluation's, kept with its record.
#[derive(Default)]
struct UnspecifiedRetry {
    excluded: Vec<Arc<RewriteRule>>,
    contingent: Option<usize>,
    reads: Reads,
    exhausted: bool,
    facts_from: crate::path_facts::Marker,
    telemetry_from: crate::coverage::TelemetryMarker,
}

/// A rule condition being evaluated (`simplify_rule_predicates`): the rule and the term it is
/// evaluated for.
type ConditionKey = (String, Term);

/// The number of applications and condition keys a [`Reads`] lists before it keeps only the
/// sufficient check of its absences.
const READS_BOUND: usize = 256;

/// What an evaluation read of its surroundings, besides the term, the definition and what it is
/// given ([`EvaluationGiven`]): everything else that can make the same evaluation elsewhere
/// differ ([`UnspecifiedValues`]).
///
/// - `reached`: the deepest open attempt it reached below where it began (an occurrence cut for
///   it, or a record it reused that had reached it); the stack up to there is read.
/// - `absent`: the `Unspecified` applications it found with no attempt open (and evaluated, or
///   reused a record for).
/// - `active`: the rule-condition keys it found active, whose condition it left unsimplified;
///   `inserted`: those it found inactive, and evaluated.
/// - `console`: whether it reached a console hook, which reads the console when there is one: a
///   read takes the input from the console's position.
///
/// `absent` and `inserted` together hold at most [`READS_BOUND`] entries; past that `unbounded`
/// is set and they are dropped, and a record keeps only the sufficient check that nothing is open
/// or active now that was not when it began.
#[derive(Clone, Default)]
struct Reads {
    reached: Option<usize>,
    absent: FxHashSet<Term>,
    active: FxHashSet<ConditionKey>,
    inserted: FxHashSet<ConditionKey>,
    unbounded: bool,
    console: bool,
}

impl Reads {
    fn absent(&mut self, application: &Term) {
        if !self.unbounded {
            self.absent.insert(application.clone());
            self.bound();
        }
    }

    fn key(&mut self, key: &ConditionKey, active: bool) {
        if active {
            self.active.insert(key.clone());
        } else if !self.unbounded {
            self.inserted.insert(key.clone());
            self.bound();
        }
    }

    fn bound(&mut self) {
        if self.absent.len() + self.inserted.len() > reads_bound() {
            self.unbounded = true;
            self.absent = FxHashSet::default();
            self.inserted = FxHashSet::default();
        }
    }

    /// Add what `other` read, keeping of its `reached` only a depth below `below`.
    fn merge(&mut self, other: &Reads, below: usize) {
        self.reached = max_depth(self.reached, other.reached.filter(|&depth| depth < below));
        self.active.extend(other.active.iter().cloned());
        self.console |= other.console;
        if other.unbounded {
            self.unbounded = true;
            self.absent = FxHashSet::default();
            self.inserted = FxHashSet::default();
        } else if !self.unbounded {
            self.absent.extend(other.absent.iter().cloned());
            self.inserted.extend(other.inserted.iter().cloned());
            self.bound();
        }
    }
}

/// One attempt of a function equation `rule` on an `Unspecified` `application`, which a lineage
/// took as a step and keeps open until it reaches its outcome: the attempt is the equation's
/// `requires`, its step, and every round of the lineage after it.
///
/// The equation `application = rhs requires R` gives the application a value only if its
/// derivation does not state it through an application whose value is still being computed.
/// While the attempt is open, the application is on the evaluation stack, and evaluation leaves
/// every occurrence it reaches of an application on that stack as it is
/// (`UnspecifiedEvaluation`). Leaving an occurrence as it is, is the identity, so every result
/// of the lineage is still equal to the application; but a result that holds such an occurrence
/// states the application through itself (`c = 1 +Int c`), or through an application an
/// enclosing attempt is computing, and is no value of it. So the lineage decides the attempt on
/// its outcome (`failed_unspecified_frame`): it fails exactly when the outcome, its term or a
/// condition added since the step, holds an occurrence cut while the attempt was the innermost
/// one open. A failed attempt is undone entirely: the lineage returns to `before`, the state it
/// had before the step (its result so far, the provenance of an undefined term, the budget, the
/// console, the diagnostics), so a discarded attempt has no effect, and the application is
/// tried again without `rule`, continuing its evaluation `history` (`UnspecifiedRetry`); as it
/// applied, `rule` still keeps lower-priority equations from applying in its place.
struct UnspecifiedFrame {
    evaluation: UnspecifiedEvaluation,
    application: Term,
    rule: Arc<RewriteRule>,
    history: UnspecifiedRetry,
    before: LineageState,
}

/// The state of a lineage before a step on an `Unspecified` application, to which it returns if
/// that attempt fails.
struct LineageState {
    accumulated: AccumulatedMark,
    total_step: Option<TotalStep>,
    /// How many of the lineage's ceil steps (`Lineage::ceil_steps`) were taken before.
    ceil_steps: usize,
    remaining: usize,
    io: Option<ExecutionIoState>,
    diagnostics: diagnostic::EmissionMark,
}

/// The latest attempt of `frames` that fails on the lineage's outcome `end`, with the conditions
/// accumulated since its step (`UnspecifiedFrame`), and the lowest depth below its own it was
/// contingent on; `None` when every attempt gives its application a value.
///
/// The latest attempt is decided first: the earlier ones are open around it, and its retry may
/// change the outcome they are decided on.
fn failed_unspecified_frame(
    frames: &[UnspecifiedFrame],
    end: &Term,
    accumulated: &Accumulated,
) -> Option<FailedFrame> {
    frames.iter().enumerate().rev().find_map(|(index, frame)| {
        let cuts = frame.evaluation.cuts();
        if cuts.is_empty() {
            return None;
        }
        let held = held_cuts(
            &cuts,
            end,
            accumulated
                .constraints_since(&frame.before.accumulated)
                .iter()
                .map(Conjunct::predicate),
        );
        (!held.is_empty()).then(|| FailedFrame {
            index,
            contingent: held
                .into_iter()
                .filter(|&depth| depth < frame.evaluation.depth)
                .min(),
        })
    })
}

/// An attempt that failed ([`failed_unspecified_frame`]): its index in the lineage's frames, and
/// the lowest stack depth below its own that an occurrence held by its outcome was cut at.
struct FailedFrame {
    index: usize,
    contingent: Option<usize>,
}

/// The stack depths of the cut occurrences `cuts` that `term` or `conditions` still hold.
fn held_cuts<'a>(
    cuts: &[(Term, usize)],
    term: &Term,
    conditions: impl IntoIterator<Item = &'a Predicate>,
) -> Vec<usize> {
    let cut = cuts.iter().cloned().collect::<FxHashMap<Term, usize>>();
    let mut held = Vec::new();
    let mut visited = FxHashSet::default();
    let mut pending = vec![term.clone()];
    for condition in conditions {
        condition.visit_terms(&mut |term| pending.push(term.clone()));
    }
    while let Some(term) = pending.pop() {
        if !visited.insert(term.clone()) {
            continue;
        }
        if let Some(&depth) = cut.get(&term) {
            held.push(depth);
            continue;
        }
        push_children(&term, &mut pending);
    }
    held
}

fn min_depth(left: Option<usize>, right: Option<usize>) -> Option<usize> {
    match (left, right) {
        (Some(left), Some(right)) => Some(left.min(right)),
        (depth, None) | (None, depth) => depth,
    }
}

fn max_depth(left: Option<usize>, right: Option<usize>) -> Option<usize> {
    left.max(right)
}

thread_local! {
    /// The applications whose hook left them `Unspecified` and on which this thread has an
    /// equation attempt open, outermost first.
    static UNSPECIFIED_EVALUATIONS: RefCell<UnspecifiedStack> =
        RefCell::new(UnspecifiedStack::default());

    /// The records of [`UnspecifiedValues`], kept while a scope is open.
    static UNSPECIFIED_VALUES: RefCell<RecordTable> = RefCell::new(RecordTable::default());
}

#[cfg(feature = "test-switches")]
thread_local! {
    /// Whether this thread reuses evaluations of `Unspecified` applications
    /// ([`without_unspecified_reuse`]).
    static UNSPECIFIED_REUSE: Cell<bool> = const { Cell::new(true) };
}

/// Run `action` with the reuse of `Unspecified` evaluations turned off on this thread: no value a
/// nested lineage computed and no failed evaluation is recorded or served
/// ([`UnspecifiedValues`]), so every application is evaluated afresh where it is reached. Reuse is
/// memoization, so the results must not change; tests compare the two. Only with the
/// `test-switches` feature, which no normal build enables.
#[cfg(feature = "test-switches")]
pub fn without_unspecified_reuse<T>(action: impl FnOnce() -> T) -> T {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            UNSPECIFIED_REUSE.set(self.0);
        }
    }
    let _restore = Restore(UNSPECIFIED_REUSE.replace(false));
    action()
}

#[cfg(feature = "test-switches")]
thread_local! {
    /// The bound of a [`Reads`] on this thread ([`with_reads_bound`]).
    static READS_BOUND_NOW: Cell<usize> = const { Cell::new(READS_BOUND) };
}

/// Run `action` with [`Reads`] bounded at `bound` entries on this thread in place of
/// [`READS_BOUND`], so that a test reaches the check a record keeps past its bound with small
/// definitions. Only with the `test-switches` feature.
#[cfg(feature = "test-switches")]
pub fn with_reads_bound<T>(bound: usize, action: impl FnOnce() -> T) -> T {
    struct Restore(usize);
    impl Drop for Restore {
        fn drop(&mut self) {
            READS_BOUND_NOW.set(self.0);
        }
    }
    let _restore = Restore(READS_BOUND_NOW.replace(bound));
    action()
}

/// The number of entries a [`Reads`] lists before it keeps only the sufficient check:
/// [`READS_BOUND`], except under `with_reads_bound` (feature `test-switches`).
#[inline(always)]
fn reads_bound() -> usize {
    #[cfg(feature = "test-switches")]
    {
        READS_BOUND_NOW.get()
    }
    #[cfg(not(feature = "test-switches"))]
    {
        READS_BOUND
    }
}

#[cfg(feature = "test-switches")]
thread_local! {
    /// How many times this thread found a rule condition it was asked to evaluate already being
    /// evaluated ([`condition_reentries`]).
    static CONDITION_REENTRIES: Cell<u64> = const { Cell::new(0) };
}

/// How many times this thread found a rule condition it was asked to evaluate already being
/// evaluated for the same term, and left it unsimplified (`simplify_rule_predicates`). Only with
/// the `test-switches` feature: a test uses it to tell an outcome that this re-entry left
/// undecided.
#[cfg(feature = "test-switches")]
pub fn condition_reentries() -> u64 {
    CONDITION_REENTRIES.get()
}

#[inline(always)]
fn note_condition_reentry() {
    #[cfg(feature = "test-switches")]
    CONDITION_REENTRIES.set(CONDITION_REENTRIES.get() + 1);
}

/// Whether evaluations of `Unspecified` applications are reused: always, except under
/// `without_unspecified_reuse` (feature `test-switches`).
#[inline(always)]
fn unspecified_reuse() -> bool {
    #[cfg(feature = "test-switches")]
    {
        UNSPECIFIED_REUSE.get()
    }
    #[cfg(not(feature = "test-switches"))]
    {
        true
    }
}

#[derive(Default)]
struct UnspecifiedStack {
    entries: Vec<StackEntry>,
    /// The depth of the innermost entry of each application. Evaluation enters an application
    /// only when it is not on the stack; the one entry nested in another of its own application
    /// is a probe of a sibling of the equation that applied there (`scan::note_tie`), which
    /// hides the outer entry until it is removed ([`StackEntry::shadows`]).
    depths: FxHashMap<Term, usize>,
    /// At each depth, the prefix of the entry last removed there, which an entry for the same
    /// application on the same prefix shares, so that equal prefixes are mostly one object.
    vacated: Vec<Option<Arc<StackPrefix>>>,
    /// The equation attempts that note the lowest depth of an occurrence cut while they run,
    /// innermost last ([`CutWatch`]).
    watches: Vec<CutWatchState>,
}

/// An open attempt's application, with the occurrences evaluation cut while that attempt was the
/// innermost one open: each occurrence with the depth of the stack entry it was cut for.
/// `prefix` is the applications of this entry and every entry below it, and `reads` what the
/// evaluation read of its surroundings while this entry was the innermost one open, or in an
/// entry above it that was removed ([`Reads`], `reached` below this entry's own depth).
struct StackEntry {
    application: Term,
    cuts: Vec<(Term, usize)>,
    prefix: Arc<StackPrefix>,
    reads: Reads,
    /// The depth of the entry below of the same application that this one hides, if any: the
    /// application's depth again once this entry is removed, so an occurrence the outer
    /// attempt's lineage reaches later is still found on the stack.
    shadows: Option<usize>,
}

/// The applications on the evaluation stack from the bottom up to one entry, as a list sharing
/// its tail with the entries below.
struct StackPrefix {
    application: Term,
    below: Option<Arc<StackPrefix>>,
}

impl StackPrefix {
    /// Whether the two prefixes hold the same applications at the same depths.
    fn same(left: &Arc<Self>, right: &Arc<Self>) -> bool {
        let (mut left, mut right) = (left, right);
        loop {
            if Arc::ptr_eq(left, right) {
                return true;
            }
            if left.application != right.application {
                return false;
            }
            match (&left.below, &right.below) {
                (Some(below_left), Some(below_right)) => {
                    left = below_left;
                    right = below_right;
                }
                (None, None) => return true,
                _ => return false,
            }
        }
    }
}

/// An `Unspecified` application with an equation attempt open on it, from the equation's
/// `requires` to the end of the lineage that took its step ([`UnspecifiedFrame`]).
///
/// Evaluation that reaches an application on the stack leaves that occurrence as it is
/// ([`Self::reenter`]): its value is what an open attempt is computing. The occurrence is
/// recorded as cut for the innermost open attempt, whose outcome then gives no value if it still
/// holds it. If the reached application is that attempt's own, the attempt states it through
/// itself. If it is one below, an enclosing attempt's, the innermost attempt has failed only for
/// want of a value an enclosing attempt is computing; that failure is contingent, and the
/// innermost attempt's application is tried with its other equations. If none gives a value, the
/// application stays unevaluated, and that occurrence is in turn cut, at the reached depth, for
/// the attempt that holds it ([`Self::cut`], from `simplify_root`), so contingency is handed down
/// one open attempt at a time, and a failed attempt's cuts are dropped with it. An application of
/// any other kind whose equation's condition stayed undecided after reaching a cut occurrence is
/// left unevaluated for want of that value too, and is cut in the same way ([`CutWatch`]).
///
/// Each attempt is nested in the ones open when it started, so the entries form a stack;
/// dropping an entry removes it and every entry above it.
struct UnspecifiedEvaluation {
    depth: usize,
}

impl UnspecifiedEvaluation {
    fn enter(application: &Term) -> Self {
        UNSPECIFIED_EVALUATIONS.with_borrow_mut(|stack| {
            let depth = stack.entries.len();
            let below = stack.entries.last().map(|entry| Arc::clone(&entry.prefix));
            let prefix = match stack.vacated.get(depth) {
                Some(Some(vacated))
                    if vacated.application == *application
                        && match (&vacated.below, &below) {
                            (Some(left), Some(right)) => Arc::ptr_eq(left, right),
                            (None, None) => true,
                            _ => false,
                        } =>
                {
                    Arc::clone(vacated)
                }
                _ => Arc::new(StackPrefix {
                    application: application.clone(),
                    below,
                }),
            };
            let shadows = stack.depths.insert(application.clone(), depth);
            stack.entries.push(StackEntry {
                application: application.clone(),
                cuts: Vec::new(),
                prefix,
                reads: Reads::default(),
                shadows,
            });
            Self { depth }
        })
    }

    /// Whether an attempt is open on `application`; if so, the occurrence is cut for the
    /// innermost open attempt.
    fn reenter(application: &Term) -> bool {
        UNSPECIFIED_EVALUATIONS.with_borrow_mut(|stack| {
            let Some(&depth) = stack.depths.get(application) else {
                if let Some(innermost) = stack.entries.last_mut() {
                    innermost.reads.absent(application);
                }
                return false;
            };
            record_cut(stack, application, depth);
            true
        })
    }

    /// Record that `application` was left unevaluated only for want of the value an attempt at
    /// `depth` is computing: it is cut, at that depth, for the innermost open attempt.
    fn cut(application: &Term, depth: usize) {
        UNSPECIFIED_EVALUATIONS.with_borrow_mut(|stack| record_cut(stack, application, depth));
    }

    /// Record that the innermost open attempt read what a record it reused read
    /// ([`UnspecifiedValues::recorded`]).
    fn reach(reads: &Reads) {
        UNSPECIFIED_EVALUATIONS.with_borrow_mut(|stack| {
            let depth = stack.entries.len().saturating_sub(1);
            if let Some(innermost) = stack.entries.last_mut() {
                innermost.reads.merge(reads, depth);
            }
        });
    }

    /// Record that the innermost open attempt found the rule-condition `key` active, or not.
    fn read_key(key: &ConditionKey, active: bool) {
        UNSPECIFIED_EVALUATIONS.with_borrow_mut(|stack| {
            if let Some(innermost) = stack.entries.last_mut() {
                innermost.reads.key(key, active);
            }
        });
    }

    /// Record that the innermost open attempt reached a console hook.
    fn read_console() {
        UNSPECIFIED_EVALUATIONS.with_borrow_mut(|stack| {
            if let Some(innermost) = stack.entries.last_mut() {
                innermost.reads.console = true;
            }
        });
    }

    /// Whether any attempt is open.
    fn any_open() -> bool {
        UNSPECIFIED_EVALUATIONS.with_borrow(|stack| !stack.entries.is_empty())
    }

    /// The occurrences cut for this attempt so far.
    fn cuts(&self) -> Vec<(Term, usize)> {
        UNSPECIFIED_EVALUATIONS.with_borrow(|stack| {
            stack
                .entries
                .get(self.depth)
                .map(|entry| entry.cuts.clone())
                .unwrap_or_default()
        })
    }

    /// The lowest depth below this attempt's own at which an occurrence was cut for it.
    fn contingent_cut(&self) -> Option<usize> {
        self.cuts()
            .into_iter()
            .map(|(_, depth)| depth)
            .filter(|&depth| depth < self.depth)
            .min()
    }

    /// What this attempt read of its surroundings while it was open, an open attempt reached
    /// counting only below its own depth.
    fn reads_below(&self) -> Reads {
        UNSPECIFIED_EVALUATIONS.with_borrow(|stack| {
            let mut reads = Reads::default();
            if let Some(entry) = stack.entries.get(self.depth) {
                reads.merge(&entry.reads, self.depth);
            }
            reads
        })
    }
}

fn record_cut(stack: &mut UnspecifiedStack, application: &Term, depth: usize) {
    let level = stack.entries.len();
    if let Some(watch) = stack.watches.last_mut()
        && watch.level == level
    {
        watch.lowest = min_depth(watch.lowest, Some(depth));
    }
    if let Some(innermost) = stack.entries.last_mut() {
        // An occurrence of its own application is its own work; only an attempt below it is a
        // read of its surroundings.
        if depth + 1 < level {
            innermost.reads.reached = max_depth(innermost.reads.reached, Some(depth));
        }
        if !innermost.cuts.iter().any(|(cut, _)| cut == application) {
            innermost.cuts.push((application.clone(), depth));
        }
    }
}

impl Drop for UnspecifiedEvaluation {
    fn drop(&mut self) {
        UNSPECIFIED_EVALUATIONS.with_borrow_mut(|stack| {
            let UnspecifiedStack {
                entries,
                depths,
                vacated,
                ..
            } = stack;
            let start = self.depth.min(entries.len());
            let mut reads = Reads::default();
            for (depth, entry) in entries.drain(start..).enumerate() {
                let depth = start + depth;
                // The application is at the depth of the entry this one hid, if that entry
                // stays; an entry hidden that is removed here too was itself handled first.
                match entry.shadows {
                    Some(below) if below < start => {
                        depths.insert(entry.application.clone(), below);
                    }
                    Some(_) => {}
                    None => {
                        depths.remove(&entry.application);
                    }
                }
                if vacated.len() <= depth {
                    vacated.resize(depth + 1, None);
                }
                vacated[depth] = Some(entry.prefix);
                // What a removed attempt read (an open attempt reached below this one) was read
                // by the work of the attempt now innermost.
                reads.merge(&entry.reads, start);
            }
            if let Some(innermost) = entries.last_mut() {
                innermost.reads.merge(&reads, start - 1);
            }
        });
    }
}

/// What a [`CutWatch`] has noted.
struct CutWatchState {
    level: usize,
    lowest: Option<usize>,
}

/// The lowest stack depth of an occurrence cut, while one equation attempt runs that opens no
/// entry of its own (`apply_theory_noting_cuts`: every root scan but an `Unspecified`
/// application's function equations), for the innermost attempt open when it started. An
/// occurrence cut for an attempt opened during it is that attempt's own, and reaches this one only
/// if that application is left unevaluated for want of it ([`UnspecifiedEvaluation::cut`]).
struct CutWatch;

impl CutWatch {
    fn start() -> Self {
        UNSPECIFIED_EVALUATIONS.with_borrow_mut(|stack| {
            let level = stack.entries.len();
            stack.watches.push(CutWatchState {
                level,
                lowest: None,
            });
        });
        CutWatch
    }

    fn lowest(&self) -> Option<usize> {
        UNSPECIFIED_EVALUATIONS
            .with_borrow(|stack| stack.watches.last().and_then(|watch| watch.lowest))
    }
}

impl Drop for CutWatch {
    fn drop(&mut self) {
        UNSPECIFIED_EVALUATIONS.with_borrow_mut(|stack| {
            stack.watches.pop();
        });
    }
}

/// The assumptions of an evaluation by content: its known predicates other than `\top` (an
/// assumption that holds trivially assumes nothing) and its path-condition replacements.
struct AssumptionContent {
    predicates: Vec<Predicate>,
    substitution: Substitution,
    replacements: Vec<(Term, Term)>,
}

impl AssumptionContent {
    fn of(assumptions: &TermAssumptions<'_>) -> Self {
        Self {
            predicates: assumptions
                .predicates
                .iter()
                .filter(|predicate| **predicate != Predicate::True)
                .cloned()
                .collect(),
            substitution: assumptions.path_condition.substitution.clone(),
            replacements: assumptions.path_condition.replacements.clone(),
        }
    }

    fn holds(&self, assumptions: &TermAssumptions<'_>) -> bool {
        self.predicates.iter().eq(assumptions
            .predicates
            .iter()
            .filter(|predicate| **predicate != Predicate::True))
            && self.replacements == assumptions.path_condition.replacements
            && self.substitution == assumptions.path_condition.substitution
    }

    /// A hash of the predicates of `assumptions` other than `\top`: assumptions of the same
    /// content ([`Self::holds`]) have the same hash. The path condition is left to
    /// [`Self::holds`].
    fn hash(assumptions: &TermAssumptions<'_>) -> u64 {
        use std::hash::{Hash, Hasher};
        let mut hasher = rustc_hash::FxHasher::default();
        for predicate in assumptions
            .predicates
            .iter()
            .filter(|predicate| **predicate != Predicate::True)
        {
            predicate.hash(&mut hasher);
        }
        hasher.finish()
    }
}

/// The evaluation of an `Unspecified` application recorded for reuse: the value a nested lineage
/// gave it, with the equation of its first step, or a failed evaluation, which ended with it
/// unevaluated after some attempt failed: the equations that failed and the contingency it
/// handed on ([`UnspecifiedRetry`]).
///
/// Each records the path facts its evaluation noted (`crate::path_facts`), undone attempts
/// included, which a served record notes again: the serving evaluation takes the values the
/// recorded one took.
#[derive(Clone)]
enum RecordedOutcome {
    Value(Simplification, Arc<RewriteRule>, FactSet),
    Failed {
        excluded: Vec<Arc<RewriteRule>>,
        contingent: Option<usize>,
        facts: FactSet,
    },
}

/// What an evaluation of an `Unspecified` application is given besides the application and the
/// definition: the assumptions, the options and the active rule-condition keys it runs under,
/// the console's read position (if there is a console) and the solver that decides its
/// conditions.
struct EvaluationGiven<'a> {
    assumptions: &'a TermAssumptions<'a>,
    options: SimplificationOptions,
    active: &'a ActiveConditions,
    console: Option<usize>,
    solver: &'a dyn SmtSolver,
}

/// The solver by identity (`SmtSolver::identity`, its address but through a forwarding counter):
/// a nested simplification (a ceil equation's predicates) decides its conditions with another
/// solver than the evaluation around it, which may decide fewer.
fn solver_address(solver: &dyn SmtSolver) -> usize {
    solver.identity()
}

/// One recorded evaluation, with everything a fresh evaluation at another point would read
/// differently ([`UnspecifiedValues`]).
struct Record {
    outcome: RecordedOutcome,
    assumptions: AssumptionContent,
    options: SimplificationOptions,
    solver: usize,
    /// The console's read position when the evaluation began, if there was a console.
    console: Option<usize>,
    reads: Reads,
    /// The stack up to `reads.reached`.
    reached: Option<Arc<StackPrefix>>,
    /// The stack and the active rule-condition keys when the evaluation began.
    stack: Option<Arc<StackPrefix>>,
    active: ActiveConditions,
    /// The evaluation mode it ran in (`crate::evaluation`). Records live only while a lineage is
    /// open, and the mode changes only where an execution, a search or an effect observer
    /// begins, never inside a lineage, so a record is never looked up in another mode than the
    /// one it was made in: the mode is not part of what a lookup compares.
    evaluation: EvaluationMode,
    coverage_open: bool,
    tie_matched: Vec<String>,
    definedness_trusted: Vec<String>,
}

impl Record {
    /// Whether an evaluation of the application now would read what this one read at every step,
    /// and so compute the same outcome.
    fn holds(&self, stack: &UnspecifiedStack, given: &EvaluationGiven<'_>) -> bool {
        debug_assert_eq!(
            self.evaluation,
            crate::evaluation::current(),
            "a record of an Unspecified evaluation is looked up in another mode than its own"
        );
        if (!self.coverage_open && crate::coverage::collecting_telemetry())
            || self.options != given.options
            || self.solver != solver_address(given.solver)
            || (self.reads.console && self.console != given.console)
            || !self.assumptions.holds(given.assumptions)
        {
            return false;
        }
        let active = given.active;
        // The open attempts it reached are open at the same depths.
        let same_reached = match (self.reads.reached, &self.reached) {
            (Some(depth), Some(prefix)) => stack
                .entries
                .get(depth)
                .is_some_and(|entry| StackPrefix::same(&entry.prefix, prefix)),
            (None, None) => true,
            _ => false,
        };
        if !same_reached || !self.reads.active.iter().all(|key| active.contains(key)) {
            return false;
        }
        // No key it inserted is active now: none is active that was not when it began, or none of
        // those it inserted.
        let keys = active.is_subset(&self.active)
            || (!self.reads.unbounded
                && active.iter().all(|key| !self.reads.inserted.contains(key)));
        if !keys {
            return false;
        }
        // No application it found not open is open now. Up to `reached` the stack is the one it
        // began on, whose applications it found open; above, every application open now was open
        // when it began, or is none of those it found not open.
        let above = &stack.entries[self.reads.reached.map_or(0, |depth| depth + 1)..];
        if above.is_empty() {
            return true;
        }
        let top = &stack.entries[stack.entries.len() - 1].prefix;
        if let Some(begun) = &self.stack
            && StackPrefix::same(top, begun)
        {
            return true;
        }
        let mut begun = FxHashSet::default();
        let mut prefix = self.stack.as_ref();
        while let Some(link) = prefix {
            begun.insert(&link.application);
            prefix = link.below.as_ref();
        }
        above.iter().all(|entry| begun.contains(&entry.application))
            || (!self.reads.unbounded
                && above
                    .iter()
                    .all(|entry| !self.reads.absent.contains(&entry.application)))
    }
}

/// The records of evaluations of `Unspecified` applications ([`UnspecifiedValues`]): those of
/// each application, by the hash of the predicates they were made under
/// ([`AssumptionContent::hash`]), in the order they were made.
///
/// A record is served only under assumptions of the same content ([`Record::holds`]), which have
/// the same hash, so every record that could be served is in the list of that hash; that list
/// keeps the order of the records in it, so its first record that holds is the first of all the
/// application's records that holds. Indexing changes which records a lookup scans, not which
/// one it serves.
#[derive(Default)]
struct RecordTable {
    scopes: usize,
    records: FxHashMap<Term, FxHashMap<u64, Vec<Record>>>,
}

/// Run `action` with this thread's records of `Unspecified` evaluations ([`UnspecifiedValues`])
/// set aside: what `action` records is dropped when it ends, and the enclosing records come back
/// unchanged, also when it unwinds. Work done only to describe a run (`coverage::isolated`) thus
/// leaves no record a later evaluation of the run would be served from.
pub(crate) fn unspecified_values_aside<T>(action: impl FnOnce() -> T) -> T {
    struct Restore(Option<RecordTable>);
    impl Drop for Restore {
        fn drop(&mut self) {
            if let Some(table) = self.0.take() {
                UNSPECIFIED_VALUES.set(table);
            }
        }
    }
    let _restore = Restore(Some(UNSPECIFIED_VALUES.take()));
    crate::coverage::telemetry_log_aside(action)
}

/// The evaluations of `Unspecified` applications kept for reuse while a lineage that took a step
/// on one is open, so that an application evaluated in an attempt that failed is not evaluated
/// again when the next equation, or a rule condition, reaches it.
///
/// A lineage opens a scope when it takes its first step on an `Unspecified` application, the
/// only kind of lineage that retries, and closes it when it ends; the records are kept until the
/// outermost scope closes. A nested lineage whose first step was on such an application, and
/// whose attempts all gave values, records the application's value
/// ([`Self::record_in_enclosing`]); an evaluation that ended with the application unevaluated
/// after some attempt failed records the equations that failed and the contingency it handed on
/// ([`Self::record_failed`]). A value is recorded only if its derivation had no console effect,
/// no exhausted budget and no undefined term, a failure only if no attempt ran out of budget.
///
/// Reuse is memoization: a record is served ([`Self::recorded`]) only where an evaluation of the
/// application would read of its surroundings what the recorded one read ([`Reads`]): the open
/// attempts it reached at the same depths, none of the applications it found not open, the
/// rule-condition keys it found active and none of those it inserted, the console at the same
/// position (or no console) if it reached a console hook, the same options, the same solver and
/// the same assumptions by content (`\top` being no assumption) and the same path condition
/// ([`EvaluationGiven`]). The evaluation is a function of those reads, so it would compute the
/// recorded outcome; a served value is that evaluation's value, and a served failure starts the
/// evaluation as its last retry, the failed equations excluded and the same contingency handed
/// on. Results differ in nothing but the budget: a reused outcome does not spend what the
/// evaluation would. Diagnostics may differ: serving a record emits none of the diagnostics its
/// evaluation emitted, so one that the evaluation would emit again at the point of reuse is
/// missing there, and is not reported at all when the recorded evaluation emitted it inside an
/// attempt that was undone, which discarded it. Path facts do not differ: a record keeps the
/// marks of open values its evaluation noted, undone attempts included, and serving it notes
/// them again (`crate::path_facts`). What the record read is added to the evaluation
/// that serves it ([`UnspecifiedEvaluation::reach`]).
///
/// A conjunct of a rule condition is evaluated under the other conjuncts not yet decided as
/// assumptions (`simplify_predicates_with_budget`; one decided to hold is `\top`, no
/// assumption), so it shares records with the evaluation around it when it is the only conjunct
/// left open: then its assumptions have the content of those around it. While two or more stay
/// open (`C1 andBool C2`, or a conjunct beside a definedness obligation that stays open), each
/// shares records only with evaluations under the same other open conjuncts.
struct UnspecifiedValues;

impl UnspecifiedValues {
    fn open() -> Self {
        UNSPECIFIED_VALUES.with_borrow_mut(|table| table.scopes += 1);
        crate::coverage::telemetry_log_enter();
        Self
    }

    /// The recorded evaluation of `application` that an evaluation now would repeat, with what it
    /// read.
    #[allow(clippy::type_complexity)]
    fn recorded(
        application: &Term,
        given: &EvaluationGiven<'_>,
    ) -> Option<(RecordedOutcome, Reads, Vec<String>, Vec<String>)> {
        if !unspecified_reuse() {
            return None;
        }
        UNSPECIFIED_VALUES.with_borrow(|table| {
            let records = table
                .records
                .get(application)?
                .get(&AssumptionContent::hash(given.assumptions))?;
            UNSPECIFIED_EVALUATIONS.with_borrow(|stack| {
                records
                    .iter()
                    .find(|record| record.holds(stack, given))
                    .map(|record| {
                        (
                            record.outcome.clone(),
                            record.reads.clone(),
                            record.tie_matched.clone(),
                            record.definedness_trusted.clone(),
                        )
                    })
            })
        })
    }

    fn record(
        application: &Term,
        outcome: RecordedOutcome,
        mut reads: Reads,
        begun_below: usize,
        given: &EvaluationGiven<'_>,
        telemetry: (bool, Vec<String>, Vec<String>),
    ) {
        if !unspecified_reuse() || UNSPECIFIED_VALUES.with_borrow(|table| table.scopes == 0) {
            return;
        }
        // A key it found active that it had inserted itself, and that was not active when it
        // began, is a read of its own work: it was active only inside its own evaluation of that
        // condition. A key active when it began is a read of its surroundings wherever it was
        // found active, even if the evaluation also met it where it was not (a condition decided
        // with no rule condition active).
        if !reads.unbounded {
            let inserted = std::mem::take(&mut reads.inserted);
            reads
                .active
                .retain(|key| !inserted.contains(key) || given.active.contains(key));
            reads.inserted = inserted;
        }
        let (reached, stack) = UNSPECIFIED_EVALUATIONS.with_borrow(|stack| {
            let prefix = |depth: usize| {
                stack
                    .entries
                    .get(depth)
                    .map(|entry| Arc::clone(&entry.prefix))
            };
            (
                reads.reached.and_then(prefix),
                begun_below.checked_sub(1).and_then(prefix),
            )
        });
        if reads.reached.is_some() && reached.is_none() {
            return;
        }
        let (coverage_open, tie_matched, definedness_trusted) = telemetry;
        let record = Record {
            outcome,
            assumptions: AssumptionContent::of(given.assumptions),
            options: given.options,
            solver: solver_address(given.solver),
            console: given.console,
            reads,
            reached,
            stack,
            active: given.active.clone(),
            evaluation: crate::evaluation::current(),
            coverage_open,
            tie_matched,
            definedness_trusted,
        };
        let hash = AssumptionContent::hash(given.assumptions);
        UNSPECIFIED_VALUES.with_borrow_mut(|table| {
            table
                .records
                .entry(application.clone())
                .or_default()
                .entry(hash)
                .or_default()
                .push(record);
        });
    }

    /// Record the evaluation `history` of `application`, which ended with the application
    /// unevaluated, begun on the stack as it is now.
    fn record_failed(application: &Term, history: &UnspecifiedRetry, given: &EvaluationGiven<'_>) {
        let depth = UNSPECIFIED_EVALUATIONS.with_borrow(|stack| stack.entries.len());
        Self::record(
            application,
            RecordedOutcome::Failed {
                excluded: history.excluded.clone(),
                contingent: history.contingent,
                facts: crate::path_facts::since(history.facts_from),
            },
            history.reads.clone(),
            depth,
            given,
            crate::coverage::telemetry_since(history.telemetry_from),
        );
    }

    /// Record the value this lineage gave the application of its first `Unspecified` step
    /// `first`: the outcome `end` with what was accumulated since that step. `outside_ceil` are
    /// the lineage's ceil steps taken before it (`CeilStep`).
    fn record_in_enclosing(
        &self,
        first: &UnspecifiedFrame,
        outside_ceil: &[CeilStep],
        end: &Term,
        accumulated: &Accumulated,
        execution: Option<&ExecutionEvaluationContext>,
        given: &EvaluationGiven<'_>,
    ) {
        if !unspecified_reuse() {
            return;
        }
        let effect_free = match (execution, &first.before.io) {
            (Some(execution), Some(io)) => execution.unchanged_since(io),
            (None, None) => true,
            _ => false,
        };
        if !effect_free
            || accumulated.exhausted.is_some()
            || accumulated.undefined_term.is_some()
            || *end == first.application
        {
            return;
        }
        // What the evaluation read: its failed attempts, and the attempts of this lineage still
        // open, the first one's and those above it.
        let depth = first.evaluation.depth;
        let mut reads = first.history.reads.clone();
        UNSPECIFIED_EVALUATIONS.with_borrow(|stack| {
            for entry in stack.entries.iter().skip(depth) {
                reads.merge(&entry.reads, depth);
            }
        });
        // A `\bottom` the evaluation reached may have been named by the lineage's `total` step
        // taken before the evaluation began: that naming, and the record it noted, belong to the
        // step, not to the evaluation, so a lineage served the value under another `total` step
        // names that one (`Accumulated::since`).
        let outside = first
            .before
            .total_step
            .as_ref()
            .map(|step| &step.application);
        let result = accumulated.since(&first.before.accumulated, end.clone(), outside);
        let mut facts = crate::path_facts::since(first.history.facts_from);
        if let Some(outside) = outside
            && accumulated
                .bottom
                .as_ref()
                .is_some_and(|found| found.named.contains(outside))
        {
            facts.retain(|fact| !fact.is_total_record_of(outside));
        }
        // Likewise a ceil equation's record of an application the lineage rewrote before the
        // evaluation began belongs to that step, not to the evaluation.
        if !outside_ceil.is_empty() && accumulated.bottom.is_some() {
            facts.retain(|fact| {
                !outside_ceil
                    .iter()
                    .any(|step| fact.is_ceil_equation_record_of(&step.application))
            });
        }
        Self::record(
            &first.application,
            RecordedOutcome::Value(result, Arc::clone(&first.rule), facts),
            reads,
            depth,
            given,
            crate::coverage::telemetry_since(first.history.telemetry_from),
        );
    }
}

/// Run `action` with a lineage's records of `Unspecified` evaluations open
/// ([`UnspecifiedValues`]), as a lineage that took a step on one holds them, for a test of work
/// that asks whether they are.
#[cfg(test)]
pub(crate) fn with_unspecified_values_open<T>(action: impl FnOnce() -> T) -> T {
    let _open = UnspecifiedValues::open();
    action()
}

impl Drop for UnspecifiedValues {
    fn drop(&mut self) {
        crate::coverage::telemetry_log_leave();
        UNSPECIFIED_VALUES.with_borrow_mut(|table| {
            table.scopes -= 1;
            if table.scopes == 0 {
                table.records.clear();
            }
        });
    }
}

/// The hook of `application`, when it is an application of a hooked symbol.
pub(crate) fn application_hook(application: &Term) -> Option<&str> {
    match application.kind() {
        TermKind::Application { symbol, .. } => symbol.attributes.hook.as_deref(),
        _ => None,
    }
}

/// The definedness of the arguments of a hooked application the hook has evaluated: the
/// `ceil_term` obligations of every argument, without duplicates and without those already among
/// `known_predicates`, which the caller's result is taken under.
///
/// The obligations are open, not a refutation: the application is not `\bottom`, so no
/// `undefined_term` is reported. A `ceil_free` argument contributes nothing, so evaluation over
/// values and constructor terms is unchanged. An obligation whose term also occurs in the
/// hook's value is kept: it is redundant there, and a redundant conjunct is sound. A hook's
/// result receives them only through `condition::ResultConditions::hook_arguments`, which records
/// every member as an obligation.
///
/// An operand of `KEQUAL.ite`, `BOOL.andThen` or `BOOL.orElse` that is not evaluated (the one
/// a literal deciding operand discards, or every operand but the deciding one while that is not
/// a literal) states its definedness only as deferred atoms (`crate::deferred`), never through
/// `ceil_term`, whose decision evaluates; an operand whose definedness depends on an impure
/// application is the [`DeferredOutcome`].
///
/// The operands the hook evaluated are facts of its result (`crate::deferred::EvaluatedOperands`,
/// from `before_children`, the application before its operands were simplified): the discarded
/// operand's occurrences of them are read as their values, and no atom is stated over a subterm
/// of one of them.
pub(crate) fn hook_argument_definedness(
    definition: &BackendDefinition,
    application: &Term,
    before_children: Option<&Term>,
    known_predicates: &[Predicate],
) -> Result<Vec<Predicate>, DeferredOutcome> {
    let TermKind::Application { arguments, .. } = application.kind() else {
        unreachable!("only applications have builtin hooks")
    };
    let deferred = deferred_positions(definition, application);
    let mut evaluated_facts = None;
    let mut obligations = Vec::new();
    for (position, argument) in arguments.iter().enumerate() {
        if argument.ceil_free() {
            continue;
        }
        let stated = if deferred.contains(&position) {
            let stated = match before_children {
                Some(before) => evaluated_facts
                    .get_or_insert_with(|| {
                        crate::deferred::EvaluatedOperands::of(
                            definition,
                            application,
                            before,
                            &deferred,
                        )
                    })
                    .discarded_obligations(definition, argument)?,
                None => deferred_obligations(definition, argument)?,
            };
            // A ground map or set the walk left an atom of its own (its keys are not apart by
            // shape alone, `ceil_free`) is decided by its row now: the operand's definedness is
            // then known where it is, and no open condition stands for it
            // (`crate::deferred::ground_collection_defined`). A refuted one makes the operand,
            // and so the strict application, `\bottom`.
            let stated = decide_ground_collections(definition, stated);
            // A fold by hooks showed the discarded operand undefined without stating an atom: the
            // strict application is `\bottom` by an operand a short-circuiting reading skips.
            if stated.contains(&Predicate::False) {
                crate::path_facts::note_short_circuit_reading(
                    application_hook(application),
                    ReadingOutcome::Undefined,
                    argument,
                );
            }
            stated
        } else {
            ceil_term(definition, argument)?
        };
        for obligation in stated {
            if !known_predicates.contains(&obligation) && !obligations.contains(&obligation) {
                obligations.push(obligation);
            }
        }
    }
    Ok(obligations)
}

/// `atoms`, the deferred atoms of an operand that is not evaluated, with each atom over a ground
/// map or set its row decides replaced by the decision: dropped where the collection is defined,
/// `\bottom` where it is not ([`crate::deferred::ground_collection_defined`]). Every other atom
/// stays.
fn decide_ground_collections(
    definition: &BackendDefinition,
    atoms: Vec<Predicate>,
) -> Vec<Predicate> {
    let mut decided = Vec::with_capacity(atoms.len());
    for atom in atoms {
        let verdict = match &atom {
            Predicate::Defined(subject) => {
                crate::deferred::ground_collection_defined(definition, subject)
            }
            _ => None,
        };
        match verdict {
            Some(true) => {}
            Some(false) => {
                if !decided.contains(&Predicate::False) {
                    decided.push(Predicate::False);
                }
            }
            None => decided.push(atom),
        }
    }
    decided
}

fn builtin_effect_result(
    definition: &BackendDefinition,
    application: &Term,
    effect: &BuiltinEffect,
) -> Result<Term, SimplificationError> {
    match effect {
        BuiltinEffect::UserLog(_) => {
            let Some(dotk) = definition.symbols().get(WellKnownSymbol::DotK.as_str()) else {
                return Err(SimplificationError::InvalidBuiltinResultSymbol {
                    hook: "IO.logString",
                    symbol: WellKnownSymbol::DotK.as_str(),
                });
            };
            if !dotk.sort_variables.is_empty() || !dotk.argument_sorts.is_empty() {
                return Err(SimplificationError::InvalidBuiltinResultSymbol {
                    hook: "IO.logString",
                    symbol: WellKnownSymbol::DotK.as_str(),
                });
            }
            let mut dotk = dotk.as_ref().clone();
            dotk.result_sort = application.sort();
            Ok(Term::application(Arc::new(dotk), Vec::new(), Vec::new()))
        }
    }
}

/// Whether `term` is one of the normalized value-like equation heads whose fixed point can be
/// retained in the term itself. Fully evaluated children exclude a closed parent whose child
/// scan was blocked, and the empty variable set keeps a symbolic application out of the cache.
/// The caller separately needs a [`NormalFormCertificate`]: complete equation selection and two
/// scans that ended in failed matches only (`TheoryScan::NotCacheable` and `TheoryScan::Blocked`
/// give none).
fn cacheable_equation_head(definition: &BackendDefinition, term: &Term) -> bool {
    let TermKind::Application {
        symbol, arguments, ..
    } = term.kind()
    else {
        return false;
    };
    term.attributes().variables.is_empty()
        && arguments
            .iter()
            .all(|argument| argument.attributes().evaluated)
        && crate::confluence::certified_root(definition, symbol)
}

#[allow(clippy::too_many_arguments)]
fn apply_theory<K: TermTheory>(
    definition: &BackendDefinition,
    term: &Term,
    assumptions: &TermAssumptions<'_>,
    options: SimplificationOptions,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
    indeterminate: &mut IndeterminateAttempts,
) -> SimplifyResult<TheoryScan<K>> {
    let known_predicates = assumptions.predicates;
    let untried = UntriedGuards {
        known_predicates,
        options,
        excluded: &[],
        path_condition_empty: assumptions.path_condition.is_empty(),
        active_conditions,
    };
    scan_term_theory::<K>(
        definition,
        term,
        indeterminate,
        &untried,
        |rule, set_aside, applied_instance| {
            apply_equation(
                definition,
                rule,
                term,
                known_predicates,
                options,
                active_conditions,
                solver,
                set_aside,
                applied_instance,
            )
        },
    )
}

/// [`apply_theory`] at a root step while an `Unspecified` attempt is open, noting in `contingent`
/// the lowest stack depth of an occurrence cut while an equation whose condition then stayed
/// undecided was tried ([`CutWatch`]).
///
/// That condition may hold for some values of the occurrence, which an open attempt is computing,
/// and be refuted for others, so the term it keeps unrewritten is kept for want of that value
/// (`UnspecifiedEvaluation`). A condition that held, or was refuted, with the occurrence as it is
/// holds, or is refuted, for every value of it.
#[allow(clippy::too_many_arguments)]
fn apply_theory_noting_cuts<K: TermTheory>(
    definition: &BackendDefinition,
    term: &Term,
    assumptions: &TermAssumptions<'_>,
    options: SimplificationOptions,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
    indeterminate: &mut IndeterminateAttempts,
    contingent: &mut Option<usize>,
) -> SimplifyResult<TheoryScan<K>> {
    if !UnspecifiedEvaluation::any_open() {
        return apply_theory::<K>(
            definition,
            term,
            assumptions,
            options,
            active_conditions,
            solver,
            indeterminate,
        );
    }
    let known_predicates = assumptions.predicates;
    let untried = UntriedGuards {
        known_predicates,
        options,
        excluded: &[],
        path_condition_empty: assumptions.path_condition.is_empty(),
        active_conditions,
    };
    scan_term_theory::<K>(
        definition,
        term,
        indeterminate,
        &untried,
        |rule, set_aside, applied_instance| {
            let watch = CutWatch::start();
            let attempt = apply_equation(
                definition,
                rule,
                term,
                known_predicates,
                options,
                active_conditions,
                solver,
                set_aside,
                applied_instance,
            )?;
            if let EquationAttempt::Indeterminate(_) = attempt {
                *contingent = min_depth(*contingent, watch.lowest());
            }
            Ok(attempt)
        },
    )
}

/// Decide the binding obligations of an equation instance whose `requires` holds
/// ([`MatchedEquation::decide`]). The obligations are simplified under the path condition first,
/// keyed by `anchor` against re-entry as `evaluate_equation_condition` does, and a verdict the
/// solver could not reach is reported as a diagnostic of the equation `rule`.
#[allow(clippy::too_many_arguments)]
fn decide_equation_bindings(
    definition: &BackendDefinition,
    rule: &RuleAttributes,
    anchor: Option<&Term>,
    matched: MatchedEquation,
    known_predicates: &[Predicate],
    options: SimplificationOptions,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
) -> SimplifyResult<DecidedEquation> {
    let decided = matched.decide(|obligations| {
        let decide = || {
            let obligations = if let Some(anchor) = anchor {
                simplify_rule_predicates_or_keep(
                    definition,
                    rule,
                    anchor,
                    obligations,
                    known_predicates,
                    options,
                    active_conditions,
                    solver,
                )?
            } else {
                obligations
            };
            // The obligations state the definedness of terms of the subject, which the
            // equation's variables are renamed apart from: none of them is the equation's.
            let verdict = decide_rule_condition(
                rule,
                &obligations,
                &BTreeSet::new(),
                known_predicates,
                solver,
            )?;
            Ok((verdict, obligations))
        };
        decide().layered()
    })??;
    Ok(decided)
}

/// Whether `substitution` binds an element variable to a pattern containing a set variable.
///
/// An element variable ranges over elements; a set variable over arbitrary patterns. An
/// equation `f(I) = rhs[I] requires R[I]` over an element variable `I` is an axiom for every
/// element `i`, and `f(t) = rhs[t]` for a term `t` follows only when `t` is functional: applied
/// to `f(@Y)`, the equation gives the union over the elements `y` of `@Y` of `rhs[y]`, which is
/// `rhs[@Y]` only when `rhs` and `R` are linear in `I`. The binding `I := t` with a set variable
/// in `t` therefore does not justify the substitution and the attempt stays indeterminate: the
/// subject is retained, and no other equation of the group fires in its place. The converse
/// direction, a rule-side set variable bound to any subject pattern, is sound and unaffected.
///
/// `Variable` orders by kind first and [`VariableKind::Set`] is the greater kind, so a value
/// holds a set variable exactly when its greatest variable is one: one look per binding,
/// whatever the number of variables the value holds.
pub(crate) fn binds_element_variable_to_set_pattern(substitution: &Substitution) -> bool {
    substitution.iter().any(|(variable, value)| {
        variable.kind == VariableKind::Element
            && value
                .attributes()
                .variables
                .last()
                .is_some_and(|greatest| greatest.kind == VariableKind::Set)
    })
}

/// Whether `substitution` binds an element variable to a pattern that has `subject` as a
/// subterm.
///
/// The instance of a ceil equation `\ceil(l) = q` under such a binding is
/// `\ceil(t) = \ceil(t) /\ q[t]` at the subject `t`: the binding's obligation contains the
/// subject's own definedness, so the instance says only that `\ceil(t)` implies `q[t]`. It
/// gives `\ceil(t)` no condition (`\ceil(X) = \top` over an element `X` holds of every element
/// and says nothing of whether `t` is one), and rewriting `\ceil(t)` by it would restate the
/// subject. So such an instance is not used. A set variable ranges over every pattern, the
/// undefined one included, so binding one to the subject carries no obligation and is used.
pub(crate) fn binds_element_variable_to_its_subject(
    substitution: &Substitution,
    subject: &Term,
) -> bool {
    substitution.iter().any(|(variable, value)| {
        if variable.kind != VariableKind::Element {
            return false;
        }
        let mut pending = vec![value];
        while let Some(term) = pending.pop() {
            if term == subject {
                return true;
            }
            pending.extend(crate::term::immediate_children(term.kind()));
        }
        false
    })
}

/// Try the function or simplification equation `rule` on `term`, instance by instance in matcher
/// order ([`scan_instances`]). Where an instance applies, `applied_instance` is set to its
/// position, which the scan reads to know which instances it tried
/// (`scan::enter_untried_guards`); it is left as it was otherwise.
#[allow(clippy::too_many_arguments)]
fn apply_equation(
    definition: &BackendDefinition,
    rule: &RewriteRule,
    term: &Term,
    known_predicates: &[Predicate],
    options: SimplificationOptions,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
    set_aside: SetAsideRequires,
    applied_instance: &Cell<usize>,
) -> SimplifyResult<EquationAttempt<Box<Simplification>, MatchFailed>> {
    measure::bump(Counter::SimplifyEquationAttempts);
    let (rule, mut instances, set_aside) = match instances_to_scan(
        definition,
        rule,
        term,
        known_predicates,
        options,
        active_conditions,
        solver,
        set_aside,
    )? {
        ControlFlow::Break(attempt) => return Ok(attempt),
        ControlFlow::Continue(scan) => scan,
    };
    // One usable instance, the common case, is applied from this frame: the scan of a single
    // instance is that instance's attempt (`scan_instances`), and the frames of the scan and of
    // its closure would be part of every frame of a recursion through the equation's `requires`.
    if instances.len() == 1
        && let Some(Instance::Usable(substitution)) =
            instances.pop_if(|instance| matches!(instance, Instance::Usable(_)))
    {
        return apply_equation_instance(
            definition,
            &rule,
            term,
            substitution,
            known_predicates,
            options,
            active_conditions,
            solver,
        );
    }
    let mut position = 0;
    scan_instances(instances, |instance| {
        let at = position;
        position += 1;
        let attempt = match SetAsideInstance::of(instance) {
            Ok(instance) => set_aside_instance(
                definition,
                &rule,
                term,
                instance,
                known_predicates,
                options,
                active_conditions,
                solver,
                set_aside,
            ),
            Err(instance) => instance.attempt(|substitution| {
                apply_equation_instance(
                    definition,
                    &rule,
                    term,
                    substitution,
                    known_predicates,
                    options,
                    active_conditions,
                    solver,
                )
            }),
        }?;
        if let EquationAttempt::Applied(_) = attempt {
            applied_instance.set(at);
        }
        Ok(attempt)
    })
}

/// An equation [`apply_equation`] tries: as written, or renamed apart from the subject, boxed so
/// that the frames of the recursion through an equation's `requires` do not hold a rule each,
/// and so that passing it on moves a pointer rather than a whole rule (a `Cow<RewriteRule>`
/// is as large as a rule, even when it only borrows one).
pub(crate) enum EquationRule<'r> {
    Written(&'r RewriteRule),
    Renamed(Box<RewriteRule>),
}

impl EquationRule<'_> {
    /// The rule itself: the renamed one, or a copy of the written one.
    pub(crate) fn into_owned(self) -> RewriteRule {
        match self {
            EquationRule::Written(rule) => rule.clone(),
            EquationRule::Renamed(rule) => *rule,
        }
    }
}

impl std::ops::Deref for EquationRule<'_> {
    type Target = RewriteRule;

    fn deref(&self) -> &RewriteRule {
        match self {
            EquationRule::Written(rule) => rule,
            EquationRule::Renamed(rule) => rule,
        }
    }
}

/// The matching of [`apply_equation`]'s equation against `term`: the attempt's outcome where
/// no instance is to be scanned (`Break`), else the equation, its instances, and whether a
/// set-aside instance's `requires` is decided (`Continue`). Out of line, as the decision of a
/// set-aside instance is ([`set_aside_instance`]): a recursion through an equation's `requires`
/// passes through `apply_equation` once per level, so only what is live across the scan is part
/// of every frame of it (`tests::recursion_stack`).
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
#[inline(never)]
fn instances_to_scan<'r>(
    definition: &BackendDefinition,
    rule: &'r RewriteRule,
    term: &Term,
    known_predicates: &[Predicate],
    options: SimplificationOptions,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
    set_aside: SetAsideRequires,
) -> SimplifyResult<
    ControlFlow<
        EquationAttempt<Box<Simplification>, MatchFailed>,
        (EquationRule<'r>, Vec<Instance>, SetAsideRequires),
    >,
> {
    let (rule, instances) =
        equation_instances_counting(definition, rule, term, known_predicates, CountsAsked::Used);
    if !matches!(instances, EquationInstances::NotMatched(_)) {
        // The left-hand side matched, or its matching is undecided: whatever the scan then
        // decides, the equation competed at this application (`crate::coverage`).
        crate::coverage::note_offered(&rule.attributes.unique_id);
    }
    let instances = match instances {
        EquationInstances::NotMatched(failed) => {
            return Ok(ControlFlow::Break(EquationAttempt::NotApplicable(failed)));
        }
        EquationInstances::LiteralCandidate(literal) => {
            return apply_literal_equation_instance(
                definition,
                &rule,
                term,
                literal,
                known_predicates,
                options,
                active_conditions,
                solver,
                set_aside,
            )
            .map(ControlFlow::Break);
        }
        EquationInstances::Undecided => {
            return Ok(ControlFlow::Break(EquationAttempt::Indeterminate(
                ConditionIndeterminacy::ImplicationIndeterminate,
            )));
        }
        EquationInstances::Matched(instances) => instances,
    };
    // An undecided instance keeps the equation from being refuted whatever the others give, so
    // deciding an unused instance cannot change the outcome.
    let set_aside = if instances
        .iter()
        .any(|instance| matches!(instance, Instance::Undecided))
    {
        SetAsideRequires::Unused
    } else {
        set_aside
    };
    Ok(ControlFlow::Continue((rule, instances, set_aside)))
}

/// An [`Instance`] whose `requires` the function scan decides where a lower function group
/// follows ([`set_aside_instance`]).
enum SetAsideInstance {
    /// [`Instance::SetAside`].
    SetAside(Substitution),
    /// [`Instance::Conditional`].
    Conditional(Substitution),
}

impl SetAsideInstance {
    /// `instance` as a set-aside or conditional instance, or `instance` itself when it is neither.
    fn of(instance: Instance) -> Result<Self, Instance> {
        match instance {
            Instance::SetAside(substitution) => Ok(Self::SetAside(substitution)),
            Instance::Conditional(substitution) => Ok(Self::Conditional(substitution)),
            instance => Err(instance),
        }
    }
}

/// A set-aside or conditional `instance` of [`apply_equation`]'s equation `rule`
/// ([`instances_to_scan`]).
#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn set_aside_instance(
    definition: &BackendDefinition,
    rule: &RewriteRule,
    term: &Term,
    instance: SetAsideInstance,
    known_predicates: &[Predicate],
    options: SimplificationOptions,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
    set_aside: SetAsideRequires,
) -> SimplifyResult<EquationAttempt<Box<Simplification>, MatchFailed>> {
    let (substitution, equalities) = match instance {
        SetAsideInstance::SetAside(substitution) => (substitution, Vec::new()),
        SetAsideInstance::Conditional(substitution) => subject_equalities(rule, substitution),
    };
    // Only where a lower function group follows can the decision change the outcome
    // (`SetAsideRequires`); elsewhere the instance is read as `Unused` undecided.
    if set_aside == SetAsideRequires::Unused {
        return Ok(EquationAttempt::Unused);
    }
    decide_unused_instance(
        definition,
        rule,
        term,
        substitution,
        equalities,
        known_predicates,
        options,
        active_conditions,
        solver,
    )
}

/// A candidate instance when matching the left-hand side left undecided only pairs of
/// a literal of the pattern and a subject term of the literal's sort (`decode(118)` against
/// `decode(Op)`), with every binding forced: its substitution, and the equalities of those
/// subject terms with their literals.
///
/// The left-hand side denotes, under the substitution, the subject exactly where each such
/// subject term equals its literal: every other pair was decided by bindings that are forced,
/// and a literal denotes one value, which a subject term matches exactly where it has that
/// value, provided each subject is functional and has no console effects. That eligibility
/// is checked only by term-equation application, with a stoppable DAG walk, before the
/// equalities can be used. Other equation consumers keep this candidate undecided without
/// scanning the subjects. `None` for any other undecided matching.
fn literal_candidate(
    rule: &RewriteRule,
    bindings: Bindings,
    substitution: &Substitution,
    remainder: &[(Term, Term)],
) -> Option<MatchSolution> {
    let lhs_variables = &rule.lhs.attributes().variables;
    if bindings != Bindings::Forced
        || substitution
            .keys()
            .any(|variable| !lhs_variables.contains(variable))
        || binds_element_variable_to_set_pattern(substitution)
    {
        return None;
    }
    let equalities = remainder
        .iter()
        .map(|(pattern, subject)| {
            let TermKind::DomainValue { sort, .. } = pattern.kind() else {
                return None;
            };
            let comparable = matches!(
                subject.kind(),
                TermKind::Variable(_) | TermKind::Application { .. }
            );
            (comparable && subject.sort() == *sort)
                .then(|| Predicate::Equals(subject.clone(), pattern.clone()))
        })
        .collect::<Option<Vec<_>>>()?;
    (!equalities.is_empty()).then(|| MatchSolution::from_parts(substitution.clone(), equalities))
}

/// A forced literal remainder is an applicability condition, never a fact to assume or an
/// open result constraint. Only a fully established augmented condition admits the equation.
#[allow(clippy::too_many_arguments)]
fn apply_literal_equation_instance(
    definition: &BackendDefinition,
    rule: &RewriteRule,
    term: &Term,
    literal: MatchSolution,
    known_predicates: &[Predicate],
    options: SimplificationOptions,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
    set_aside: SetAsideRequires,
) -> SimplifyResult<EquationAttempt<Box<Simplification>, MatchFailed>> {
    let (substitution, equalities) = literal.into_parts();
    let subjects = equalities.iter().map(|equality| {
        let Predicate::Equals(subject, _) = equality else {
            unreachable!("literal candidates contain only equalities");
        };
        subject
    });
    if !crate::deferred::functional_without_console_effects(definition, subjects)? {
        return Ok(EquationAttempt::Indeterminate(
            ConditionIndeterminacy::ImplicationIndeterminate,
        ));
    }
    // SMT-hook heads already have a solver reading. Contextual equation rewrites of
    // those heads can erase Boolean guard terms still needed by surrounding
    // definedness checks. Preserve their previous refutation-only path; this recovery
    // adds the missing table behavior of heads without a theory-operation mapping.
    if matches!(term.kind(), TermKind::Application { symbol, .. }
        if matches!(symbol.attributes.smt, Some(crate::smt::SmtType::Hook(_))))
    {
        if set_aside == SetAsideRequires::Decide
            && let EquationAttempt::ContextDependent =
                decide_unused_instance::<Box<Simplification>, MatchFailed>(
                    definition,
                    rule,
                    term,
                    substitution,
                    equalities,
                    known_predicates,
                    options,
                    active_conditions,
                    solver,
                )?
        {
            return Ok(EquationAttempt::ContextDependent);
        }
        return Ok(EquationAttempt::Indeterminate(
            ConditionIndeterminacy::ImplicationIndeterminate,
        ));
    }
    match classify_equation_instance(
        rule,
        term,
        substitution,
        Bindings::Forced,
        CountsAsked::Matched,
    ) {
        Instance::Usable(substitution) => {
            if let Some(attempt) = hookless_equation_attempt(rule, term, &substitution) {
                return attempt;
            }
            let condition = Condition::new(
                equalities
                    .into_iter()
                    .chain(rule.requires.iter().cloned())
                    .collect(),
            );
            let consumed = ConsumedDefinedness::of_arguments(definition, &rule.lhs, term)
                .map_err(SimplificationError::from)?;
            let instance = EquationInstance::new(definition, &condition, substitution, consumed)
                .map_err(SimplificationError::from)?;
            apply_prepared_equation_instance(
                definition,
                rule,
                term,
                instance,
                crate::matching::OwedCounts::none(),
                known_predicates,
                options,
                active_conditions,
                solver,
            )
        }
        Instance::SetAside(substitution) if set_aside == SetAsideRequires::Decide => {
            decide_unused_instance(
                definition,
                rule,
                term,
                substitution,
                equalities,
                known_predicates,
                options,
                active_conditions,
                solver,
            )
        }
        instance => instance.attempt(|_| unreachable!("usable literal instance handled above")),
    }
}

/// The instance of `rule` under the bindings of `substitution` to its left-hand side's
/// variables, and the equalities between subject terms, one per binding of a subject variable,
/// under which that instance is a matching of the equation ([`Instance::Conditional`]).
fn subject_equalities(
    rule: &RewriteRule,
    substitution: Substitution,
) -> (Substitution, Vec<Predicate>) {
    let lhs_variables = &rule.lhs.attributes().variables;
    let (instance, subject): (Substitution, Substitution) = substitution
        .into_iter()
        .partition(|(variable, _)| lhs_variables.contains(variable));
    let equalities = subject
        .into_iter()
        .map(|(variable, value)| Predicate::Equals(Term::variable(variable), value))
        .collect();
    (instance, equalities)
}

/// The outcome of an instance of `rule` at `term` that the evaluator does not use: one a
/// `concrete` or `symbolic` attribute set aside ([`Instance::SetAside`], no `equalities`), or
/// one that matches only where the subject `equalities` hold ([`Instance::Conditional`]).
///
/// Neither choice changes what the equation means: `term` equals the instance's right-hand side
/// wherever the equalities and the instance's `requires` hold. Their conjunction therefore
/// decides what the instance says about the equations below it. A lower-priority function
/// equation (an `owise` one, or one of a lower priority group) states its value only where no
/// higher equation applies, which negates this equation's left-hand side together with its
/// `requires`. Refuted under the path condition, the instance says nothing about `term`, and it
/// is `ContextDependent`, as a usable instance whose `requires` is refuted. Held or undecided,
/// the equation holds or may hold of `term`, which the lower equations' premises then exclude,
/// and it is `Unused`, which keeps the lower function groups from applying
/// (`scan::scan_term_theory`). An empty conjunction holds. Called only where a lower function
/// group follows (`scan::SetAsideRequires`), the one place where the two outcomes differ.
#[allow(clippy::too_many_arguments)]
fn decide_unused_instance<T, N>(
    definition: &BackendDefinition,
    rule: &RewriteRule,
    term: &Term,
    substitution: Substitution,
    equalities: Vec<Predicate>,
    known_predicates: &[Predicate],
    options: SimplificationOptions,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
) -> SimplifyResult<EquationAttempt<T, N>> {
    if rule.requires.is_empty() && equalities.is_empty() {
        return Ok(EquationAttempt::Unused);
    }
    let condition = if equalities.is_empty() {
        Cow::Borrowed(&rule.requires)
    } else {
        // The equalities mention only subject variables, which `substitution` does not bind,
        // so instantiating them changes nothing.
        Cow::Owned(Condition::new(
            equalities
                .into_iter()
                .chain(rule.requires.iter().cloned())
                .collect(),
        ))
    };
    let consumed = ConsumedDefinedness::of_arguments(definition, &rule.lhs, term)
        .map_err(SimplificationError::from)?;
    let instance = EquationInstance::new(definition, &condition, substitution, consumed)
        .map_err(SimplificationError::from)?;
    let verdict = evaluate_equation_condition(
        definition,
        &rule.attributes,
        &rule.computed_attributes.unbound_result_variables,
        &rule.computed_attributes.unbound_variables,
        Some(term),
        instance,
        GuardSite {
            requires: rule.requires.conjuncts(),
            match_conditions: &condition.conjuncts()[..condition.len() - rule.requires.len()],
        },
        known_predicates,
        options,
        active_conditions,
        solver,
    )?;
    // Held or undecided, the instance is unused, which holds in every reading of the rows its
    // `requires` reads; only a refutation, which lets the lower groups apply, may rest on them
    // ([`requires_reading_verdict`]).
    let verdict = match verdict {
        EquationCondition::Refuted => requires_reading_verdict(rule, term, verdict)?,
        verdict => verdict,
    };
    Ok(match verdict {
        EquationCondition::Refuted => EquationAttempt::ContextDependent,
        EquationCondition::Satisfied(_) | EquationCondition::Indeterminate(_) => {
            EquationAttempt::Unused
        }
    })
}

/// The instances of an equation at a subject, one per matching of its left-hand side, or why
/// there is none.
pub(crate) enum EquationInstances {
    /// The left-hand side does not match the subject: no instance of the equation is the subject.
    NotMatched(MatchFailed),
    /// Matching could not decide whether the left-hand side matches the subject: matching modulo
    /// the map and set axioms left it open, or the matcher met a question it does not answer
    /// ([`MatchResult::Undecided`]).
    Undecided,
    /// The instances in the matcher's order; never empty. When matching modulo the map and set
    /// axioms decided some matchings but not every one, or some matching rests on a binding that
    /// only suffices ([`Bindings::Sufficient`]), the decided instances come first and the last
    /// one is [`Instance::Undecided`].
    Matched(Vec<Instance>),
    /// Matching is undecided only at forced literal pairs. Functionality and absence of
    /// console effects are not checked yet: only term-equation application scans these
    /// subjects and may establish their equalities. All other consumers keep this undecided.
    LiteralCandidate(MatchSolution),
}

/// One matching of an equation's left-hand side against a subject, as the checks every use of
/// the equation shares classify it. They decide whether the evaluator may use the instance, not
/// whether the equation holds, so none of them refutes it.
pub(crate) enum Instance {
    /// The evaluator may use the instance under this substitution.
    Usable(Substitution),
    /// The matching binds a variable outside the left-hand side by an assignment that only
    /// suffices ([`Bindings::Sufficient`]) or beside a binding of an element variable to a set
    /// pattern, so the bindings say nothing exact about the subject, or the instance of a ceil
    /// equation binds an element variable to a pattern
    /// containing its subject ([`binds_element_variable_to_its_subject`]): the evaluator does
    /// not use the equation on this instance.
    Unused,
    /// The matching binds variables of the subject, each binding forced
    /// ([`Bindings::Forced`]): a left-hand side variable bound to a subject term reappears where
    /// the subject holds another term, such as a map key the subject holds under another
    /// symbolic key. The substitution is then a matching of the equation exactly where each
    /// such subject variable equals the term bound to it, which the evaluator does not assume.
    /// The function scan decides those equalities with the instance's `requires` where a lower
    /// function group follows ([`decide_unused_instance`], `scan::SetAsideRequires`); every
    /// other use of the equation reads the instance as `Unused`.
    Conditional(Substitution),
    /// A `concrete` or `symbolic` attribute rejects the binding: the evaluator does not use the
    /// equation's result on this instance, but the equation holds of it. The function scan
    /// decides its `requires` under the substitution where a lower function group follows
    /// ([`decide_unused_instance`], `scan::SetAsideRequires`); every other use of the
    /// equation reads it as `Unused`.
    SetAside(Substitution),
    /// The matching binds an element variable to a pattern with a set variable
    /// ([`binds_element_variable_to_set_pattern`]), or to a pattern not known to denote at most
    /// one element that the instance uses twice or in a predicate
    /// (`matching::instance_missing_one_value`), which does not justify the instance.
    NonFunctionalBinding,
    /// The instance uses a binding twice or in a predicate, and the bound pattern's at most one
    /// element rests on a reading the run's scope stopped at, taking none
    /// (`matching::instance_missing_one_value`, constructor-term-value-count in a strict run):
    /// every use of the equation stops there, naming the point, at the subject, as
    /// [`hookless_equation_attempt`] stops at a hookless literal. Work that withholds the point
    /// reads [`Self::NonFunctionalBinding`] instead. The function scan asks a constructor's count
    /// not here but where the instance's outcome rests on it ([`owed_counts_verdict`]).
    Open {
        points: crate::open_point::OpenPoints,
        term: Term,
    },
    /// The matchings that matching modulo the map and set axioms could not decide, beside the
    /// decided instances before it: there may be more instances of the equation than those. It
    /// is undecided, so the equation applies only through a decided instance, and is refuted
    /// never, since an undecided matching may hold.
    Undecided,
}

impl Instance {
    /// The outcome of the instance: `attempt` under its substitution when it is usable, and
    /// otherwise the outcome its classification gives every use of the equation.
    fn attempt<T, N>(
        self,
        attempt: impl FnOnce(Substitution) -> SimplifyResult<EquationAttempt<T, N>>,
    ) -> SimplifyResult<EquationAttempt<T, N>> {
        match self {
            Instance::Usable(substitution) => attempt(substitution),
            Instance::Unused | Instance::SetAside(_) | Instance::Conditional(_) => {
                Ok(EquationAttempt::Unused)
            }
            Instance::NonFunctionalBinding => Ok(EquationAttempt::Indeterminate(
                ConditionIndeterminacy::NonFunctionalBinding,
            )),
            Instance::Open { points, term } => {
                Err(SimplificationError::OpenPoint { points, term }.into())
            }
            Instance::Undecided => Ok(EquationAttempt::Indeterminate(
                ConditionIndeterminacy::ImplicationIndeterminate,
            )),
        }
    }
}

/// The instances of `rule` at `term`, the one enumeration that equation evaluation, ceil
/// equations and `\top` lemmas share, and the equation they instantiate: `rule` renamed apart
/// from the subject and its constraints when it has to be.
///
/// Matching modulo the map and set axioms can decompose one subject in several ways; each
/// decomposition `σ` is an instance `f(t) = rhs σ requires R σ` of the equation, which holds by
/// itself, so a caller applies the equation when one instance does ([`scan_instances`]),
/// whichever the matcher enumerates first. A match without a collection remainder has one
/// instance. Where the matcher decides some decompositions but not all, each decided one is
/// still an instance, whatever the others turn out to be, and an [`Instance::Undecided`] after
/// them stands for the rest, so that the equation is never refuted while one may hold. A matching
/// whose bindings only suffice ([`Bindings::Sufficient`]: the arguments of an application of a
/// function with algebraic axioms, bound as written) is an instance too, but other bindings may
/// match the same subject, so the marker follows it as well: a `requires` refuted under the
/// written bindings refutes nothing about the others.
pub(crate) fn equation_instances<'r>(
    definition: &BackendDefinition,
    rule: &'r RewriteRule,
    term: &Term,
    known_predicates: &[Predicate],
) -> (EquationRule<'r>, EquationInstances) {
    equation_instances_counting(
        definition,
        rule,
        term,
        known_predicates,
        CountsAsked::Matched,
    )
}

/// Where an instance's constructor counts (`matching::instance_one_value_owing`) are asked.
#[derive(Clone, Copy, Eq, PartialEq)]
pub(crate) enum CountsAsked {
    /// Where the instance is classified, before anything is decided of it.
    Matched,
    /// Where its outcome rests on them, once its `requires` is decided
    /// ([`apply_equation_instance`]): the function scan's. Also where the instance rests on
    /// none of them: a selector's domain row at an input on its K-sequence spine
    /// (`definedness::spine_counts`).
    Used,
}

/// [`equation_instances`], asking the instances' constructor counts as `counts` says.
pub(crate) fn equation_instances_counting<'r>(
    definition: &BackendDefinition,
    rule: &'r RewriteRule,
    term: &Term,
    known_predicates: &[Predicate],
    counts: CountsAsked,
) -> (EquationRule<'r>, EquationInstances) {
    let rule = match rename_apart(rule, &term.attributes().variables, known_predicates) {
        Some((renamed, _)) => EquationRule::Renamed(Box::new(renamed)),
        None => EquationRule::Written(rule),
    };
    let (matched, bindings) = match_equation_in_definition(
        definition,
        &rule.lhs,
        term,
        &rule.computed_attributes.unread_map_frames,
    );
    let mut undecided = false;
    let substitutions = match matched {
        MatchResult::Failed(_) => {
            let failed = matched
                .refutation()
                .expect("a failed match states its refutation");
            return (rule, EquationInstances::NotMatched(failed));
        }
        // A question matching does not answer, such as a sort question that depends on a
        // sort-parametric equation's sort variable: some instance of the equation may match, so
        // it is not refuted and lower-priority equations do not apply.
        MatchResult::Undecided(_) => return (rule, EquationInstances::Undecided),
        MatchResult::Indeterminate {
            substitution,
            remainder,
        } => {
            let literal = literal_candidate(&rule, bindings, &substitution, &remainder);
            let hint = CollectionMatchHint {
                first_only: rule.computed_attributes.commutative_ac_fast_path
                    && remainder.len() == 1,
                unread_frames: (!rule.computed_attributes.unread_map_frames.is_empty())
                    .then_some(&rule.computed_attributes.unread_map_frames),
            };
            match match_collection_remainders_with_hint(
                MatchMode::Evaluate,
                definition,
                substitution,
                &remainder,
                // Each decided matching is an instance of the equation by itself.
                DecidedSolutions::Keep,
                hint,
            ) {
                CollectionMatches::Solutions(solutions) => solutions,
                CollectionMatches::NoSolution(failed) => {
                    return (rule, EquationInstances::NotMatched(failed));
                }
                CollectionMatches::Undecided(solutions) if solutions.is_empty() => {
                    return (
                        rule,
                        literal.map_or(
                            EquationInstances::Undecided,
                            EquationInstances::LiteralCandidate,
                        ),
                    );
                }
                CollectionMatches::Undecided(solutions) => {
                    undecided = true;
                    solutions
                }
            }
        }
        MatchResult::Success(substitution) => vec![(substitution, bindings)],
    };
    let undecided = undecided
        || substitutions.iter().any(|(_, collection_bindings)| {
            bindings.max(*collection_bindings) == Bindings::Sufficient
        });
    let instances = substitutions
        .into_iter()
        .map(|(substitution, collection_bindings)| {
            classify_equation_instance(
                &rule,
                term,
                substitution,
                bindings.max(collection_bindings),
                counts,
            )
        })
        .chain(undecided.then_some(Instance::Undecided))
        .collect();
    (rule, EquationInstances::Matched(instances))
}

/// Classify ordinary and literal-recovered bindings under the same restrictions.
fn classify_equation_instance(
    rule: &RewriteRule,
    term: &Term,
    substitution: Substitution,
    bindings: Bindings,
    counts: CountsAsked,
) -> Instance {
    if substitution
        .keys()
        .any(|variable| !rule.lhs.attributes().variables.contains(variable))
    {
        // The equalities are exact only if every binding of the match is forced, the
        // top-level match's as well as the collection solver's: a binding that only
        // suffices may have fixed the term a later key was compared under. A binding of
        // an element variable to a set pattern does not justify the instance either.
        if bindings == Bindings::Forced && !binds_element_variable_to_set_pattern(&substitution) {
            Instance::Conditional(substitution)
        } else {
            Instance::Unused
        }
    } else if matches!(rule.rhs, RuleRhs::Predicates(_))
        && binds_element_variable_to_its_subject(&substitution, term)
    {
        Instance::Unused
    } else if binds_element_variable_to_set_pattern(&substitution) {
        // Before the attributes: the binding does not justify the instance, so its
        // `requires` decides nothing about the subject, whether or not an attribute would
        // set it aside.
        Instance::NonFunctionalBinding
    } else if check_concreteness(rule, &substitution).is_some() {
        Instance::SetAside(substitution)
    } else {
        // After the attributes, so that the one-value fact is asked only of an instance the
        // evaluator would use: the instance uses a binding twice or in a predicate, and is the
        // equation's instance with the bound pattern written in place of the variable only
        // where that pattern denotes at most one element. Where the run's scope stopped at the
        // fact, taking no reading, the instance stops there ([`Instance::Open`]). Where the
        // counts are asked once the instance is decided ([`CountsAsked::Used`]), only a fact
        // missing whatever a constructor's reading says is asked here.
        let stops = crate::open_point::stops();
        let missing = match counts {
            CountsAsked::Matched => {
                crate::matching::instance_missing_one_value(rule, &substitution)
            }
            CountsAsked::Used => {
                crate::matching::instance_one_value_owing(rule, &substitution).err()
            }
        };
        if missing.is_none() {
            Instance::Usable(substitution)
        } else if let Some(points) = crate::open_point::stopped_since(&stops) {
            Instance::Open {
                points,
                term: term.clone(),
            }
        } else {
            Instance::NonFunctionalBinding
        }
    }
}

/// Apply the instance of `rule` under `substitution`, one matching of its left-hand side against
/// `term` that the evaluator may use ([`Instance::Usable`]). Inlined, as
/// [`apply_prepared_equation_instance`] is: both are frames of a recursion through an equation's
/// `requires`, and what they hold across the decision of the condition is small.
#[allow(clippy::too_many_arguments)]
#[inline]
fn apply_equation_instance(
    definition: &BackendDefinition,
    rule: &RewriteRule,
    term: &Term,
    substitution: Substitution,
    known_predicates: &[Predicate],
    options: SimplificationOptions,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
) -> SimplifyResult<EquationAttempt<Box<Simplification>, MatchFailed>> {
    if let Some(attempt) = hookless_equation_attempt(rule, term, &substitution) {
        return attempt;
    }
    // The constructor counts the instance owes, asked where its outcome rests on them
    // ([`owed_counts_verdict`]). The classification asked a fact missing whatever their readings
    // say ([`CountsAsked::Used`]).
    let owed = crate::matching::instance_counts_owed(rule, &substitution)
        .unwrap_or_else(|_| crate::matching::OwedCounts::none());
    let instance = equation_instance(definition, rule, term, substitution)?;
    apply_prepared_equation_instance(
        definition,
        rule,
        term,
        instance,
        owed,
        known_predicates,
        options,
        active_conditions,
        solver,
    )
}

/// How the verdict of an instance's `requires` answers the constructor counts the instance owes
/// (`owed`, [`crate::matching::instance_counts_owed`]): a verdict that it holds uses the
/// instance, and a refutation where `owed.refutation_rests` rests on them, so each asks them: read,
/// the verdict is kept; a strict run stops at the first not taken, naming `term`; and work that
/// withholds the point leaves the binding unjustified
/// ([`ConditionIndeterminacy::NonFunctionalBinding`]). Any other verdict asks nothing: a
/// refutation that carries to every element of the bound patterns holds in every reading of
/// their counts, and an undecided verdict decides nothing (ruling a8, the equation-instance site
/// of kk:t400-ctor-functional).
#[inline(never)]
fn owed_counts_verdict(
    owed: crate::matching::OwedCounts,
    term: &Term,
    verdict: EquationCondition,
) -> SimplifyResult<EquationCondition> {
    let rests = match verdict {
        EquationCondition::Satisfied(_) => true,
        EquationCondition::Refuted => owed.refutation_rests,
        EquationCondition::Indeterminate(_) => false,
    };
    if !rests || owed.resting.is_empty() {
        return Ok(verdict);
    }
    let stops = crate::open_point::stops();
    if crate::matching::missing_constructor_one_value(&owed.resting).is_none() {
        Ok(verdict)
    } else if let Some(points) = crate::open_point::stopped_since(&stops) {
        Err(SimplificationError::OpenPoint {
            points,
            term: term.clone(),
        }
        .into())
    } else {
        Ok(EquationCondition::Indeterminate(
            ConditionIndeterminacy::NonFunctionalBinding,
        ))
    }
}

/// The attempt of the equation `rule` at `term` under `substitution` where the instance rests on
/// what a hookless literal denotes beyond the subject's premise
/// (`rewrite::reads_hookless_literal`: it writes one that no term its match binds holds, or uses
/// a variable bound to a term holding one more than once), and the evaluation takes no reading of kk:t440-hookless-token-dv there:
/// a strict run stops, naming the point, and work no run answers with leaves the attempt
/// undecided. `None` where the instance goes on, recorded in a default-mode run.
fn hookless_equation_attempt(
    rule: &RewriteRule,
    term: &Term,
    substitution: &Substitution,
) -> Option<SimplifyResult<EquationAttempt<Box<Simplification>, MatchFailed>>> {
    if !crate::rewrite::reads_hookless_literal(rule, substitution) {
        return None;
    }
    match crate::hookless::answer() {
        crate::open_point::Answer::Read => None,
        crate::open_point::Answer::Open => Some(Err(SimplificationError::OpenPoint {
            points: crate::open_point::OpenPoint::HOOKLESS_TOKEN_LITERAL.into(),
            term: term.clone(),
        }
        .into())),
        crate::open_point::Answer::Withhold => Some(Ok(EquationAttempt::Indeterminate(
            ConditionIndeterminacy::ImplicationIndeterminate,
        ))),
    }
}

/// The verdict on the `requires` of an attempt of the term equation `rule` at `term`, once the
/// registry rows that `requires` reads are answered ([`crate::rule::RequiresReads`]). Its
/// condition slot's encoding `\equals{Bool, S}(P, true)` is read as "`P` holds", `true` among
/// the values `P` denotes, where the written equality states that `P` denotes `true` alone; where
/// `P` may denote both Booleans the two part, and the verdict rests on `can-evaluate-to-true`.
/// It does where the `requires` holds (the instance is used), and, for an encoding in a position
/// that is not positive, where it is refuted too (a lower-priority equation is then tried, where
/// the written equality's failing would have made the `requires` hold). An undecided verdict
/// uses nothing and reads nothing, nor does a refutation of a positive encoding, which holds in
/// both readings. Where it rests on them a default-mode run takes the readings and records them
/// (`open_point::answer`), a strict run stops naming the first, and work no run answers with
/// leaves the attempt undecided, so that no lower-priority equation is tried in its place.
/// Asked of the verdict as the caller receives it, served by the condition memo or decided, so
/// that each attempt answers in its own scope. Out of line, as the rest of the attempt is
/// (`tests::recursion_stack`).
///
/// A verdict that the `requires` holds uses the instance, which is what the axiom states only
/// under the readings it rests on (`RuleAttributes::frontend_readings`), so it answers them too,
/// as the rows above: recorded in a default-mode run, a strict run stops naming `term`, and work
/// no run answers with leaves the attempt undecided. A refutation uses no instance and holds
/// in every reading, since a reading that gives the axiom no instance refutes it too.
#[inline(never)]
fn requires_reading_verdict(
    rule: &RewriteRule,
    term: &Term,
    verdict: EquationCondition,
) -> SimplifyResult<EquationCondition> {
    let verdict = reads_verdict(rule.computed_attributes.requires_reads, Some(term), verdict)?;
    axiom_readings_verdict(&rule.attributes, Some(term), verdict)
}

/// How a verdict of an equation's `requires` (a term equation's or a predicate equation's)
/// answers the readings the axiom rests on (`RuleAttributes::frontend_readings`): a verdict that
/// it holds uses the instance, so a default-mode run takes and records them, a strict run stops
/// naming `term`, and work no run answers with leaves the attempt undecided; at a subject of no
/// term, which names nothing to stop at, the attempt is left undecided, taking no reading, as in
/// [`reads_verdict`]. Any other verdict is kept.
fn axiom_readings_verdict(
    attributes: &crate::rule::RuleAttributes,
    term: Option<&Term>,
    verdict: EquationCondition,
) -> SimplifyResult<EquationCondition> {
    if !matches!(verdict, EquationCondition::Satisfied(_)) {
        return Ok(verdict);
    }
    match (attributes.readings_answer(), term) {
        (None | Some((_, crate::open_point::Answer::Read)), _) => Ok(verdict),
        (Some((point, crate::open_point::Answer::Open)), Some(term)) => {
            Err(SimplificationError::OpenPoint {
                points: point.into(),
                term: term.clone(),
            }
            .into())
        }
        (Some((_, crate::open_point::Answer::Open | crate::open_point::Answer::Withhold)), _) => {
            Ok(EquationCondition::Indeterminate(
                ConditionIndeterminacy::ImplicationIndeterminate,
            ))
        }
    }
}

/// [`requires_reading_verdict`] of an attempt of an equation whose `requires` reads the rows of
/// `reads`, at the subject whose first term is `term`: a term equation's, or a predicate
/// equation's (`PredicateRewriteRule::requires_reads`). A strict run stops naming `term`; at a
/// subject of no term, which names nothing to stop at, the attempt is left undecided, taking no
/// reading, as work no run answers with is.
fn reads_verdict(
    reads: crate::rule::RequiresReads,
    term: Option<&Term>,
    verdict: EquationCondition,
) -> SimplifyResult<EquationCondition> {
    let holds = match verdict {
        EquationCondition::Satisfied(_) => true,
        EquationCondition::Refuted => false,
        EquationCondition::Indeterminate(_) => return Ok(verdict),
    };
    match (reads.answer(holds), term) {
        (None | Some((_, crate::open_point::Answer::Read)), _) => Ok(verdict),
        (Some((point, crate::open_point::Answer::Open)), Some(term)) => {
            Err(SimplificationError::OpenPoint {
                points: point.into(),
                term: term.clone(),
            }
            .into())
        }
        (Some((_, crate::open_point::Answer::Open | crate::open_point::Answer::Withhold)), _) => {
            Ok(EquationCondition::Indeterminate(
                ConditionIndeterminacy::ImplicationIndeterminate,
            ))
        }
    }
}

/// The instance of `rule` at `term` under `substitution` ([`apply_equation_instance`]). Out of
/// line, as the work of [`apply_prepared_equation_instance`] after its condition is
/// ([`equation_instance_result`]): a recursion through an equation's `requires` passes through
/// both once per level, so only what is live across the decision of the condition is part of
/// every frame of it (`tests::recursion_stack`).
#[inline(never)]
fn equation_instance(
    definition: &BackendDefinition,
    rule: &RewriteRule,
    term: &Term,
    substitution: Substitution,
) -> SimplifyResult<EquationInstance> {
    let consumed = ConsumedDefinedness::of_arguments(definition, &rule.lhs, term)
        .map_err(SimplificationError::from)?;
    EquationInstance::new(definition, &rule.requires, substitution, consumed)
        .map_err(|failure| SimplificationError::from(failure).into())
}

/// Decide the `requires` of the equation instance `instance` of `rule` at `term`, and the attempt
/// its verdict gives ([`equation_attempt_of_verdict`]). Always inlined: a recursion through an
/// equation's `requires` passes through here once per level, and a frame of its own would hold
/// little but the arguments of the decision, copied again from its caller's
/// (`tests::recursion_stack`).
#[allow(clippy::too_many_arguments)]
#[inline(always)]
fn apply_prepared_equation_instance(
    definition: &BackendDefinition,
    rule: &RewriteRule,
    term: &Term,
    instance: EquationInstance,
    owed: crate::matching::OwedCounts,
    known_predicates: &[Predicate],
    options: SimplificationOptions,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
) -> SimplifyResult<EquationAttempt<Box<Simplification>, MatchFailed>> {
    // The equation `f(X) = rhs requires R` is an axiom over every element `X`. A term `t` bound
    // to `X` is a functional pattern (at most one element), so `f(t) = \ceil(t) /\ rhs[t]` when
    // `R[t]` holds on that element: both sides are empty when `t` is, and equal to `rhs[t]`
    // otherwise. An unknown `R[t]` must stay indeterminate, because applying the equation would
    // narrow the subject to the part where `R` holds. A refuted `R[t]` remains context dependent:
    // it permits lower-priority equations in this scan but cannot justify caching the term across
    // simplifier calls with different path conditions.
    let verdict = evaluate_equation_condition(
        definition,
        &rule.attributes,
        &rule.computed_attributes.unbound_result_variables,
        &rule.computed_attributes.unbound_variables,
        Some(term),
        instance,
        GuardSite::written(&rule.requires),
        known_predicates,
        options,
        active_conditions,
        solver,
    )?;
    equation_attempt_of_verdict(
        definition,
        rule,
        term,
        owed,
        verdict,
        known_predicates,
        options,
        active_conditions,
        solver,
    )
}

/// The rest of [`apply_prepared_equation_instance`] once the instance's `requires` is decided to
/// `verdict`: the verdict as the counts the instance owes (`owed`) and the readings its `requires`
/// rests on answer it, then the attempt it gives. Out of line, as [`equation_instance_result`] is:
/// a recursion through an equation's `requires` passes through `apply_prepared_equation_instance`
/// once per level, and each verdict this work carries would otherwise take its own slot of every
/// frame of it (`tests::recursion_stack`).
#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn equation_attempt_of_verdict(
    definition: &BackendDefinition,
    rule: &RewriteRule,
    term: &Term,
    owed: crate::matching::OwedCounts,
    verdict: EquationCondition,
    known_predicates: &[Predicate],
    options: SimplificationOptions,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
) -> SimplifyResult<EquationAttempt<Box<Simplification>, MatchFailed>> {
    let verdict = owed_counts_verdict(owed, term, verdict)?;
    let matched = match requires_reading_verdict(rule, term, verdict)? {
        EquationCondition::Satisfied(matched) => matched,
        EquationCondition::Refuted => return Ok(EquationAttempt::ContextDependent),
        EquationCondition::Indeterminate(reason) => {
            return Ok(EquationAttempt::Indeterminate(reason));
        }
    };
    equation_instance_result(
        definition,
        rule,
        term,
        matched,
        known_predicates,
        options,
        active_conditions,
        solver,
    )
}

/// The rest of [`apply_prepared_equation_instance`] once the instance's `requires` was
/// satisfied with `matched`: the definedness of its bindings decided, then its `ensures`, and
/// the result ([`equation_instance`]).
#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn equation_instance_result(
    definition: &BackendDefinition,
    rule: &RewriteRule,
    term: &Term,
    matched: crate::condition::MatchedEquation,
    known_predicates: &[Predicate],
    options: SimplificationOptions,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
) -> SimplifyResult<EquationAttempt<Box<Simplification>, MatchFailed>> {
    // The definedness obligations are not a reason to refuse the equation: an obligation the
    // path condition does not decide is carried as a constraint of the result, where it keeps
    // the `\ceil(t)` factor of the equality explicit. A refuted obligation means `t` is empty
    // under the path condition, and the subject reaches `t` only through applications,
    // injections, collections, and `\and`, all strict, so the subject is empty whichever
    // equation is tried; the result reports it as `\bottom`. Only the equation's own `requires`,
    // decided above, says nothing about the subject when refuted.
    // What the instance bound, read from its match and recorded where it gives a result
    // (`coverage::read_bindings`); nothing is evaluated.
    let bindings = crate::coverage::read_bindings(definition, rule, None, matched.substitution());
    let defined = match decide_equation_bindings(
        definition,
        &rule.attributes,
        Some(term),
        matched,
        known_predicates,
        options,
        active_conditions,
        solver,
    )? {
        DecidedEquation::Defined(defined) => defined,
        DecidedEquation::Refuted(_) => {
            note_equation_bindings(rule, bindings.as_deref());
            return Ok(EquationAttempt::Applied(Box::new(
                Simplification::bottom_subject(rule, term, claims_checked_in(definition)),
            )));
        }
    };
    let (alternatives, is_disjunction) = match &rule.rhs {
        RuleRhs::Term(rhs) => (
            vec![(
                substitute(rhs, defined.substitution()),
                rule.ensures.clone(),
                false,
            )],
            false,
        ),
        RuleRhs::Bottom => (vec![(term.clone(), rule.ensures.clone(), true)], false),
        RuleRhs::Disjunction(alternatives) => (
            alternatives
                .iter()
                .map(|alternative| {
                    let ensures = rule.ensures.merged(&alternative.ensures);
                    (
                        substitute(&alternative.term, defined.substitution()),
                        ensures,
                        false,
                    )
                })
                .collect(),
            true,
        ),
        // The result is not a term the subject can be rewritten to. A `\top` lemma is used
        // where its subject is an operand of a term-level conjunction, which drops the operand
        // (`matches_top_equation`); elsewhere the evaluator does not use it, which is sound,
        // since the subject is kept, equal to itself. Only a simplification lemma reaches this
        // arm: a function or anywhere equation with a `\top` right-hand side is refused when the
        // definition is loaded (`RulePatternError::TopFunctionEquation`), and a predicate
        // right-hand side belongs to a ceil axiom.
        RuleRhs::Top | RuleRhs::Predicates(_) => return Ok(EquationAttempt::Unused),
    };
    let mut live = Vec::new();
    for (rhs, ensures, rhs_is_bottom) in alternatives {
        // Where the right side is a term, a refuted `ensures` is what gives the application no
        // value (`NoValueSource::EquationCondition`), and its equalities are compared as
        // sentences of the theory ([`EnsuresPosition`]); a `\bottom` right side gives it none
        // whatever the `ensures`.
        let _position = EnsuresPosition::enter(!rhs_is_bottom);
        match evaluate_ensures(
            definition,
            rule,
            term,
            defined.instantiate_ensures(&ensures),
            known_predicates,
            options,
            active_conditions,
            solver,
        )? {
            EnsuresVerdict::Refuted => {
                if !is_disjunction {
                    live.push((rhs, vec![Predicate::False]));
                }
            }
            EnsuresVerdict::Holds => live.push((
                rhs,
                if rhs_is_bottom {
                    vec![Predicate::False]
                } else {
                    Vec::new()
                },
            )),
            EnsuresVerdict::Open(mut constraints) => {
                if rhs_is_bottom {
                    constraints.push(Predicate::False);
                }
                live.push((rhs, constraints));
            }
        }
    }
    match live.len() {
        0 => {
            note_equation_bindings(rule, bindings.as_deref());
            Ok(EquationAttempt::Applied(Box::new(
                Simplification::bottom_result(rule, term),
            )))
        }
        1 => {
            note_equation_bindings(rule, bindings.as_deref());
            let (term, ensures) = live.pop().expect("one live alternative");
            // The open `ensures` is what the equation asserts of its result; a `\bottom` here
            // is a refuted `ensures` or a bottom right-hand side, the subject's own emptiness.
            Ok(EquationAttempt::Applied(Box::new(
                Simplification::equation(rule, term, ensures, defined.into_carried()),
            )))
        }
        alternatives => Err(SimplificationError::DisjunctiveResult {
            rule_id: rule.attributes.unique_id.clone(),
            alternatives,
        }
        .into()),
    }
}

/// Record what an instance of the equation `rule` bound, read before its binding obligations
/// were decided, now that it gives a result (`coverage::note_bindings`); nothing without a
/// reading.
#[inline]
fn note_equation_bindings(rule: &RewriteRule, bindings: Option<&crate::coverage::Fired>) {
    if let Some(fired) = bindings {
        crate::coverage::note_bindings(&rule.attributes.unique_id, fired);
    }
}

enum EnsuresVerdict {
    Refuted,
    Holds,
    Open(Vec<Predicate>),
}

#[allow(clippy::too_many_arguments)]
fn evaluate_ensures(
    definition: &BackendDefinition,
    rule: &RewriteRule,
    term: &Term,
    ensures: InstantiatedCondition,
    known_predicates: &[Predicate],
    options: SimplificationOptions,
    active_conditions: &ActiveConditions,
    solver: &dyn SmtSolver,
) -> SimplifyResult<EnsuresVerdict> {
    // An `ensures` constrains the result only where its terms are defined.
    let ensures = ensures.simplify(
        definition,
        known_predicates,
        known_predicates,
        |ensures, known, first_attempt| {
            if first_attempt {
                simplify_rule_predicates(
                    definition,
                    (&rule.attributes.unique_id, term),
                    &ensures,
                    known,
                    options,
                    active_conditions,
                    solver,
                )
                .layered()
            } else {
                simplify_rule_predicates_or_keep(
                    definition,
                    &rule.attributes,
                    term,
                    ensures,
                    known,
                    options,
                    active_conditions,
                    solver,
                )
                .layered()
            }
        },
    )??;
    // An `ensures` is a conjunct of the result by definition, so every verdict the solver does
    // not reach carries it: an open implication, no solver, a query the encoding cannot pose,
    // and an inconsistent path condition, which under the path condition alone says nothing
    // about the equation. No diagnostic is emitted here, as none was before.
    // The decision reads the truth of the simplified equalities again (`predicates_truth`), so
    // it compares their sides as the simplification did ([`EnsuresPosition`]); it simplifies
    // nothing. over-ask: it does not tell a separation under `\not`, which makes the `ensures`
    // true and so rests on no reading, from one that refutes it.
    let _equality = crate::term::head::EnsuresEquality::enter(EnsuresPosition::within());
    match decide_condition(&ensures, known_predicates, solver)? {
        Ok(RuleCondition::Satisfied) => Ok(EnsuresVerdict::Holds),
        Ok(RuleCondition::Refuted) => Ok(EnsuresVerdict::Refuted),
        Ok(RuleCondition::Indeterminate(_)) => Ok(EnsuresVerdict::Open(ensures)),
        Err(error) => Err(SimplificationError::Smt {
            rule_id: rule.attributes.unique_id.clone(),
            error,
        }
        .into()),
    }
}

#[cfg(test)]
mod tests {
    use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

    use super::*;
    use crate::{
        stop::{Stop, StopCause},
        term::{CollectionSymbols, ListDefinition, MapDefinition, Sort},
    };

    /// The inner layer of an entry point's result, for the tests that arm no stop: a stop is a
    /// test failure, reported with its cause.
    fn unstopped<T>(
        result: Stoppable<Result<T, SimplificationError>>,
    ) -> Result<T, SimplificationError> {
        result.unwrap_or_else(|stop| {
            panic!(
                "the simplification stopped although no stop was armed: {}",
                stop.into_cause()
            )
        })
    }

    fn term(definition: &BackendDefinition, source: &str) -> Term {
        let syntax = parse_pattern(source).expect("term should parse");
        definition
            .internalize_term(&syntax, &[])
            .expect("term should internalize")
    }

    fn collection_symbols(prefix: &str) -> CollectionSymbols {
        CollectionSymbols {
            unit: format!("{prefix}Unit").into(),
            element: format!("{prefix}Element").into(),
            concat: format!("{prefix}Concat").into(),
        }
    }

    #[test]
    fn path_condition_replacements_preserve_unaffected_term_identity() {
        let int = Sort::builtin(BuiltinSort::Int);
        let one = Term::raw_domain_value(int, "1");
        let two = Term::raw_domain_value(int, "2");
        let subject = Term::injection(int, Sort::simple("SortKItem"), one.clone());

        let empty = PathConditionReplacements {
            substitution: Substitution::new(),
            replacements: Vec::new(),
        };
        assert!(empty.apply(&subject).ptr_eq(&subject));

        let unrelated = PathConditionReplacements {
            substitution: Substitution::new(),
            replacements: vec![(two, Term::raw_domain_value(int, "3"))],
        };
        assert!(unrelated.apply(&subject).ptr_eq(&subject));

        let substitution = PathConditionReplacements {
            substitution: Substitution::from([(
                Variable::new("X", int),
                Term::raw_domain_value(int, "4"),
            )]),
            replacements: Vec::new(),
        };
        assert!(substitution.apply(&subject).ptr_eq(&subject));
    }

    #[test]
    fn path_condition_replacements_descend_through_injections_and_collections() {
        let int = Sort::builtin(BuiltinSort::Int);
        let one = Term::raw_domain_value(int, "1");
        let two = Term::raw_domain_value(int, "2");
        let key = Term::raw_domain_value(Sort::simple("SortKey"), "key");
        let map_definition = Arc::new(MapDefinition {
            symbols: collection_symbols("map"),
            key_sort: Sort::simple("SortKey"),
            value_sort: Sort::simple("SortInt"),
            map_sort: "SortMap".into(),
            map_kind: crate::term::CollectionSortKind::Library,
        });
        let list_definition = Arc::new(ListDefinition {
            symbols: collection_symbols("list"),
            element_sort: Sort::simple("SortInt"),
            list_sort: "SortList".into(),
            set_kind: crate::term::SetSortKind::Library,
        });
        let set_definition = Arc::new(ListDefinition {
            symbols: collection_symbols("set"),
            element_sort: Sort::simple("SortInt"),
            list_sort: "SortSet".into(),
            set_kind: crate::term::SetSortKind::Library,
        });
        let composite = Term::and(
            Term::injection(int, Sort::simple("SortKItem"), one.clone()),
            Term::and(
                Term::map(
                    map_definition.clone(),
                    vec![(key.clone(), one.clone())],
                    None,
                ),
                Term::and(
                    Term::list(list_definition.clone(), vec![one.clone()], None),
                    Term::set(set_definition.clone(), vec![one.clone()], None),
                ),
            ),
        );
        let attributes = composite.attributes().clone();
        let replacements = PathConditionReplacements {
            substitution: Substitution::new(),
            replacements: vec![(one, two.clone())],
        };
        let replaced = replacements.apply(&composite);
        let expected = Term::and(
            Term::injection(int, Sort::simple("SortKItem"), two.clone()),
            Term::and(
                Term::map(map_definition, vec![(key, two.clone())], None),
                Term::and(
                    Term::list(list_definition, vec![two.clone()], None),
                    Term::set(set_definition, vec![two], None),
                ),
            ),
        );

        assert_eq!(replaced, expected);
        assert_eq!(replaced.attributes().variables, attributes.variables);
        assert_eq!(replaced.attributes().evaluated, attributes.evaluated);
        assert_eq!(
            replaced.attributes().constructor_like,
            attributes.constructor_like
        );
        assert_eq!(
            replaced.attributes().concrete_after_normalization,
            attributes.concrete_after_normalization
        );
        assert_eq!(
            replaced.attributes().can_be_evaluated,
            attributes.can_be_evaluated
        );
        assert!(!replaced.ptr_eq(&composite));
    }

    #[test]
    fn applies_the_canonically_first_same_priority_ceil_equation() {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                sort SortS{} [hasDomainValues{}()]
                symbol f{}(SortS{}) : SortS{} [function{}()]
                axiom{R, Q} \implies{R}(
                    \top{R}(),
                    \equals{Q, R}(
                        \ceil{SortS{}, Q}(f{}(X:SortS{})),
                        \and{Q}(\top{Q}(), \top{Q}())
                    )
                ) [label{}("ceil-first")]
                axiom{R, Q} \implies{R}(
                    \top{R}(),
                    \equals{Q, R}(
                        \ceil{SortS{}, Q}(f{}(X:SortS{})),
                        \and{Q}(\bottom{Q}(), \top{Q}())
                    )
                ) [label{}("ceil-second")]
            endmodule []"#,
        )
        .expect("ceil definition should parse");
        let definition = BackendDefinition::internalize(&syntax, "MAIN")
            .expect("ceil definition should internalize");
        let predicate = Predicate::Ceil(term(&definition, r#"f{}(\dv{SortS{}}("value"))"#));
        assert_eq!(
            definition
                .ceil_theory()
                .values()
                .flat_map(|groups| groups.values())
                .flatten()
                .count(),
            2
        );

        let result = apply_ceil_theory(
            &definition,
            &predicate,
            &[],
            SimplificationOptions::default(),
            &ActiveConditions::new(),
            &NoSolver,
            &mut IndeterminateAttempts::default(),
        )
        .expect("the first applicable ceil equation should win")
        .expect("the first ceil equation should apply");

        assert_eq!(result, Predicate::True);
    }

    /// The simplifier applies a ceil equation carrying `simplification` at a hooked head, a claim
    /// (kk:t217), only where a row of `builtin::HOST_HOOK_DOMAINS` decides it
    /// (`definedness::ceil_claim_gate`), as every other site. kore.k's `\ceil(I1 /Int I2) = I2
    /// =/=Int 0` states INT.tdiv's row (kk:t31-int-division) and applies. `padLeftBytes` has the
    /// row kk:t181-pad-at-least backs, unsettled but with the domain identical under every
    /// reading (a value exactly at `LEN >= 0` and `0 <= VAL < 256`): the claim
    /// `\ceil(padLeftBytes(B, LEN, VAL)) = 0 <=Int LEN ∧ 0 <=Int VAL ∧ VAL <Int 256`, its
    /// conjuncts written as ML conjunctions, states that same condition, so the row decides it
    /// and it applies. At a symbolic `N` with `0 <=Int N` on the path the `\ceil` is then
    /// decided `\top`, resting on no reading of the pad's open point; with nothing known of `N`
    /// it stays the condition `0 <=Int N`, undecided. The same sentence without
    /// `simplification`, an axiom of the text, applies alike. A claim stronger than the row
    /// (`VAL <Int 255`) is withheld.
    #[test]
    fn a_hooked_ceil_claim_applies_at_execution_only_where_a_row_decides_it() {
        let text = |pad_attributes: &str, value_bound: &str| {
            format!(
                r#"[]
            module MAIN
                hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
                hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
                hooked-sort SortBytes{{}} [hook{{}}("BYTES.Bytes"), hasDomainValues{{}}()]
                hooked-symbol divInt{{}}(SortInt{{}}, SortInt{{}}) : SortInt{{}}
                    [function{{}}(), hook{{}}("INT.tdiv"), smt-hook{{}}("div")]
                hooked-symbol neInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
                    [function{{}}(), total{{}}(), hook{{}}("INT.ne"), smt-hook{{}}("distinct")]
                hooked-symbol leInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
                    [function{{}}(), total{{}}(), hook{{}}("INT.le"), smt-hook{{}}("<=")]
                hooked-symbol ltInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
                    [function{{}}(), total{{}}(), hook{{}}("INT.lt"), smt-hook{{}}("<")]
                hooked-symbol geInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
                    [function{{}}(), total{{}}(), hook{{}}("INT.ge"), smt-hook{{}}(">=")]
                hooked-symbol padLeftBytes{{}}(SortBytes{{}}, SortInt{{}}, SortInt{{}}) : SortBytes{{}}
                    [function{{}}(), hook{{}}("BYTES.padLeft")]
                axiom{{R, Q}} \implies{{R}}(\top{{R}}(), \equals{{Q, R}}(
                    \ceil{{SortInt{{}}, Q}}(divInt{{}}(I1:SortInt{{}}, I2:SortInt{{}})),
                    \and{{Q}}(\equals{{SortBool{{}}, Q}}(neInt{{}}(I2:SortInt{{}}, \dv{{SortInt{{}}}}("0")),
                        \dv{{SortBool{{}}}}("true")), \top{{Q}}())))
                    [UNIQUE'Unds'ID{{}}("tdiv-claim"), simplification{{}}()]
                axiom{{R, Q}} \implies{{R}}(\top{{R}}(), \equals{{Q, R}}(
                    \ceil{{SortBytes{{}}, Q}}(padLeftBytes{{}}(B:SortBytes{{}}, LEN:SortInt{{}}, VAL:SortInt{{}})),
                    \and{{Q}}(\and{{Q}}(\and{{Q}}(
                        \equals{{SortBool{{}}, Q}}(leInt{{}}(\dv{{SortInt{{}}}}("0"), LEN:SortInt{{}}), \dv{{SortBool{{}}}}("true")),
                        \equals{{SortBool{{}}, Q}}(leInt{{}}(\dv{{SortInt{{}}}}("0"), VAL:SortInt{{}}), \dv{{SortBool{{}}}}("true"))),
                        \equals{{SortBool{{}}, Q}}(ltInt{{}}(VAL:SortInt{{}}, \dv{{SortInt{{}}}}("{value_bound}")), \dv{{SortBool{{}}}}("true"))),
                        \top{{Q}}())))
                    [UNIQUE'Unds'ID{{}}("pad-ceil"){pad_attributes}]
            endmodule []"#
            )
        };
        let load_bounded = |pad_attributes: &str, value_bound: &str| {
            let syntax = parse_definition(&text(pad_attributes, value_bound))
                .expect("the claims' text parses");
            BackendDefinition::internalize(&syntax, "MAIN").expect("the claims' text loads")
        };
        let load = |pad_attributes: &str| load_bounded(pad_attributes, "256");
        let ceil_equation = |definition: &BackendDefinition, id: &str| {
            definition
                .ceil_theory()
                .values()
                .flat_map(|groups| groups.values())
                .flatten()
                .find(|rule| rule.attributes.unique_id == id)
                .unwrap_or_else(|| panic!("{id} is loaded"))
                .clone()
        };
        let apply = |definition: &BackendDefinition, subject: &str, known: &[Predicate]| {
            apply_ceil_theory(
                definition,
                &Predicate::Ceil(term(definition, subject)),
                known,
                SimplificationOptions::default(),
                &ActiveConditions::new(),
                &NoSolver,
                &mut IndeterminateAttempts::default(),
            )
            .expect("the ceil theory is read without a stop")
        };
        let quotient = "divInt{}(X:SortInt{}, Y:SortInt{})";
        let padded = r#"padLeftBytes{}(B:SortBytes{}, N:SortInt{}, \dv{SortInt{}}("0"))"#;

        let claims = load(", simplification{}()");
        let crate::definedness::CeilClaimGate::DecidedBy(row) =
            crate::definedness::ceil_claim_gate(&claims, &ceil_equation(&claims, "tdiv-claim"))
        else {
            panic!("INT.tdiv's row decides the claim");
        };
        assert_eq!(row.hook, "INT.tdiv");
        assert!(
            row.entry.starts_with("kk:t31-int-division"),
            "{}",
            row.entry
        );
        let divisor_nonzero = apply(&claims, quotient, &[]).expect("the claim applies");
        assert_ne!(divisor_nonzero, Predicate::True);

        let pad = ceil_equation(&claims, "pad-ceil");
        let crate::definedness::CeilClaimGate::DecidedBy(row) =
            crate::definedness::ceil_claim_gate(&claims, &pad)
        else {
            panic!("BYTES.padLeft's row decides the claim");
        };
        assert_eq!(row.hook, "BYTES.padLeft");
        assert!(
            row.entry
                .starts_with("kk:t181-pad-at-least, domain identical under every reading"),
            "{}",
            row.entry
        );
        let length_nonnegative = Predicate::Term(term(
            &claims,
            r#"leInt{}(\dv{SortInt{}}("0"), N:SortInt{})"#,
        ));
        // The claim applies, giving the row's condition, which the path's `0 <=Int N` implies
        // (the integer readers, asking nothing) and nothing known of `N` does not.
        let condition = apply(&claims, padded, std::slice::from_ref(&length_nonnegative))
            .expect("the claim applies at 0 <= N");
        assert!(
            crate::confluence::conditions::implied_by_integers(
                &claims,
                std::slice::from_ref(&length_nonnegative),
                &condition,
            ),
            "the row decides the \\ceil at 0 <= N: {condition:?}"
        );
        let unknown_length = apply(&claims, padded, &[]).expect("the claim applies");
        assert!(
            !crate::confluence::conditions::implied_by_integers(&claims, &[], &unknown_length),
            "with nothing known of N the condition stays undecided: {unknown_length:?}"
        );

        // A claim stronger than the row's domain (`VAL <Int 255`, false at 255) is decided by no
        // row and is withheld: the gate compares the conditions, not the head alone.
        let stronger = load_bounded(", simplification{}()", "255");
        assert!(
            crate::definedness::ceil_claim_gate(&stronger, &ceil_equation(&stronger, "pad-ceil"))
                .withheld()
        );

        let axioms = load("");
        let pad = ceil_equation(&axioms, "pad-ceil");
        assert!(matches!(
            crate::definedness::ceil_claim_gate(&axioms, &pad),
            crate::definedness::CeilClaimGate::Axiom
        ));
        assert!(
            apply(&axioms, padded, std::slice::from_ref(&length_nonnegative)).is_some(),
            "the axiom applies"
        );
    }

    /// At execution a ceil claim the gate admits is applied only at an instance binding each set
    /// variable to at most one element (`definedness::check_ceil_claim_instance`), asked in the
    /// run's mode in the withholding form (a8 ruling C, 2026-12-04). kore.k's shape
    /// `\ceil(@I1 /Int @I2) = {0 =/=Int @I2 #Equals true} ∧ \ceil(@I1) ∧ \ceil(@I2)` is decided by
    /// INT.tdiv's row. At `fa(X) /Int Y`, `@I1` is bound to an application of a symbol written
    /// `functional{}()` alone, one element only by kk:t397's `functional-axiom` (a constructor
    /// cannot be declared at the hooked `SortInt`; kk:t400's `one-value` is asked through the
    /// same accessor): a strict run does not apply the claim and does not stop, and the row
    /// decides (`\not(Y = 0)`, no `=/=Int`); a default-mode run applies it and records
    /// `functional-axiom` among the run's readings. At `5 /Int Y` the domain
    /// value is one element outright: the claim applies in a strict run, asking nothing. A set
    /// variable bound to `@X`, admitted in no mode, leaves the `\ceil` to the row too (ruling D:
    /// not admitted falls back to the row, never blocks the group).
    #[test]
    fn a_hooked_ceil_claim_instance_at_execution_is_asked_in_the_run_mode() {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                hooked-symbol divInt{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), hook{}("INT.tdiv"), smt-hook{}("div")]
                hooked-symbol neInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.ne"), smt-hook{}("distinct")]
                symbol fa{}(SortInt{}) : SortInt{} [functional{}()]
                axiom{R, Q0} \implies{R}(\top{R}(), \equals{Q0, R}(
                    \ceil{SortInt{}, Q0}(divInt{}(@VarI1:SortInt{}, @VarI2:SortInt{})),
                    \and{Q0}(\and{Q0}(\and{Q0}(
                        \equals{SortBool{}, Q0}(neInt{}(\dv{SortInt{}}("0"), @VarI2:SortInt{}),
                            \dv{SortBool{}}("true")),
                        \ceil{SortInt{}, Q0}(@VarI1:SortInt{})),
                        \ceil{SortInt{}, Q0}(@VarI2:SortInt{})), \top{Q0}())))
                    [UNIQUE'Unds'ID{}("tdiv-claim"), simplification{}()]
            endmodule []"#,
        )
        .expect("the claim's text parses");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("the claim's text loads");
        let claim = definition
            .ceil_theory()
            .values()
            .flat_map(|groups| groups.values())
            .flatten()
            .find(|rule| rule.attributes.unique_id == "tdiv-claim")
            .expect("the claim is loaded")
            .clone();
        assert!(matches!(
            crate::definedness::ceil_claim_gate(&definition, &claim),
            crate::definedness::CeilClaimGate::DecidedBy(_)
        ));
        let apply = |subject: &str| {
            apply_ceil_theory(
                &definition,
                &Predicate::Ceil(term(&definition, subject)),
                &[],
                SimplificationOptions::default(),
                &ActiveConditions::new(),
                &NoSolver,
                &mut IndeterminateAttempts::default(),
            )
            .expect("the ceil theory is read without a stop")
            .expect("the claim or the row states the \\ceil")
        };
        // Whether the claim's own condition (an `=/=Int` atom) is in the result: the row's
        // condition is `\not(Y = 0)` and holds none.
        let from_claim = |result: &Predicate| {
            let mut found = false;
            let mut pending = vec![result];
            while let Some(predicate) = pending.pop() {
                match predicate {
                    Predicate::And(parts) => pending.extend(parts.iter()),
                    other => other.visit_terms(&mut |term: &Term| {
                        found |= matches!(term.kind(), TermKind::Application { symbol, .. } if symbol.name.as_ref() == "neInt");
                    }),
                }
            }
            found
        };
        let constructor = "divInt{}(fa{}(X:SortInt{}), Y:SortInt{})";
        {
            let run =
                crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Strict);
            let result = apply(constructor);
            assert!(!from_claim(&result), "the row decides: {result:?}");
            assert!(run.readings().is_empty(), "{:?}", run.readings());
            assert_eq!(run.opened(), None);
            let result = apply(r#"divInt{}(\dv{SortInt{}}("5"), Y:SortInt{})"#);
            assert!(
                from_claim(&result),
                "a domain value is one element: {result:?}"
            );
            assert!(run.readings().is_empty(), "{:?}", run.readings());
            let result = apply("divInt{}(@X:SortInt{}, Y:SortInt{})");
            assert!(
                !from_claim(&result),
                "a set variable is not admitted: {result:?}"
            );
            assert_eq!(run.opened(), None);
        }
        {
            let run =
                crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
            let result = apply(constructor);
            assert!(from_claim(&result), "the claim applies: {result:?}");
            assert!(
                run.readings()
                    .contains(&crate::open_point::FUNCTIONAL_AXIOM),
                "{:?}",
                run.readings()
            );
        }
    }

    /// `wrap` is a constructor, `partial` and `opaque` are partial functions without equations,
    /// `discard` and `guarded` are total functions whose equations discard their argument;
    /// `guarded` additionally requires its argument to be the value `expected`. `SortS` carries a
    /// hook the backend does not know, so each of its literals is one value, apart from the
    /// others by its text.
    fn definedness_definition() -> BackendDefinition {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortS{} [hook{}("BOX.Box"), hasDomainValues{}()]
                sort SortC{} []
                symbol wrap{}(SortS{}) : SortC{} [constructor{}(), functional{}(), injective{}()]
                symbol partial{}(SortS{}) : SortS{} [function{}()]
                symbol opaque{}(SortS{}) : SortS{} [function{}()]
                symbol discard{}(SortS{}) : SortS{} [function{}(), total{}()]
                symbol guarded{}(SortS{}) : SortS{} [function{}(), total{}()]
                axiom{R} \implies{R}(
                    \top{R}(),
                    \equals{SortS{}, R}(
                        discard{}(X:SortS{}),
                        \and{SortS{}}(\dv{SortS{}}("done"), \top{SortS{}}())
                    )
                ) [label{}("discard"), simplification{}()]
                axiom{R} \implies{R}(
                    \and{R}(
                        \equals{SortS{}, R}(X:SortS{}, \dv{SortS{}}("expected")),
                        \top{R}()
                    ),
                    \equals{SortS{}, R}(
                        guarded{}(X:SortS{}),
                        \and{SortS{}}(\dv{SortS{}}("done"), \top{SortS{}}())
                    )
                ) [label{}("guarded"), simplification{}()]
            endmodule []"#,
        )
        .expect("definedness definition should parse");
        BackendDefinition::internalize(&syntax, "MAIN")
            .expect("definedness definition should internalize")
    }

    #[test]
    fn intersection_idempotence_normalizes_aliases_without_losing_obligations() {
        let definition = definedness_definition();
        for source in [r#"\dv{SortS{}}("expected")"#, "partial{}(Y:SortS{})"] {
            let operand = term(&definition, source);
            let result = unstopped(simplify(
                &definition,
                &Term::and(operand.clone(), operand.clone()),
                SimplificationOptions::default(),
            ))
            .unwrap();
            assert_eq!(result.term, operand);
        }

        // Both sides become the same literal, but evaluating the left side has an
        // open obligation. Intersection idempotence must not erase it.
        let result = unstopped(simplify(
            &definition,
            &Term::and(
                term(&definition, "discard{}(partial{}(Y:SortS{}))"),
                term(&definition, r#"\dv{SortS{}}("done")"#),
            ),
            SimplificationOptions::default(),
        ))
        .unwrap();
        assert_eq!(result.term, term(&definition, r#"\dv{SortS{}}("done")"#));
        assert_eq!(
            result.constraints(),
            vec![Predicate::Ceil(term(&definition, "partial{}(Y:SortS{})"))]
        );

        // An alias under a function must expose the constructor needed by its rule.
        let result = unstopped(simplify(
            &definition,
            &term(
                &definition,
                r#"guarded{}(\and{SortS{}}(\dv{SortS{}}("expected"), \dv{SortS{}}("expected")))"#,
            ),
            SimplificationOptions::default(),
        ))
        .unwrap();
        assert_eq!(result.term, term(&definition, r#"\dv{SortS{}}("done")"#));
        assert!(result.constraints().is_empty());
    }

    #[test]
    fn applies_an_equation_under_an_open_definedness_obligation() {
        let definition = definedness_definition();
        let argument = term(&definition, "partial{}(Y:SortS{})");
        let input = term(&definition, "discard{}(partial{}(Y:SortS{}))");
        let done = term(&definition, r#"\dv{SortS{}}("done")"#);

        // `discard(t) = \ceil(t) /\ "done"`: nothing decides `\ceil(partial(Y))`, so the
        // equation applies and the obligation becomes a constraint of the result.
        let result = unstopped(simplify(
            &definition,
            &input,
            SimplificationOptions::default(),
        ))
        .expect("the equation should apply");
        assert_eq!(result.term, done);
        assert_eq!(
            result.constraints(),
            vec![Predicate::Ceil(argument.clone())]
        );
        assert_eq!(result.applied_rules, vec!["discard".to_owned()]);

        // A path condition that already carries the obligation discharges it.
        let result = unstopped(simplify_with_solver(
            &definition,
            &input,
            &[Predicate::Ceil(argument)],
            SimplificationOptions::default(),
            &NoSolver,
        ))
        .expect("the equation should apply");
        assert_eq!(result.term, done);
        assert!(result.constraints().is_empty());
    }

    #[test]
    fn an_unknown_requires_keeps_the_equation_indeterminate() {
        let definition = definedness_definition();
        let done = term(&definition, r#"\dv{SortS{}}("done")"#);

        // Negative control: the same open definedness obligation, but the equation's own
        // `requires` is undecided, so applying it would narrow the subject.
        let input = term(&definition, "guarded{}(partial{}(Y:SortS{}))");
        let result = unstopped(simplify(
            &definition,
            &input,
            SimplificationOptions::default(),
        ))
        .expect("an indeterminate equation retains the subject");
        assert_eq!(result.term, input);
        assert!(result.constraints().is_empty());
        assert!(result.applied_rules.is_empty());

        // Positive control: the equation itself applies once `requires` is decided.
        let input = term(&definition, r#"guarded{}(\dv{SortS{}}("expected"))"#);
        let result = unstopped(simplify(
            &definition,
            &input,
            SimplificationOptions::default(),
        ))
        .expect("the guarded equation should apply");
        assert_eq!(result.term, done);
        assert!(result.constraints().is_empty());
    }

    #[test]
    fn drops_a_ceil_conjunct_entailed_by_the_pattern_term() {
        let definition = definedness_definition();
        let argument = term(&definition, "partial{}(Y:SortS{})");
        let obligation = Predicate::Ceil(argument.clone());
        let simplify_pattern = |source: &str| {
            unstopped(simplify_pattern_with_solver(
                &definition,
                &Pattern {
                    term: term(&definition, source),
                    constraints: vec![obligation.clone()],
                },
                SimplificationOptions::default(),
                &NoSolver,
            ))
            .expect("the pattern should simplify")
        };

        // `wrap` is a constructor: `\ceil(t) /\ wrap(t) = wrap(t)`.
        let entailed = simplify_pattern("wrap{}(partial{}(Y:SortS{}))");
        assert_eq!(
            entailed.term,
            term(&definition, "wrap{}(partial{}(Y:SortS{}))")
        );
        assert!(entailed.constraints.is_empty());

        // Negative control: under a partial function symbol the conjunct is kept.
        let under_function = simplify_pattern("opaque{}(partial{}(Y:SortS{}))");
        assert_eq!(
            under_function.term,
            term(&definition, "opaque{}(partial{}(Y:SortS{}))")
        );
        assert_eq!(under_function.constraints, vec![obligation.clone()]);

        // Negative control: a term that does not contain `t` entails nothing about it.
        let unrelated = simplify_pattern("wrap{}(Y:SortS{})");
        assert_eq!(unrelated.constraints, vec![obligation.clone()]);

        // An equation that discards `t` leaves the carried obligation as the only witness.
        let discarded = unstopped(simplify_pattern_with_solver(
            &definition,
            &Pattern {
                term: term(&definition, "wrap{}(discard{}(partial{}(Y:SortS{})))"),
                constraints: Vec::new(),
            },
            SimplificationOptions::default(),
            &NoSolver,
        ))
        .expect("the pattern should simplify");
        assert_eq!(
            discarded.term,
            term(&definition, r#"wrap{}(\dv{SortS{}}("done"))"#)
        );
        assert_eq!(discarded.constraints, vec![obligation]);
    }

    /// A solver that refutes every query.
    struct RefutingSolver;

    impl SmtSolver for RefutingSolver {
        fn is_sat(
            &self,
            _predicates: &[Predicate],
            _substitution: &Substitution,
        ) -> Stoppable<Result<crate::smt::Satisfiability, SmtError>> {
            unreachable!()
        }

        fn check_predicates(
            &self,
            _known: &[Predicate],
            _substitution: &Substitution,
            _checked: &[Predicate],
        ) -> Stoppable<Result<Validity, SmtError>> {
            Ok(Ok(Validity::Refuted))
        }
    }

    /// `f`, `h`, and `partial` are partial functions; `\ceil(f(X))` rewrites to `X = "ok"`
    /// unconditionally and `\ceil(h(X))` to `\top` when `X = "expected"`. Both are axioms of the
    /// text: a ceil claim at a head no hook carries is withheld (`definedness::ceil_claim_gate`).
    fn conditional_ceil_definition() -> BackendDefinition {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                sort SortS{} [hasDomainValues{}()]
                symbol f{}(SortS{}) : SortS{} [function{}()]
                symbol h{}(SortS{}) : SortS{} [function{}()]
                symbol partial{}(SortS{}) : SortS{} [function{}()]
                axiom{R, Q} \implies{R}(
                    \top{R}(),
                    \equals{Q, R}(
                        \ceil{SortS{}, Q}(f{}(X:SortS{})),
                        \and{Q}(
                            \equals{SortS{}, Q}(X:SortS{}, \dv{SortS{}}("ok")),
                            \top{Q}()
                        )
                    )
                ) [label{}("ceil-f")]
                axiom{R, Q} \implies{R}(
                    \and{R}(
                        \equals{SortS{}, R}(X:SortS{}, \dv{SortS{}}("expected")),
                        \top{R}()
                    ),
                    \equals{Q, R}(
                        \ceil{SortS{}, Q}(h{}(X:SortS{})),
                        \and{Q}(\top{Q}(), \top{Q}())
                    )
                ) [label{}("ceil-h")]
            endmodule []"#,
        )
        .expect("conditional ceil definition should parse");
        BackendDefinition::internalize(&syntax, "MAIN")
            .expect("conditional ceil definition should internalize")
    }

    #[test]
    fn ceil_equations_carry_open_element_binding_definedness() {
        let definition = conditional_ceil_definition();
        let argument = term(&definition, r#"partial{}(\dv{SortS{}}("v"))"#);
        let obligation = Predicate::Ceil(argument.clone());
        let subject = Predicate::Ceil(term(&definition, r#"f{}(partial{}(\dv{SortS{}}("v")))"#));
        let rhs = Predicate::Equals(argument, term(&definition, r#"\dv{SortS{}}("ok")"#));
        let apply = |known: &[Predicate], solver: &dyn SmtSolver| {
            apply_ceil_theory(
                &definition,
                &subject,
                known,
                SimplificationOptions::default(),
                &ActiveConditions::new(),
                solver,
                &mut IndeterminateAttempts::default(),
            )
            .expect("the ceil equation should not fail")
        };

        // `\ceil(f(t)) = \ceil(t) /\ q[t]`: the open obligation is conjoined to the result.
        assert_eq!(
            apply(&[], &NoSolver),
            Some(Predicate::And(vec![rhs.clone(), obligation.clone()].into()))
        );
        // A path condition that carries the obligation discharges it.
        assert_eq!(
            apply(std::slice::from_ref(&obligation), &NoSolver),
            Some(rhs.clone())
        );
        // A refuted obligation means `t` is empty, and so is the subject `\ceil(f(t))`.
        assert_eq!(apply(&[], &RefutingSolver), Some(Predicate::False));

        // The standalone predicate entry reaches the equation in one call: the ceil arm's
        // expansion supplies `\ceil(t)` as a sibling, and the conjunction is simplified again.
        assert_eq!(
            unstopped(simplify_predicate_with_solver(
                &definition,
                &subject,
                &[],
                SimplificationOptions::default(),
                &NoSolver,
            ))
            .expect("the predicate should simplify"),
            Predicate::And(vec![rhs, obligation].into())
        );

        // Negative control: an undecided `requires` still refuses, obligation or not.
        let guarded = Predicate::Ceil(term(&definition, r#"h{}(partial{}(\dv{SortS{}}("v")))"#));
        assert_eq!(
            apply_ceil_theory(
                &definition,
                &guarded,
                &[],
                SimplificationOptions::default(),
                &ActiveConditions::new(),
                &NoSolver,
                &mut IndeterminateAttempts::default(),
            )
            .expect("an indeterminate ceil equation should not fail"),
            None
        );
    }

    #[test]
    fn strict_variables_is_a_conservative_under_approximation() {
        let definition = conditional_ceil_definition();
        let x = Variable::new("X", Sort::simple("SortS"));
        let f_x = term(&definition, "f{}(X:SortS{})");
        let h_x = term(&definition, "h{}(X:SortS{})");
        let value = term(&definition, r#"\dv{SortS{}}("c")"#);
        let substitution = Substitution::from_iter([(
            x.clone(),
            term(&definition, r#"partial{}(\dv{SortS{}}("v"))"#),
        )]);
        let strict = |lhs: &Predicate, known: &[Predicate]| {
            strict_variables(&definition, lhs, &substitution, known)
        };
        let only_x = BTreeSet::from([x.clone()]);
        let none = BTreeSet::new();

        // `\ceil` and `\in` are strict in their operands.
        assert_eq!(strict(&Predicate::Ceil(f_x.clone()), &[]), only_x);
        assert_eq!(
            strict(&Predicate::In(f_x.clone(), value.clone()), &[]),
            only_x
        );
        // `\equals(f(X), "c")` is strict in `X`: the other side is a defined value.
        assert_eq!(
            strict(&Predicate::Equals(f_x.clone(), value.clone()), &[]),
            only_x
        );
        // `\equals(f(X), h(X))` is not: with `X` empty both sides are, and the equality holds.
        let both_sides = Predicate::Equals(f_x.clone(), h_x.clone());
        assert_eq!(strict(&both_sides, &[]), none);
        // It becomes strict once the path condition defines the other side.
        let h_defined = [
            Predicate::Ceil(term(&definition, r#"h{}(partial{}(\dv{SortS{}}("v")))"#)),
            Predicate::Ceil(term(&definition, r#"partial{}(\dv{SortS{}}("v"))"#)),
        ];
        assert_eq!(strict(&both_sides, &h_defined), only_x);
        // A term-level `\and` has no definedness witness: `Y /\ Z` is empty unless `Y = Z`, so
        // `\equals(f(X), Y /\ Z)` is not strict in `X` even though `ceil_term` derives nothing
        // for the conjunction of two element variables.
        let conjunction = term(&definition, r"\and{SortS{}}(Y:SortS{}, Z:SortS{})");
        assert_eq!(
            strict(&Predicate::Equals(f_x.clone(), conjunction.clone()), &[]),
            none
        );
        assert_eq!(
            strict(&Predicate::Equals(f_x.clone(), conjunction), &h_defined),
            none
        );
        // `\not(\equals(f(X), "c"))` is not: `\not(\bottom)` is `\top`.
        let negated = Predicate::Not(Arc::new(Predicate::Equals(f_x.clone(), value.clone())));
        assert_eq!(strict(&negated, &[]), none);
        assert_eq!(strict(&Predicate::Floor(f_x.clone()), &[]), none);
        // A conjunction is strict in the variables of any conjunct, a disjunction only in
        // those of every disjunct.
        assert_eq!(
            strict(
                &Predicate::And(vec![negated.clone(), Predicate::Ceil(f_x.clone())].into()),
                &[]
            ),
            only_x
        );
        assert_eq!(
            strict(
                &Predicate::Or(vec![negated, Predicate::Ceil(f_x.clone())].into()),
                &[]
            ),
            none
        );
        assert_eq!(
            strict(
                &Predicate::Or(vec![Predicate::Ceil(h_x), Predicate::Ceil(f_x)].into()),
                &[]
            ),
            only_x
        );
    }

    /// B5: the fixed-point cache keeps equation heads and overloaded heads. An `anywhere`
    /// symbol that is a declared function is a function, evaluated on each simplification, so a
    /// closed application whose equation does not apply is returned unchanged and unmarked.
    #[test]
    fn anywhere_declared_function_is_not_cached_as_a_normal_form() {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                sort SortS{} [hasDomainValues{}()]
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                symbol cached{}(SortBool{}) : SortS{}
                    [anywhere{}(), function{}(), total{}(), no-evaluators{}()]
                axiom{R} \implies{R}(
                    \and{R}(
                        \top{R}(),
                        \and{R}(
                            \in{SortBool{}, R}(B:SortBool{}, \dv{SortBool{}}("true")),
                            \top{R}()
                        )
                    ),
                    \equals{SortS{}, R}(
                        cached{}(B:SortBool{}),
                        \and{SortS{}}(\dv{SortS{}}("result"), \top{SortS{}}())
                    )
                ) [label{}("cached-true"), anywhere{}()]
            endmodule []"#,
        )
        .expect("anywhere function definition should parse");
        let definition = BackendDefinition::internalize(&syntax, "MAIN")
            .expect("anywhere function definition should internalize");
        let input = term(&definition, r#"cached{}(\dv{SortBool{}}("false"))"#);

        let result = unstopped(simplify(
            &definition,
            &input,
            SimplificationOptions::default(),
        ))
        .expect("the incompatible equation should reach a fixed point");

        assert_eq!(result.term, input);
        assert!(result.applied_rules.is_empty());
        assert!(!result.term.attributes().evaluated);
    }

    /// Anywhere equations `q(a, Y) = q(b, Y)`, `q(b, Y) = q(a, Y)`, `p(X) = p(a)`, the
    /// three-cycle `r(a) = r(b)`, `r(b) = r(c)`, `r(c) = r(a)`, and `w(X) = w(id(X))` with the
    /// function `id(X) = X`.
    const REWRITING_BACK: &str = r#"[]
            module MAIN
                sort SortS{} []
                symbol a{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
                symbol b{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
                symbol c{}() : SortS{} [constructor{}(), functional{}(), injective{}()]
                symbol p{}(SortS{}) : SortS{} [anywhere{}(), functional{}()]
                symbol q{}(SortS{}, SortS{}) : SortS{} [anywhere{}(), functional{}()]
                symbol r{}(SortS{}) : SortS{} [anywhere{}(), functional{}()]
                axiom{R} \implies{R}(
                    \and{R}(\top{R}(), \and{R}(\in{SortS{}, R}(X:SortS{}, a{}()), \and{R}(\in{SortS{}, R}(Y:SortS{}, Z:SortS{}), \top{R}()))),
                    \equals{SortS{}, R}(q{}(X:SortS{}, Y:SortS{}), \and{SortS{}}(q{}(b{}(), Z:SortS{}), \top{SortS{}}()))
                ) [label{}("ab"), anywhere{}()]
                axiom{R} \implies{R}(
                    \and{R}(\top{R}(), \and{R}(\in{SortS{}, R}(X:SortS{}, b{}()), \and{R}(\in{SortS{}, R}(Y:SortS{}, Z:SortS{}), \top{R}()))),
                    \equals{SortS{}, R}(q{}(X:SortS{}, Y:SortS{}), \and{SortS{}}(q{}(a{}(), Z:SortS{}), \top{SortS{}}()))
                ) [label{}("ba"), anywhere{}()]
                axiom{R} \implies{R}(
                    \and{R}(\top{R}(), \and{R}(\in{SortS{}, R}(X:SortS{}, Z:SortS{}), \top{R}())),
                    \equals{SortS{}, R}(p{}(X:SortS{}), \and{SortS{}}(p{}(a{}()), \top{SortS{}}()))
                ) [label{}("stutter"), anywhere{}()]
                axiom{R} \implies{R}(
                    \and{R}(\top{R}(), \and{R}(\in{SortS{}, R}(X:SortS{}, a{}()), \top{R}())),
                    \equals{SortS{}, R}(r{}(X:SortS{}), \and{SortS{}}(r{}(b{}()), \top{SortS{}}()))
                ) [label{}("r-ab"), anywhere{}()]
                axiom{R} \implies{R}(
                    \and{R}(\top{R}(), \and{R}(\in{SortS{}, R}(X:SortS{}, b{}()), \top{R}())),
                    \equals{SortS{}, R}(r{}(X:SortS{}), \and{SortS{}}(r{}(c{}()), \top{SortS{}}()))
                ) [label{}("r-bc"), anywhere{}()]
                axiom{R} \implies{R}(
                    \and{R}(\top{R}(), \and{R}(\in{SortS{}, R}(X:SortS{}, c{}()), \top{R}())),
                    \equals{SortS{}, R}(r{}(X:SortS{}), \and{SortS{}}(r{}(a{}()), \top{SortS{}}()))
                ) [label{}("r-ca"), anywhere{}()]
                symbol w{}(SortS{}) : SortS{} [anywhere{}(), functional{}()]
                symbol id{}(SortS{}) : SortS{} [function{}(), functional{}()]
                axiom{R} \implies{R}(
                    \and{R}(\top{R}(), \and{R}(\in{SortS{}, R}(X:SortS{}, Z:SortS{}), \top{R}())),
                    \equals{SortS{}, R}(w{}(X:SortS{}), \and{SortS{}}(w{}(id{}(Z:SortS{})), \top{SortS{}}()))
                ) [label{}("w-id"), anywhere{}()]
                axiom{R} \implies{R}(
                    \and{R}(\top{R}(), \and{R}(\in{SortS{}, R}(X:SortS{}, Z:SortS{}), \top{R}())),
                    \equals{SortS{}, R}(id{}(X:SortS{}), \and{SortS{}}(Z:SortS{}, \top{SortS{}}()))
                ) [label{}("id")]
            endmodule []"#;

    /// Ground equation steps that reach a term again repeat without end, so the term has no
    /// normal form and its evaluation is refused, naming the term reached again and the length of
    /// the cycle: `q(a, c)` reaches `q(b, c)` again after two steps, and `r(a)` reaches itself
    /// after three. An equation whose instance is `t = t` gives `t` no other value and ends the
    /// evaluation there: `p(b)` is `p(a)`. So does one whose instance is `t = t` once the result's
    /// arguments are evaluated, a recurrence of one step: `w(a) = w(id(a))`, and `id(a)` is `a`,
    /// so `w(a)` is the value.
    #[test]
    fn ground_equation_steps_that_reach_a_term_again_are_refused_as_a_cycle() {
        let definition = BackendDefinition::internalize(
            &parse_definition(REWRITING_BACK).expect("the definition should parse"),
            "MAIN",
        )
        .expect("the definition should internalize");
        let cycle = |source: &str| match unstopped(simplify(
            &definition,
            &term(&definition, source),
            SimplificationOptions::default(),
        )) {
            Err(SimplificationError::EvaluationCycle { steps, term }) => (steps, term),
            other => panic!("{source}: {other:?}"),
        };
        assert_eq!(
            cycle("q{}(a{}(), c{}())"),
            (2, term(&definition, "q{}(b{}(), c{}())"))
        );
        assert_eq!(cycle("r{}(a{}())"), (3, term(&definition, "r{}(a{}())")));
        let stutter = unstopped(simplify(
            &definition,
            &term(&definition, "p{}(b{}())"),
            SimplificationOptions::default(),
        ))
        .expect("an equation whose instance is `t = t` ends the evaluation");
        assert_eq!(stutter.term, term(&definition, "p{}(a{}())"));
        let up_to_arguments = unstopped(simplify(
            &definition,
            &term(&definition, "w{}(a{}())"),
            SimplificationOptions::default(),
        ))
        .expect("an instance `t = t` up to its arguments' evaluation ends the evaluation");
        assert_eq!(up_to_arguments.term, term(&definition, "w{}(a{}())"));
    }

    /// A log write is output: equation steps that reach a term again but write the log on each
    /// lap are not one state repeated, so they are not refused as a cycle, and only a deadline
    /// ends them (`lg(a, K) = lg(b, log("x"))`, `lg(b, K) = lg(a, log("x"))`).
    #[test]
    fn steps_that_write_the_log_on_each_lap_are_not_refused_as_a_cycle() {
        let definition = BackendDefinition::internalize(
            &parse_definition(
                r#"[]
            module MAIN
                sort SortK{} []
                hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
                symbol a{}() : SortK{} [constructor{}(), functional{}(), injective{}()]
                symbol b{}() : SortK{} [constructor{}(), functional{}(), injective{}()]
                symbol dotk{}() : SortK{} [constructor{}()]
                hooked-symbol log{}(SortString{}) : SortK{}
                    [function{}(), total{}(), hook{}("IO.logString")]
                symbol lg{}(SortK{}, SortK{}) : SortK{} [function{}()]
                axiom{R} \implies{R}(
                    \and{R}(\top{R}(), \and{R}(\in{SortK{}, R}(X:SortK{}, a{}()), \and{R}(\in{SortK{}, R}(Y:SortK{}, Z:SortK{}), \top{R}()))),
                    \equals{SortK{}, R}(lg{}(X:SortK{}, Y:SortK{}), \and{SortK{}}(lg{}(b{}(), log{}(\dv{SortString{}}("x"))), \top{SortK{}}()))
                ) [label{}("lg-ab")]
                axiom{R} \implies{R}(
                    \and{R}(\top{R}(), \and{R}(\in{SortK{}, R}(X:SortK{}, b{}()), \and{R}(\in{SortK{}, R}(Y:SortK{}, Z:SortK{}), \top{R}()))),
                    \equals{SortK{}, R}(lg{}(X:SortK{}, Y:SortK{}), \and{SortK{}}(lg{}(a{}(), log{}(\dv{SortString{}}("x"))), \top{SortK{}}()))
                ) [label{}("lg-ba")]
            endmodule []"#,
            )
            .expect("the definition should parse"),
            "MAIN",
        )
        .expect("the definition should internalize");
        let mode = crate::timeout::StepTimeoutMode::Manual(std::time::Duration::from_millis(200));
        let deadline = crate::stop::arm_deadline(
            std::time::Instant::now() + std::time::Duration::from_millis(200),
            mode,
        );
        let result = simplify(
            &definition,
            &term(&definition, "lg{}(a{}(), dotk{}())"),
            SimplificationOptions::default(),
        );
        drop(deadline);
        match result {
            Err(stop) => assert_eq!(stop.into_cause(), StopCause::Deadline(mode)),
            Ok(other) => panic!("only the deadline ends a lap that writes the log: {other:?}"),
        }
    }

    /// Steps on a symbolic application charge the budget, which ends their cycle: the watch reads
    /// only a lineage whose steps are each a function of the term, and `q(a, Y)` ends at the
    /// iteration limit, not as a cycle.
    #[test]
    fn steps_that_charge_the_budget_end_at_the_iteration_limit_not_as_a_cycle() {
        let definition = BackendDefinition::internalize(
            &parse_definition(REWRITING_BACK).expect("the definition should parse"),
            "MAIN",
        )
        .expect("the definition should internalize");
        let result = unstopped(simplify(
            &definition,
            &term(&definition, "q{}(a{}(), Y:SortS{})"),
            SimplificationOptions {
                max_iterations: 7,
                budget: BudgetPolicy::Fail,
            },
        ));
        assert!(
            matches!(
                result,
                Err(SimplificationError::IterationLimit { limit: 7, .. })
            ),
            "{result:?}"
        );
    }

    /// A value recorded with what its evaluation read: one computed with the console after
    /// reaching a console hook is not reused where there is none. `T = substr("abc", 4, 1)`
    /// reads the console (empty: nothing changes), `A = substr("abc", 2, 1) = g(T)` and `g(Z) =
    /// "seen" requires lengthString(T) == 0`: the condition is decided without the console, where
    /// `T` cannot be read, so `g("")` stays unevaluated, as it does with reuse turned off.
    #[cfg(feature = "test-switches")]
    #[test]
    fn a_value_read_from_the_console_is_not_reused_without_it() {
        let guard = |index: &str| {
            format!(
                r#"andBool{{}}(eqInt{{}}(I:SortInt{{}}, \dv{{SortInt{{}}}}("{index}")), eqInt{{}}(J:SortInt{{}}, \dv{{SortInt{{}}}}("1")))"#
            )
        };
        let t = r#"substr{}(\dv{SortString{}}("abc"), \dv{SortInt{}}("4"), \dv{SortInt{}}("1"))"#;
        let equation = |lhs: &str, requires: &str, rhs: &str, label: &str| {
            format!(
                r#"
                axiom{{R}} \implies{{R}}(
                    \and{{R}}(
                        \top{{R}}(),
                        \and{{R}}(
                            \equals{{SortBool{{}}, R}}({requires}, \dv{{SortBool{{}}}}("true")),
                            \top{{R}}()
                        )
                    ),
                    \equals{{SortString{{}}, R}}({lhs}, \and{{SortString{{}}}}({rhs}, \top{{SortString{{}}}}()))
                ) [label{{}}("{label}")]"#
            )
        };
        let substr = "substr{}(S:SortString{}, I:SortInt{}, J:SortInt{})";
        let source = format!(
            r#"[]
            module MAIN
                hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
                hooked-sort SortString{{}} [hook{{}}("STRING.String"), hasDomainValues{{}}()]
                hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
                hooked-symbol substr{{}}(SortString{{}}, SortInt{{}}, SortInt{{}}) : SortString{{}}
                    [function{{}}(), total{{}}(), hook{{}}("STRING.substr")]
                hooked-symbol lengthString{{}}(SortString{{}}) : SortInt{{}}
                    [function{{}}(), total{{}}(), hook{{}}("STRING.length")]
                hooked-symbol eqInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
                    [function{{}}(), total{{}}(), hook{{}}("INT.eq")]
                hooked-symbol andBool{{}}(SortBool{{}}, SortBool{{}}) : SortBool{{}}
                    [function{{}}(), total{{}}(), hook{{}}("BOOL.and")]
                hooked-symbol readConsole{{}}(SortInt{{}}, SortInt{{}}) : SortString{{}}
                    [function{{}}(), hook{{}}("IO.read"), impure{{}}()]
                symbol g{{}}(SortString{{}}) : SortString{{}} [function{{}}(), total{{}}()]
                {g}
                {t_reads}
                {a_is_g}
            endmodule []"#,
            g = equation(
                "g{}(Z:SortString{})",
                &format!(r#"eqInt{{}}(lengthString{{}}({t}), \dv{{SortInt{{}}}}("0"))"#),
                r#"\dv{SortString{}}("seen")"#,
                "g"
            ),
            t_reads = equation(
                substr,
                &guard("4"),
                r#"readConsole{}(\dv{SortInt{}}("0"), \dv{SortInt{}}("1"))"#,
                "t"
            ),
            a_is_g = equation(substr, &guard("2"), &format!("g{{}}({t})"), "a"),
        );
        let syntax = parse_definition(&source).expect("definition should parse");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
        let a = term(
            &definition,
            r#"substr{}(\dv{SortString{}}("abc"), \dv{SortInt{}}("2"), \dv{SortInt{}}("1"))"#,
        );
        let run = || {
            let mut execution =
                crate::transition::ExecutionIoState::new(Vec::new()).begin_evaluation();
            let (result, _) = diagnostic::collect(|| {
                simplify_in_execution_with_solver(
                    &definition,
                    &a,
                    &[],
                    SimplificationOptions::default(),
                    &NoSolver,
                    &mut execution,
                )
            });
            unstopped(result).expect("no error").term
        };
        let reused = run();
        let fresh = without_unspecified_reuse(run);
        assert_eq!(reused, term(&definition, r#"g{}(\dv{SortString{}}(""))"#));
        assert_eq!(reused, fresh);
    }

    /// A failed evaluation that read the console is not reused once the console has moved on:
    /// its attempts read input that a later evaluation would not read. `F = substr("abc", 4, 1)
    /// = g(read())` with `g("x") = F ++ ""` (no value) and `g("y") = "v"`, inside `T =
    /// substr("abc", 5, 1) = F ++ read() ++ F` on the input `"xy"`: the first `F` reads `"x"`
    /// and fails (its read undone), `T` reads `"x"`, and the second `F` reads `"y"` and is `"v"`,
    /// as it is with reuse turned off.
    #[cfg(feature = "test-switches")]
    #[test]
    fn a_failed_evaluation_that_read_the_console_is_not_reused_after_it_moved_on() {
        let guard = |index: &str| {
            format!(
                r#"andBool{{}}(eqInt{{}}(I:SortInt{{}}, \dv{{SortInt{{}}}}("{index}")), eqInt{{}}(J:SortInt{{}}, \dv{{SortInt{{}}}}("1")))"#
            )
        };
        let f = r#"substr{}(\dv{SortString{}}("abc"), \dv{SortInt{}}("4"), \dv{SortInt{}}("1"))"#;
        let read = r#"readConsole{}(\dv{SortInt{}}("0"), \dv{SortInt{}}("1"))"#;
        let equation = |lhs: &str, requires: &str, rhs: &str, label: &str| {
            format!(
                r#"
                axiom{{R}} \implies{{R}}(
                    \and{{R}}(
                        \top{{R}}(),
                        \and{{R}}(
                            \equals{{SortBool{{}}, R}}({requires}, \dv{{SortBool{{}}}}("true")),
                            \top{{R}}()
                        )
                    ),
                    \equals{{SortString{{}}, R}}({lhs}, \and{{SortString{{}}}}({rhs}, \top{{SortString{{}}}}()))
                ) [label{{}}("{label}")]"#
            )
        };
        let substr = "substr{}(S:SortString{}, I:SortInt{}, J:SortInt{})";
        let is = |value: &str| {
            format!(r#"eqString{{}}(Z:SortString{{}}, \dv{{SortString{{}}}}("{value}"))"#)
        };
        let source = format!(
            r#"[]
            module MAIN
                hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
                hooked-sort SortString{{}} [hook{{}}("STRING.String"), hasDomainValues{{}}()]
                hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
                hooked-symbol substr{{}}(SortString{{}}, SortInt{{}}, SortInt{{}}) : SortString{{}}
                    [function{{}}(), total{{}}(), hook{{}}("STRING.substr")]
                hooked-symbol concatString{{}}(SortString{{}}, SortString{{}}) : SortString{{}}
                    [function{{}}(), total{{}}(), hook{{}}("STRING.concat")]
                hooked-symbol eqString{{}}(SortString{{}}, SortString{{}}) : SortBool{{}}
                    [function{{}}(), total{{}}(), hook{{}}("STRING.eq")]
                hooked-symbol eqInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
                    [function{{}}(), total{{}}(), hook{{}}("INT.eq")]
                hooked-symbol andBool{{}}(SortBool{{}}, SortBool{{}}) : SortBool{{}}
                    [function{{}}(), total{{}}(), hook{{}}("BOOL.and")]
                hooked-symbol readConsole{{}}(SortInt{{}}, SortInt{{}}) : SortString{{}}
                    [function{{}}(), hook{{}}("IO.read"), impure{{}}()]
                symbol g{{}}(SortString{{}}) : SortString{{}} [function{{}}()]
                {g_x}
                {g_y}
                {f_is_g}
                {t_reads}
            endmodule []"#,
            g_x = equation(
                "g{}(Z:SortString{})",
                &is("x"),
                &format!(r#"concatString{{}}({f}, \dv{{SortString{{}}}}(""))"#),
                "g-x"
            ),
            g_y = equation(
                "g{}(Z:SortString{})",
                &is("y"),
                r#"\dv{SortString{}}("v")"#,
                "g-y"
            ),
            f_is_g = equation(substr, &guard("4"), &format!("g{{}}({read})"), "f"),
            t_reads = equation(
                substr,
                &guard("5"),
                &format!("concatString{{}}({f}, concatString{{}}({read}, {f}))"),
                "t"
            ),
        );
        let syntax = parse_definition(&source).expect("definition should parse");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
        let t = term(
            &definition,
            r#"substr{}(\dv{SortString{}}("abc"), \dv{SortInt{}}("5"), \dv{SortInt{}}("1"))"#,
        );
        let run = || {
            let mut execution =
                crate::transition::ExecutionIoState::new(b"xy".to_vec()).begin_evaluation();
            let (result, _) = diagnostic::collect(|| {
                simplify_in_execution_with_solver(
                    &definition,
                    &t,
                    &[],
                    SimplificationOptions::default(),
                    &NoSolver,
                    &mut execution,
                )
            });
            unstopped(result).expect("no error").term
        };
        let reused = run();
        let fresh = without_unspecified_reuse(run);
        let expected = term(
            &definition,
            &format!(r#"concatString{{}}({f}, \dv{{SortString{{}}}}("xv"))"#),
        );
        assert_eq!(reused, expected);
        assert_eq!(fresh, expected);
    }

    /// The equation of `tchr`'s attempt tests below: `lhs = rhs requires condition`, at sort
    /// `sort` (`condition` a `SortBool` term).
    fn attempt_equation(sort: &str, lhs: &str, condition: &str, rhs: &str, label: &str) -> String {
        format!(
            r#"
                axiom{{R}} \implies{{R}}(
                    \and{{R}}(
                        \top{{R}}(),
                        \and{{R}}(
                            \equals{{SortBool{{}}, R}}({condition}, \dv{{SortBool{{}}}}("true")),
                            \top{{R}}()
                        )
                    ),
                    \equals{{{sort}{{}}, R}}({lhs}, \and{{{sort}{{}}}}({rhs}, \top{{{sort}{{}}}}()))
                ) [label{{}}("{label}")]"#
        )
    }

    /// `tchr{}(I)` holding `I` equal to `number`, the condition of an attempt equation.
    fn tchr_at(number: &str) -> String {
        format!(r#"eqInt{{}}(I:SortInt{{}}, \dv{{SortInt{{}}}}("{number}"))"#)
    }

    /// `tchr{}(\dv{SortInt{}}("<number>"))`.
    fn tchr_of(number: &str) -> String {
        format!(r#"tchr{{}}(\dv{{SortInt{{}}}}("{number}"))"#)
    }

    /// The text of the attempt tests below, with `equations` at its end. `tchr` is a `total`
    /// symbol of the text's own hooked `STRING.chr`. At a surrogate's number (55296 to 57343) the
    /// registry row string-surrogate-code-points' default `scalar-values-only` gives the hook no
    /// value, which the `total` declaration excludes, so the hook declines with a defined value it
    /// does not compute, and the equations run: an application with an `Unspecified` value. The
    /// console hooks are the library's (`IO.write`, `IO.getc`, `IO.read`); `keepK`, `keepI` and
    /// `keepS` are the second argument once the first, a console effect or a value, is
    /// evaluated; `code` gives an integer read as its decimal string, and `rd` a string read.
    fn attempt_definition(equations: &str) -> BackendDefinition {
        let keep = |name: &str, first: &str| {
            format!(
                r#"symbol {name}{{}}({first}{{}}, SortString{{}}) : SortString{{}} [function{{}}(), total{{}}()]
                axiom{{R}} \implies{{R}}(
                    \and{{R}}(
                        \top{{R}}(),
                        \and{{R}}(
                            \in{{{first}{{}}, R}}(X0:{first}{{}}, X:{first}{{}}),
                            \and{{R}}(\in{{SortString{{}}, R}}(X1:SortString{{}}, Y:SortString{{}}), \top{{R}}())
                        )
                    ),
                    \equals{{SortString{{}}, R}}(
                        {name}{{}}(X0:{first}{{}}, X1:SortString{{}}),
                        \and{{SortString{{}}}}(Y:SortString{{}}, \top{{SortString{{}}}}())
                    )
                ) [label{{}}("{name}")]"#
            )
        };
        let source = format!(
            r#"[]
            module MAIN
                hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
                hooked-sort SortString{{}} [hook{{}}("STRING.String"), hasDomainValues{{}}()]
                hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
                sort SortIOError{{}} []
                sort SortIOInt{{}} []
                sort SortIOString{{}} []
                sort SortK{{}} []
                symbol inj{{From, To}}(From) : To [sortInjection{{}}()]
                axiom{{R}} \exists{{R}}(V:SortIOInt{{}}, \equals{{SortIOInt{{}}, R}}(V:SortIOInt{{}}, inj{{SortInt{{}}, SortIOInt{{}}}}(F:SortInt{{}}))) [subsort{{SortInt{{}}, SortIOInt{{}}}}()]
                axiom{{R}} \exists{{R}}(V:SortIOString{{}}, \equals{{SortIOString{{}}, R}}(V:SortIOString{{}}, inj{{SortString{{}}, SortIOString{{}}}}(F:SortString{{}}))) [subsort{{SortString{{}}, SortIOString{{}}}}()]
                symbol dotk{{}}() : SortK{{}} [constructor{{}}(), total{{}}()]
                symbol Lbl'Hash'EOF{{}}() : SortIOError{{}} [constructor{{}}(), total{{}}()]
                hooked-symbol tchr{{}}(SortInt{{}}) : SortString{{}}
                    [function{{}}(), total{{}}(), hook{{}}("STRING.chr")]
                hooked-symbol int2string{{}}(SortInt{{}}) : SortString{{}}
                    [function{{}}(), total{{}}(), hook{{}}("STRING.int2string")]
                hooked-symbol lengthString{{}}(SortString{{}}) : SortInt{{}}
                    [function{{}}(), total{{}}(), hook{{}}("STRING.length")]
                hooked-symbol concatString{{}}(SortString{{}}, SortString{{}}) : SortString{{}}
                    [function{{}}(), total{{}}(), hook{{}}("STRING.concat")]
                hooked-symbol eqString{{}}(SortString{{}}, SortString{{}}) : SortBool{{}}
                    [function{{}}(), total{{}}(), hook{{}}("STRING.eq")]
                hooked-symbol eqInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
                    [function{{}}(), total{{}}(), hook{{}}("INT.eq")]
                hooked-symbol leInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
                    [function{{}}(), total{{}}(), hook{{}}("INT.le")]
                hooked-symbol andBool{{}}(SortBool{{}}, SortBool{{}}) : SortBool{{}}
                    [function{{}}(), total{{}}(), hook{{}}("BOOL.and")]
                hooked-symbol getc{{}}(SortInt{{}}) : SortIOInt{{}}
                    [function{{}}(), total{{}}(), hook{{}}("IO.getc")]
                hooked-symbol read{{}}(SortInt{{}}, SortInt{{}}) : SortIOString{{}}
                    [function{{}}(), total{{}}(), hook{{}}("IO.read")]
                hooked-symbol write{{}}(SortInt{{}}, SortString{{}}) : SortK{{}}
                    [function{{}}(), total{{}}(), hook{{}}("IO.write")]
                {keep_k}
                {keep_i}
                {keep_s}
                symbol code{{}}(SortIOInt{{}}) : SortString{{}} [function{{}}()]
                axiom{{R}} \implies{{R}}(
                    \and{{R}}(\top{{R}}(), \and{{R}}(\in{{SortIOInt{{}}, R}}(X0:SortIOInt{{}}, inj{{SortInt{{}}, SortIOInt{{}}}}(N:SortInt{{}})), \top{{R}}())),
                    \equals{{SortString{{}}, R}}(
                        code{{}}(X0:SortIOInt{{}}),
                        \and{{SortString{{}}}}(int2string{{}}(N:SortInt{{}}), \top{{SortString{{}}}}())
                    )
                ) [label{{}}("code")]
                symbol rd{{}}(SortIOString{{}}) : SortString{{}} [function{{}}()]
                axiom{{R}} \implies{{R}}(
                    \and{{R}}(\top{{R}}(), \and{{R}}(\in{{SortIOString{{}}, R}}(X0:SortIOString{{}}, inj{{SortString{{}}, SortIOString{{}}}}(S:SortString{{}})), \top{{R}}())),
                    \equals{{SortString{{}}, R}}(
                        rd{{}}(X0:SortIOString{{}}),
                        \and{{SortString{{}}}}(S:SortString{{}}, \top{{SortString{{}}}}())
                    )
                ) [label{{}}("rd")]
                symbol g{{}}(SortString{{}}) : SortString{{}} [function{{}}()]
                {equations}
            endmodule []"#,
            keep_k = keep("keepK", "SortK"),
            keep_i = keep("keepI", "SortIOInt"),
            keep_s = keep("keepS", "SortString"),
        );
        let syntax = parse_definition(&source).expect("definition should parse");
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
    }

    /// `subject` simplified in an execution whose standard input is `input`, with no solver: its
    /// result, the diagnostics the simplification gave, and the console the evaluation committed.
    fn run_attempt(
        definition: &BackendDefinition,
        subject: &str,
        input: &[u8],
    ) -> (
        Term,
        Vec<diagnostic::BackendDiagnostic>,
        crate::transition::ExecutionIoState,
    ) {
        let subject = term(definition, subject);
        let mut execution =
            crate::transition::ExecutionIoState::new(input.to_vec()).begin_evaluation();
        let (result, diagnostics) = diagnostic::collect(|| {
            simplify_in_execution_with_solver(
                definition,
                &subject,
                &[],
                SimplificationOptions::default(),
                &NoSolver,
                &mut execution,
            )
        });
        (
            unstopped(result).expect("no error").term,
            diagnostics,
            execution.commit(),
        )
    }

    /// An equation attempt on an `Unspecified` application that fails is undone entirely, its
    /// console effects included: what it read is unread and what it wrote unwritten. The first
    /// equation of `tchr(55296)` writes, reads a byte, then needs the application's own value;
    /// the second reads a byte and gives its code. Whichever is listed first, the evaluation reads
    /// `A` once (`B` is left), gives `"65"`, and writes nothing, the one outcome an evaluation of
    /// the text has; the hook declines without a diagnostic. (Moved from `cli.rs`, where `krun`
    /// now refuses the text at the whole text: the equations at the hooked `tchr` are sentences
    /// about `STRING.chr`'s values that krust does not decide. The `krun` version's condition
    /// `I >=Int 55296` also held at the code points from 57344, where the equations state values
    /// chr gives otherwise, a theory that contradicts the hook's meaning; the condition is bounded
    /// to the surrogates, 55296 to 57343, here.)
    #[test]
    fn a_failed_unspecified_attempt_undoes_its_console_effects() {
        let surrogate = r#"andBool{}(leInt{}(\dv{SortInt{}}("55296"), I:SortInt{}), leInt{}(I:SortInt{}, \dv{SortInt{}}("57343")))"#;
        let recurring = attempt_equation(
            "SortString",
            "tchr{}(I:SortInt{})",
            surrogate,
            r#"keepK{}(write{}(\dv{SortInt{}}("2"), \dv{SortString{}}("E1 wrote\n")), keepI{}(getc{}(\dv{SortInt{}}("0")), tchr{}(I:SortInt{})))"#,
            "recurring",
        );
        let reading = attempt_equation(
            "SortString",
            "tchr{}(I:SortInt{})",
            surrogate,
            r#"code{}(getc{}(\dv{SortInt{}}("0")))"#,
            "reading",
        );
        for (order, equations) in [
            ("recurring first", format!("{recurring}\n{reading}")),
            ("reading first", format!("{reading}\n{recurring}")),
        ] {
            let definition = attempt_definition(&equations);
            let (result, diagnostics, console) = run_attempt(&definition, &tchr_of("55296"), b"AB");
            assert_eq!(
                result,
                term(&definition, r#"\dv{SortString{}}("65")"#),
                "{order}"
            );
            assert_eq!(console.remaining_input(), b"B", "{order}");
            assert!(console.transcript().is_empty(), "{order}: {console:?}");
            assert!(diagnostics.is_empty(), "{order}: {diagnostics:?}");
        }
    }

    /// A value an attempt computed with a console effect is computed again, effect included, when
    /// the next equation needs it: the failed attempt's effect was undone, so reusing the value
    /// without the effect would lose it. `T = tchr(55299)` writes `T wrote` and is `"t"`; `A =
    /// tchr(55297)` first tries `keepS(T, A)`, which fails, then `keepS(T, "v")`. The evaluation
    /// ends with `"v"` and `T wrote` written once. (Moved from `cli.rs`, where `krun` now refuses
    /// the text at the whole text, as for
    /// [`a_failed_unspecified_attempt_undoes_its_console_effects`].)
    #[test]
    fn a_value_a_failed_attempt_computed_repeats_its_effects() {
        let equations = [
            attempt_equation(
                "SortString",
                "tchr{}(I:SortInt{})",
                &tchr_at("55299"),
                r#"keepK{}(write{}(\dv{SortInt{}}("2"), \dv{SortString{}}("T wrote\n")), \dv{SortString{}}("t"))"#,
                "t",
            ),
            attempt_equation(
                "SortString",
                "tchr{}(I:SortInt{})",
                &tchr_at("55297"),
                &format!("keepS{{}}({}, tchr{{}}(I:SortInt{{}}))", tchr_of("55299")),
                "a-recurring",
            ),
            attempt_equation(
                "SortString",
                "tchr{}(I:SortInt{})",
                &tchr_at("55297"),
                &format!(r#"keepS{{}}({}, \dv{{SortString{{}}}}("v"))"#, tchr_of("55299")),
                "a-v",
            ),
        ]
        .join("\n");
        let definition = attempt_definition(&equations);
        let (result, _, console) = run_attempt(&definition, &tchr_of("55297"), b"");
        assert_eq!(result, term(&definition, r#"\dv{SortString{}}("v")"#));
        assert_eq!(
            console.transcript(),
            [crate::transition::DescriptorTranscriptEntry {
                hook: "IO.write",
                descriptor: 2,
                bytes: b"T wrote\n".as_slice().into(),
            }]
        );
    }

    /// A rule condition's verdict does not depend on whether the execution happened to compute a
    /// value it reads before. `T = tchr(55299)` reads standard input; `g`'s condition asks for
    /// `T`. Whether `A = tchr(55297)` computes `T` before `g` (`g(T)`) or not (`g("")`), the
    /// condition is the same and `g` stays unevaluated: the two results are one term, and neither
    /// is `"seen"`. The console's own checks are pinned by
    /// `a_value_read_from_the_console_is_not_reused_without_it` and
    /// [`a_failed_evaluation_that_read_stdin_is_not_reused_after_the_console_moved_on`]; this
    /// test holds with either removed, since a record is also refused on its simplification
    /// options (`Record::holds`). (Moved from `cli.rs`, where `krun` now refuses the text at the
    /// whole text, as for [`a_failed_unspecified_attempt_undoes_its_console_effects`].)
    #[test]
    fn a_condition_is_decided_alike_whether_its_value_was_computed_before() {
        let results = [
            format!("g{{}}({})", tchr_of("55299")),
            r#"g{}(\dv{SortString{}}(""))"#.to_owned(),
        ]
        .map(|a| {
            let equations = [
                attempt_equation(
                    "SortString",
                    "g{}(Z:SortString{})",
                    &format!(
                        r#"eqInt{{}}(lengthString{{}}({}), \dv{{SortInt{{}}}}("0"))"#,
                        tchr_of("55299")
                    ),
                    r#"\dv{SortString{}}("seen")"#,
                    "g",
                ),
                attempt_equation(
                    "SortString",
                    "tchr{}(I:SortInt{})",
                    &tchr_at("55299"),
                    r#"rd{}(read{}(\dv{SortInt{}}("0"), \dv{SortInt{}}("1")))"#,
                    "t",
                ),
                attempt_equation(
                    "SortString",
                    "tchr{}(I:SortInt{})",
                    &tchr_at("55297"),
                    &a,
                    "a",
                ),
            ]
            .join("\n");
            let definition = attempt_definition(&equations);
            let (result, _, _) = run_attempt(&definition, &tchr_of("55297"), b"");
            assert_ne!(
                result,
                term(&definition, r#"\dv{SortString{}}("seen")"#),
                "{a}"
            );
            result
        });
        assert_eq!(results[0], results[1]);
    }

    /// A failed evaluation that read standard input is not reused once the console has moved on:
    /// its attempts read input that a later evaluation reads differently. `F = tchr(55299)` is
    /// `g` of one byte read, with `g("x") = F ++ ""` (no value: `F` is open) and `g("y") = "v"`;
    /// `A = tchr(55297)` is `F ++ (read ++ F)` on the input `"xy"`. The first `F` reads `"x"` and
    /// fails, its read undone; the read in `A` takes `"x"`; the second `F` reads `"y"` and is
    /// `"v"`, so `A` is `F ++ "xv"`. Both evaluations of `F` are made by the one simplification,
    /// under the same options, solver and assumptions, so only the console's checks tell them
    /// apart: the test fails when the console position is not compared, or when a console hook
    /// is not noted as read. (Moved from `cli.rs`, where `krun` now refuses the text at the whole
    /// text, as for [`a_failed_unspecified_attempt_undoes_its_console_effects`].)
    #[test]
    fn a_failed_evaluation_that_read_stdin_is_not_reused_after_the_console_moved_on() {
        let read = r#"rd{}(read{}(\dv{SortInt{}}("0"), \dv{SortInt{}}("1")))"#;
        let f = tchr_of("55299");
        let is = |value: &str| {
            format!(r#"eqString{{}}(Z:SortString{{}}, \dv{{SortString{{}}}}("{value}"))"#)
        };
        let equations = [
            attempt_equation(
                "SortString",
                "g{}(Z:SortString{})",
                &is("x"),
                &format!(r#"concatString{{}}({f}, \dv{{SortString{{}}}}(""))"#),
                "g-x",
            ),
            attempt_equation(
                "SortString",
                "g{}(Z:SortString{})",
                &is("y"),
                r#"\dv{SortString{}}("v")"#,
                "g-y",
            ),
            attempt_equation(
                "SortString",
                "tchr{}(I:SortInt{})",
                &tchr_at("55299"),
                &format!("g{{}}({read})"),
                "f",
            ),
            attempt_equation(
                "SortString",
                "tchr{}(I:SortInt{})",
                &tchr_at("55297"),
                &format!("concatString{{}}({f}, concatString{{}}({read}, {f}))"),
                "a",
            ),
        ]
        .join("\n");
        let definition = attempt_definition(&equations);
        let (result, _, _) = run_attempt(&definition, &tchr_of("55297"), b"xy");
        assert_eq!(
            result,
            term(
                &definition,
                &format!(r#"concatString{{}}({f}, \dv{{SortString{{}}}}("xv"))"#)
            )
        );
    }

    /// A value recorded under one solver is not reused under another, which may decide fewer of
    /// its conditions. `U = substr("abc", 4, 1)` is `"a"` if `g(3) > 0` (first priority), else
    /// `"v"`, with `g` given no equation: a solver that refutes every condition gives `"v"`; with
    /// none, the first equation's condition is undecided and `U` stays unevaluated, as it does
    /// when nothing was recorded before.
    #[test]
    fn a_value_computed_with_a_solver_is_not_reused_without_it() {
        /// Refutes every condition; not zero-sized, so it has an address of its own.
        struct Refuting(#[allow(dead_code)] u8);
        impl SmtSolver for Refuting {
            fn is_sat(
                &self,
                _predicates: &[Predicate],
                _substitution: &Substitution,
            ) -> Stoppable<Result<crate::smt::Satisfiability, SmtError>> {
                unreachable!()
            }

            fn check_predicates(
                &self,
                _known: &[Predicate],
                _substitution: &Substitution,
                _checked: &[Predicate],
            ) -> Stoppable<Result<Validity, SmtError>> {
                Ok(Ok(Validity::Refuted))
            }
        }
        let equation = |requires: &str, rhs: &str, priority: &str| {
            format!(
                r#"
                axiom{{R}} \implies{{R}}(
                    \and{{R}}(
                        \equals{{SortBool{{}}, R}}({requires}, \dv{{SortBool{{}}}}("true")),
                        \and{{R}}(
                            \in{{SortString{{}}, R}}(X0:SortString{{}}, S:SortString{{}}),
                            \and{{R}}(
                                \in{{SortInt{{}}, R}}(X1:SortInt{{}}, \dv{{SortInt{{}}}}("4")),
                                \and{{R}}(
                                    \in{{SortInt{{}}, R}}(X2:SortInt{{}}, \dv{{SortInt{{}}}}("1")),
                                    \top{{R}}()
                                )
                            )
                        )
                    ),
                    \equals{{SortString{{}}, R}}(
                        substr{{}}(X0:SortString{{}}, X1:SortInt{{}}, X2:SortInt{{}}),
                        \and{{SortString{{}}}}({rhs}, \top{{SortString{{}}}}())
                    )
                ) [priority{{}}("{priority}")]"#
            )
        };
        let source = format!(
            r#"[]
            module MAIN
                hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
                hooked-sort SortString{{}} [hook{{}}("STRING.String"), hasDomainValues{{}}()]
                hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
                hooked-symbol substr{{}}(SortString{{}}, SortInt{{}}, SortInt{{}}) : SortString{{}}
                    [function{{}}(), total{{}}(), hook{{}}("STRING.substr")]
                hooked-symbol gtInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
                    [function{{}}(), total{{}}(), hook{{}}("INT.gt"), smt-hook{{}}(">")]
                symbol g{{}}(SortInt{{}}) : SortInt{{}} [function{{}}(), total{{}}()]
                {}
                {}
            endmodule []"#,
            equation(
                r#"gtInt{}(g{}(\dv{SortInt{}}("3")), \dv{SortInt{}}("0"))"#,
                r#"\dv{SortString{}}("a")"#,
                "10"
            ),
            equation(
                r#"\dv{SortBool{}}("true")"#,
                r#"\dv{SortString{}}("v")"#,
                "20"
            ),
        );
        let syntax = parse_definition(&source).expect("definition should parse");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
        let u = term(
            &definition,
            r#"substr{}(\dv{SortString{}}("abc"), \dv{SortInt{}}("4"), \dv{SortInt{}}("1"))"#,
        );
        let evaluate = |solver: &dyn SmtSolver| {
            let (result, _) = diagnostic::collect(|| {
                simplify_with_solver(
                    &definition,
                    &u,
                    &[],
                    SimplificationOptions::default(),
                    solver,
                )
            });
            unstopped(result).expect("no error").term
        };
        let fresh = evaluate(&NoSolver);
        assert_eq!(fresh, u);
        let _scope = UnspecifiedValues::open();
        assert_eq!(
            evaluate(&Refuting(0)),
            term(&definition, r#"\dv{SortString{}}("v")"#)
        );
        assert_eq!(evaluate(&NoSolver), fresh);
    }

    /// The definition of `a_value_computed_with_a_solver_is_not_reused_without_it`: `U =
    /// substr("abc", 4, 1)` is `"a"` if `g(3) > 0`, else `"v"`, `g` given no equation.
    fn substr_by_condition_definition() -> BackendDefinition {
        let equation = |requires: &str, rhs: &str, priority: &str| {
            format!(
                r#"
                axiom{{R}} \implies{{R}}(
                    \and{{R}}(
                        \equals{{SortBool{{}}, R}}({requires}, \dv{{SortBool{{}}}}("true")),
                        \and{{R}}(
                            \in{{SortString{{}}, R}}(X0:SortString{{}}, S:SortString{{}}),
                            \and{{R}}(
                                \in{{SortInt{{}}, R}}(X1:SortInt{{}}, \dv{{SortInt{{}}}}("4")),
                                \and{{R}}(
                                    \in{{SortInt{{}}, R}}(X2:SortInt{{}}, \dv{{SortInt{{}}}}("1")),
                                    \top{{R}}()
                                )
                            )
                        )
                    ),
                    \equals{{SortString{{}}, R}}(
                        substr{{}}(X0:SortString{{}}, X1:SortInt{{}}, X2:SortInt{{}}),
                        \and{{SortString{{}}}}({rhs}, \top{{SortString{{}}}}())
                    )
                ) [priority{{}}("{priority}")]"#
            )
        };
        let source = format!(
            r#"[]
            module MAIN
                hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
                hooked-sort SortString{{}} [hook{{}}("STRING.String"), hasDomainValues{{}}()]
                hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
                hooked-symbol substr{{}}(SortString{{}}, SortInt{{}}, SortInt{{}}) : SortString{{}}
                    [function{{}}(), total{{}}(), hook{{}}("STRING.substr")]
                hooked-symbol gtInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
                    [function{{}}(), total{{}}(), hook{{}}("INT.gt"), smt-hook{{}}(">")]
                symbol g{{}}(SortInt{{}}) : SortInt{{}} [function{{}}(), total{{}}()]
                {}
                {}
            endmodule []"#,
            equation(
                r#"gtInt{}(g{}(\dv{SortInt{}}("3")), \dv{SortInt{}}("0"))"#,
                r#"\dv{SortString{}}("a")"#,
                "10"
            ),
            equation(
                r#"\dv{SortBool{}}("true")"#,
                r#"\dv{SortString{}}("v")"#,
                "20"
            ),
        );
        let syntax = parse_definition(&source).expect("definition should parse");
        BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
    }

    /// A served record notes again the path facts its evaluation noted (`crate::path_facts`), so
    /// that the serving evaluation's path carries the values the recorded one took. `U`'s
    /// evaluation under a refuting solver records the value `"v"`; that record, given a fact, and
    /// a recorded failure in its place, given the fact, are each served inside a collection,
    /// which receives the fact.
    #[test]
    fn a_served_record_notes_the_path_facts_of_its_evaluation_again() {
        /// Refutes every condition; not zero-sized, so it has an address of its own.
        struct Refuting(#[allow(dead_code)] u8);
        impl SmtSolver for Refuting {
            fn is_sat(
                &self,
                _predicates: &[Predicate],
                _substitution: &Substitution,
            ) -> Stoppable<Result<crate::smt::Satisfiability, SmtError>> {
                unreachable!()
            }

            fn check_predicates(
                &self,
                _known: &[Predicate],
                _substitution: &Substitution,
                _checked: &[Predicate],
            ) -> Stoppable<Result<Validity, SmtError>> {
                Ok(Ok(Validity::Refuted))
            }
        }
        let definition = substr_by_condition_definition();
        let u = term(
            &definition,
            r#"substr{}(\dv{SortString{}}("abc"), \dv{SortInt{}}("4"), \dv{SortInt{}}("1"))"#,
        );
        let v = term(&definition, r#"\dv{SortString{}}("v")"#);
        let fact = crate::path_facts::PathFact::ChosenValue(crate::builtin::ChosenValue::new(
            Arc::from("MAP.keys_list"),
            crate::builtin::ChosenClass::Order,
        ));
        let refuting = Refuting(0);
        let evaluate = || {
            let ((result, _), facts) = crate::path_facts::collect(|| {
                diagnostic::collect(|| {
                    simplify_with_solver(
                        &definition,
                        &u,
                        &[],
                        SimplificationOptions::default(),
                        &refuting,
                    )
                })
            });
            (unstopped(result).expect("no error").term, facts.all())
        };
        // Change every record of the table, as if its evaluation had noted the fact.
        let edit =
            |change: &dyn Fn(&mut RecordedOutcome)| {
                UNSPECIFIED_VALUES.with_borrow_mut(|table| {
                    let mut edited = 0;
                    for record in table.records.values_mut().flat_map(|by_hash| {
                        by_hash.values_mut().flat_map(|records| records.iter_mut())
                    }) {
                        change(&mut record.outcome);
                        edited += 1;
                    }
                    edited
                })
            };
        let give_value_the_fact = |outcome: &mut RecordedOutcome| match outcome {
            RecordedOutcome::Value(_, _, facts) | RecordedOutcome::Failed { facts, .. } => {
                facts.insert(fact.clone());
            }
        };
        let fail_with_the_fact = |outcome: &mut RecordedOutcome| {
            *outcome = RecordedOutcome::Failed {
                excluded: Vec::new(),
                contingent: None,
                facts: FactSet::from([fact.clone()]),
            };
        };
        for change in [
            &give_value_the_fact as &dyn Fn(&mut RecordedOutcome),
            &fail_with_the_fact,
        ] {
            let _scope = UnspecifiedValues::open();
            let (first, noted) = evaluate();
            assert_eq!(first, v);
            assert!(noted.is_empty(), "{noted:?}");
            assert!(edit(change) > 0, "the evaluation is recorded");
            let (served, noted) = evaluate();
            assert_eq!(served, v);
            assert_eq!(noted, FactSet::from([fact.clone()]));
        }
    }

    /// A rule-condition key that was active around an evaluation stays among what it read, even
    /// if the evaluation also found it inactive (in a nested simplification with no rule
    /// condition active, as a ceil equation's predicates are): where that key is not active, a
    /// fresh evaluation decides the condition it left unsimplified, so the record is not served.
    /// A key it found active only inside its own evaluation of that condition is its own work.
    #[test]
    fn a_record_keeps_a_rule_condition_key_active_around_it_among_its_reads() {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
            endmodule []"#,
        )
        .expect("definition should parse");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
        let application = term(&definition, r#"\dv{SortString{}}("application")"#);
        let around: ConditionKey = (
            "around".to_owned(),
            term(&definition, r#"\dv{SortString{}}("k")"#),
        );
        let own: ConditionKey = (
            "own".to_owned(),
            term(&definition, r#"\dv{SortString{}}("k")"#),
        );
        let path_condition = PathConditionReplacements::new(&[]);
        let assumptions = TermAssumptions {
            predicates: &[],
            path_condition: &path_condition,
        };
        let given = |active: &ActiveConditions| {
            UnspecifiedValues::recorded(
                &application,
                &EvaluationGiven {
                    assumptions: &assumptions,
                    options: SimplificationOptions::default(),
                    active,
                    console: None,
                    solver: &NoSolver,
                },
            )
            .is_some()
        };
        let _scope = UnspecifiedValues::open();
        // It found both keys inactive, then both active; `around` was active when it began.
        let mut reads = Reads::default();
        reads.key(&around, false);
        reads.key(&own, false);
        reads.key(&around, true);
        reads.key(&own, true);
        let began = ActiveConditions::new().with(around.clone());
        UnspecifiedValues::record(
            &application,
            RecordedOutcome::Failed {
                excluded: Vec::new(),
                contingent: None,
                facts: FactSet::new(),
            },
            reads,
            0,
            &EvaluationGiven {
                assumptions: &assumptions,
                options: SimplificationOptions::default(),
                active: &began,
                console: None,
                solver: &NoSolver,
            },
            (false, Vec::new(), Vec::new()),
        );
        assert!(given(&began));
        assert!(!given(&ActiveConditions::new()));
    }

    /// A record is served only where no application it found not open is open, also when the
    /// stack ends with the application on which its evaluation began: `R`'s evaluation began on
    /// `[A]` and found `X` not open. On `[A]` it is served; on `[X, A]`, whose top is `A` too, a
    /// fresh evaluation would find `X` open and cut it, so it is not.
    #[test]
    fn a_record_is_not_served_where_an_application_it_found_not_open_is_open_below_the_top() {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
            endmodule []"#,
        )
        .expect("definition should parse");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
        let [r, a, x] = ["r", "a", "x"]
            .map(|name| term(&definition, &format!(r#"\dv{{SortString{{}}}}("{name}")"#)));
        let path_condition = PathConditionReplacements::new(&[]);
        let assumptions = TermAssumptions {
            predicates: &[],
            path_condition: &path_condition,
        };
        let active = ActiveConditions::new();
        let given = EvaluationGiven {
            assumptions: &assumptions,
            options: SimplificationOptions::default(),
            active: &active,
            console: None,
            solver: &NoSolver,
        };
        let served = || UnspecifiedValues::recorded(&r, &given).is_some();
        let _scope = UnspecifiedValues::open();
        let on_a = UnspecifiedEvaluation::enter(&a);
        let mut reads = Reads::default();
        reads.absent(&x);
        UnspecifiedValues::record(
            &r,
            RecordedOutcome::Failed {
                excluded: Vec::new(),
                contingent: None,
                facts: FactSet::new(),
            },
            reads,
            1,
            &given,
            (false, Vec::new(), Vec::new()),
        );
        assert!(served(), "on the stack it began on");
        drop(on_a);
        let on_x = UnspecifiedEvaluation::enter(&x);
        let on_a = UnspecifiedEvaluation::enter(&a);
        assert!(!served(), "with X open below A");
        drop(on_a);
        drop(on_x);
    }

    /// `\top` assumes nothing: a record made under the assumptions `P, \top`, as a `requires` of
    /// one predicate evaluates its terms under `P` (`\top` in place of itself), is served under
    /// `P` alone, and the other way round, so that such a `requires` reuses what was evaluated
    /// around it.
    #[test]
    fn a_record_made_under_top_is_served_without_it() {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
            endmodule []"#,
        )
        .expect("definition should parse");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
        let [made_under_top, made_under_none] = ["top", "none"]
            .map(|name| term(&definition, &format!(r#"\dv{{SortString{{}}}}("{name}")"#)));
        let path_condition = PathConditionReplacements::new(&[]);
        let active = ActiveConditions::new();
        let under = |predicates: &[Predicate], application: &Term, record: bool| {
            let assumptions = TermAssumptions {
                predicates,
                path_condition: &path_condition,
            };
            let given = EvaluationGiven {
                assumptions: &assumptions,
                options: SimplificationOptions::default(),
                active: &active,
                console: None,
                solver: &NoSolver,
            };
            if record {
                UnspecifiedValues::record(
                    application,
                    RecordedOutcome::Failed {
                        excluded: Vec::new(),
                        contingent: None,
                        facts: FactSet::new(),
                    },
                    Reads::default(),
                    0,
                    &given,
                    (false, Vec::new(), Vec::new()),
                );
            }
            UnspecifiedValues::recorded(application, &given).is_some()
        };
        let p = Predicate::Ceil(term(&definition, r#"\dv{SortString{}}("p")"#));
        let with_top = [p.clone(), Predicate::True];
        let without = [p];
        let _scope = UnspecifiedValues::open();
        assert!(under(&with_top, &made_under_top, true));
        assert!(under(&without, &made_under_top, false));
        assert!(under(&without, &made_under_none, true));
        assert!(under(&with_top, &made_under_none, false));
    }

    /// Of an application's records under the same assumptions, a lookup serves the first one
    /// made that holds: one that does not hold is passed over, and a later one that also holds
    /// is not served. Every record that holds gives the outcome a fresh evaluation would, so the
    /// order decides only which is served, and this pins the one the index documents
    /// ([`RecordTable`]). The records differ in the contingency they hand on, which tells them
    /// apart; the first read a rule-condition key that is not active now.
    #[test]
    fn the_first_record_that_holds_is_served() {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
            endmodule []"#,
        )
        .expect("definition should parse");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
        let application = term(&definition, r#"\dv{SortString{}}("a")"#);
        let path_condition = PathConditionReplacements::new(&[]);
        let assumptions = TermAssumptions {
            predicates: &[],
            path_condition: &path_condition,
        };
        let active = ActiveConditions::new();
        let given = EvaluationGiven {
            assumptions: &assumptions,
            options: SimplificationOptions::default(),
            active: &active,
            console: None,
            solver: &NoSolver,
        };
        let inactive = Reads {
            active: std::iter::once(("other".to_owned(), application.clone())).collect(),
            ..Reads::default()
        };
        let _scope = UnspecifiedValues::open();
        for (contingent, reads) in [(1, inactive), (2, Reads::default()), (3, Reads::default())] {
            UnspecifiedValues::record(
                &application,
                RecordedOutcome::Failed {
                    excluded: Vec::new(),
                    contingent: Some(contingent),
                    facts: FactSet::new(),
                },
                reads,
                0,
                &given,
                (false, Vec::new(), Vec::new()),
            );
        }
        let served = match UnspecifiedValues::recorded(&application, &given) {
            Some((RecordedOutcome::Failed { contingent, .. }, _, _, _)) => contingent,
            _ => None,
        };
        assert_eq!(served, Some(2));
    }

    /// A record is served only under the same path condition as well as the same predicates:
    /// the path condition is given beside the predicates, not computed from them. A `\ceil`
    /// conjunct is simplified with its sibling conjuncts among the predicates but under the path
    /// condition of the known predicates alone (`simplify_predicates_with_budget`), where a
    /// sibling equality `X = "c"` does not rewrite `X`; elsewhere the same predicates come with
    /// the path condition they state, which does.
    #[test]
    fn a_record_is_not_served_under_another_path_condition_with_the_same_predicates() {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
            endmodule []"#,
        )
        .expect("definition should parse");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
        let application = term(&definition, r#"\dv{SortString{}}("application")"#);
        let equality = [Predicate::Equals(
            term(&definition, "X:SortString{}"),
            term(&definition, r#"\dv{SortString{}}("c")"#),
        )];
        let stated = PathConditionReplacements::new(&equality);
        let unstated = PathConditionReplacements::new(&[]);
        assert!(!stated.substitution.is_empty());
        let active = ActiveConditions::new();
        let under = |path_condition: &PathConditionReplacements, record: bool| {
            let assumptions = TermAssumptions {
                predicates: &equality,
                path_condition,
            };
            let given = EvaluationGiven {
                assumptions: &assumptions,
                options: SimplificationOptions::default(),
                active: &active,
                console: None,
                solver: &NoSolver,
            };
            if record {
                UnspecifiedValues::record(
                    &application,
                    RecordedOutcome::Failed {
                        excluded: Vec::new(),
                        contingent: None,
                        facts: FactSet::new(),
                    },
                    Reads::default(),
                    0,
                    &given,
                    (false, Vec::new(), Vec::new()),
                );
            }
            UnspecifiedValues::recorded(&application, &given).is_some()
        };
        let _scope = UnspecifiedValues::open();
        assert!(
            under(&unstated, true),
            "under the path condition it was recorded under"
        );
        assert!(
            !under(&stated, false),
            "under the path condition the predicates state"
        );
    }

    /// A recorded evaluation carries everything its evaluation read, and serving it adds that to
    /// the evaluation that serves it. `Z = substr("abc", 4, 1) = "z"` is evaluated, and so read
    /// not open, by `X = keep(Z, "x")` (a value, in its attempt), by `X2 = keep(Z, X2)` (a
    /// failure, in its failed attempt), and by the refuted `requires` (`lengthString(Z) == 5`) of
    /// `V`'s first equation, which is the first priority, before `V = "v"` (a value, in an
    /// attempt before its own). Each equation is stated for its application alone, so no other
    /// evaluation reads `Z`. Evaluated twice inside the same open attempt, the second evaluation
    /// of each is served from its record, and the attempt has read that `Z` was not open.
    #[test]
    fn a_served_evaluation_adds_what_it_read_to_the_attempt_that_serves_it() {
        let at = |index: &str| {
            format!(
                r#"substr{{}}(\dv{{SortString{{}}}}("abc"), \dv{{SortInt{{}}}}("{index}"), \dv{{SortInt{{}}}}("1"))"#
            )
        };
        // The arguments are matched through `\in` constraints before the `requires` is decided.
        let equation = |index: &str, requires: &str, rhs: &str, attributes: &str| {
            format!(
                r#"
                axiom{{R}} \implies{{R}}(
                    \and{{R}}(
                        \equals{{SortBool{{}}, R}}({requires}, \dv{{SortBool{{}}}}("true")),
                        \and{{R}}(
                            \in{{SortString{{}}, R}}(X0:SortString{{}}, S:SortString{{}}),
                            \and{{R}}(
                                \in{{SortInt{{}}, R}}(X1:SortInt{{}}, \dv{{SortInt{{}}}}("{index}")),
                                \and{{R}}(
                                    \in{{SortInt{{}}, R}}(X2:SortInt{{}}, \dv{{SortInt{{}}}}("1")),
                                    \top{{R}}()
                                )
                            )
                        )
                    ),
                    \equals{{SortString{{}}, R}}(
                        substr{{}}(X0:SortString{{}}, X1:SortInt{{}}, X2:SortInt{{}}),
                        \and{{SortString{{}}}}({rhs}, \top{{SortString{{}}}}())
                    )
                ) [{attributes}]"#
            )
        };
        let z = at("4");
        let always = r#"\dv{SortBool{}}("true")"#;
        let source = format!(
            r#"[]
            module MAIN
                hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
                hooked-sort SortString{{}} [hook{{}}("STRING.String"), hasDomainValues{{}}()]
                hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
                hooked-symbol substr{{}}(SortString{{}}, SortInt{{}}, SortInt{{}}) : SortString{{}}
                    [function{{}}(), total{{}}(), hook{{}}("STRING.substr")]
                hooked-symbol lengthString{{}}(SortString{{}}) : SortInt{{}}
                    [function{{}}(), total{{}}(), hook{{}}("STRING.length")]
                hooked-symbol eqInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
                    [function{{}}(), total{{}}(), hook{{}}("INT.eq")]
                symbol keep{{}}(SortString{{}}, SortString{{}}) : SortString{{}} [function{{}}(), total{{}}()]
                axiom{{R}} \implies{{R}}(
                    \and{{R}}(\top{{R}}(), \and{{R}}(\top{{R}}(), \top{{R}}())),
                    \equals{{SortString{{}}, R}}(
                        keep{{}}(K:SortString{{}}, L:SortString{{}}),
                        \and{{SortString{{}}}}(L:SortString{{}}, \top{{SortString{{}}}}())
                    )
                ) [label{{}}("keep")]
                {}
            endmodule []"#,
            [
                equation("4", always, r#"\dv{SortString{}}("z")"#, r#"label{}("z")"#),
                equation(
                    "3",
                    always,
                    &format!(r#"keep{{}}({z}, \dv{{SortString{{}}}}("x"))"#),
                    r#"label{}("x")"#
                ),
                equation(
                    "5",
                    always,
                    &format!("keep{{}}({z}, {})", at("5")),
                    r#"label{}("x2")"#
                ),
                equation(
                    "7",
                    &format!(r#"eqInt{{}}(lengthString{{}}({z}), \dv{{SortInt{{}}}}("5"))"#),
                    r#"\dv{SortString{}}("a")"#,
                    r#"label{}("v-refuted"), priority{}("10")"#
                ),
                equation(
                    "7",
                    always,
                    r#"\dv{SortString{}}("v")"#,
                    r#"label{}("v"), priority{}("20")"#
                ),
            ]
            .concat()
        );
        let syntax = parse_definition(&source).expect("definition should parse");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
        let z = term(&definition, &z);
        let open = term(&definition, &at("9"));
        let _scope = UnspecifiedValues::open();
        for (index, value) in [("3", Some("x")), ("5", None), ("7", Some("v"))] {
            let input = term(&definition, &at(index));
            let evaluate = || {
                let attempt = UnspecifiedEvaluation::enter(&open);
                let (result, _) = diagnostic::collect(|| {
                    simplify(&definition, &input, SimplificationOptions::default())
                });
                let result = unstopped(result).expect("no error").term;
                (result, attempt.reads_below())
            };
            let expected = match value {
                Some(value) => term(&definition, &format!(r#"\dv{{SortString{{}}}}("{value}")"#)),
                None => input.clone(),
            };
            let (first, first_reads) = evaluate();
            assert_eq!(first, expected, "substr(abc, {index}, 1), first");
            assert!(
                first_reads.absent.contains(&z),
                "substr(abc, {index}, 1), first"
            );
            let (served, served_reads) = evaluate();
            assert_eq!(served, expected, "substr(abc, {index}, 1), served");
            assert!(
                served_reads.absent.contains(&z),
                "substr(abc, {index}, 1), served"
            );
        }
    }

    /// A cancellation observed by the predicate simplifier is returned on the outer layer with
    /// its cause: no simplified conjunction and no failure stands in for it.
    #[test]
    fn a_stop_is_returned_on_the_outer_layer_with_its_cause() {
        let definition = definedness_definition();
        let predicates = vec![Predicate::Ceil(term(&definition, "partial{}(Y:SortS{})"))];
        let simplify = || {
            simplify_predicates_with_solver(
                &definition,
                &predicates,
                &[],
                SimplificationOptions::default(),
                &NoSolver,
            )
            .map_err(Stop::into_cause)
        };

        assert!(matches!(simplify(), Ok(Ok(_))), "{:?}", simplify());
        let token = stop::CancellationToken::new();
        token.cancel();
        assert_eq!(token.scope(simplify), Err(StopCause::Cancelled));
    }

    /// The layering rejects a fallback written against the single-layer result at compile time
    /// (the `compile_fail` example on `simplify_predicates_with_solver`), but a two-layer
    /// wildcard compiles and absorbs the stop as that fallback did. The unreported-stop checker
    /// catches it at run time: the stop the wildcard drops is dropped armed.
    #[cfg(debug_assertions)]
    #[test]
    #[should_panic(expected = "was dropped without being propagated or published")]
    fn a_two_layer_wildcard_fallback_over_a_simplification_stop_panics() {
        let definition = definedness_definition();
        let predicates = vec![Predicate::Ceil(term(&definition, "partial{}(Y:SortS{})"))];
        let fallback = predicates.clone();
        let token = stop::CancellationToken::new();
        token.cancel();
        let _kept = token.scope(|| {
            match simplify_predicates_with_solver(
                &definition,
                &predicates,
                &[],
                SimplificationOptions::default(),
                &NoSolver,
            ) {
                Ok(Ok(simplified)) => simplified,
                _ => fallback,
            }
        });
    }

    /// Atoms whose truth the atom rules decide in each way: `\top`, `\bottom`, a Boolean literal,
    /// a reflexive equality, an equality of distinct literals, and undecided ones.
    fn normalization_atom(index: usize) -> Predicate {
        let int = Sort::builtin(BuiltinSort::Int);
        let bool_sort = Sort::builtin(BuiltinSort::Bool);
        let variable = |name: &str, sort: &Sort| Term::variable(Variable::new(name, *sort));
        let int_value = |value: &str| Term::raw_domain_value(int, value);
        match index {
            0 => Predicate::True,
            1 => Predicate::False,
            2 => Predicate::Term(Term::raw_domain_value(bool_sort, "true")),
            3 => Predicate::Term(Term::raw_domain_value(bool_sort, "false")),
            4 => Predicate::Term(variable("B", &bool_sort)),
            5 => Predicate::Equals(int_value("1"), int_value("1")),
            6 => Predicate::Equals(int_value("1"), int_value("2")),
            7 => Predicate::Equals(variable("X", &int), int_value("1")),
            8 => Predicate::Equals(variable("Y", &int), int_value("2")),
            _ => Predicate::Ceil(variable("X", &int)),
        }
    }

    fn normalization_tree() -> impl proptest::strategy::Strategy<Value = Predicate> {
        use proptest::{collection::vec, prelude::*};
        let atom = (0usize..10).prop_map(normalization_atom);
        atom.prop_recursive(5, 48, 4, |inner| {
            let binder = Variable::new("X", Sort::builtin(BuiltinSort::Int));
            prop_oneof![
                inner.clone().prop_map(|p| Predicate::Not(Arc::new(p))),
                vec(inner.clone(), 0..4).prop_map(|items| Predicate::And(items.into())),
                vec(inner.clone(), 0..4).prop_map(|items| Predicate::Or(items.into())),
                (inner.clone(), inner.clone())
                    .prop_map(|(l, r)| Predicate::Implies(Arc::new(l), Arc::new(r))),
                (inner.clone(), inner.clone())
                    .prop_map(|(l, r)| Predicate::Iff(Arc::new(l), Arc::new(r))),
                (inner.clone(), any::<bool>()).prop_map(move |(p, exists)| if exists {
                    Predicate::Exists(binder.clone(), Arc::new(p))
                } else {
                    Predicate::Forall(binder.clone(), Arc::new(p))
                }),
            ]
        })
    }

    /// `predicate` and every sub-predicate of it.
    fn sub_predicates(predicate: &Predicate) -> Vec<&Predicate> {
        let mut found = vec![predicate];
        let mut next = 0;
        while let Some(predicate) = found.get(next).copied() {
            next += 1;
            match predicate {
                Predicate::Not(inner)
                | Predicate::Exists(_, inner)
                | Predicate::Forall(_, inner) => found.push(inner),
                Predicate::And(inner) | Predicate::Or(inner) => found.extend(inner.iter()),
                Predicate::Implies(left, right) | Predicate::Iff(left, right) => {
                    found.extend([&**left, &**right])
                }
                _ => {}
            }
        }
        found
    }

    fn with_children_hereditarily_normalized(predicate: Predicate) -> Predicate {
        let boxed = |predicate: Arc<Predicate>| {
            Arc::new(normalize_hereditary(Arc::unwrap_or_clone(predicate)))
        };
        match predicate {
            Predicate::Not(inner) => Predicate::Not(boxed(inner)),
            Predicate::And(inner) => {
                Predicate::And(inner.iter().cloned().map(normalize_hereditary).collect())
            }
            Predicate::Or(inner) => {
                Predicate::Or(inner.iter().cloned().map(normalize_hereditary).collect())
            }
            Predicate::Implies(left, right) => Predicate::Implies(boxed(left), boxed(right)),
            Predicate::Iff(left, right) => Predicate::Iff(boxed(left), boxed(right)),
            Predicate::Exists(variable, inner) => Predicate::Exists(variable, boxed(inner)),
            Predicate::Forall(variable, inner) => Predicate::Forall(variable, boxed(inner)),
            atom => atom,
        }
    }

    proptest::proptest! {
        /// Every sub-predicate of a hereditary normalization is a fixed point of
        /// `normalize_predicate`.
        #[test]
        fn hereditary_normalization_is_hereditarily_normalized(predicate in normalization_tree()) {
            let normalized = normalize_hereditary(predicate);
            for sub_predicate in sub_predicates(&normalized) {
                proptest::prop_assert_eq!(
                    &normalize_predicate(sub_predicate.clone()),
                    sub_predicate,
                    "in {:?}",
                    normalized
                );
            }
        }

        /// Over hereditarily normalized children, one level of normalization equals
        /// `normalize_predicate`.
        #[test]
        fn one_level_normalization_agrees_over_normalized_children(predicate in normalization_tree()) {
            let predicate = with_children_hereditarily_normalized(predicate);
            proptest::prop_assert_eq!(
                normalize_root(predicate.clone()),
                normalize_predicate(predicate)
            );
        }

        /// The key a negation lookup computes from the predicate is the key of its negation.
        #[test]
        fn a_negation_key_is_the_key_of_the_negation(predicate in normalization_tree()) {
            for sub_predicate in sub_predicates(&predicate) {
                let negation = Predicate::Not(Arc::new(sub_predicate.clone()));
                proptest::prop_assert_eq!(
                    ShallowKey::of_negation(sub_predicate).0,
                    ShallowKey::of(&negation).0
                );
            }
        }

        /// The keyed indexes find exactly the assumed conjuncts: the known index those of its
        /// predicates, and a conjunction's index those of its slots other than the excluded one.
        #[test]
        fn the_keyed_indexes_find_exactly_the_assumed_conjuncts(
            assumed in proptest::collection::vec(normalization_tree(), 0..4),
            excluded in 0usize..4,
            probe in normalization_tree(),
        ) {
            let flattened = |predicates: &[Predicate]| {
                let mut parts = Vec::new();
                for predicate in predicates {
                    collect_conjunct_parts(predicate, &mut parts);
                }
                parts
            };
            let known = KnownConjuncts::of(&assumed);
            let mut probes = sub_predicates(&probe);
            probes.extend(assumed.iter().flat_map(sub_predicates));
            for candidate in &probes {
                proptest::prop_assert_eq!(
                    known.contains(candidate),
                    flattened(&assumed).contains(candidate)
                );
            }
            let mut level = LevelConjuncts::new(0);
            for predicate in &assumed {
                level.push(predicate);
            }
            let empty = KnownConjuncts::default();
            let path_condition = PathConditionReplacements::new(&[]);
            let excluded = (excluded < assumed.len()).then_some(excluded);
            let view = PredicateAssumptions::new(
                TermAssumptions {
                    predicates: &assumed,
                    path_condition: &path_condition,
                },
                &empty,
                Some((&level, excluded)),
            );
            let others = assumed
                .iter()
                .enumerate()
                .filter(|(slot, _)| Some(*slot) != excluded)
                .map(|(_, predicate)| predicate.clone())
                .collect::<Vec<_>>();
            for candidate in probes {
                let expected = flattened(&others).contains(candidate);
                proptest::prop_assert_eq!(view.contains(candidate), expected);
                let negation = Predicate::Not(Arc::new(candidate.clone()));
                proptest::prop_assert_eq!(
                    view.truth(candidate),
                    if expected {
                        Some(true)
                    } else {
                        flattened(&others).contains(&negation).then_some(false)
                    }
                );
            }
        }
    }

    /// `normalize_predicate` does not enter the operand of a negated conjunction, nor normalize
    /// again what a double negation exposes, so its result can hold a reducible pattern; the
    /// hereditary normalization reduces it, by the same equivalences.
    #[test]
    fn hereditary_normalization_reduces_what_normalize_predicate_leaves() {
        let atom = normalization_atom(7);
        let negated_conjunction_with_bottom = Predicate::Not(Arc::new(Predicate::And(
            vec![Predicate::False, atom.clone()].into(),
        )));
        assert_eq!(
            normalize_predicate(negated_conjunction_with_bottom.clone()),
            negated_conjunction_with_bottom
        );
        assert_eq!(
            normalize_hereditary(negated_conjunction_with_bottom),
            Predicate::True
        );
        let double_negation = Predicate::Not(Arc::new(Predicate::Not(Arc::new(Predicate::And(
            vec![Predicate::True, atom.clone()].into(),
        )))));
        assert_eq!(
            normalize_predicate(double_negation.clone()),
            Predicate::And(vec![Predicate::True, atom.clone()].into())
        );
        assert_eq!(normalize_hereditary(double_negation), atom);
    }

    /// `predicate` with each equation's sides in the order of `Term`, an equation and its
    /// converse being one atom.
    fn oriented(predicate: Predicate) -> Predicate {
        match predicate {
            Predicate::Equals(left, right) if right < left => Predicate::Equals(right, left),
            Predicate::Not(inner) => {
                Predicate::Not(Arc::new(oriented(Arc::unwrap_or_clone(inner))))
            }
            Predicate::And(inner) => Predicate::And(inner.iter().cloned().map(oriented).collect()),
            Predicate::Or(inner) => Predicate::Or(inner.iter().cloned().map(oriented).collect()),
            predicate => predicate,
        }
    }

    /// `Set:in(e, S) = b` over a set `S` whose elements are all written is decided by the
    /// equations of `e` with them: `true` is some equation, `false` none, each beside the
    /// definedness of `S` (its elements pairwise different). A constructor-like `e` has no
    /// equation with a different constructor-like element, and a set with a part of its own is
    /// left as the membership.
    #[test]
    fn membership_in_a_set_of_written_elements_is_equality_with_one_of_them() {
        // `SortSet` declares its element at `SortInt`, not `KItem`, so it is no library Set
        // (`SetSortKind::Other`): the definedness of `S` (its elements pairwise different) is
        // the reading `hook-carries` of hook-at-declared-sort, which a default-mode scope takes,
        // recording it (`definedness::repeat_reading_stated`).
        let scope = crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
        let source = r#"[]
            module MAIN
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-sort SortSet{}
                    [hook{}("SET.Set"), unit{}(setUnit{}()), element{}(setItem{}()), concat{}(setConcat{}())]
                hooked-symbol setUnit{}() : SortSet{}
                    [function{}(), total{}(), hook{}("SET.unit")]
                hooked-symbol setItem{}(SortInt{}) : SortSet{}
                    [function{}(), total{}(), hook{}("SET.element")]
                hooked-symbol setConcat{}(SortSet{}, SortSet{}) : SortSet{}
                    [function{}(), hook{}("SET.concat"), assoc{}(), comm{}()]
                hooked-symbol inSet{}(SortInt{}, SortSet{}) : SortBool{}
                    [function{}(), total{}(), hook{}("SET.in")]
            endmodule []"#;
        let definition = BackendDefinition::internalize(
            &parse_definition(source).expect("definition should parse"),
            "MAIN",
        )
        .expect("definition should internalize");
        let membership = |element: &str, set: &str, value: bool| {
            let membership = term(&definition, &format!("inSet{{}}({element}, {set})"));
            let value = Term::raw_domain_value(
                Sort::builtin(BuiltinSort::Bool),
                if value { "true" } else { "false" },
            );
            unstopped(simplify_predicates_with_solver(
                &definition,
                &[Predicate::Equals(value, membership)],
                &[],
                SimplificationOptions::default(),
                &NoSolver,
            ))
            .expect("the membership should simplify")
            .into_iter()
            .map(oriented)
            .collect::<Vec<_>>()
        };
        let equals = |left: &str, right: &str| {
            oriented(Predicate::Equals(
                term(&definition, left),
                term(&definition, right),
            ))
        };
        let not = |predicate: Predicate| Predicate::Not(Arc::new(predicate));
        let (k, a, b) = ("K:SortInt{}", "A:SortInt{}", "B:SortInt{}");
        let one = r#"\dv{SortInt{}}("1")"#;
        let two = r#"\dv{SortInt{}}("2")"#;
        let pair = format!("setConcat{{}}(setItem{{}}({a}), setItem{{}}({b}))");

        assert_eq!(
            membership(k, &pair, true),
            vec![
                not(equals(a, b)),
                Predicate::Or(vec![equals(k, a), equals(k, b)].into()),
            ]
        );
        assert_eq!(
            membership(k, &pair, false),
            vec![not(equals(a, b)), not(equals(k, a)), not(equals(k, b))]
        );

        let with_two = format!("setConcat{{}}(setItem{{}}({a}), setItem{{}}({two}))");
        assert_eq!(
            membership(one, &with_two, true),
            // `A = 1` makes `A` differ from 2, so the definedness conjunct goes.
            vec![equals(one, a)]
        );
        assert_eq!(
            membership(one, &with_two, false),
            vec![not(equals(a, two)), not(equals(one, a))]
        );

        let open = format!("setConcat{{}}(setItem{{}}({a}), S:SortSet{{}})");
        let open_membership = term(&definition, &format!("inSet{{}}({k}, {open})"));
        assert_eq!(
            membership(k, &open, true),
            vec![Predicate::Term(open_membership)]
        );
        assert_eq!(
            scope.readings(),
            vec![crate::open_point::ParameterReading::of(
                crate::open_point::OpenPoint::HOOK_AT_DECLARED_SORT,
                crate::open_point::HOOK_CARRIES,
            )]
        );
    }

    /// A definition with the library's List and Set shapes (elements at `SortKItem{}`, so both
    /// pass kk:t405-hook-attribute [ruling.kore] (2)'s test), constructors `pA`, `pB`, `kNot`,
    /// `kCeil` and `wrap` of `SortP`, a plain symbol `g` whose values nothing states, and the
    /// hookless token sort `SortId`.
    fn library_lists_definition() -> BackendDefinition {
        let source = r#"[]
            module MAIN
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                sort SortKItem{} []
                sort SortP{} []
                sort SortId{} [hasDomainValues{}()]
                symbol inj{From, To}(From) : To [sortInjection{}()]
                axiom{R} \exists{R}(Val:SortKItem{},
                    \equals{SortKItem{}, R}(Val:SortKItem{}, inj{SortP{}, SortKItem{}}(From:SortP{})))
                    [subsort{SortP{}, SortKItem{}}()]
                hooked-sort SortList{}
                    [hook{}("LIST.List"), unit{}(listUnit{}()), element{}(listItem{}()),
                     concat{}(listConcat{}())]
                hooked-symbol listUnit{}() : SortList{} [function{}(), total{}(), hook{}("LIST.unit")]
                hooked-symbol listItem{}(SortKItem{}) : SortList{}
                    [function{}(), total{}(), hook{}("LIST.element")]
                hooked-symbol listConcat{}(SortList{}, SortList{}) : SortList{}
                    [function{}(), total{}(), hook{}("LIST.concat"), assoc{}()]
                hooked-sort SortSet{}
                    [hook{}("SET.Set"), unit{}(setUnit{}()), element{}(setItem{}()),
                     concat{}(setConcat{}())]
                hooked-symbol setUnit{}() : SortSet{} [function{}(), total{}(), hook{}("SET.unit")]
                hooked-symbol setItem{}(SortKItem{}) : SortSet{}
                    [function{}(), total{}(), hook{}("SET.element")]
                hooked-symbol setConcat{}(SortSet{}, SortSet{}) : SortSet{}
                    [function{}(), hook{}("SET.concat"), assoc{}(), comm{}()]
                hooked-symbol inSet{}(SortKItem{}, SortSet{}) : SortBool{}
                    [function{}(), total{}(), hook{}("SET.in")]
                symbol pA{}() : SortP{} [constructor{}(), functional{}()]
                symbol pB{}() : SortP{} [constructor{}(), functional{}()]
                symbol kNot{}(SortP{}) : SortP{} [constructor{}(), functional{}()]
                symbol kCeil{}(SortP{}) : SortP{} [constructor{}(), functional{}()]
                symbol wrap{}(SortId{}, SortList{}) : SortP{} [constructor{}(), functional{}()]
                symbol g{}(SortP{}) : SortP{} []
                symbol cell{}(SortP{}, SortP{}) : SortP{}
                    [constructor{}(), functional{}(), unit{}(pA{}())]
            endmodule []"#;
        BackendDefinition::internalize(
            &parse_definition(source).expect("definition should parse"),
            "MAIN",
        )
        .expect("definition should internalize")
    }

    /// The list of the `SortP` items `items`, each injected into `SortKItem{}`, in KORE.
    fn written_list(items: &[&str]) -> String {
        items
            .iter()
            .map(|item| format!("listItem{{}}(inj{{SortP{{}}, SortKItem{{}}}}({item}))"))
            .reduce(|list, item| format!("listConcat{{}}({list}, {item})"))
            .unwrap_or_else(|| "listUnit{}()".to_owned())
    }

    /// Two written ground lists of the library's List sort are one list exactly when they have
    /// one length and the items at each position are equal (kk:t34-collection-values
    /// [ruling.kore] (2)(c)): `ListItem(\not a)` and `ListItem(\ceil a)` differ as their items do,
    /// `.List` and `ListItem(a)` by length, and so do lists of two and one items; the order
    /// counts. An item pair nothing decides leaves the equation of those items.
    #[test]
    fn written_ground_lists_are_equal_exactly_when_their_items_are_in_order() {
        // The text writes no no-confusion sentence for `pA`, `pB`, `kNot` and `kCeil`: items
        // apart by their roots are apart by kk:t396-ctor-attribute-alone's reading, which a
        // default-mode run takes.
        let _scope =
            crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
        let definition = library_lists_definition();
        let equality = |left: &[&str], right: &[&str]| {
            unstopped(simplify_predicates_with_solver(
                &definition,
                &[Predicate::Equals(
                    term(&definition, &written_list(left)),
                    term(&definition, &written_list(right)),
                )],
                &[],
                SimplificationOptions::default(),
                &NoSolver,
            ))
            .expect("the equality should simplify")
            .into_iter()
            .map(oriented)
            .collect::<Vec<_>>()
        };
        let refuted = vec![Predicate::False];
        assert_eq!(equality(&["kNot{}(pA{}())"], &["kCeil{}(pA{}())"]), refuted);
        assert_eq!(equality(&[], &["pA{}()"]), refuted);
        assert_eq!(equality(&["pA{}()", "pB{}()"], &["pA{}()"]), refuted);
        assert_eq!(
            equality(&["pA{}()", "pB{}()"], &["pB{}()", "pA{}()"]),
            refuted
        );
        assert_eq!(
            equality(&["kNot{}(pA{}())", "pB{}()"], &["kNot{}(pA{}())", "pB{}()"]),
            Vec::<Predicate>::new()
        );
        assert_eq!(
            equality(&["g{}(pA{}())"], &["g{}(pB{}())"]),
            vec![oriented(Predicate::Equals(
                term(&definition, "g{}(pA{}())"),
                term(&definition, "g{}(pB{}())"),
            ))]
        );
    }

    /// How `predicate_truth` decides `\equals(l, r)` of two constructor-like terms in each
    /// reading mode: the truth outside a run, whether a strict run stops at
    /// kk:t396-ctor-attribute-alone, and the readings a default-mode run records with its truth.
    fn constructor_like_equality_in_each_mode(
        left: &Term,
        right: &Term,
    ) -> (
        crate::rewrite::Truth,
        bool,
        (
            crate::rewrite::Truth,
            Vec<crate::open_point::ParameterReading>,
        ),
    ) {
        use crate::open_point::{OpenPoint, ReadingMode, ReadingScope};
        use crate::rewrite::predicate_truth;
        assert!(left.attributes().constructor_like, "{left:?}");
        assert!(right.attributes().constructor_like, "{right:?}");
        let equality = Predicate::Equals(left.clone(), right.clone());
        let outside = predicate_truth(&equality);
        let stops = {
            let scope = ReadingScope::enter(ReadingMode::Strict);
            let _ = predicate_truth(&equality);
            scope.opened() == Some(OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING.into())
        };
        let scope = ReadingScope::enter(ReadingMode::Default);
        let truth = predicate_truth(&equality);
        (outside, stops, (truth, scope.readings().to_vec()))
    }

    /// Two written lists of different lengths are apart by LIST's theory alone: equal lists
    /// have equal lengths (kk:t34-collection-values [ruling.kore] (2)(c)), so their equality is
    /// `false` reading nothing of kk:t396-ctor-attribute-alone, whatever their items are: even
    /// where an item is `cell(pB, pB)`, a constructor carrying `unit{}()`, whose no confusion
    /// the default `constructors-unless-equated` does not state (t396 (11), ruling a8). Two
    /// lists of one length are compared item by item: `pA` and `pB`, which no sentence equates,
    /// are apart in every reading (t396 (4)), so reversing them gives `false` reading nothing
    /// too. The contrast is the cause: lists of one length whose items differ only by
    /// `cell(pB, pB)` against `pA` are apart only under `no-confusion`, so the default leaves
    /// the equation open after recording its reading, and a strict run stops there.
    #[test]
    fn written_lists_of_different_lengths_are_apart_reading_nothing_of_the_constructor_attribute() {
        use crate::open_point::CONSTRUCTORS_UNLESS_EQUATED;
        use crate::rewrite::Truth;
        let definition = library_lists_definition();
        let list = |items: &[&str]| term(&definition, &written_list(items));
        let cell = "cell{}(pB{}(), pB{}())";
        for (left, right) in [
            (list(&[]), list(&["pA{}()"])),
            (list(&["pA{}()", "pB{}()"]), list(&["pA{}()"])),
            (list(&[cell, "pB{}()"]), list(&["pA{}()"])),
            (list(&["pA{}()", "pB{}()"]), list(&["pB{}()", "pA{}()"])),
        ] {
            assert_eq!(
                constructor_like_equality_in_each_mode(&left, &right),
                (Truth::False, false, (Truth::False, Vec::new())),
                "{left:?} = {right:?}"
            );
        }
        assert_eq!(
            constructor_like_equality_in_each_mode(
                &list(&[cell, "pB{}()"]),
                &list(&["pA{}()", "pB{}()"])
            ),
            (
                Truth::Unknown,
                true,
                (Truth::Unknown, vec![CONSTRUCTORS_UNLESS_EQUATED])
            )
        );
    }

    /// Two maps of one sort and different key sets are apart reading nothing where their keys
    /// are apart reading nothing, whatever their values hold: `kA` and `kB`, which a written
    /// sentence states apart, and `pA` and `pB`, which no sentence equates, so that their
    /// distinctness holds in every reading of kk:t396-ctor-attribute-alone (t396 (4)). One
    /// parametric constructor at two sort arguments names two such symbols, of one sort, so
    /// it is apart reading nothing too. The contrast is the cause: where a key is apart from
    /// the other map's only by the no confusion of `cell`, a constructor carrying `unit{}()`,
    /// which the default `constructors-unless-equated` does not state (t396 (11), ruling a8),
    /// the equation stays open in every scope, recording nothing and stopping nowhere: an
    /// undecided answer asks no reading (k-rust-a8's ruling Q-O4 of 2026-12-04,
    /// `Term::constructor_like_terms_separate`). Before the ruling the default recorded that
    /// reading and a strict run stopped there.
    ///
    /// The maps are the library's Map, their element at `(KItem, KItem)` (kk:t405-hook-attribute
    /// [ruling.kore] (2)), keys and values injected into `KItem`: K's text states their binding
    /// and concatenation (kk:t36-map-concat), so what is read is the keys' apartness alone.
    #[test]
    fn map_key_sets_are_apart_reading_nothing_only_where_their_keys_are() {
        use crate::rewrite::Truth;
        let definition = BackendDefinition::internalize(
            &parse_definition(
                r#"[]
                module MAIN
                    sort SortKItem{} []
                    sort SortP{} []
                    sort SortQ{} []
                    symbol inj{From, To}(From) : To [sortInjection{}()]
                    axiom{R} \exists{R}(Y:SortKItem{}, \equals{SortKItem{}, R}(Y:SortKItem{}, inj{SortP{}, SortKItem{}}(X:SortP{})))
                        [subsort{SortP{}, SortKItem{}}()]
                    hooked-sort SortMap{}
                        [hook{}("MAP.Map"), unit{}(mapUnit{}()), element{}(mapItem{}()),
                         concat{}(mapConcat{}())]
                    hooked-symbol mapUnit{}() : SortMap{} [function{}(), total{}(), hook{}("MAP.unit")]
                    hooked-symbol mapItem{}(SortKItem{}, SortKItem{}) : SortMap{}
                        [function{}(), total{}(), hook{}("MAP.element")]
                    hooked-symbol mapConcat{}(SortMap{}, SortMap{}) : SortMap{}
                        [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
                    symbol pA{}() : SortP{} [constructor{}(), functional{}()]
                    symbol pB{}() : SortP{} [constructor{}(), functional{}()]
                    symbol kA{}() : SortP{} [constructor{}(), functional{}()]
                    symbol kB{}() : SortP{} [constructor{}(), functional{}()]
                    symbol par{S}() : SortP{} [constructor{}(), functional{}()]
                    symbol cell{}(SortP{}, SortP{}) : SortP{}
                        [constructor{}(), functional{}(), unit{}(pA{}())]
                    axiom{} \not{SortP{}}(\and{SortP{}}(kA{}(), kB{}())) [constructor{}()]
                endmodule []"#,
            )
            .expect("definition should parse"),
            "MAIN",
        )
        .expect("definition should internalize");
        let map = |entries: &[(&str, &str)]| {
            let source = entries
                .iter()
                .map(|(key, value)| {
                    format!(
                        "mapItem{{}}(inj{{SortP{{}}, SortKItem{{}}}}({key}), inj{{SortP{{}}, SortKItem{{}}}}({value}))"
                    )
                })
                .reduce(|map, entry| format!("mapConcat{{}}({map}, {entry})"))
                .unwrap_or_else(|| "mapUnit{}()".to_owned());
            term(&definition, &source)
        };
        let free = (Truth::False, false, (Truth::False, Vec::new()));
        for (left, right) in [
            (
                map(&[("kA{}()", "pA{}()"), ("kB{}()", "pB{}()")]),
                map(&[("kA{}()", "pA{}()")]),
            ),
            (
                map(&[("pA{}()", "pA{}()"), ("pB{}()", "pB{}()")]),
                map(&[("pA{}()", "pA{}()")]),
            ),
            (
                term(&definition, "par{SortP{}}()"),
                term(&definition, "par{SortQ{}}()"),
            ),
        ] {
            assert_eq!(
                constructor_like_equality_in_each_mode(&left, &right),
                free,
                "{left:?} = {right:?}"
            );
        }
        assert_eq!(
            constructor_like_equality_in_each_mode(
                &map(&[("pA{}()", "pA{}()"), ("cell{}(pB{}(), pB{}())", "pB{}()")]),
                &map(&[("pA{}()", "pA{}()"), ("pB{}()", "pB{}()")])
            ),
            (Truth::Unknown, false, (Truth::Unknown, Vec::new()))
        );
    }

    /// `Set:in(e, S)` where `e` holds a hookless literal and so does every element of `S`
    /// (`wrap(x, L)`, `x` a `SortId` token): every element is a candidate
    /// (`set_membership_equations`), and the equations of `e` with them are decided by the lists
    /// they hold, which differ in length or in an item. So `e` is in no element of `S` it
    /// differs from by a list, and is in `S` once `S` holds it.
    #[test]
    fn membership_reads_the_lists_its_elements_hold() {
        let _scope =
            crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
        let definition = library_lists_definition();
        let wrapped = |items: &[&str]| {
            format!(
                r#"inj{{SortP{{}}, SortKItem{{}}}}(wrap{{}}(\dv{{SortId{{}}}}("x"), {}))"#,
                written_list(items)
            )
        };
        let set = |elements: &[String]| {
            elements
                .iter()
                .map(|element| format!("setItem{{}}({element})"))
                .reduce(|set, element| format!("setConcat{{}}({set}, {element})"))
                .expect("a set of at least one element")
        };
        let membership = |element: &str, set: &str, value: bool| {
            let value = Term::raw_domain_value(
                Sort::builtin(BuiltinSort::Bool),
                if value { "true" } else { "false" },
            );
            unstopped(simplify_predicates_with_solver(
                &definition,
                &[Predicate::Equals(
                    value,
                    term(&definition, &format!("inSet{{}}({element}, {set})")),
                )],
                &[],
                SimplificationOptions::default(),
                &NoSolver,
            ))
            .expect("the membership should simplify")
        };
        let element = wrapped(&["kNot{}(pA{}())"]);
        let others = [
            wrapped(&["kCeil{}(pA{}())"]),
            wrapped(&[]),
            wrapped(&["kNot{}(pA{}())", "pB{}()"]),
        ];
        // The element is constructor-like, lists and all, yet holds a hookless literal, as every
        // element of the set does: every element is a candidate, and the equations with them
        // are what decides. Each holds only where two lists of different lengths or items are
        // one, so the disjunction is refuted.
        let element_term = term(&definition, &element);
        assert!(element_term.attributes().constructor_like);
        assert!(element_term.holds_reading_pair_value());
        assert_eq!(
            set_membership_equations(
                &definition,
                &element_term,
                &term(&definition, &set(&others)),
                true,
                &|_| false,
            ),
            Some(Predicate::False)
        );
        assert_eq!(
            membership(&element, &set(&others), true),
            vec![Predicate::False]
        );
        assert_eq!(
            membership(&element, &set(&others), false),
            Vec::<Predicate>::new()
        );
        let mut holding = others.to_vec();
        holding.push(element.clone());
        assert_eq!(
            membership(&element, &set(&holding), true),
            Vec::<Predicate>::new()
        );
    }

    /// GAP K25: the simplifier (`defined_where_its_arguments_are`) and the solver's domain of an
    /// application (`builtin::hook_domain`) read one judgement, `builtin::hook_definedness`, so
    /// they agree on every class it reads: an evaluator's value, a result above a size bound, one
    /// of several values the definition admits with a value (`Unspecified` with `defined`), and a
    /// stated `\bottom` on literal arguments; a digest, which has a value for every byte string,
    /// and a value the definition leaves to the implementation that its class defines, on
    /// symbolic arguments. A value the definition leaves open with no value guaranteed, the
    /// `\bottom` outside the inputs a description covers, and symbolic arguments no reading
    /// decides are of unknown definedness: the simplifier does not read them as defined and the
    /// solver leaves them open.
    #[test]
    fn the_simplifier_and_the_solver_read_one_hook_definedness() {
        // `2 ^Int -1` stands for a `\bottom` the evaluator states: the policy's `no-value` of
        // int-pow-negative, which a default-mode run takes (kk:t202-int-pow-negative).
        let _scope =
            crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
        use crate::{
            builtin::{HookDefinedness, Undefinedness},
            evaluation::{EvaluationMode, with_evaluation},
        };
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
                hooked-sort SortBytes{} [hook{}("BYTES.Bytes"), hasDomainValues{}()]
                hooked-sort SortKVar{} [hook{}("KVAR.KVar"), hasDomainValues{}()]
                sort SortExp{} []
                symbol inj{From, To}(From) : To [sortInjection{}()]
                symbol lambda{}(SortKVar{}, SortExp{}) : SortExp{} [constructor{}(), binder{}()]
                hooked-symbol pow{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), hook{}("INT.pow")]
                hooked-symbol digest{}(SortBytes{}) : SortBytes{}
                    [function{}(), hook{}("KRYPTO.keccak256raw")]
                hooked-symbol base2string{}(SortInt{}, SortInt{}) : SortString{}
                    [function{}(), hook{}("STRING.base2string")]
                hooked-symbol string2int{}(SortString{}) : SortInt{}
                    [function{}(), hook{}("STRING.string2int")]
                hooked-symbol decodeBytes{}(SortString{}, SortBytes{}) : SortString{}
                    [function{}(), hook{}("BYTES.decodeBytes")]
                hooked-symbol substOne{}(SortExp{}, SortExp{}, SortKVar{}) : SortExp{}
                    [function{}(), hook{}("SUBSTITUTION.substOne")]
                axiom{R}
                    \exists{R}(
                        Val:SortExp{},
                        \equals{SortExp{}, R}(
                            Val:SortExp{},
                            inj{SortKVar{}, SortExp{}}(From:SortKVar{})
                        )
                    )
                    [subsort{SortKVar{}, SortExp{}}()]
            endmodule []"#,
        )
        .expect("definition should parse");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
        let int = |value: &str| format!(r#"\dv{{SortInt{{}}}}("{value}")"#);
        let pow = |base: &str, exponent: &str| format!("pow{{}}({}, {})", int(base), int(exponent));
        // Moved: `String2Int("abc")` stood for the `\bottom` outside the inputs a description
        // covers, of unknown definedness; off INT's syntax it has no value in every model now
        // (kk:t466-string-int-conversions-off-syntax, point string2int-off-syntax, settled), a
        // stated `\bottom` in both modes, and `decodeBytes` of a byte its encoding does not
        // decode stood for that class. Moved: at this partial `decodeBytes` too an ill-formed
        // sequence is kk:t541-decodebytes-ill-formed's point, whose decided `no-value` the
        // default-mode scope takes, as int-pow-negative's at `pow(2, -1)`: a stated `\bottom`,
        // undefined, in both modes (cause: DECPART). No evaluator outcome here is of that class
        // now.
        let not_a_number = r#"string2int{}(\dv{SortString{}}("abc"))"#;
        let undecodable = r#"decodeBytes{}(\dv{SortString{}}("UTF-8"), \dv{SortBytes{}}("\xff"))"#;
        let too_large = pow("2", &(1_u64 << 40).to_string());
        let letter_digit = format!("base2string{{}}({}, {})", int("255"), int("16"));
        let evaluator_classes = [
            (
                pow("2", "3"),
                EvaluationMode::Proof,
                HookDefinedness::Defined,
            ),
            (too_large, EvaluationMode::Proof, HookDefinedness::Defined),
            (
                letter_digit,
                EvaluationMode::Proof,
                HookDefinedness::Defined,
            ),
            (
                undecodable.to_owned(),
                EvaluationMode::Proof,
                HookDefinedness::Undefined,
            ),
            (
                pow("2", "-1"),
                EvaluationMode::Proof,
                HookDefinedness::Undefined,
            ),
            (
                undecodable.to_owned(),
                EvaluationMode::Execution,
                HookDefinedness::Undefined,
            ),
            (
                not_a_number.to_owned(),
                EvaluationMode::Proof,
                HookDefinedness::Undefined,
            ),
            (
                not_a_number.to_owned(),
                EvaluationMode::Execution,
                HookDefinedness::Undefined,
            ),
        ];
        // Each literal case reaches the evaluator class it stands for.
        let outcome = |source: &str, mode| {
            with_evaluation(mode, || {
                crate::builtin::evaluate_in_definition(&term(&definition, source), &definition)
            })
            .expect("evaluation should not stop")
            .expect("evaluation should not fail")
        };
        let classes = evaluator_classes
            .iter()
            .map(|(source, mode, _)| outcome(source, *mode))
            .collect::<Vec<_>>();
        assert!(matches!(classes[0], BuiltinResult::Value(_)), "{classes:?}");
        assert!(
            matches!(
                classes[1],
                BuiltinResult::Unsupported(UnsupportedHookReason::ResultTooLarge { .. })
            ),
            "{classes:?}"
        );
        // Moved: a letter digit was the class letter-case, withheld in a proof as a defined
        // value; it is the open point base2string-letter-case now, whose decided `lowercase` the
        // default-mode scope takes, giving "ff" (kk:t466-string-int-conversions-off-syntax).
        assert!(matches!(classes[2], BuiltinResult::Value(_)), "{classes:?}");
        for stated in &classes[3..] {
            assert_eq!(*stated, BuiltinResult::Bottom(Undefinedness::Stated));
        }
        let symbolic = [
            ("digest{}(B:SortBytes{})", HookDefinedness::Defined),
            (
                r#"substOne{}(lambda{}(\dv{SortKVar{}}("y"), E:SortExp{}), V:SortExp{}, \dv{SortKVar{}}("x"))"#,
                HookDefinedness::Defined,
            ),
            ("pow{}(X:SortInt{}, Y:SortInt{})", HookDefinedness::Unknown),
        ]
        .map(|(source, expected)| (source.to_owned(), EvaluationMode::Proof, expected));
        for (source, mode, expected) in evaluator_classes.into_iter().chain(symbolic) {
            let application = term(&definition, &source);
            let (shared, simplifier, solver) = with_evaluation(mode, || {
                (
                    crate::builtin::hook_definedness(&definition, &application)
                        .expect("the judgement should not stop")
                        .expect("the judgement should not fail"),
                    unstopped(defined_where_its_arguments_are(&definition, &application).layered())
                        .expect("the simplifier's judgement should not fail"),
                    crate::builtin::hook_domain(&definition, &application)
                        .expect("the solver's judgement should not stop"),
                )
            });
            assert_eq!(
                simplifier,
                expected == HookDefinedness::Defined,
                "the simplifier on {source} in {mode:?}"
            );
            assert_eq!(
                solver,
                match expected {
                    HookDefinedness::Defined => Some(true),
                    HookDefinedness::Undefined => Some(false),
                    HookDefinedness::Unknown => None,
                },
                "the solver on {source} in {mode:?}"
            );
            assert_eq!(shared, expected, "{source} in {mode:?}");
        }
    }
    /// A definition with constructors `c` and `f(A, A)` and a partial function `k(A)` without
    /// equations, and a 28-level diamond `f(t, t)` over `k(Y)`: 30 distinct nodes (`Y` included)
    /// and 2^29 - 1 occurrences of `f` and `k`.
    fn diamond() -> (BackendDefinition, Term, Term) {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                sort SortA{} []
                symbol c{}() : SortA{} [constructor{}(), functional{}(), injective{}()]
                symbol f{}(SortA{}, SortA{}) : SortA{} [constructor{}(), functional{}(), injective{}()]
                symbol k{}(SortA{}) : SortA{} [function{}()]
            endmodule []"#,
        )
        .expect("definition should parse");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
        let bottom = term(&definition, "k{}(Y:SortA{})");
        let mut diamond = bottom.clone();
        for _ in 0..28 {
            diamond = Term::application(
                definition.symbols()["f"].clone(),
                vec![],
                vec![diamond.clone(), diamond],
            );
        }
        (definition, diamond, bottom)
    }

    /// The polls `walk` charges to a poll budget: `polls` with the least budget under which the
    /// next poll after the walk still passes, found among `0..64`; `None` when it charges more.
    fn charged_polls(mut walk: impl FnMut()) -> Option<u64> {
        let mode = crate::timeout::StepTimeoutMode::Manual(std::time::Duration::from_secs(1));
        (1..=64_u64)
            .find(|&polls| {
                let ((), record) = stop::with_poll_budget(polls, mode, || {
                    walk();
                    // The record says whether the poll passed; the stop is not this test's.
                    if let Err(stop) = stop::check() {
                        stop.forgo_refinement();
                    }
                });
                !record.budget_exhausted
            })
            .map(|polls| polls - 1)
    }

    /// The number of distinct nodes of `term`, by allocation.
    fn distinct_nodes(term: &Term) -> usize {
        let mut seen = FxHashSet::default();
        let mut pending = vec![term.clone()];
        while let Some(term) = pending.pop() {
            if seen.insert(std::ptr::from_ref(term.kind()) as usize) {
                pending.extend(
                    crate::term::immediate_children(term.kind())
                        .into_iter()
                        .cloned(),
                );
            }
        }
        seen.len()
    }

    /// GAP K28: the path condition's containment walk visits each node of a shared term once and
    /// charges the budget by those nodes: on a 28-level diamond over `k(Y)` it finds `k(Y)` on
    /// its 29th node and, looking for `k(Z)`, which it does not hold, it visits the 30 distinct
    /// nodes and charges 30 polls. Before, it visited occurrences, more than 2^29 of them, and
    /// charged those.
    #[test]
    fn the_containment_walk_visits_each_node_of_a_shared_term_once() {
        let (definition, diamond, bottom) = diamond();
        let one = term(&definition, "c{}()");
        let present = [(bottom, one.clone())];
        let absent = [(term(&definition, "k{}(Z:SortA{})"), one)];
        assert_eq!(
            charged_polls(|| assert!(term_contains_replacement_original(&diamond, &present))),
            Some(29)
        );
        assert_eq!(
            charged_polls(|| assert!(!term_contains_replacement_original(&diamond, &absent))),
            Some(30)
        );
    }

    /// GAP K28: the path condition's replacement walk rebuilds each node of a shared term once,
    /// shares the rebuilt node in its result and charges the budget by the nodes: replacing
    /// `k(Y)` by `c` in a 28-level diamond over it gives the 28-level diamond over `c`, of 29
    /// distinct nodes, for the 30 polls of the diamond's distinct nodes. Before, it rebuilt every
    /// occurrence, more than 2^29 of them, into an unshared tree.
    #[test]
    fn the_replacement_walk_rebuilds_each_node_of_a_shared_term_once() {
        let (definition, diamond, bottom) = diamond();
        let one = term(&definition, "c{}()");
        let replacements = [(bottom, one.clone())];
        let mut rebuilt = None;
        assert_eq!(
            charged_polls(|| rebuilt = Some(replace_terms_bottom_up(&diamond, &replacements))),
            Some(30)
        );
        let rebuilt = rebuilt.expect("the walk ran");
        assert_eq!(distinct_nodes(&rebuilt), 29);
        let mut level = rebuilt;
        for _ in 0..28 {
            let TermKind::Application {
                symbol, arguments, ..
            } = level.kind()
            else {
                panic!("a level of the diamond is an application: {level:?}");
            };
            assert_eq!(&*symbol.name, "f");
            assert!(arguments[0].ptr_eq(&arguments[1]));
            level = arguments[0].clone();
        }
        assert_eq!(level, one);
    }

    /// GAP K28 (K18 Task 6): a `\ceil` nested under `\exists`, of an application whose evaluation
    /// does not end (`pf(Y) = pf(k(Y))`), beside a sibling replacement (`q(X) = 1`), ends within
    /// a poll budget: each round of `pf`'s evaluation walks the growing term for the replacement,
    /// and the walks are charged to the budget. Without the charge the rounds' walks are
    /// quadratic in the polls and the simplification runs past the guard.
    #[test]
    fn a_nested_ceil_beside_a_sibling_replacement_ends_within_its_budget() {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                sort SortA{} []
                symbol c{}() : SortA{} [constructor{}(), functional{}(), injective{}()]
                symbol k{}(SortA{}) : SortA{} [constructor{}(), functional{}(), injective{}()]
                symbol pf{}(SortA{}) : SortA{} [function{}()]
                symbol q{}(SortA{}) : SortInt{} [function{}()]
                axiom{R} \implies{R}(
                    \and{R}(\top{R}(), \and{R}(\in{SortA{}, R}(X0:SortA{}, VarY:SortA{}), \top{R}())),
                    \equals{SortA{}, R}(
                        pf{}(X0:SortA{}),
                        \and{SortA{}}(pf{}(k{}(VarY:SortA{})), \top{SortA{}}())
                    )
                ) []
            endmodule []"#,
        )
        .expect("definition should parse");
        let definition =
            BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize");
        let z = Variable::new("Z", Sort::simple("SortA"));
        let predicates = [
            Predicate::Exists(
                z.clone(),
                Arc::new(Predicate::And(Arc::from([
                    Predicate::Ceil(term(&definition, "pf{}(c{}())")),
                    Predicate::Equals(Term::variable(z.clone()), Term::variable(z)),
                ]))),
            ),
            Predicate::Equals(
                term(&definition, "q{}(X:SortA{})"),
                term(&definition, r#"\dv{SortInt{}}("1")"#),
            ),
        ];
        let mode = crate::timeout::StepTimeoutMode::Manual(std::time::Duration::from_secs(1));
        let (sender, receiver) = std::sync::mpsc::channel();
        let worker = std::thread::Builder::new()
            .stack_size(64 << 20)
            .spawn(move || {
                let (result, record) = stop::with_poll_budget(4_000_000, mode, || {
                    simplify_predicates_with_solver(
                        &definition,
                        &predicates,
                        &[],
                        SimplificationOptions::default(),
                        &NoSolver,
                    )
                });
                let _ = sender.send((format!("{result:?}"), record.budget_exhausted));
            });
        worker.expect("the thread starts");
        let (result, exhausted) = receiver
            .recv_timeout(std::time::Duration::from_secs(10))
            .expect("the simplification ends within the 10 s guard");
        assert!(exhausted, "the budget ends it: {result}");
    }

    /// An implied integer atom: a conjunct built of integer comparisons alone that the known
    /// predicates imply by the integer readers is `\top` where they hold, so the conjunction drops
    /// it. Under `0 <= X < 128`, `X < 1114112` and `X < 55296 ∨ X >= 57344` are dropped; under
    /// `0 <= X < 2000000`, the contrast, neither is implied and both stay. Only the known
    /// predicates are read, never the other conjuncts: `X < 5 ∧ X <= 4` beside `0 <= X` keeps a
    /// bound, though each conjunct implies the other.
    #[test]
    fn a_conjunct_the_facts_imply_by_integers_is_dropped() {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                hooked-symbol ltInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.lt"), smt-hook{}("<")]
                hooked-symbol leInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.le"), smt-hook{}("<=")]
                hooked-symbol geInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.ge"), smt-hook{}(">=")]
            endmodule []"#,
        )
        .expect("the text parses");
        let definition = BackendDefinition::internalize(&syntax, "MAIN").expect("the text loads");
        let x = term(&definition, "X:SortInt{}");
        let at_least = |bound: &str| crate::definedness::int_at_least(&definition, &x, bound);
        let below = |bound: &str| crate::definedness::int_below(&definition, &x, bound);
        let at_least = |bound: &str| at_least(bound).expect("`>=Int` is declared");
        let below = |bound: &str| below(bound).expect("`<Int` is declared");
        let within = |high: &str| vec![at_least("0"), below(high)];
        let below_code_points = below("1114112");
        let off_surrogates = Predicate::Or(vec![below("55296"), at_least("57344")].into());
        let simplified = |predicates: &[Predicate], known: &[Predicate]| {
            unstopped(simplify_predicates_with_solver(
                &definition,
                predicates,
                known,
                SimplificationOptions::default(),
                &NoSolver,
            ))
            .expect("the conjunction simplifies")
        };
        let conjunction = [below_code_points.clone(), off_surrogates.clone()];
        assert_eq!(simplified(&conjunction, &within("128")), Vec::new());
        assert_eq!(
            simplified(&conjunction, &within("2000000")),
            conjunction.to_vec()
        );
        let at_most_four = Predicate::Term(term(
            &definition,
            r#"leInt{}(X:SortInt{}, \dv{SortInt{}}("4"))"#,
        ));
        let bounds = [below("5"), at_most_four];
        assert_eq!(simplified(&bounds, &[at_least("0")]), bounds.to_vec());
    }

    /// The definition of the implied-atom pins below: `Int` comparisons and `^Int`, whose value
    /// at a negative exponent is kk:t202-int-pow-negative's point (a default run takes and
    /// records its reading `integer-power`).
    fn implied_atom_definition() -> BackendDefinition {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                hooked-symbol ltInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.lt"), smt-hook{}("<")]
                hooked-symbol leInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.le"), smt-hook{}("<=")]
                hooked-symbol geInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.ge"), smt-hook{}(">=")]
                hooked-symbol powInt{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), hook{}("INT.pow"), smt-hook{}("^")]
                hooked-symbol addInt{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), total{}(), hook{}("INT.add"), smt-hook{}("+")]
            endmodule []"#,
        )
        .expect("the text parses");
        BackendDefinition::internalize(&syntax, "MAIN").expect("the text loads")
    }

    /// An implied atom is discharged before it is simplified: discharging it asks nothing and
    /// records nothing, while simplifying it first may take a reading its answer does not need.
    /// `1 ^Int -1 <Int 0 ∨ X >=Int 0` under `0 <=Int X` is implied by its second disjunct, and is
    /// dropped with no reading taken. The contrast, under `-5 <=Int X`, which does not imply it:
    /// it is simplified, and evaluating `1 ^Int -1` takes and records `integer-power`.
    #[test]
    fn an_implied_atom_is_discharged_before_it_is_simplified() {
        use crate::open_point::{OpenPoint, ReadingMode, ReadingScope};
        let definition = implied_atom_definition();
        let atom = |source: &str| Predicate::Term(term(&definition, source));
        let conjunct = Predicate::Or(
            vec![
                atom(
                    r#"ltInt{}(powInt{}(\dv{SortInt{}}("1"), \dv{SortInt{}}("-1")), \dv{SortInt{}}("0"))"#,
                ),
                atom(r#"geInt{}(X:SortInt{}, \dv{SortInt{}}("0"))"#),
            ]
            .into(),
        );
        let simplified = |known: &[Predicate]| {
            let scope = ReadingScope::enter(ReadingMode::Default);
            let simplified = unstopped(simplify_predicates_with_solver(
                &definition,
                std::slice::from_ref(&conjunct),
                known,
                SimplificationOptions::default(),
                &NoSolver,
            ))
            .expect("the conjunction simplifies");
            (simplified, scope.readings())
        };
        let (left, readings) = simplified(&[atom(r#"leInt{}(\dv{SortInt{}}("0"), X:SortInt{})"#)]);
        assert_eq!(left, Vec::new());
        assert_eq!(readings, Vec::new());
        let (left, readings) = simplified(&[atom(r#"leInt{}(\dv{SortInt{}}("-5"), X:SortInt{})"#)]);
        assert_ne!(left, Vec::new());
        assert_eq!(
            readings,
            vec![crate::open_point::parameter_reading!(
                OpenPoint::INT_POW_NEGATIVE,
                "integer-power"
            )]
        );
    }

    /// An implied atom `\equals(X, v)` of a variable and a value stays, in either orientation: it
    /// states the substitution of `v` for `X` (a8 2026-12-04). Under `2 <= X < 3` each is
    /// implied and kept; the contrast `X >=Int 1`, implied and no such binding, is dropped. An
    /// atom of another form is dropped as written before it is simplified, even where simplifying
    /// would make it a binding: `\equals(X +Int 0, 2)` is dropped (only the written form is
    /// kept). Contrast: where a rule's match left `X` open ([`MatchOpenScope`]), both stay.
    #[test]
    fn an_implied_atom_binding_a_variable_to_a_value_stays() {
        let definition = implied_atom_definition();
        let x = term(&definition, "X:SortInt{}");
        let two = term(&definition, r#"\dv{SortInt{}}("2")"#);
        let known = vec![
            crate::definedness::int_at_least(&definition, &x, "2").expect("`>=Int` is declared"),
            crate::definedness::int_below(&definition, &x, "3").expect("`<Int` is declared"),
        ];
        let simplified = |predicate: Predicate| {
            unstopped(simplify_predicates_with_solver(
                &definition,
                std::slice::from_ref(&predicate),
                &known,
                SimplificationOptions::default(),
                &NoSolver,
            ))
            .expect("the conjunction simplifies")
        };
        for binding in [
            Predicate::Equals(x.clone(), two.clone()),
            Predicate::Equals(two.clone(), x.clone()),
        ] {
            let left = simplified(binding.clone());
            assert_eq!(left.len(), 1, "{left:?}");
            assert!(binds_variable_to_value(&left[0]), "{left:?}");
        }
        let at_least_one =
            crate::definedness::int_at_least(&definition, &x, "1").expect("`>=Int` is declared");
        assert_eq!(simplified(at_least_one.clone()), Vec::new());
        let plus_zero = term(&definition, r#"addInt{}(X:SortInt{}, \dv{SortInt{}}("0"))"#);
        let plus_zero_is_two = Predicate::Equals(plus_zero, two);
        assert_eq!(simplified(plus_zero_is_two.clone()), Vec::new());
        // Where a rule's match left `X` for its `requires` to bind, no atom over `X` is
        // discharged: it completes the match. Each atom dropped above stays.
        let TermKind::Variable(x_variable) = x.kind() else {
            panic!("{x:?}")
        };
        let _open = MatchOpenScope::enter(BTreeSet::from([x_variable.clone()]));
        assert_ne!(simplified(at_least_one), Vec::new());
        assert_ne!(simplified(plus_zero_is_two), Vec::new());
    }

    /// Under a binder, a fact is read only if it does not mention the bound variable: a fact
    /// about a free `X` speaks of another variable than the `X` that `\exists X` binds. Under
    /// `0 <= X < 128` and `0 <= Y < 128`, in `\exists X. (X < 1114112 ∧ Y < 1114112)` the atom
    /// over `Y` is implied and dropped, and the atom over the bound `X`, whose facts mention `X`,
    /// stays.
    #[test]
    fn an_implied_atom_under_a_binder_reads_no_fact_of_its_variable() {
        let definition = implied_atom_definition();
        let x = Variable::new("X", Sort::simple("SortInt"));
        let y = term(&definition, "Y:SortInt{}");
        let bound = |variable: &Term, low: &str, high: &str| {
            vec![
                crate::definedness::int_at_least(&definition, variable, low)
                    .expect("`>=Int` is declared"),
                crate::definedness::int_below(&definition, variable, high)
                    .expect("`<Int` is declared"),
            ]
        };
        let below_code_points = |variable: &Term| {
            crate::definedness::int_below(&definition, variable, "1114112")
                .expect("`<Int` is declared")
        };
        let x_term = Term::variable(x.clone());
        let mut known = bound(&x_term, "0", "128");
        known.extend(bound(&y, "0", "128"));
        let quantified = Predicate::Exists(
            x.clone(),
            Arc::new(Predicate::And(
                vec![below_code_points(&x_term), below_code_points(&y)].into(),
            )),
        );
        let left = unstopped(simplify_predicates_with_solver(
            &definition,
            std::slice::from_ref(&quantified),
            &known,
            SimplificationOptions::default(),
            &NoSolver,
        ))
        .expect("the conjunction simplifies");
        let [Predicate::Exists(variable, body)] = left.as_slice() else {
            panic!("{left:?}");
        };
        assert_eq!(*variable, x);
        let mut atoms = Vec::new();
        collect_conjunct_parts(body, &mut atoms);
        assert_eq!(atoms, vec![below_code_points(&x_term)], "{left:?}");
    }
}

#[cfg(test)]
mod literal_admission_tests {
    use super::*;
    use k_rust_kore::kore::parser::{parse_definition, parse_pattern};
    fn definition() -> BackendDefinition {
        let syntax = parse_definition(r#"[]
        module MAIN
            hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
            symbol pair{}(SortBool{}, SortBool{}) : SortBool{} [function{}(), total{}()]
            symbol partial{}(SortBool{}) : SortBool{} [function{}()]
            symbol effect{}(SortBool{}) : SortBool{} [function{}(), total{}(), impure{}()]
            symbol table{}(SortBool{}) : SortBool{} [function{}(), total{}()]
            axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortBool{}, R}(A:SortBool{}, \dv{SortBool{}}("true")), \top{R}())), \equals{SortBool{}, R}(table{}(A:SortBool{}), \and{SortBool{}}(\dv{SortBool{}}("false"), \top{SortBool{}}()))) [label{}("table-true")]
        endmodule []"#).unwrap();
        BackendDefinition::internalize(&syntax, "MAIN").unwrap()
    }

    fn parse(definition: &BackendDefinition, source: &str) -> Term {
        definition
            .internalize_term(&parse_pattern(source).unwrap(), &[])
            .unwrap()
    }

    fn dag(definition: &BackendDefinition, depth: usize) -> Term {
        let mut term = parse(definition, "X:SortBool{}");
        for _ in 0..depth {
            term = Term::application(
                definition.symbols()["pair"].clone(),
                vec![],
                vec![term.clone(), term],
            );
        }
        term
    }

    #[test]
    fn literal_admission_scans_distinct_nodes_across_subjects_and_propagates_stops() {
        use crate::{
            deferred::functional_without_console_effects,
            stop::{StopCause, with_poll_budget},
            timeout::StepTimeoutMode,
        };
        let definition = definition();
        let depth = 64;
        let term = dag(&definition, depth);
        let mode = StepTimeoutMode::Manual(std::time::Duration::from_secs(1));
        // One poll per distinct node, including the variable; repeated roots share the scan.
        let (result, record) = with_poll_budget((depth + 1) as u64, mode, || {
            functional_without_console_effects(&definition, [&term, &term]).unwrap()
        });
        assert!(result);
        assert!(!record.any());
        let (cause, record) = with_poll_budget(depth as u64, mode, || {
            functional_without_console_effects(&definition, [&term])
                .unwrap_err()
                .into_cause()
        });
        assert_eq!(cause, StopCause::Deadline(mode));
        assert!(record.budget_exhausted);
    }

    #[test]
    fn literal_admission_retains_functionality_and_effect_eligibility() {
        let definition = definition();
        for subject in [
            "X:SortBool{}",
            "@S:SortBool{}",
            "pair{}(X:SortBool{}, X:SortBool{})",
            "partial{}(X:SortBool{})",
            "effect{}(X:SortBool{})",
            "pair{}(X:SortBool{}, effect{}(X:SortBool{}))",
            r#"\dv{SortBool{}}("true")"#,
            r"\and{SortBool{}}(X:SortBool{}, Y:SortBool{})",
        ] {
            let subject = parse(&definition, subject);
            let before = crate::rewrite::is_functional_pattern(&subject)
                && !crate::deferred::holds_console_effect(&definition, &subject);
            let after =
                crate::deferred::functional_without_console_effects(&definition, [&subject])
                    .unwrap();
            assert_eq!(before, after, "{subject:?}");
        }
    }

    #[test]
    fn literal_candidate_is_lazy_and_application_propagates_cancellation() {
        use crate::{
            stop::{CancellationToken, StopCause, with_poll_budget},
            timeout::StepTimeoutMode,
        };
        let definition = definition();
        let subject = Term::application(
            definition.symbols()["table"].clone(),
            vec![],
            vec![dag(&definition, 64)],
        );
        let rule = definition
            .function_theory()
            .values()
            .flat_map(|groups| groups.values())
            .flatten()
            .next()
            .unwrap();
        let mode = StepTimeoutMode::Manual(std::time::Duration::from_secs(1));
        let ((rule, candidate), record) = with_poll_budget(0, mode, || {
            equation_instances(&definition, rule, &subject, &[])
        });
        assert!(
            !record.any(),
            "matching must not scan a literal candidate's subject"
        );
        let EquationInstances::LiteralCandidate(candidate) = candidate else {
            panic!("expected literal candidate")
        };
        let token = CancellationToken::new();
        token.cancel();
        let cause = token.scope(|| {
            match apply_literal_equation_instance(
                &definition,
                &rule,
                &subject,
                candidate,
                &[],
                SimplificationOptions::default(),
                &ActiveConditions::new(),
                &NoSolver,
                SetAsideRequires::Unused,
            ) {
                Err(Unwind::Stop(stop)) => stop.into_cause(),
                Err(Unwind::Fail(failure)) => panic!("unexpected failure: {failure:?}"),
                Ok(_) => panic!("cancelled admission must propagate a stop"),
            }
        });
        assert_eq!(cause, StopCause::Cancelled);
    }

    #[test]
    fn literal_dag_public_simplification_retains_unknown_conditions() {
        let definition = definition();
        let subject = Term::application(
            definition.symbols()["table"].clone(),
            vec![],
            vec![dag(&definition, 12)],
        );
        let result = simplify_with_solver(
            &definition,
            &subject,
            &[],
            SimplificationOptions {
                max_iterations: 1,
                ..SimplificationOptions::default()
            },
            &NoSolver,
        )
        .unwrap()
        .unwrap();
        assert_eq!(result.term, subject);
        assert!(result.constraints().is_empty());
    }

    #[test]
    fn literal_dag_public_simplification_observes_request_bounds() {
        use crate::{
            stop::{CancellationToken, StopCause, with_poll_budget},
            timeout::StepTimeoutMode,
        };
        let definition = definition();
        let subject = Term::application(
            definition.symbols()["table"].clone(),
            vec![],
            vec![dag(&definition, 64)],
        );
        let mode = StepTimeoutMode::Manual(std::time::Duration::from_secs(1));
        let options = SimplificationOptions {
            max_iterations: 1,
            ..SimplificationOptions::default()
        };
        let (result, record) = with_poll_budget(256, mode, || {
            simplify_with_solver(&definition, &subject, &[], options, &NoSolver)
        });
        assert_eq!(result.unwrap_err().into_cause(), StopCause::Deadline(mode));
        assert!(record.budget_exhausted);
        let token = CancellationToken::new();
        token.cancel();
        let result =
            token.scope(|| simplify_with_solver(&definition, &subject, &[], options, &NoSolver));
        assert_eq!(result.unwrap_err().into_cause(), StopCause::Cancelled);
    }
}

/// The contract of [`ConditionMemo`]: a verdict served is what a new decision would give, with
/// what it would note and emit, and none is kept or served where its key does not hold all a
/// decision reads.
#[cfg(test)]
mod condition_memo_tests {
    use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

    use super::*;
    use crate::{
        evaluation::{EvaluationMode, with_evaluation},
        path_facts::PathFact,
        smt::Satisfiability,
    };

    /// `f(X) = X` only under `X >Int 0`, a condition the solver decides; `g(X) = X` only under
    /// `missing(X)`, a partial hook without an evaluator, which a simplification leaves
    /// unevaluated as an unsupported hook; `k(X) = X` only under `X >Int 0 andThenBool p(X)`,
    /// whose discarded operand `p(X)` (a partial function without equations) stays undecided;
    /// `w(X) = X` with no condition, and `m(X) = X` only under `w(X) >Int 0`, whose decision
    /// applies `w`; `n(X) = X` only under `g(X) >Int 0`, whose decision leaves `g`'s condition
    /// undecided inside.
    fn definition() -> BackendDefinition {
        let equation = |symbol: &str, requires: &str| {
            format!(
                r#"axiom{{R}} \implies{{R}}(
                    \and{{R}}(
                        \equals{{SortBool{{}}, R}}({requires}, \dv{{SortBool{{}}}}("true")),
                        \and{{R}}(\in{{SortInt{{}}, R}}(X0:SortInt{{}}, Z:SortInt{{}}), \top{{R}}())
                    ),
                    \equals{{SortInt{{}}, R}}(
                        {symbol}{{}}(X0:SortInt{{}}),
                        \and{{SortInt{{}}}}(Z:SortInt{{}}, \top{{SortInt{{}}}}())
                    )
                ) [label{{}}("{symbol}-guarded")]"#
            )
        };
        let source = format!(
            r#"[]
            module MAIN
                hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
                hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
                symbol f{{}}(SortInt{{}}) : SortInt{{}} [function{{}}()]
                symbol g{{}}(SortInt{{}}) : SortInt{{}} [function{{}}()]
                hooked-symbol gtInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
                    [function{{}}(), total{{}}(), hook{{}}("INT.gt"), smt-hook{{}}(">")]
                hooked-symbol missing{{}}(SortInt{{}}) : SortBool{{}}
                    [function{{}}(), hook{{}}("TEST.missing")]
                symbol k{{}}(SortInt{{}}) : SortInt{{}} [function{{}}()]
                symbol p{{}}(SortInt{{}}) : SortBool{{}} [function{{}}()]
                symbol w{{}}(SortInt{{}}) : SortInt{{}} [function{{}}()]
                symbol m{{}}(SortInt{{}}) : SortInt{{}} [function{{}}()]
                symbol n{{}}(SortInt{{}}) : SortInt{{}} [function{{}}()]
                hooked-symbol andThenBool{{}}(SortBool{{}}, SortBool{{}}) : SortBool{{}}
                    [function{{}}(), total{{}}(), hook{{}}("BOOL.andThen")]
                {}
                {}
                {}
                {}
                {}
                {}
            endmodule []"#,
            equation("f", r#"gtInt{}(X0:SortInt{}, \dv{SortInt{}}("0"))"#),
            equation("g", "missing{}(X0:SortInt{})"),
            equation(
                "k",
                r#"andThenBool{}(gtInt{}(X0:SortInt{}, \dv{SortInt{}}("0")), p{}(X0:SortInt{}))"#,
            ),
            equation("w", r#"\dv{SortBool{}}("true")"#).replace("w-guarded", "w-any"),
            equation("m", r#"gtInt{}(w{}(X0:SortInt{}), \dv{SortInt{}}("0"))"#),
            equation("n", r#"gtInt{}(g{}(X0:SortInt{}), \dv{SortInt{}}("0"))"#),
        );
        let syntax = parse_definition(&source).expect("the definition parses");
        BackendDefinition::internalize(&syntax, "MAIN").expect("the definition internalizes")
    }

    /// Answers every validity check with `answer`, and counts the checks; with `stack_stop`, a
    /// check first meets and dismisses a stop for lack of native stack, as a refinement inside a
    /// decision may.
    struct Scripted {
        answer: Validity,
        reproducible: bool,
        stack_stop: bool,
        checks: Cell<usize>,
    }

    impl Scripted {
        fn new(answer: Validity) -> Self {
            Self {
                answer,
                reproducible: false,
                stack_stop: false,
                checks: Cell::new(0),
            }
        }
    }

    impl SmtSolver for Scripted {
        fn is_sat(
            &self,
            _predicates: &[Predicate],
            _substitution: &Substitution,
        ) -> Stoppable<Result<Satisfiability, SmtError>> {
            Ok(Ok(Satisfiability::Sat))
        }

        fn check_predicates(
            &self,
            _known: &[Predicate],
            _substitution: &Substitution,
            _checked: &[Predicate],
        ) -> Stoppable<Result<Validity, SmtError>> {
            self.checks.set(self.checks.get() + 1);
            if self.stack_stop {
                stop::dismiss_a_stack_stop();
            }
            Ok(Ok(self.answer.clone()))
        }

        fn undecided_answers_reproducible(&self) -> bool {
            self.reproducible
        }
    }

    /// One simplification of `source`, by the work inside `scope`.
    #[derive(Debug)]
    struct Outcome {
        term: Term,
        /// What a collector open around it received, if one was.
        diagnostics: Vec<BackendDiagnostic>,
        /// What the run record open around it received.
        facts: Vec<PathFact>,
        /// The solver's checks it made.
        checks: usize,
        /// The verdicts the memo served it.
        served: usize,
        /// The equation conditions and attempts it counted undecided ([`UNDECIDED`]).
        undecided: u64,
    }

    fn simplified(
        definition: &BackendDefinition,
        source: &str,
        solver: &Scripted,
        scope: &ConditionMemoScope<'_>,
        collecting: bool,
    ) -> Outcome {
        let (checks, served) = (solver.checks.get(), CONDITION_MEMO_SERVED.get());
        let undecided = undecided_so_far();
        let input = definition
            .internalize_term(&parse_pattern(source).expect("the term parses"), &[])
            .expect("the term internalizes");
        let simplify = || {
            simplify_with_solver(
                definition,
                &input,
                &[],
                SimplificationOptions::default(),
                scope.solver(),
            )
            .map_err(stop::Stop::into_cause)
            .expect("no stop is armed")
            .expect("the simplification succeeds")
            .term
        };
        let ((term, diagnostics), facts) = crate::path_facts::run(|| {
            if collecting {
                diagnostic::collect(simplify)
            } else {
                (simplify(), Vec::new())
            }
        });
        Outcome {
            term,
            diagnostics,
            facts,
            checks: solver.checks.get() - checks,
            served: CONDITION_MEMO_SERVED.get() - served,
            undecided: undecided_so_far() - undecided,
        }
    }

    fn kept_verdicts() -> usize {
        CONDITION_MEMO.with_borrow(|memo| memo.verdicts.len())
    }

    /// A place noted for one list does not serve another list found at it later, as a freed and
    /// reused allocation would be: the held value noted there is compared with the list, and the
    /// list is then found by its content, or not at all.
    #[test]
    fn a_noted_place_finds_only_an_equal_list() {
        let first = [Predicate::Term(Term::int(1)), Predicate::True];
        let second = [Predicate::Term(Term::int(2)), Predicate::True];
        let place = slice_place(&first);
        let mut table = InternTable::<[Predicate]>::default();
        let held = table.insert(place, Arc::from(&first[..]));
        assert!(Arc::ptr_eq(table.find(&first, place).unwrap(), &held));
        // An equal list elsewhere is the same held value; a different list at the noted place is
        // none until it is held, and then its own.
        let copy = first.clone();
        assert!(Arc::ptr_eq(
            table.find(&copy, slice_place(&copy)).unwrap(),
            &held
        ));
        assert!(table.find(&second, place).is_none());
        let other = table.insert(slice_place(&second), Arc::from(&second[..]));
        let found = table.find(&second, place).unwrap();
        assert!(Arc::ptr_eq(found, &other) && **found == second[..]);
        assert!(Arc::ptr_eq(table.find(&first, place).unwrap(), &held));
    }

    const F: &str = "f{}(X:SortInt{})";
    const G: &str = r#"g{}(\dv{SortInt{}}("3"))"#;
    const M: &str = "m{}(X:SortInt{})";

    /// A verdict met again under the same inputs is served, with no solver check, and the
    /// serving simplification receives the same term, diagnostics and path facts as the first,
    /// which decided it: `f`'s condition undecided by a clock-free solver (an
    /// `UndecidedCondition`), and `g`'s left open by an unsupported hook (its report and its
    /// fact in the run record).
    #[test]
    fn a_served_verdict_gives_what_its_decision_gave() {
        let definition = definition();
        let solver = Scripted {
            reproducible: true,
            ..Scripted::new(Validity::Unknown("scripted".into()))
        };
        let scope = condition_memo_scope(&solver);
        for (source, fact) in [(F, false), (G, true)] {
            let first = simplified(&definition, source, &solver, &scope, true);
            assert_eq!(first.served, 0, "{source}: {first:?}");
            assert!(first.checks > 0, "{source}: {first:?}");
            assert!(!first.diagnostics.is_empty(), "{source}: {first:?}");
            assert_eq!(!first.facts.is_empty(), fact, "{source}: {first:?}");
            let again = simplified(&definition, source, &solver, &scope, true);
            assert!(again.served > 0, "{source}: {again:?}");
            assert_eq!(again.checks, 0, "{source}: {again:?}");
            assert_eq!(again.term, first.term, "{source}");
            assert_eq!(again.diagnostics, first.diagnostics, "{source}");
            assert_eq!(again.facts, first.facts, "{source}");
        }
    }

    /// A served verdict counts the conditions and attempts its decision left undecided inside
    /// ([`UNDECIDED`]) again, as a new decision counts them: `n`'s decision leaves `g`'s condition
    /// undecided inside, and then `n`'s own, on decided answers (`Contingent`). A serve that
    /// counted only its own verdict would count one where the decision counted more; and one
    /// whose own verdict is refuted would count nothing where its decision counted something,
    /// so that `simplify_ground_subterm`, which compares two readings of the count, would keep
    /// or prepare a subterm according to what the memo held.
    #[test]
    fn a_served_verdict_counts_the_undecided_work_inside_its_decision_again() {
        const N: &str = "n{}(X:SortInt{})";
        let definition = definition();
        let solver = Scripted::new(Validity::Contingent);
        let scope = condition_memo_scope(&solver);
        let first = simplified(&definition, N, &solver, &scope, false);
        // `g`'s verdict, decided inside, may be served again within the same decision.
        assert!(first.checks > 0, "{first:?}");
        // At least `g`'s inside and `n`'s own.
        assert!(first.undecided >= 2, "{first:?}");
        let again = simplified(&definition, N, &solver, &scope, false);
        assert!(again.served > 0 && again.checks == 0, "{again:?}");
        assert_eq!(again.term, first.term);
        assert_eq!(again.undecided, first.undecided);
    }

    /// The guard outcomes a run collects (`coverage::guards`) count an equation's entry whose
    /// verdict the memo serves: the entry is folded before the memo is probed. `g`'s condition,
    /// decided with no coverage collection open and served inside one, is reported there with
    /// the served verdict (undecided) and its atom's outcome.
    #[test]
    fn a_served_verdict_still_enters_the_collected_guard() {
        use crate::coverage::{GuardCollection, GuardOutcome, NodeOutcome};
        let definition = definition();
        let solver = Scripted {
            reproducible: true,
            ..Scripted::new(Validity::Unknown("scripted".into()))
        };
        let scope = condition_memo_scope(&solver);
        let first = simplified(&definition, G, &solver, &scope, true);
        assert_eq!(first.served, 0, "{first:?}");
        let (again, coverage) = crate::coverage::collect_recording(
            false,
            false,
            false,
            None,
            Some(GuardCollection::new(["g-guarded"])),
            || simplified(&definition, G, &solver, &scope, true),
        );
        assert!(again.served > 0, "{again:?}");
        let guards = coverage.guards.expect("the collection named guards");
        let guard = guards
            .iter()
            .find(|guard| guard.axiom == "g-guarded")
            .unwrap_or_else(|| panic!("the served entry is collected: {guards:?}"));
        assert!(
            guard
                .outcomes
                .iter()
                .all(|outcome| matches!(outcome, GuardOutcome::Undecided(_)))
                && !guard.outcomes.is_empty(),
            "{guard:?}"
        );
        assert!(
            guard.nodes.iter().any(|node| node.shape.is_atom()
                && node
                    .reached
                    .iter()
                    .any(|outcome| matches!(outcome, NodeOutcome::Undecided(_)))),
            "{guard:?}"
        );
    }

    /// The equations a served condition verdict's decision applied record their bindings as
    /// they record `applied` (`coverage::bindings`): when the verdict was decided. `m`'s
    /// condition `w(X) > 0` applies `w`, whose instance binds `Z` to `X`, and is left undecided by
    /// a clock-free solver, so its verdict is kept. Decided and served inside one collection, it
    /// records what one decision records; served alone inside another, it records neither `w`'s
    /// use nor its binder.
    #[test]
    fn a_served_verdict_records_bindings_as_applied_does() {
        use crate::coverage::{BindingCollection, collect_all};
        let definition = definition();
        let solver = Scripted {
            reproducible: true,
            ..Scripted::new(Validity::Unknown("scripted".into()))
        };
        let scope = condition_memo_scope(&solver);
        let collected = |runs: usize| {
            let bindings = BindingCollection::default().with_binder("w-any", "Z", 4);
            collect_all(false, false, false, None, None, Some(bindings), || {
                (0..runs)
                    .map(|_| simplified(&definition, M, &solver, &scope, true))
                    .collect::<Vec<_>>()
            })
        };
        let binders = |coverage: &crate::coverage::RunCoverage| {
            coverage
                .bindings
                .as_ref()
                .expect("the collection asked for bindings")
                .binders
                .clone()
        };
        let (decided, once) = collected(2);
        assert_eq!(decided[0].served, 0, "{decided:?}");
        assert!(decided[1].served > 0, "{decided:?}");
        assert!(once.applied.contains("w-any"), "{once:?}");
        let recorded = binders(&once);
        assert!(
            recorded.len() == 1 && recorded[0].nonliteral && recorded[0].values.is_empty(),
            "{recorded:?}"
        );
        let (served, alone) = collected(1);
        assert!(served[0].served > 0, "{served:?}");
        assert!(!alone.applied.contains("w-any"), "{alone:?}");
        assert_eq!(binders(&alone), Vec::new());
    }

    /// An undecided answer may be a timeout, which a later check of the same query need not
    /// meet: a verdict that rests on one is not kept, unless the solver's undecided answers are
    /// a function of the query. A decided answer's verdict is kept.
    #[test]
    fn a_verdict_on_an_undecided_answer_is_kept_only_where_such_answers_are_reproducible() {
        let definition = definition();
        for (solver, kept) in [
            (Scripted::new(Validity::Unknown("timeout".into())), false),
            (
                Scripted {
                    reproducible: true,
                    ..Scripted::new(Validity::Unknown("rlimit".into()))
                },
                true,
            ),
            (Scripted::new(Validity::Contingent), true),
        ] {
            let scope = condition_memo_scope(&solver);
            let first = simplified(&definition, F, &solver, &scope, true);
            assert!(first.checks > 0, "{first:?}");
            let again = simplified(&definition, F, &solver, &scope, true);
            assert_eq!(again.served > 0, kept, "{again:?}");
            assert_eq!(again.checks == 0, kept, "{again:?}");
            assert_eq!(again.diagnostics, first.diagnostics);
        }
    }

    /// An execution's evaluation may read and advance a console, which no key holds: nothing is
    /// kept there, so nothing is served.
    #[test]
    fn nothing_is_kept_in_an_execution() {
        let definition = definition();
        let solver = Scripted::new(Validity::Contingent);
        let scope = condition_memo_scope(&solver);
        with_evaluation(EvaluationMode::Execution, || {
            let first = simplified(&definition, F, &solver, &scope, true);
            assert!(first.checks > 0, "{first:?}");
            assert_eq!(kept_verdicts(), 0);
            let again = simplified(&definition, F, &solver, &scope, true);
            assert_eq!((again.served, again.checks), (0, first.checks), "{again:?}");
        });
        assert_eq!(kept_verdicts(), 0);
    }

    /// A run with a console reads and advances it in `Proof` too (a backend execution with the
    /// default options), and which of its operands' effects happen is noted according to the
    /// console: nothing is kept there either, so nothing is served.
    #[test]
    fn nothing_is_kept_in_a_run_with_a_console() {
        let definition = definition();
        let solver = Scripted::new(Validity::Contingent);
        let scope = condition_memo_scope(&solver);
        {
            let _run = crate::evaluation::EvaluationScope::enter_run(EvaluationMode::Proof, true);
            let first = simplified(&definition, F, &solver, &scope, true);
            assert!(first.checks > 0, "{first:?}");
            assert_eq!(kept_verdicts(), 0);
            let again = simplified(&definition, F, &solver, &scope, true);
            assert_eq!((again.served, again.checks), (0, first.checks), "{again:?}");
        }
        assert_eq!(kept_verdicts(), 0);
        let first = simplified(&definition, F, &solver, &scope, true);
        assert!(first.checks > 0 && kept_verdicts() > 0, "{first:?}");
    }

    /// While an attempt on an `Unspecified` application is open, or a lineage on one records
    /// what its evaluation reads, a decision reads the open attempts, which no key holds: no
    /// verdict kept before is served there.
    #[test]
    fn nothing_is_served_while_an_unspecified_attempt_or_lineage_is_open() {
        let definition = definition();
        let solver = Scripted::new(Validity::Contingent);
        let scope = condition_memo_scope(&solver);
        let first = simplified(&definition, F, &solver, &scope, true);
        assert!(first.checks > 0 && kept_verdicts() > 0, "{first:?}");
        let application = definition
            .internalize_term(&parse_pattern(G).expect("the term parses"), &[])
            .expect("the term internalizes");
        for open in [
            &|| Box::new(UnspecifiedEvaluation::enter(&application)) as Box<dyn std::any::Any>,
            &|| Box::new(UnspecifiedValues::open()) as Box<dyn std::any::Any>,
        ] as [&dyn Fn() -> Box<dyn std::any::Any>; 2]
        {
            let _open = open();
            let again = simplified(&definition, F, &solver, &scope, true);
            assert_eq!((again.served, again.checks), (0, first.checks), "{again:?}");
        }
        let after = simplified(&definition, F, &solver, &scope, true);
        assert!(after.served > 0 && after.checks == 0, "{after:?}");
    }

    /// A decision during which a refinement dismissed a stop for lack of native stack may be
    /// coarser than one with more stack: its verdict is not kept.
    #[test]
    fn a_verdict_whose_decision_dismissed_a_stack_stop_is_not_kept() {
        let definition = definition();
        for (stack_stop, kept) in [(true, false), (false, true)] {
            let solver = Scripted {
                stack_stop,
                ..Scripted::new(Validity::Contingent)
            };
            let scope = condition_memo_scope(&solver);
            let first = simplified(&definition, F, &solver, &scope, true);
            assert!(first.checks > 0, "{first:?}");
            let again = simplified(&definition, F, &solver, &scope, true);
            assert_eq!(again.served > 0, kept, "{again:?}");
            assert_eq!(again.checks == 0, kept, "{again:?}");
        }
    }

    /// A verdict reached while no collector was open holds no diagnostic, so it is not served
    /// where one is open: there it is decided again, emitting what it emits, and the verdict that
    /// decision reaches is served from then on.
    #[test]
    fn a_verdict_reached_without_a_collector_is_decided_again_where_one_is_open() {
        let definition = definition();
        let solver = Scripted {
            reproducible: true,
            ..Scripted::new(Validity::Unknown("scripted".into()))
        };
        let scope = condition_memo_scope(&solver);
        let uncollected = simplified(&definition, F, &solver, &scope, false);
        assert!(uncollected.checks > 0, "{uncollected:?}");
        let served = simplified(&definition, F, &solver, &scope, false);
        assert!(served.served > 0 && served.checks == 0, "{served:?}");
        let collected = simplified(&definition, F, &solver, &scope, true);
        assert_eq!(collected.served, 0, "{collected:?}");
        assert_eq!(collected.checks, uncollected.checks, "{collected:?}");
        assert!(!collected.diagnostics.is_empty(), "{collected:?}");
        let again = simplified(&definition, F, &solver, &scope, true);
        assert!(again.served > 0 && again.checks == 0, "{again:?}");
        assert_eq!(again.diagnostics, collected.diagnostics);
    }

    /// A verdict served to another rule's work lists its short-circuit readings under that rule,
    /// as the decision done anew there would: `k`'s condition `X >Int 0 andThenBool p(X)` leaves
    /// `p(X)` undecided, the verdict (undecided by a reproducible solver) is kept under rule `a`'s
    /// work and served under rule `b`'s, and the run lists the reading once for each rule.
    #[test]
    fn a_served_verdict_lists_its_readings_under_the_rule_it_is_served_to() {
        use crate::path_facts::{
            Dependence, ObservingRule, ReadingOutcome, RuleIdentity, RunRecord, observed_by,
        };
        let definition = definition();
        let solver = Scripted {
            reproducible: true,
            ..Scripted::new(Validity::Unknown("scripted".into()))
        };
        let scope = condition_memo_scope(&solver);
        let rule = |id: &str| {
            Some(ObservingRule::with(
                Arc::new(RuleIdentity {
                    unique_id: id.to_owned(),
                    label: None,
                    origin: None,
                    claims_defined_result: false,
                    binds_set_variable: false,
                }),
                Dependence::default(),
            ))
        };
        const K: &str = "k{}(X:SortInt{})";
        let ((first, again), facts) = crate::path_facts::run(|| {
            (
                observed_by(
                    || rule("a"),
                    || simplified(&definition, K, &solver, &scope, false),
                ),
                observed_by(
                    || rule("b"),
                    || simplified(&definition, K, &solver, &scope, false),
                ),
            )
        });
        assert_eq!(first.served, 0, "{first:?}");
        assert!(again.served > 0, "{again:?}");
        // The decision states `p(X)`'s definedness as a deferred atom, which it leaves open.
        let readings = RunRecord::of(&facts)
            .short_circuit_readings
            .into_iter()
            .map(|reading| {
                (
                    reading.outcome,
                    reading.head.as_deref().map(str::to_owned),
                    reading.rule.map(|rule| rule.unique_id.clone()),
                )
            })
            .collect::<Vec<_>>();
        let reading = |rule: &str| {
            (
                ReadingOutcome::Undecided,
                Some("p".to_owned()),
                Some(rule.to_owned()),
            )
        };
        assert!(readings.contains(&reading("a")), "{readings:?}");
        assert!(readings.contains(&reading("b")), "{readings:?}");
        assert!(
            readings.iter().all(|(_, _, rule)| rule.is_some()),
            "{readings:?}"
        );
    }
}

/// The sites that note a short-circuit reading (`crate::path_facts::ShortCircuitReading`), each
/// on the smallest term that reaches it: a reading is noted exactly where k-rust decides the
/// definedness of an operand a short-circuiting reading skips (the operand after a deciding left
/// operand) and does not find it defined.
#[cfg(test)]
mod short_circuit_reading_tests {
    use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

    use super::*;
    use crate::path_facts::{ReadingOutcome, RunRecord};

    /// `p` is a partial function without equations; `divInt` is undefined at a zero divisor.
    fn definition() -> BackendDefinition {
        let source = r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                symbol p{}(SortInt{}) : SortBool{} [function{}()]
                hooked-symbol gtInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.gt"), smt-hook{}(">")]
                hooked-symbol divInt{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), hook{}("INT.tdiv"), smt-hook{}("div")]
                hooked-symbol andThenBool{}(SortBool{}, SortBool{}) : SortBool{}
                    [function{}(), total{}(), hook{}("BOOL.andThen")]
                hooked-symbol andBool{}(SortBool{}, SortBool{}) : SortBool{}
                    [function{}(), total{}(), hook{}("BOOL.and"), smt-hook{}("and")]
                hooked-symbol orBool{}(SortBool{}, SortBool{}) : SortBool{}
                    [function{}(), total{}(), hook{}("BOOL.or"), smt-hook{}("or")]
                hooked-symbol notBool{}(SortBool{}) : SortBool{}
                    [function{}(), total{}(), hook{}("BOOL.not"), smt-hook{}("not")]
            endmodule []"#;
        let syntax = parse_definition(source).expect("the definition parses");
        BackendDefinition::internalize(&syntax, "MAIN").expect("the definition internalizes")
    }

    /// The readings noted while `predicate` is simplified.
    fn predicate_readings(definition: &BackendDefinition, predicate: &Predicate) -> Vec<Reading> {
        readings(|| {
            simplify_predicate_with_solver(
                definition,
                predicate,
                &[],
                SimplificationOptions::default(),
                &NoSolver,
            )
            .map_err(stop::Stop::into_cause)
            .expect("no stop is armed")
            .expect("the simplification succeeds")
        })
    }

    /// A Boolean term read as a predicate (`Predicate::Term`, `C = true`) has the same truth
    /// value in both readings along its positive conjunct chain (`ConjunctLink`): a link
    /// `false andBool B` is `false` there and `\bottom` strictly where `B` is undefined, and
    /// neither is `true`. So no link notes a reading, at any polarity of the predicate, with a
    /// decided or a symbolic left operand, through a nested link and through `andThenBool`.
    /// Contrast, differing only in where the link stands: the same term simplified as a term,
    /// where its value is read, notes the reading; under `notBool` (`false` and `\bottom` part
    /// there), as an operand of `orBool`, and inside a leaf, it is noted too; and `true orBool B`
    /// is no link: it is `true` where `B` is skipped and `\bottom` where it is undefined.
    #[test]
    fn a_predicates_conjunct_chain_notes_no_reading() {
        let definition = definition();
        let undefined = format!("gtInt{{}}(divInt{{}}({}, {}), {})", int(1), int(0), int(0));
        let partial = format!("p{{}}({X})");
        let symbolic = format!("gtInt{{}}({X}, {})", int(0));
        let and = |left: &str, right: &str| format!("andBool{{}}({left}, {right})");
        let or = |left: &str, right: &str| format!("orBool{{}}({left}, {right})");
        let not = |operand: &str| format!("notBool{{}}({operand})");
        let held = |source: &str| Predicate::Term(term(&definition, source));
        let decided = and(&boolean(false), &undefined);
        let undefined_and = [reading(
            Some("BOOL.and"),
            ReadingOutcome::Undefined,
            "gtInt",
        )];
        for chain in [
            decided.clone(),
            and(&symbolic, &partial),
            and(&decided, &symbolic),
            and(&symbolic, &decided),
            format!("andThenBool{{}}({}, {undefined})", boolean(false)),
        ] {
            assert_eq!(
                predicate_readings(&definition, &held(&chain)),
                [],
                "{chain}"
            );
            assert_eq!(
                predicate_readings(&definition, &Predicate::Not(Arc::new(held(&chain)))),
                [],
                "{chain}"
            );
            // The equality written, as a frontend writes a `requires`.
            let equality =
                Predicate::Equals(term(&definition, &chain), term(&definition, &boolean(true)));
            assert_eq!(predicate_readings(&definition, &equality), [], "{chain}");
        }
        // Equal to `false`, the conjunction is read for its value: `false andBool B` is `false`
        // there where `B` is skipped and `\bottom` strictly.
        assert_eq!(
            predicate_readings(
                &definition,
                &Predicate::Equals(
                    term(&definition, &decided),
                    term(&definition, &boolean(false))
                )
            ),
            undefined_and
        );
        // The same link read for its value.
        assert_eq!(simplified(&definition, &decided, &[]), undefined_and);
        assert_eq!(
            simplified(&definition, &and(&symbolic, &partial), &[]),
            [reading(Some("BOOL.and"), ReadingOutcome::Undecided, "p")]
        );
        assert_eq!(
            predicate_readings(&definition, &held(&not(&decided))),
            undefined_and
        );
        assert_eq!(
            predicate_readings(&definition, &held(&and(&symbolic, &not(&decided)))),
            undefined_and
        );
        assert_eq!(
            predicate_readings(&definition, &held(&or(&decided, &symbolic))),
            undefined_and
        );
        assert_eq!(
            predicate_readings(&definition, &held(&or(&boolean(true), &undefined))),
            [reading(Some("BOOL.or"), ReadingOutcome::Undefined, "gtInt")]
        );
    }

    fn term(definition: &BackendDefinition, source: &str) -> Term {
        definition
            .internalize_term(&parse_pattern(source).expect("the term parses"), &[])
            .expect("the term internalizes")
    }

    /// `(operator, outcome, head)` of each reading `action` noted, in order.
    type Reading = (Option<String>, ReadingOutcome, Option<String>);

    fn readings<T>(action: impl FnOnce() -> T) -> Vec<Reading> {
        let (_, facts) = crate::path_facts::run(action);
        RunRecord::of(&facts)
            .short_circuit_readings
            .into_iter()
            .map(|reading| {
                (
                    reading.operator.as_deref().map(str::to_owned),
                    reading.outcome,
                    reading.head.as_deref().map(str::to_owned),
                )
            })
            .collect()
    }

    fn reading(operator: Option<&str>, outcome: ReadingOutcome, head: &str) -> Reading {
        (operator.map(str::to_owned), outcome, Some(head.to_owned()))
    }

    fn simplified(
        definition: &BackendDefinition,
        source: &str,
        known: &[Predicate],
    ) -> Vec<Reading> {
        let input = term(definition, source);
        readings(|| {
            simplify_with_solver(
                definition,
                &input,
                known,
                SimplificationOptions::default(),
                &NoSolver,
            )
            .map_err(stop::Stop::into_cause)
            .expect("no stop is armed")
            .expect("the simplification succeeds")
        })
    }

    const X: &str = "X:SortInt{}";

    fn int(value: i64) -> String {
        format!(r#"\dv{{SortInt{{}}}}("{value}")"#)
    }

    fn boolean(value: bool) -> String {
        format!(r#"\dv{{SortBool{{}}}}("{value}")"#)
    }

    /// `f` is a total function without equations over the library's Map sort, its element at
    /// `(KItem, KItem)` (kk:t405-hook-attribute [ruling.kore] (2)), whose keys are literals of
    /// `SortId`, a sort with domain values and no hook (hookless literals), injected into
    /// `KItem`, as are its `Bool` values.
    fn ground_map_definition() -> BackendDefinition {
        let source = r#"[]
            module MAIN
                sort SortKItem{} []
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                sort SortId{} [hasDomainValues{}()]
                symbol inj{From, To}(From) : To [sortInjection{}()]
                axiom{R} \exists{R}(Y:SortKItem{}, \equals{SortKItem{}, R}(Y:SortKItem{}, inj{SortId{}, SortKItem{}}(X:SortId{})))
                    [subsort{SortId{}, SortKItem{}}()]
                axiom{R} \exists{R}(Y:SortKItem{}, \equals{SortKItem{}, R}(Y:SortKItem{}, inj{SortBool{}, SortKItem{}}(X:SortBool{})))
                    [subsort{SortBool{}, SortKItem{}}()]
                hooked-sort SortMap{}
                    [hook{}("MAP.Map"), unit{}(mapUnit{}()), element{}(mapItem{}()),
                     concat{}(mapConcat{}())]
                hooked-symbol mapUnit{}() : SortMap{} [function{}(), total{}(), hook{}("MAP.unit")]
                hooked-symbol mapItem{}(SortKItem{}, SortKItem{}) : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.element")]
                hooked-symbol mapConcat{}(SortMap{}, SortMap{}) : SortMap{}
                    [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
                symbol f{}(SortMap{}) : SortBool{} [function{}(), total{}()]
                hooked-symbol andThenBool{}(SortBool{}, SortBool{}) : SortBool{}
                    [function{}(), total{}(), hook{}("BOOL.andThen")]
                hooked-symbol andBool{}(SortBool{}, SortBool{}) : SortBool{}
                    [function{}(), total{}(), hook{}("BOOL.and"), smt-hook{}("and")]
            endmodule []"#;
        let syntax = parse_definition(source).expect("the definition parses");
        BackendDefinition::internalize(&syntax, "MAIN").expect("the definition internalizes")
    }

    /// A decided `andThenBool` discards `f(M)`, `f` total: the operand is defined where `M` is.
    /// `M`, a ground map of two hookless keys, is not apart by shape alone (`ceil_free`), and its
    /// definedness is decided by the map row: keys pairwise distinct, which for two hookless
    /// literals rests on sentence (a) of kk:t440-hookless-token-dv. So a default-mode run
    /// records that reading and the enclosing `false andBool _` notes no short-circuit reading;
    /// a strict run stops at the point, leaving the atom open, which the enclosing `andBool`
    /// lists. Contrast, differing only in a key: with a variable key the map keeps its atom, and
    /// the `andBool` lists its reading in a default run too, with no open point read.
    #[test]
    fn a_discarded_ground_map_is_decided_by_its_row() {
        use crate::open_point::{OpenPoint, ReadingMode, ReadingScope};
        let definition = ground_map_definition();
        let id = |text: &str| format!(r#"\dv{{SortId{{}}}}("{text}")"#);
        let source = |first_key: &str| {
            format!(
                "andBool{{}}({no}, andThenBool{{}}({no}, f{{}}(mapConcat{{}}(mapItem{{}}(inj{{SortId{{}}, SortKItem{{}}}}({first_key}), {yes}), mapItem{{}}(inj{{SortId{{}}, SortKItem{{}}}}({b}), {yes})))))",
                no = boolean(false),
                yes = format!("inj{{SortBool{{}}, SortKItem{{}}}}({})", boolean(true)),
                b = id("b"),
            )
        };
        // The short-circuit readings of one run whose one phase simplifies `source`: a reading
        // of an open point is a fact of a phase, as in an execution. A strict stop is the
        // simplification's result, not a failure of the test.
        let phase = |source: &str| {
            let input = term(&definition, source);
            let (_, facts) = crate::path_facts::run(|| {
                crate::path_facts::collect(|| {
                    let _ = simplify_with_solver(
                        &definition,
                        &input,
                        &[],
                        SimplificationOptions::default(),
                        &NoSolver,
                    )
                    .map_err(stop::Stop::into_cause);
                })
            });
            RunRecord::of(&facts).short_circuit_readings
        };
        let brief = |readings: Vec<crate::path_facts::ShortCircuitReading>| {
            readings
                .into_iter()
                .map(|reading| {
                    (
                        reading.operator.as_deref().map(str::to_owned),
                        reading.outcome,
                        reading.head.as_deref().map(str::to_owned),
                    )
                })
                .collect::<Vec<Reading>>()
        };
        let undecided = [(Some("BOOL.and".to_owned()), ReadingOutcome::Undecided, None)];
        let ground = source(&id("a"));
        {
            let scope = ReadingScope::enter(ReadingMode::Default);
            assert_eq!(brief(phase(&ground)), []);
            assert!(
                scope
                    .readings()
                    .iter()
                    .any(|reading| reading.parameter == "hookless-token-literal"),
                "{:?}",
                scope.readings()
            );
        }
        {
            let scope = ReadingScope::enter(ReadingMode::Strict);
            assert_eq!(brief(phase(&ground)), undecided);
            assert_eq!(
                scope.opened(),
                Some(OpenPoint::HOOKLESS_TOKEN_LITERAL.into())
            );
        }
        let symbolic = source("K:SortId{}");
        let scope = ReadingScope::enter(ReadingMode::Default);
        let record = phase(&symbolic);
        assert_eq!(brief(record.clone()), undecided);
        assert!(scope.readings().is_empty(), "{:?}", scope.readings());
        // The record names the open atom, the map with the variable key, and the right operand
        // as written, the `andThenBool` application its simplification made `false` of.
        let input = term(&definition, &symbolic);
        let TermKind::Application { arguments, .. } = input.kind() else {
            unreachable!("the input is an `andBool` application")
        };
        let written = arguments[1].clone();
        let TermKind::Application { arguments, .. } = written.kind() else {
            unreachable!("the right operand is an `andThenBool` application")
        };
        let TermKind::Application { arguments, .. } = arguments[1].kind() else {
            unreachable!("the discarded operand is an `f` application")
        };
        let map = arguments[0].clone();
        let [reading] = record.as_slice() else {
            panic!("one reading: {record:?}")
        };
        assert_eq!(reading.open_atom.as_ref(), Some(&map), "{reading:?}");
        assert_eq!(reading.written.as_ref(), Some(&written), "{reading:?}");
        drop(scope);
    }

    /// Site A: the discarded operand of a decided `andThenBool` folds to `\bottom` by builtin
    /// hooks; the entry names the operand.
    #[test]
    fn a_discarded_operand_folded_to_bottom_is_undefined() {
        let definition = definition();
        let undefined = format!("gtInt{{}}(divInt{{}}({}, {}), {})", int(1), int(0), int(0));
        assert_eq!(
            simplified(
                &definition,
                &format!("andThenBool{{}}({}, {undefined})", boolean(false)),
                &[]
            ),
            [reading(
                Some("BOOL.andThen"),
                ReadingOutcome::Undefined,
                "gtInt"
            )]
        );
        // The deciding operand selects it: both readings evaluate it.
        assert_eq!(
            simplified(
                &definition,
                &format!("andThenBool{{}}({}, {undefined})", boolean(true)),
                &[]
            ),
            []
        );
    }

    /// Site B: the definedness walk of an unsimplified decided `andThenBool` whose discarded
    /// operand builtin hooks show undefined states `\bottom` without an atom.
    #[test]
    fn a_fold_shortcut_of_the_definedness_walk_is_undefined() {
        let definition = definition();
        let input = term(
            &definition,
            &format!(
                "andThenBool{{}}({}, gtInt{{}}(divInt{{}}({}, {}), {}))",
                boolean(false),
                int(1),
                int(0),
                int(0)
            ),
        );
        let mut obligations = Vec::new();
        let noted = readings(|| {
            obligations = ceil_term(&definition, &input).expect("the walk is pure");
        });
        assert!(obligations.contains(&Predicate::False), "{obligations:?}");
        assert_eq!(
            noted,
            [reading(
                Some("BOOL.andThen"),
                ReadingOutcome::Undefined,
                "gtInt"
            )]
        );
    }

    /// Site C: a deferred atom refuted by builtin hooks is undefined, one left open is undecided,
    /// one a known fact refutes is undefined, one a known fact establishes is nothing; none knows
    /// its operator.
    #[test]
    fn a_deferred_atom_decision_is_noted() {
        let definition = definition();
        let decided = |subject: &str, known: &[Predicate]| {
            let atom = Predicate::Defined(term(&definition, subject));
            readings(|| {
                simplify_predicate_with_solver(
                    &definition,
                    &atom,
                    known,
                    SimplificationOptions::default(),
                    &NoSolver,
                )
                .map_err(stop::Stop::into_cause)
                .expect("no stop is armed")
                .expect("the simplification succeeds")
            })
        };
        let division = format!("divInt{{}}({}, {})", int(1), int(0));
        assert_eq!(
            decided(&division, &[]),
            [reading(None, ReadingOutcome::Undefined, "divInt")]
        );
        let open = format!("p{{}}({X})");
        assert_eq!(
            decided(&open, &[]),
            [reading(None, ReadingOutcome::Undecided, "p")]
        );
        let atom = Predicate::Defined(term(&definition, &open));
        assert_eq!(
            decided(&open, &[Predicate::Not(Arc::new(atom.clone()))]),
            [reading(None, ReadingOutcome::Undefined, "p")]
        );
        assert_eq!(decided(&open, &[atom]), []);
        assert_eq!(
            decided(&format!("divInt{{}}({}, {})", int(4), int(2)), &[]),
            []
        );
    }

    /// Site D: `andBool` evaluates both operands. Where the left one is the absorbing `false`,
    /// or symbolic and so absorbing on some instance, a right one that is not known defined is
    /// noted; where the left one is `true`, or the right one is defined or known defined,
    /// nothing is. A left operand that may be undefined is evaluated by both readings and is
    /// never noted.
    #[test]
    fn a_strict_connective_notes_the_operand_an_absorbing_left_one_skips() {
        let definition = definition();
        let partial = format!("p{{}}({X})");
        let symbolic = format!("gtInt{{}}({X}, {})", int(0));
        let and = |left: &str, right: &str| format!("andBool{{}}({left}, {right})");
        let undecided = [reading(Some("BOOL.and"), ReadingOutcome::Undecided, "p")];
        assert_eq!(
            simplified(&definition, &and(&boolean(false), &partial), &[]),
            undecided
        );
        assert_eq!(
            simplified(&definition, &and(&symbolic, &partial), &[]),
            undecided
        );
        assert_eq!(
            simplified(&definition, &and(&boolean(true), &partial), &[]),
            []
        );
        assert_eq!(
            simplified(
                &definition,
                &and(&symbolic, &format!("gtInt{{}}({X}, {})", int(1))),
                &[]
            ),
            []
        );
        let known = Predicate::Ceil(term(&definition, &partial));
        assert_eq!(
            simplified(&definition, &and(&boolean(false), &partial), &[known]),
            []
        );
        assert_eq!(
            simplified(&definition, &and(&partial, &boolean(false)), &[]),
            []
        );
        // The right operand's definedness is tested by a walk of its partial applications,
        // which applies no equation: `X /Int 2` beside a symbolic left operand is listed.
        let half = format!("gtInt{{}}(divInt{{}}({X}, {}), {})", int(2), int(0));
        assert_eq!(
            simplified(&definition, &and(&symbolic, &half), &[]),
            [reading(
                Some("BOOL.and"),
                ReadingOutcome::Undecided,
                "gtInt"
            )]
        );
        let undefined = format!("gtInt{{}}(divInt{{}}({}, {}), {})", int(1), int(0), int(0));
        assert_eq!(
            simplified(&definition, &and(&boolean(false), &undefined), &[]),
            [reading(
                Some("BOOL.and"),
                ReadingOutcome::Undefined,
                "gtInt"
            )]
        );
    }

    /// Site G: while the deciding operand of `andThenBool` is not a literal, the application
    /// stays as written, strict in its other operand, which is noted unless its atoms are known.
    #[test]
    fn a_short_circuit_left_as_written_notes_its_other_operands() {
        let definition = definition();
        let partial = format!("p{{}}({X})");
        let then = |left: &str, right: &str| format!("andThenBool{{}}({left}, {right})");
        let symbolic = format!("gtInt{{}}({X}, {})", int(0));
        assert_eq!(
            simplified(&definition, &then(&symbolic, &partial), &[]),
            [reading(
                Some("BOOL.andThen"),
                ReadingOutcome::Undecided,
                "p"
            )]
        );
        let known = Predicate::Defined(term(&definition, &partial));
        assert_eq!(
            simplified(&definition, &then(&symbolic, &partial), &[known]),
            []
        );
        assert_eq!(
            simplified(
                &definition,
                &then(&symbolic, &format!("gtInt{{}}({X}, {})", int(1))),
                &[]
            ),
            []
        );
        // A known `\ceil` states the same definedness as the atom.
        let ceil = Predicate::Ceil(term(&definition, &partial));
        assert_eq!(
            simplified(&definition, &then(&symbolic, &partial), &[ceil]),
            []
        );
        // Nothing is decided to list less: an operand defined on every instance whose
        // definedness only a ceil equation or a step shows is listed (an over-report
        // docs/compatibility.md names).
        let half = format!("gtInt{{}}(divInt{{}}({X}, {}), {})", int(2), int(0));
        assert_eq!(
            simplified(&definition, &then(&symbolic, &half), &[]),
            [reading(
                Some("BOOL.andThen"),
                ReadingOutcome::Undecided,
                "gtInt"
            )]
        );
    }

    /// Site F: `(a andBool b) = false` is rewritten into a disjunction conjoined with both
    /// operands' definedness; `b`'s, on the disjunct `a = false`, is what a short-circuiting
    /// reading skips. `a`'s is owed by both readings.
    #[test]
    fn a_connective_decided_by_one_operand_notes_the_right_operand() {
        let definition = definition();
        let partial = format!("p{{}}({X})");
        let symbolic = format!("gtInt{{}}({X}, {})", int(0));
        let normalized = |left: &str, right: &str| {
            let application = term(&definition, &format!("andBool{{}}({left}, {right})"));
            readings(|| {
                normalize_hooked_boolean_predicate(
                    &definition,
                    Predicate::Equals(application, Term::bool(false)),
                    &|_| false,
                )
            })
        };
        assert_eq!(
            normalized(&symbolic, &partial),
            [reading(Some("BOOL.and"), ReadingOutcome::Undecided, "p")]
        );
        assert_eq!(normalized(&partial, &symbolic), []);
    }

    /// `g` is a function not declared `total` whose one equation gives `g(c) = true`, and none
    /// applies at `d`; `h` is another, `h(c) = true`, and `k(c) = c`, so no equation of `h`
    /// matches `h(k(c))` before `k(c)` has its value.
    fn deferred_atom_definition() -> BackendDefinition {
        let source = r#"[]
            module MAIN
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                sort SortNat{} []
                symbol c{}() : SortNat{} [constructor{}(), functional{}()]
                symbol d{}() : SortNat{} [constructor{}(), functional{}()]
                symbol g{}(SortNat{}) : SortBool{} [function{}()]
                symbol h{}(SortNat{}) : SortBool{} [function{}()]
                symbol k{}(SortNat{}) : SortNat{} [function{}()]
                hooked-symbol andThenBool{}(SortBool{}, SortBool{}) : SortBool{}
                    [function{}(), total{}(), hook{}("BOOL.andThen")]
                hooked-symbol andBool{}(SortBool{}, SortBool{}) : SortBool{}
                    [function{}(), total{}(), hook{}("BOOL.and"), smt-hook{}("and")]
                hooked-symbol notBool{}(SortBool{}) : SortBool{}
                    [function{}(), total{}(), hook{}("BOOL.not"), smt-hook{}("not")]
                axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortNat{}, R}(X0:SortNat{}, c{}()), \top{R}())), \equals{SortBool{}, R}(g{}(X0:SortNat{}), \and{SortBool{}}(\dv{SortBool{}}("true"), \top{SortBool{}}()))) [label{}("g-c")]
                axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortNat{}, R}(X0:SortNat{}, c{}()), \top{R}())), \equals{SortBool{}, R}(h{}(X0:SortNat{}), \and{SortBool{}}(\dv{SortBool{}}("true"), \top{SortBool{}}()))) [label{}("h-c")]
                axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortNat{}, R}(X0:SortNat{}, c{}()), \top{R}())), \equals{SortNat{}, R}(k{}(X0:SortNat{}), \and{SortNat{}}(c{}(), \top{SortNat{}}()))) [label{}("k-c")]
            endmodule []"#;
        let syntax = parse_definition(source).expect("the definition parses");
        BackendDefinition::internalize(&syntax, "MAIN").expect("the definition internalizes")
    }

    /// `B andBool (false andThenBool g(N))` under `notBool`, where its value is read: the
    /// right operand is `false` conjoined with the deferred atom `Defined(g(N))` alone, so the
    /// `andBool` notes an `undecided` reading resting on that atom
    /// (`ShortCircuitReading::rests_on`), and the predicate simplifier decides the atom after, in
    /// its next pass over the result.
    /// - At `c`, the atom is decided `\top` with no assumption (one equation step, whose
    ///   instance owes nothing): the operand is defined, and the reading is withdrawn. So is the
    ///   reading on `Defined(h(k(c)))`, which those steps leave open and the evaluation of its
    ///   ground subject decides.
    /// - At `d`, no equation applies and the evaluation of `g(d)` gives no value: the atom stays
    ///   open, and the reading stays, beside the atom's own.
    /// - At `d` under the known fact `\not(Defined(g(d)))`, the atom is decided `\bottom`:
    ///   the reading stays.
    /// - At both, in one predicate, the one reading (the two notes are one entry) rests on an
    ///   atom decided `\top` and on one left open: it stays.
    #[test]
    fn a_strict_connective_reading_on_a_deferred_atom_is_withdrawn_once_the_atom_is_decided_true()
    {
        let definition = deferred_atom_definition();
        let read_at = |operand: &str| {
            format!(
                "notBool{{}}(andBool{{}}(B:SortBool{{}}, andThenBool{{}}({}, {operand})))",
                boolean(false)
            )
        };
        let read = |argument: &str| read_at(&format!("g{{}}({argument}{{}}())"));
        let held = |source: &str| Predicate::Term(term(&definition, source));
        let and_reading = (Some("BOOL.and".to_owned()), ReadingOutcome::Undecided, None);
        let atom_reading = |outcome| (None, outcome, Some("g".to_owned()));
        // One pass conjoins the atom to the simplified term; the next decides it, as a run's
        // later simplification of the path's constraints does.
        let under = |predicate: &Predicate, known: &[Predicate]| {
            let pass = |predicate: &Predicate| {
                simplify_predicate_with_solver(
                    &definition,
                    predicate,
                    known,
                    SimplificationOptions::default(),
                    &NoSolver,
                )
                .map_err(stop::Stop::into_cause)
                .expect("no stop is armed")
                .expect("the simplification succeeds")
            };
            let mut decided = None;
            let noted = readings(|| decided = Some(pass(&pass(predicate))));
            (noted, decided.expect("the passes ran"))
        };
        assert_eq!(under(&held(&read("c")), &[]).0, []);
        // Decided by the evaluation of the ground subject (`ground_value_defined`), the steps of
        // `crate::deferred` leaving it open.
        assert_eq!(
            crate::deferred::decide_defined(&definition, &term(&definition, "h{}(k{}(c{}()))"))
                .expect("the decision runs")
                .map(|decision| matches!(decision, DeferredDecision::Open))
                .ok(),
            Some(true)
        );
        assert_eq!(under(&held(&read_at("h{}(k{}(c{}()))")), &[]).0, []);
        assert_eq!(
            under(&held(&read("d")), &[]).0,
            [and_reading.clone(), atom_reading(ReadingOutcome::Undecided)]
        );
        let undefined_d = Predicate::Not(Arc::new(Predicate::Defined(term(
            &definition,
            "g{}(d{}())",
        ))));
        assert_eq!(
            under(&held(&read("d")), std::slice::from_ref(&undefined_d)),
            (vec![and_reading.clone()], Predicate::False)
        );
        let both = Predicate::And(vec![held(&read("c")), held(&read("d"))].into());
        assert_eq!(
            under(&both, &[]).0,
            [and_reading, atom_reading(ReadingOutcome::Undecided)]
        );
    }

    /// `g` as in [`deferred_atom_definition`] (`g(c) = true`, no equation at `d`); `p` a
    /// function without equations, not declared total; `m` a total function without equations.
    fn run_order_definition() -> BackendDefinition {
        let source = r#"[]
            module MAIN
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                sort SortNat{} []
                symbol c{}() : SortNat{} [constructor{}(), functional{}()]
                symbol d{}() : SortNat{} [constructor{}(), functional{}()]
                symbol g{}(SortNat{}) : SortBool{} [function{}()]
                symbol p{}(SortBool{}) : SortBool{} [function{}()]
                symbol m{}(SortBool{}, SortBool{}) : SortBool{} [function{}(), total{}()]
                hooked-symbol andThenBool{}(SortBool{}, SortBool{}) : SortBool{}
                    [function{}(), total{}(), hook{}("BOOL.andThen")]
                hooked-symbol andBool{}(SortBool{}, SortBool{}) : SortBool{}
                    [function{}(), total{}(), hook{}("BOOL.and"), smt-hook{}("and")]
                hooked-symbol notBool{}(SortBool{}) : SortBool{}
                    [function{}(), total{}(), hook{}("BOOL.not"), smt-hook{}("not")]
                axiom{R} \implies{R}(\and{R}(\top{R}(), \and{R}(\in{SortNat{}, R}(X0:SortNat{}, c{}()), \top{R}())), \equals{SortBool{}, R}(g{}(X0:SortNat{}), \and{SortBool{}}(\dv{SortBool{}}("true"), \top{SortBool{}}()))) [label{}("g-c")]
            endmodule []"#;
        let syntax = parse_definition(source).expect("the definition parses");
        BackendDefinition::internalize(&syntax, "MAIN").expect("the definition internalizes")
    }

    /// The readings noted, and each condition's decision, where the state term
    /// `notBool(B andBool operand)` is simplified once and each condition of its result is then
    /// decided by the predicate simplifier under `known`, the term not simplified again: the
    /// order a run takes.
    fn in_run_order(
        definition: &BackendDefinition,
        operand: &str,
        known: &[Predicate],
    ) -> (Vec<Reading>, Vec<Predicate>) {
        let state = term(
            definition,
            &format!("notBool{{}}(andBool{{}}(B:SortBool{{}}, {operand}))"),
        );
        let mut decided = Vec::new();
        let noted = readings(|| {
            let simplified = simplify_with_solver(
                definition,
                &state,
                &[],
                SimplificationOptions::default(),
                &NoSolver,
            )
            .map_err(stop::Stop::into_cause)
            .expect("no stop is armed")
            .expect("the simplification succeeds");
            for condition in simplified.into_parts().conditions.as_slice() {
                decided.push(
                    simplify_predicate_with_solver(
                        definition,
                        condition,
                        known,
                        SimplificationOptions::default(),
                        &NoSolver,
                    )
                    .map_err(stop::Stop::into_cause)
                    .expect("no stop is armed")
                    .expect("the simplification succeeds"),
                );
            }
        });
        (noted, decided)
    }

    /// In run order, the right operand's result conjoins `Defined(g(c))`, which its condition's
    /// decision establishes, while its term still holds a partial application the condition does
    /// not cover: `p(false)` (`p(false andThenBool g(c))`), or `g(d)` beside it
    /// (`m(g(d), false andThenBool g(c))`). The operand may still be undefined, so the
    /// `andBool` reading stays.
    #[test]
    fn a_conditioned_operand_whose_term_stays_partial_keeps_its_reading_in_run_order() {
        let definition = run_order_definition();
        let deferred = format!("andThenBool{{}}({}, g{{}}(c{{}}()))", boolean(false));
        let mut withdrawn = Vec::new();
        for (operand, head) in [
            (format!("p{{}}({deferred})"), "p"),
            (format!("m{{}}(g{{}}(d{{}}()), {deferred})"), "m"),
        ] {
            let (noted, decided) = in_run_order(&definition, &operand, &[]);
            assert_eq!(decided, [Predicate::True], "{operand}: Defined(g(c)) is decided");
            if !noted.contains(&reading(Some("BOOL.and"), ReadingOutcome::Undecided, head)) {
                withdrawn.push((operand, noted));
            }
        }
        assert_eq!(withdrawn, [], "the andBool reading was withdrawn");
    }

    /// In run order, where the operand's only partiality is the atom its condition's decision
    /// establishes (`false andThenBool g(c)`, and the same under the total `m`), the operand is
    /// defined and the `andBool` reading is withdrawn.
    #[test]
    fn a_conditioned_operand_defined_once_its_atom_is_established_loses_its_reading_in_run_order()
    {
        let definition = run_order_definition();
        let deferred = format!("andThenBool{{}}({}, g{{}}(c{{}}()))", boolean(false));
        for operand in [deferred.clone(), format!("m{{}}({}, {deferred})", boolean(true))] {
            let (noted, decided) = in_run_order(&definition, &operand, &[]);
            assert_eq!(decided, [Predicate::True], "{operand}: Defined(g(c)) is decided");
            assert!(
                noted
                    .iter()
                    .all(|(operator, _, _)| operator.as_deref() != Some("BOOL.and")),
                "{operand}: the andBool reading stayed: {noted:?}"
            );
        }
    }

    /// In run order, `Defined(g(d))` is decided `\top` through the known fact `Defined(g(d))`
    /// alone, an assumption: nothing establishes it, so the reading of
    /// `false andThenBool g(d)` stays.
    #[test]
    fn a_condition_decided_true_through_a_known_fact_keeps_the_reading() {
        let definition = run_order_definition();
        let known = [Predicate::Defined(term(&definition, "g{}(d{}())"))];
        let operand = format!("andThenBool{{}}({}, g{{}}(d{{}}()))", boolean(false));
        let (noted, decided) = in_run_order(&definition, &operand, &known);
        assert_eq!(decided, [Predicate::True]);
        assert!(
            noted.contains(&(Some("BOOL.and".to_owned()), ReadingOutcome::Undecided, None)),
            "the andBool reading was withdrawn: {noted:?}"
        );
    }
}
