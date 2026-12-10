//! Run coverage: the rules and equations an execution used, as sets of axiom identities
//! collected on the thread that runs it.
//!
//! An execution that asks for it (`rewrite::ExecutionOptions::collect_coverage`) opens a
//! collection in its entry point, after the definition has been selected, and closes it after
//! final leaf selection; the result carries the sets as `rewrite::ExecutionResult::coverage`
//! ([`RunCoverage`] states what they hold). The backend reports to the collection where it
//! applies an axiom or begins deciding a matched instance's condition, not where a caller keeps
//! a result, so every caller is covered alike: state, constraint and remainder simplification, a
//! rule's `requires`, `ensures`, definedness and narrowing phases and its right-hand side,
//! another equation's condition at any depth, the definedness analysis (`definedness::ceil_term`)
//! and its decisions about operands a conditional does not evaluate (`deferred::decide_defined`),
//! and attempts that are later rewound or discarded.
//!
//! A rewrite rule's definedness may be discharged when the definition is loaded, before any run
//! (`BackendDefinition::discharge_rewrite_definedness`): the discharge's own coverage is
//! collected there and kept on the rule (`ComputedRuleAttributes::discharged_by`), and a run that
//! builds a right-hand side alternative of the rule reports its sets as its own, since the
//! discharge removed the obligations that construction would otherwise decide: a rule that keeps
//! its obligation decides it where it builds its result, after its `requires` held, so an
//! instance whose `requires` was refuted or left undecided decides none of them. Equations only the load-time
//! confluence check uses are uses by the definition, not by a run, and appear in no run's sets.
//!
//! The collection is per thread. Everything an execution evaluates runs on its own thread before
//! its entry point returns (`crate::evaluation`), so the collection sees every application of the
//! run and nothing of another thread. With no collection open, a report reads one thread-local
//! flag and returns.
//!
//! An execution that also asks for counts (`rewrite::ExecutionOptions::collect_counts`) receives,
//! beside the sets, the number of reports of each applied id ([`RunCoverage::applied_counts`]).
//! The collection counts them in any case, at the cost of the set's own lookup, and only closing
//! it reads whether they are asked for.
//!
//! An execution that also asks for the offered level (`rewrite::ExecutionOptions::collect_offered`)
//! opens an offering collection. The backend reports to it, besides, where a site that selected
//! candidates for a subject by priority group (a rewrite step, an equation scan of a term or a
//! predicate, a definedness decision) stops before trying some of them, and where it tries one
//! whose left-hand side matched: each candidate left untried is matched against the subject by
//! a probe (`offer`) that runs isolated from the run, so that asking for the level changes
//! nothing else ([`RunCoverage::offered`] states what it holds). Such a site takes its
//! candidates from a `Selection`, which offers what the site never took on every exit.
//!
//! An execution that also names rules (`rewrite::ExecutionOptions::collect_conditions`) records,
//! besides, what each entry into a named rule's `requires` saw: the bindings of the variables
//! the condition reads and its atoms evaluated under the instance ([`RunCoverage::conditions`],
//! [`ConditionRecord`]). The evaluation is isolated from the run (`isolated`).
//!
//! An execution that also names axioms (`rewrite::ExecutionOptions::collect_guards`) collects,
//! besides, the outcomes each node of a named rule's or equation's `requires` took where it was
//! reached, at every site that notes `matched` for a condition it decides, with the same
//! isolated evaluation ([`RunCoverage::guards`], [`AxiomGuard`]).
//!
//! An execution that also asks for bindings (`rewrite::ExecutionOptions::collect_bindings`)
//! records, besides, per axiom the named symbols that were the head of an operand of a fired
//! instance (a committed rewrite step, a term equation's instance that gave a result) and the
//! values selected template binders were bound to, read from the substitution the instance's
//! match already made, with no evaluation ([`RunCoverage::bindings`], [`RunBindings`]).
//!
//! An execution that also asks for windows of length up to `d`
//! (`rewrite::ExecutionOptions::collect_windows`) receives, besides, every sequence of at most `d`
//! rewrite rules some path committed to as consecutive steps ([`RunCoverage::windows`]). The
//! execution collects them itself, from the last steps each path carries and, under `state-set`,
//! from the forward sets of the states it merges into (`windows`), not through the thread's
//! collection.
//!
//! Collection is crate-private: only the execute entry point opens one around a run, and the
//! definition load around a rule's discharge. A caller that could open one around its own calls
//! would also collect what selecting or loading a module applies, which depends on the requests
//! made before (`session::BackendSession::definition` builds a module on its first use).

use std::{
    cell::{Cell, RefCell},
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};

use k_rust_kore::measure::{self, Counter};
use rustc_hash::{FxHashMap, FxHashSet};

mod bindings;
mod conditions;
mod guards;
mod windows;

pub use bindings::{
    AxiomOperands, AxiomPaths, BinderKey, BinderValues, BindingCollection, FiredAlternative,
    RunBindings, SyntaxPath,
};
pub(crate) use bindings::{CarriedBindings, Fired};

pub use conditions::{
    ConditionAtom, ConditionCollection, ConditionNode, ConditionRecord, Connective,
    DEFAULT_CONDITION_LIMIT, DEFAULT_MAX_VALUE_SIZE, DEFAULT_RECORD_POLLS, RecordedValue,
    RuleConditions, Truth, Verdict,
};
pub use guards::{
    AttemptCause, AxiomGuard, Combination, DEFAULT_COMBINATION_LIMIT, DEFAULT_GUARD_CACHE_KEYS,
    GuardCollection, GuardNode, GuardOutcome, GuardShape, NodeOutcome, OperandCause, Refutation,
    skeletons,
};
pub(crate) use guards::{
    Decided, GuardHandle, collects_guard_of, enter_untried, rule_entry_aside, untried_application,
    untried_step,
};
pub(crate) use windows::{Forward, WindowCollection, WindowPath};

/// The axioms a run used, by `UNIQUE_ID`.
///
/// Each set is defined by the places the backend reports to it (the recording sites, listed
/// here by what they record); nothing else adds to them.
///
/// `applied` holds the id of an axiom when, while the collection was open:
/// - a function, simplification, `anywhere` or overload equation's instance gave a result: the
///   instantiated right-hand side, or the subject stated empty by a refuted binding obligation,
///   `ensures` or a `#Bottom` right-hand side (`Simplification::equation`,
///   `Simplification::bottom_subject`), even where the scan then reads a result equal to the
///   application as no value; or a `#Top` lemma dropped an operand of a term-level `#And`;
/// - a ceil or predicate equation's instance gave its instantiated right-hand side or refuted
///   its subject (`apply_ceil_equation_instance`, `apply_predicate_equation`);
/// - the definedness analysis took an unconditional ceil equation's instance as the condition of
///   a partial application (`definedness::ceil_theory_condition`);
/// - a decision about the definedness of an operand that a conditional does not evaluate came
///   from one equation (`deferred::decide_defined`): the value of one function-equation step
///   (D1), an unconditional ceil equation that refuted, established or restated the atom (D2,
///   D2'), or one function-equation step that refuted or established it (D4);
/// - a rewrite step built a successor of a rule (`AppliedRule`) or an undefined-step entry of it
///   (`TrivialApplication`), whether or not the step kept it;
/// - a rewrite step began building a right-hand side alternative of a rule, its `requires`
///   having held: the `applied` ids of its `ComputedRuleAttributes::discharged_by`.
///
/// `matched` holds `applied`, plus the id of an axiom when the backend began deciding a
/// condition of an instance whose left-hand side matched:
/// - a rewrite rule's `requires` phase was entered, which happens when its left-hand side
///   matched, or unified under a narrowing condition the solver did not refute;
/// - a rewrite step began building a right-hand side alternative of a rule: the `matched` ids
///   of its `discharged_by`;
/// - an equation's condition evaluation was entered (`simplify::evaluate_equation_condition`):
///   for a usable instance of a term, ceil, predicate or `#Top` equation; and, in a function
///   scan where a lower group follows (`simplify::scan::SetAsideRequires::Decide`), for an
///   instance that matches only under equalities of the subject's variables, with those
///   equalities, and for one a `concrete` or `symbolic` attribute set aside whose `requires`
///   is not empty. A set-aside instance with an empty `requires` and no such equalities is not
///   decided and not counted;
/// - a definedness decision considered an equation instance (`deferred::decide_defined`): the
///   function equation selected for one step, whose condition is then checked, and every usable
///   instance of an unconditional ceil equation, whose condition is then folded.
///
/// `matched` is noted on entry, before any verdict: an instance whose condition was refuted, left
/// undecided, or cut short by a stop is in it, and so is one whose attempt then failed without a
/// result (a disjunctive right-hand side, or an error after the condition held).
///
/// Neither set depends on whether the caller kept what was recorded: an application in an
/// attempt that was later rewound or discarded counts. A compiler-generated axiom without an id
/// is recorded as `UNKNOWN`. Builtin hooks are not axioms and are never recorded. Claims, macro
/// and alias rules, and `smt-lemma` axioms have no recording site, and neither has matching
/// modulo overloads, which consults the `symbol-overload` relation the compiler generates from
/// production attributes (`matching`), not an author's sentence; an overload equation applied as
/// an equation is recorded as any other.
///
/// The sets are a deterministic function of the definition, the request, the solver profile and
/// the k-rust version. They depend on the backend's trial order and stopping rules (an equation
/// group is scanned until one equation applies, a rewrite step stops at the first productive
/// priority group), but not on the order or multiplicity of applications, and they do not grow
/// with the number of leaves. The guard outcomes below do not depend on the trial order within
/// a priority group: the equations of the group that applied after the one that applied, the
/// rules of an `All` step's undecided group after the one that left it undecided, and every rule
/// of an `Any` step's group get untried entries, within the limits `guards` states.
///
/// `offered`, present exactly when the collection offered (`collect_offering`), holds
/// `matched`, plus the id of an axiom whose left-hand side matched a subject at a site where the
/// backend selected the axiom as a candidate for it, whether or not the site went on to decide
/// the axiom's condition there. Two kinds of report add to it:
/// - a candidate never tried: every site that selects candidates by priority group and stops
///   before trying them all takes them from a `Selection`, which offers each candidate the
///   site never took, matched against the site's subject by a probe (`offer`). The sites are
///   the rewrite steps (`rewrite::step`: the rules of the groups below the step's first
///   productive or undecided group and of that undecided group after the rule that left it
///   undecided, the rules after the one that took the state under `ExecutionMode::Any`, and, in
///   the fold of the lower groups through the remainder, the rules of a group after the one
///   that left the remainder undecided and of the groups after it, against the remainder),
///   the function and simplification term scans (`simplify::scan::scan_term_theory`), the ceil
///   and predicate scans of the predicate simplifier (`simplify::apply_ceil_theory`,
///   `simplify::apply_predicate_theory`), the `#Top` lemmas of an operand of a term-level
///   conjunction (`simplify::matches_top_equation`), the ceil equations of the definedness
///   analysis (`definedness::ceil_theory_condition`), and the definedness decisions of an
///   operand a conditional does not evaluate (`deferred`: the one-step function selection and
///   the unconditional ceil equations);
/// - a candidate tried: every attempt at those sites whose match of the left-hand side
///   succeeded or was left undecided notes the axiom, however the attempt then ends: refuted
///   before its condition (a rewrite rule's narrowing, an undefined binding), set aside by
///   `concrete` or `symbolic`, read as unused, undecided, or decided.
///
/// A match left undecided counts, and an undecided match blocks the lower groups of its site: an
/// axiom in no set cannot change the run when it is raised, loses its `owise`, `concrete` or
/// `symbolic`, or is lowered (a lower priority, an added `owise`, `concrete` or `symbolic`),
/// whereas lowering an axiom in `offered` alone can. Each probe is one match attempt, isolated
/// from the run (`offer`). An axiom already in a set is not probed again, but one whose probe
/// failed is probed again at the next site that skips it: the probes cost at most one match per
/// candidate a site skipped, at every visit of the site while the candidate has not matched, so
/// over a run they grow with the visits times the skipped candidates. A tried candidate costs no
/// probe, except that a rewrite step under `ExecutionMode::All` skips the rules of the groups
/// below its first productive group, probed against its subject, before the fold tries them on
/// the remainder.
///
/// `conditions`, present exactly when the collection recorded conditions
/// (`collect_recording`), holds for each rule it names whose `requires` phase was entered (the
/// first recording site of `matched` above) the records of those entries, by rule id
/// ([`RuleConditions`], [`ConditionRecord`]). A record is a function of the entry's bindings and
/// its path and match conditions, so the records, like the sets, do not depend on an entry's
/// multiplicity; unlike the sets they are kept in the order the run first made them, up to the
/// collection's limit per rule, which the backend's trial order and exploration order fix.
///
/// `applied_counts`, present exactly when the collection counted (`collect_recording`), maps
/// each id of `applied` to the number of reports of it to `applied` while the collection was
/// open: its keys are `applied`, and every count is at least 1. A report is one recording site
/// of `applied` reached once, so the count of a rewrite rule is the number of successors (one
/// per right-hand-side alternative) and undefined-step entries its steps built, and that of an
/// equation the number of instances that gave a result where the backend computed one; a
/// right-hand side alternative a step began to build reports each `applied` id of its rule's
/// `discharged_by` once.
/// Unlike the sets, the counts depend on multiplicity: on how many states the run explored (so
/// a `state-set` run that skips a twin subtree counts less than the `path-set` run), on attempts
/// later rewound or discarded, which count as often as they ran, and on the backend's
/// memoization, since an evaluation the run is served from a memo reports nothing again (an
/// equation-condition verdict `simplify::ConditionMemo` serves reports none of the equations its
/// decision applied). They
/// are a deterministic function of the same inputs as the sets.
///
/// `committed`, present exactly when the collection was asked to report it
/// (`collect_recording`), holds the id of every rewrite rule a step built a successor of that
/// the run committed to: a successor whose own normalization showed it defined
/// ([`note_committed`], at its sites in `rewrite::execute`), so that it is a configuration
/// some path reached by that rule. A candidate the step rolled back (its successor normalized
/// to `\bottom`, so it denotes no configuration and its instances belong to the step's
/// undefined step or to its siblings) is in `applied` and not here, and so is an undefined-step
/// entry, a cut-point rule's proposed successor, and a successor a stop or the work budget cut
/// before its normalization finished. A successor that a state-set merge then absorbed was
/// committed (its path is real, and its continuation is the recorded state's explored
/// subtree), so on a run that every explored path ends in a leaf of, the set is the union of
/// the rewrite entries of every explored path's trace, absorbed paths included. It is a subset
/// of `applied`, does not depend on the result modality where the explored paths agree, and is
/// a deterministic function of the same inputs as the other sets.
///
/// `guards`, present exactly when the collection collected guards (`collect_recording`), holds
/// for each axiom it names with a non-empty `requires` that some site entered (a rewrite rule's
/// `requires` phase, an equation's condition evaluation, a definedness decision's one-step
/// selection: the sites of `matched` that decide a condition), or that a function scan or a
/// rewrite step gave an untried entry (an equation of the group that applied, after the one that
/// applied, whose left-hand side matches the application; a rule of the group that decides a
/// step's subject, whose left-hand side matches it: `guards`), the outcomes of its guard
/// ([`AxiomGuard`]): per node of the written `requires`, the outcomes it took on the entries
/// where it was reached; the guard outcomes of the entries; and their valuation combinations,
/// bounded. Each is a union over the run's distinct entries, so like the sets they depend on
/// neither the multiplicity nor the order of the entries, and they are a deterministic function
/// of the same inputs (`guards`).
///
/// `bindings`, present exactly when the collection collected bindings (`collect_all`), holds
/// per axiom the symbols the collection names that were the head, through injections, of a value
/// a fired instance bound to a left-hand-side variable, and the values selected template
/// binders were bound to at fired instances, capped to the least ones ([`RunBindings`]). A
/// rewrite rule's instance is fired where the run committed to its successor (as for
/// `committed`, whether or not the collection reports `committed`), a term equation's where it
/// gave a result (a site of `applied` that has its substitution). Under a collection with a depth
/// `D` above 1 it also holds, per axiom, the syntax paths of length `2..=D` its fired instances
/// touched: the sequences of named symbols along consecutive argument positions that start at a
/// position the instance inspected, built or took as an operand and lie in its left-hand side
/// or right-hand side under its substitution. Each is a union over the
/// fired instances of a function of the instance, so like the sets it depends on neither the
/// multiplicity nor the order of the instances, and it is a deterministic function of the same
/// inputs (`bindings`).
///
/// `windows`, present exactly when the run asked for windows of length up to `d`
/// (`rewrite::ExecutionOptions::collect_windows`), holds every rule window of length `1..=d` the
/// run took: each sequence of rewrite rules, by id, that some path committed to as consecutive
/// steps, a step being committed where `committed` records its rule (`windows`). The windows of
/// length 1 are `committed`; no equation is in one, and neither is a cut-point rule's proposed
/// step. Under `state-set` a merged arrival takes, besides, the windows that begin on its path and
/// end in the recorded state's subtree, so the set is that of the `path-set` run wherever the two
/// explore the same states. Like the sets it depends on neither the multiplicity nor the order
/// of the steps, and it is a deterministic function of the same inputs. Unlike them it is
/// collected by the execution itself, which carries each path's last steps, not reported from
/// the sites that apply an axiom: a collection opened elsewhere has none.
///
/// `equation_edges` holds a pair `(parent, child)` of axiom ids when, while the collection was
/// open, a report to `applied` of the equation `child` (any recording site of `applied` above
/// but a rewrite step's) was made while the backend evaluated the `requires` or the right-hand
/// side of an instance of the equation `parent` ([`EquationScope`]):
/// - the `requires` of `parent`'s instance: its condition evaluation
///   (`simplify::evaluate_equation_condition`), so `parent` is in `matched`, whether or not the
///   condition then held;
/// - the right-hand side of `parent`'s instance: the rounds of the term simplifier's lineage
///   after its root step applied `parent` (`simplify::Lineage`), which simplify that instance's
///   result, so `parent` is in `applied`. Each later equation the lineage's root step applies
///   becomes the parent of the rounds after it: its result is what they simplify.
///
/// An application with no such parent (one a rewrite rule's own phases, a state's or a
/// constraint's simplification reached directly) is no edge: no root marker is recorded. The
/// set is bounded by the pairs of equations of the definition, not by the instances a run met:
/// each pair is held once. Work done inside a collection opened within another one is work of
/// the evaluation the outer one was in: when the inner one closes, the ids reported in it with
/// no parent (`roots`) become children of the scope open in the outer one there, and the same
/// holds of a stored coverage reported again ([`replay`]).
///
/// Like `applied` it is defined by the reports made, so it can only under-observe an edge, never
/// invent one:
/// - a ground term the simplifier marked `evaluated` (no equation applies to it,
///   `term::Term::marked_evaluated`) is not simplified again where later work reads it, so the
///   edges its simplification gave stay under the parent that first produced it;
/// - an evaluation a memo or a cache serves reports nothing again. Its edges are in the set
///   when the evaluation that filled the entry reported to the collection the serve reports to
///   (edges are held once per run, so a second report adds nothing) and its parent at the serve
///   is the one at the fill. The memo of conditions (`simplify::ConditionMemo`) holds the
///   equation whose `requires` it decides in its key, under that equation's scope, so its
///   parent is the same; the refutation memo of rewrite rules (`rewrite::refutation_memo`) and
///   the sibling memo of the tie check (`simplify::scan`) serve within one run, whose rule-level
///   work has no parent, and a sibling's attempt reports nothing at all; the memo of normal
///   forms keeps and serves nothing while a collection is open; the memo of pure hooks
///   (`deferred`) holds builtin results, whose evaluation applies no equation. The value
///   recorded for an `Unspecified` application (`simplify::UnspecifiedValues`) is served under
///   whatever scope is open at the serve, which its key does not hold: the served equation
///   becomes a child of that scope ([`note_served`]) where the collection holds it applied. An
///   entry filled where its reports reached no collection the serve reports to (under
///   `suspend`, or in a nested collection whose coverage was dropped) leaves those edges
///   unobserved, as it leaves its ids out of `applied`.
///
/// The equations a ceil or predicate equation's right-hand side, an `ensures`, or a binding
/// obligation reached are reported under whatever scope was open there, never under an
/// equation whose scope had closed. The speculative attempts and isolated evaluations that report
/// to no collection (`suspend`, `isolated`, `offer`) give no edge either.
///
/// `roots`, internal to the backend and not part of a run's report, holds the ids reported to
/// `applied` with no parent equation in the collection's own work, so that a stored coverage
/// reported again under an equation's scope gives them that parent ([`replay`]).
///
/// The type is `non_exhaustive` so that further sets of the run can be added beside these.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
#[non_exhaustive]
pub struct RunCoverage {
    pub applied: BTreeSet<String>,
    pub matched: BTreeSet<String>,
    pub offered: Option<BTreeSet<String>>,
    pub conditions: Option<Vec<RuleConditions>>,
    pub applied_counts: Option<BTreeMap<String, u64>>,
    pub committed: Option<BTreeSet<String>>,
    pub guards: Option<Vec<AxiomGuard>>,
    pub bindings: Option<RunBindings>,
    pub windows: Option<BTreeSet<Vec<String>>>,
    pub equation_edges: BTreeSet<(String, String)>,
    pub tie_matched: BTreeSet<String>,
    pub definedness_trusted: BTreeSet<String>,
    /// Whether the run asked for agreement pruning's telemetry
    /// (`rewrite::ExecutionOptions::collect_prune_telemetry`): only then do `tie_matched` and
    /// `definedness_trusted` say what it relied on; otherwise they are empty and say nothing.
    pub prune_telemetry: bool,
    pub(crate) roots: BTreeSet<String>,
}

/// The ids reported to the open collection, inserted once each; `applied` also counts its
/// reports, which costs what a set's lookup does, so a collection counts whether or not its
/// caller reads the counts.
#[derive(Default)]
struct Sink {
    applied: FxHashMap<String, u64>,
    matched: FxHashSet<String>,
    offered: FxHashSet<String>,
    committed: FxHashSet<String>,
    /// The children of each parent ([`RunCoverage::equation_edges`]), by parent: a lookup by two
    /// borrowed ids, so that an edge already held allocates nothing.
    edges: FxHashMap<String, FxHashSet<String>>,
    /// Axioms matched or applied inside speculative same-priority tie checks (`note_tie`) or
    /// SMT function summaries, kept apart from `matched`/`applied`.
    tie_matched: FxHashSet<String>,
    /// Non-constructor symbols whose `total`/`functional` (`!owes_definedness` / one-value)
    /// attribute the run relied on to discharge an obligation without reducing them.
    definedness_trusted: FxHashSet<String>,
    /// The ids reported to `applied` with no parent ([`RunCoverage::roots`]).
    roots: FxHashSet<String>,
}

impl Sink {
    /// Note `id`, reported to `applied`, as a child of `parent`: an edge where there is one, a
    /// root where there is none.
    fn child(&mut self, parent: Option<&str>, id: &str) {
        match parent {
            Some(parent) => add_edge(&mut self.edges, parent, id),
            None => {
                if !self.roots.contains(id) {
                    self.roots.insert(id.to_owned());
                }
            }
        }
    }

    /// Add what `inner`, a collection opened inside this one, received, where `parent` is the
    /// equation of the scope open in this one now ([`RunCoverage::equation_edges`]).
    fn absorb(&mut self, inner: &Sink, parent: Option<&str>) {
        for id in &inner.roots {
            self.child(parent, id);
        }
        for (id, count) in &inner.applied {
            add(&mut self.applied, id, *count);
        }
        self.matched.extend(inner.matched.iter().cloned());
        self.offered.extend(inner.offered.iter().cloned());
        self.committed.extend(inner.committed.iter().cloned());
        self.tie_matched.extend(inner.tie_matched.iter().cloned());
        self.definedness_trusted
            .extend(inner.definedness_trusted.iter().cloned());
        for (parent, children) in &inner.edges {
            for child in children {
                add_edge(&mut self.edges, parent, child);
            }
        }
    }

    fn holds(&self, id: &str) -> bool {
        self.offered.contains(id) || self.matched.contains(id) || self.applied.contains_key(id)
    }

    fn into_coverage(self, offering: bool, counting: bool, committing: bool) -> RunCoverage {
        let mut matched = self.matched;
        matched.extend(self.applied.keys().cloned());
        let offered = offering.then(|| {
            let mut offered = self.offered;
            offered.extend(matched.iter().cloned());
            offered.into_iter().collect()
        });
        let applied_counts = counting.then(|| {
            self.applied
                .iter()
                .map(|(id, n)| (id.clone(), *n))
                .collect()
        });
        let committed = committing.then(|| self.committed.into_iter().collect());
        let equation_edges = self
            .edges
            .into_iter()
            .flat_map(|(parent, children)| {
                children
                    .into_iter()
                    .map(move |child| (parent.clone(), child))
            })
            .collect();
        RunCoverage {
            applied: self.applied.into_keys().collect(),
            matched: matched.into_iter().collect(),
            offered,
            conditions: None,
            applied_counts,
            committed,
            guards: None,
            bindings: None,
            windows: None,
            equation_edges,
            tie_matched: self.tie_matched.into_iter().collect(),
            definedness_trusted: self.definedness_trusted.into_iter().collect(),
            // Set by the run that asked for it, once its telemetry is known complete
            // (`rewrite::execute`).
            prune_telemetry: false,
            roots: self.roots.into_iter().collect(),
        }
    }
}

/// The equation of the innermost open scope, if any: the parent of an equation reported applied
/// now ([`RunCoverage::equation_edges`]).
fn innermost(parents: &[Option<String>]) -> Option<&str> {
    parents.last().and_then(Option::as_deref)
}

/// Add `count` reports of `id` to `counts`.
fn add(counts: &mut FxHashMap<String, u64>, id: &str, count: u64) {
    if let Some(reports) = counts.get_mut(id) {
        *reports = reports.saturating_add(count);
    } else {
        counts.insert(id.to_owned(), count);
    }
}

/// Add the edge from `parent` to `child` to `edges`, once.
fn add_edge(edges: &mut FxHashMap<String, FxHashSet<String>>, parent: &str, child: &str) {
    match edges.get_mut(parent) {
        Some(children) => {
            if !children.contains(child) {
                children.insert(child.to_owned());
            }
        }
        None => {
            edges.insert(
                parent.to_owned(),
                std::iter::once(child.to_owned()).collect(),
            );
        }
    }
}

thread_local! {
    /// Whether reports are collected now: a collection is open and no [`suspend`] is in effect.
    static OPEN: Cell<bool> = const { Cell::new(false) };
    /// Whether the run collecting now asked for agreement pruning's telemetry
    /// ([`with_prune_telemetry`]): the speculative consultations ([`RunCoverage::tie_matched`])
    /// and the definedness claims ([`RunCoverage::definedness_trusted`]) it relied on. Off, no
    /// site notes them, captures them or reads whether they were captured, so a collection that
    /// does not ask runs as one did before they existed: a verdict or value stored outside a
    /// collection is served inside it as before, and a speculative check is suspended as before.
    static PRUNE_TELEMETRY: Cell<bool> = const { Cell::new(false) };
    /// Whether, under [`with_prune_telemetry`], a collection relied on something whose telemetry
    /// was not recorded ([`note_telemetry_incomplete`]): the run's telemetry is then incomplete
    /// and it says so ([`RunCoverage::prune_telemetry`] stays false).
    static TELEMETRY_INCOMPLETE: Cell<bool> = const { Cell::new(false) };
    /// Whether speculative tie-check capture ([`collect_tie`]) is active and no [`suspend`] is in effect.
    static TIE_ACTIVE: Cell<bool> = const { Cell::new(false) };
    /// What the innermost [`collect_tie`] scope has received: `(tie_matched, definedness_trusted)`.
    static TIE_SINK: RefCell<Option<(FxHashSet<String>, FxHashSet<String>)>> =
        const { RefCell::new(None) };
    /// Whether the innermost open collection offers.
    static OFFERING: Cell<bool> = const { Cell::new(false) };
    /// Whether the innermost open collection reports committed successors.
    static COMMITTING: Cell<bool> = const { Cell::new(false) };
    /// What the innermost open collection has received.
    static SINK: RefCell<Sink> = RefCell::new(Sink::default());
    /// The equation scopes open now, innermost last ([`EquationScope`]); the innermost one's
    /// equation, if any, is the parent of an equation reported applied now
    /// ([`RunCoverage::equation_edges`]). A collection opens with a scope of no equation.
    static PARENTS: RefCell<Vec<Option<String>>> = const { RefCell::new(Vec::new()) };
    /// Whether any [`TelemetryCapture`] frame is currently active on this thread.
    static TELEMETRY_CAPTURING: Cell<bool> = const { Cell::new(false) };
    /// Active [`TelemetryCapture`] frames (`(tie_matched, definedness_trusted)`).
    static TELEMETRY_CAPTURES: RefCell<Vec<(FxHashSet<String>, FxHashSet<String>)>> =
        const { RefCell::new(Vec::new()) };
    /// Whether an append-only telemetry log (`UnspecifiedValues`) is open on this thread.
    static TELEMETRY_LOG_ACTIVE: Cell<bool> = const { Cell::new(false) };
    /// Append-only telemetry log `(depth, tie_ids, def_syms, tie_mark_water, def_mark_water)` for
    /// marker/since slicing. `*_mark_water` records the highest marker length taken so adjacent
    /// dedup never suppresses the first event after a marker boundary.
    static TELEMETRY_LOG: RefCell<TelemetryLog> =
        const { RefCell::new((0, Vec::new(), Vec::new(), 0, 0)) };
}

/// The append-only telemetry log's state: `(depth, tie_ids, def_syms, tie_mark_water,
/// def_mark_water)` (`TELEMETRY_LOG`).
type TelemetryLog = (usize, Vec<String>, Vec<String>, usize, usize);

/// Snapshot position in the append-only telemetry log (mirroring `path_facts::Marker`).
#[derive(Clone, Copy, Default)]
pub(crate) struct TelemetryMarker {
    tie_len: usize,
    def_len: usize,
    open: bool,
}

/// Opens a reference-counted scope on the append-only telemetry log (used by `UnspecifiedValues`).
pub(crate) fn telemetry_log_enter() {
    TELEMETRY_LOG.with_borrow_mut(|log| {
        log.0 += 1;
        TELEMETRY_LOG_ACTIVE.set(true);
    });
}

/// Closes a scope on the append-only telemetry log, clearing it when the outermost scope closes.
pub(crate) fn telemetry_log_leave() {
    TELEMETRY_LOG.with_borrow_mut(|log| {
        log.0 = log.0.saturating_sub(1);
        if log.0 == 0 {
            log.1.clear();
            log.2.clear();
            log.3 = 0;
            log.4 = 0;
            TELEMETRY_LOG_ACTIVE.set(false);
        }
    });
}

/// Runs `action` with the append-only telemetry log set aside (restored on unwind).
pub(crate) fn telemetry_log_aside<T>(action: impl FnOnce() -> T) -> T {
    struct Restore(bool, (usize, Vec<String>, Vec<String>, usize, usize));
    impl Drop for Restore {
        fn drop(&mut self) {
            TELEMETRY_LOG_ACTIVE.set(self.0);
            let outer = std::mem::take(&mut self.1);
            TELEMETRY_LOG.with_borrow_mut(|log| *log = outer);
        }
    }
    let outer = TELEMETRY_LOG.with_borrow_mut(std::mem::take);
    let _restore = Restore(TELEMETRY_LOG_ACTIVE.replace(false), outer);
    action()
}

/// Current position in the append-only telemetry log plus whether both coverage and the telemetry
/// log are open here (fails closed when the log has not yet been entered).
pub(crate) fn telemetry_marker() -> TelemetryMarker {
    let active = TELEMETRY_LOG_ACTIVE.get();
    let open = collecting_telemetry() && active;
    if !active {
        return TelemetryMarker {
            tie_len: 0,
            def_len: 0,
            open: false,
        };
    }
    TELEMETRY_LOG.with_borrow_mut(|log| {
        let tie_len = log.1.len();
        let def_len = log.2.len();
        log.3 = tie_len;
        log.4 = def_len;
        TelemetryMarker {
            tie_len,
            def_len,
            open,
        }
    })
}

/// Sorted, deduplicated `(coverage_open, tie_matched, definedness_trusted)` recorded since `marker`.
/// Fails closed (`coverage_open = false`) if the log or coverage was not active at marker or now.
pub(crate) fn telemetry_since(marker: TelemetryMarker) -> (bool, Vec<String>, Vec<String>) {
    if !marker.open || !TELEMETRY_LOG_ACTIVE.get() || !collecting_telemetry() {
        return (false, Vec::new(), Vec::new());
    }
    TELEMETRY_LOG.with_borrow(|log| {
        let mut tie: Vec<String> = if marker.tie_len <= log.1.len() {
            log.1[marker.tie_len..].to_vec()
        } else {
            Vec::new()
        };
        tie.sort();
        tie.dedup();
        let mut def: Vec<String> = if marker.def_len <= log.2.len() {
            log.2[marker.def_len..].to_vec()
        } else {
            Vec::new()
        };
        def.sort();
        def.dedup();
        (true, tie, def)
    })
}

/// RAII capture of `(tie_matched, definedness_trusted)` reported during a memoized computation
/// (`ConditionMemo`, `HOOK_VALUES`, `Z3Solver::typed_cache`) so subsequent cache hits replay the
/// exact axioms and definedness-trusted symbols relied on by the computation.
///
/// Zero-cost (no allocation, single `Cell<bool>` read) when no coverage collection is active.
pub(crate) struct TelemetryCapture {
    active: bool,
}

impl TelemetryCapture {
    /// Start capturing telemetry if a collection that asked for it is open
    /// ([`collecting_telemetry`]).
    #[inline]
    pub(crate) fn start() -> Self {
        if !collecting_telemetry() {
            return Self { active: false };
        }
        TELEMETRY_CAPTURES.with_borrow_mut(|stack| {
            stack.push((FxHashSet::default(), FxHashSet::default()));
        });
        TELEMETRY_CAPTURING.set(true);
        Self { active: true }
    }

    /// Close this capture frame and return `(was_active, tie_matched, definedness_trusted)`.
    /// Any enclosing capture frame receives the captured entries as well.
    pub(crate) fn finish(mut self) -> (bool, Vec<String>, Vec<String>) {
        if !self.active {
            return (false, Vec::new(), Vec::new());
        }
        self.active = false;
        let (tie, def) = TELEMETRY_CAPTURES.with_borrow_mut(|stack| {
            let popped = stack.pop().unwrap_or_default();
            if let Some((parent_tie, parent_def)) = stack.last_mut() {
                parent_tie.extend(popped.0.iter().cloned());
                parent_def.extend(popped.1.iter().cloned());
            } else {
                TELEMETRY_CAPTURING.set(false);
            }
            popped
        });
        let mut tie_ids: Vec<String> = tie.into_iter().collect();
        tie_ids.sort();
        let mut def_syms: Vec<String> = def.into_iter().collect();
        def_syms.sort();
        (true, tie_ids, def_syms)
    }
}

impl Drop for TelemetryCapture {
    fn drop(&mut self) {
        if self.active {
            self.active = false;
            TELEMETRY_CAPTURES.with_borrow_mut(|stack| {
                let popped = stack.pop();
                if let (Some((t, d)), Some((pt, pd))) = (popped, stack.last_mut()) {
                    pt.extend(t);
                    pd.extend(d);
                } else if stack.is_empty() {
                    TELEMETRY_CAPTURING.set(false);
                }
            });
        }
    }
}

#[inline]
fn capture_tie_id(id: &str) {
    if !PRUNE_TELEMETRY.get() {
        return;
    }
    if TELEMETRY_CAPTURING.get() {
        TELEMETRY_CAPTURES.with_borrow_mut(|stack| {
            if let Some((tie, _)) = stack.last_mut() {
                insert(tie, id);
            }
        });
    }
    if TELEMETRY_LOG_ACTIVE.get() {
        TELEMETRY_LOG.with_borrow_mut(|log| {
            if log.1.len() == log.3 || log.1.last().map(String::as_str) != Some(id) {
                log.1.push(id.to_owned());
            }
        });
    }
}

#[inline]
fn capture_def_sym(sym: &str) {
    if !PRUNE_TELEMETRY.get() {
        return;
    }
    if TELEMETRY_CAPTURING.get() {
        TELEMETRY_CAPTURES.with_borrow_mut(|stack| {
            if let Some((_, def)) = stack.last_mut() {
                insert(def, sym);
            }
        });
    }
    if TELEMETRY_LOG_ACTIVE.get() {
        TELEMETRY_LOG.with_borrow_mut(|log| {
            if log.2.len() == log.4 || log.2.last().map(String::as_str) != Some(sym) {
                log.2.push(sym.to_owned());
            }
        });
    }
}

/// An open scope of [`RunCoverage::equation_edges`]: while it is open, an equation reported
/// applied is a child of the scope's equation. Opened only while reports are collected; closing
/// it (dropping it, unwinding included) restores the enclosing scope. Scopes close in the reverse
/// of the order they open, as the evaluations they belong to nest. It is no larger than a flag,
/// so that a lineage of the term simplifier, part of every frame of a nested evaluation, can
/// keep one ([`Self::follow`]).
pub(crate) struct EquationScope(());

impl EquationScope {
    /// Open a scope of the equation `id`, the work that evaluates the `requires` or the
    /// right-hand side of one of its instances; `None` where no collection is open.
    pub(crate) fn open(id: &str) -> Option<Self> {
        Self::push(OPEN.get().then(|| Some(id.to_owned())))
    }

    /// Open a scope of no equation: work whose reports have no parent.
    fn root() -> Self {
        Self::push(Some(None)).expect("pushed")
    }

    fn push(parent: Option<Option<String>>) -> Option<Self> {
        let parent = parent?;
        PARENTS.with_borrow_mut(|parents| parents.push(parent));
        Some(Self(()))
    }

    /// Make `id` the equation of `scope`, a lineage's scope, opening it if it is not open: the
    /// lineage's root step applied `id`, so the rounds after it simplify its result. Nothing
    /// where no collection is open.
    pub(crate) fn follow(scope: &mut Option<Self>, id: &str) {
        if !OPEN.get() {
            return;
        }
        match scope {
            Some(_) => PARENTS.with_borrow_mut(|parents| {
                let top = parents.last_mut().expect("an open scope is on the stack");
                if top.as_deref() != Some(id) {
                    *top = Some(id.to_owned());
                }
            }),
            None => *scope = Self::open(id),
        }
    }
}

impl Drop for EquationScope {
    fn drop(&mut self) {
        PARENTS.with_borrow_mut(|parents| {
            parents.pop();
        });
    }
}

/// Run `action` with a collection open and return what it reported.
///
/// A collection opened inside another one also feeds the outer one when it closes. The flag and
/// the outer collection's contents are restored when `action` unwinds, and then nothing it
/// reported reaches the outer collection.
pub(crate) fn collect<T>(action: impl FnOnce() -> T) -> (T, RunCoverage) {
    collect_offering(false, action)
}

/// [`collect`], with the offered level collected when `offering` holds
/// ([`RunCoverage::offered`]). A collection opened inside does not offer unless it asks, and its
/// offered ids feed this one when it closes.
pub(crate) fn collect_offering<T>(offering: bool, action: impl FnOnce() -> T) -> (T, RunCoverage) {
    collect_recording(offering, false, false, None, None, action)
}

/// [`collect_offering`], with the reports to `applied` counted when `counting` holds
/// ([`RunCoverage::applied_counts`]), the committed successors reported when `committing` holds
/// ([`RunCoverage::committed`]), and the condition entries of the rules `conditions` names
/// recorded when it is given ([`RunCoverage::conditions`]), and the guard outcomes of the axioms
/// `guards` names collected when it is given ([`RunCoverage::guards`]). A collection opened
/// inside records no conditions and collects no guards unless it asks, and its records and
/// guards stay its own; its counts and committed ids are added to this one's when it closes.
pub(crate) fn collect_recording<T>(
    offering: bool,
    counting: bool,
    committing: bool,
    conditions: Option<ConditionCollection>,
    guards: Option<GuardCollection>,
    action: impl FnOnce() -> T,
) -> (T, RunCoverage) {
    collect_all(
        offering, counting, committing, conditions, guards, None, action,
    )
}

/// [`collect_recording`], with the bindings of fired instances collected when `bindings` is
/// given ([`RunCoverage::bindings`]). A collection opened inside collects no bindings unless it
/// asks, and its bindings stay its own.
pub(crate) fn collect_all<T>(
    offering: bool,
    counting: bool,
    committing: bool,
    conditions: Option<ConditionCollection>,
    guards: Option<GuardCollection>,
    bindings: Option<BindingCollection>,
    action: impl FnOnce() -> T,
) -> (T, RunCoverage) {
    /// The inner sinks a closed collection hands back.
    type Inner = (
        Sink,
        Option<conditions::Sink>,
        Option<guards::Sink>,
        Option<bindings::Sink>,
    );
    /// Restores the flags and the outer sinks on every exit, and hands the inner ones back.
    struct Restore {
        was_open: bool,
        was_tie: bool,
        was_offering: bool,
        was_committing: bool,
        outer: Option<Sink>,
        outer_conditions: Option<Option<conditions::Sink>>,
        outer_guards: Option<Option<guards::Sink>>,
        outer_bindings: Option<Option<bindings::Sink>>,
    }
    impl Restore {
        fn close(mut self) -> Inner {
            let outer = self.outer.take().unwrap_or_default();
            let inner = SINK.replace(outer);
            if self.was_open {
                // The collection's root scope is closed: the innermost scope is the outer work's.
                PARENTS.with_borrow(|parents| {
                    SINK.with_borrow_mut(|sink| sink.absorb(&inner, innermost(parents)));
                });
            } else if self.was_tie {
                TIE_SINK.with_borrow_mut(|tie| {
                    if let Some((tie_matched, def_trusted)) = tie.as_mut() {
                        tie_matched.extend(inner.applied.keys().cloned());
                        tie_matched.extend(inner.matched.iter().cloned());
                        tie_matched.extend(inner.tie_matched.iter().cloned());
                        def_trusted.extend(inner.definedness_trusted.iter().cloned());
                    }
                });
            }
            let inner_conditions = conditions::replace(self.outer_conditions.take().flatten());
            let inner_guards = guards::replace(self.outer_guards.take().flatten());
            let inner_bindings = bindings::replace(self.outer_bindings.take().flatten());
            (inner, inner_conditions, inner_guards, inner_bindings)
        }
    }
    impl Drop for Restore {
        fn drop(&mut self) {
            OPEN.set(self.was_open);
            TIE_ACTIVE.set(self.was_tie);
            OFFERING.set(self.was_offering);
            COMMITTING.set(self.was_committing);
            if let Some(outer) = self.outer.take() {
                // Unwinding: the inner reports are dropped with the action.
                SINK.set(outer);
            }
            if let Some(outer) = self.outer_conditions.take() {
                conditions::replace(outer);
            }
            if let Some(outer) = self.outer_guards.take() {
                guards::replace(outer);
            }
            if let Some(outer) = self.outer_bindings.take() {
                bindings::replace(outer);
            }
        }
    }

    let restore = Restore {
        was_open: OPEN.replace(true),
        was_tie: TIE_ACTIVE.replace(false),
        was_offering: OFFERING.replace(offering),
        was_committing: COMMITTING.replace(committing),
        outer: Some(SINK.take()),
        outer_conditions: Some(conditions::replace(conditions.map(conditions::Sink::new))),
        outer_guards: Some(guards::replace(guards.map(guards::Sink::new))),
        outer_bindings: Some(bindings::replace(bindings.map(bindings::Sink::new))),
    };
    // What the collection receives has no parent unless its own work opens a scope; closed
    // before `restore`, on every exit.
    let root = EquationScope::root();
    let result = action();
    drop(root);
    let (inner, inner_conditions, inner_guards, inner_bindings) = restore.close();
    let mut coverage = inner.into_coverage(offering, counting, committing);
    coverage.conditions = inner_conditions.map(conditions::Sink::finish);
    coverage.guards = inner_guards.map(guards::Sink::finish);
    coverage.bindings = inner_bindings.map(bindings::Sink::finish);
    (result, coverage)
}

/// Report every set of `coverage`, a coverage collected earlier and stored (such as a rule's
/// load-time discharge, `ComputedRuleAttributes::discharged_by`), to the open collection, each
/// id to the set it was collected in, once: a replay counts one report of each `applied` id,
/// whatever its stored count.
pub(crate) fn replay(coverage: &RunCoverage) {
    let RunCoverage {
        applied,
        matched,
        offered,
        conditions: _,
        applied_counts: _,
        committed: _,
        guards: _,
        bindings: _,
        windows: _,
        equation_edges,
        tie_matched,
        definedness_trusted,
        prune_telemetry: _,
        roots,
    } = coverage;
    // The stored edges are the evaluation's own; the ids it reported with no parent are the
    // work it is replayed into, children of the scope open here (`RunCoverage::roots`).
    if OPEN.get() {
        PARENTS.with_borrow(|parents| {
            SINK.with_borrow_mut(|sink| {
                for id in applied {
                    add(&mut sink.applied, id, 1);
                }
                for (parent, child) in equation_edges {
                    add_edge(&mut sink.edges, parent, child);
                }
                let parent = innermost(parents);
                for id in roots {
                    sink.child(parent, id);
                }
                if PRUNE_TELEMETRY.get() {
                    for id in tie_matched {
                        insert(&mut sink.tie_matched, id);
                    }
                    for sym in definedness_trusted {
                        insert(&mut sink.definedness_trusted, sym);
                    }
                }
            });
        });
        if TELEMETRY_CAPTURING.get() || TELEMETRY_LOG_ACTIVE.get() {
            for id in applied.iter().chain(matched).chain(tie_matched) {
                capture_tie_id(id);
            }
            for sym in definedness_trusted {
                capture_def_sym(sym);
            }
        }
    } else if TIE_ACTIVE.get() {
        TIE_SINK.with_borrow_mut(|tie| {
            if let Some((tie_set, def_set)) = tie.as_mut() {
                for id in applied.iter().chain(matched).chain(tie_matched) {
                    insert(tie_set, id);
                }
                for sym in definedness_trusted {
                    insert(def_set, sym);
                }
            }
        });
        if TELEMETRY_CAPTURING.get() || TELEMETRY_LOG_ACTIVE.get() {
            for id in applied.iter().chain(matched).chain(tie_matched) {
                capture_tie_id(id);
            }
            for sym in definedness_trusted {
                capture_def_sym(sym);
            }
        }
    }
    for id in matched {
        note_matched(id);
    }
    for id in offered.iter().flatten() {
        note_offered(id);
    }
}

/// Run `action` with no report collected: caller code that runs inside an execution, such as
/// the legacy effect observer, is not part of the run. Both normal and tie-check collection flags
/// are cleared and restored afterwards, also when `action` unwinds.
pub(crate) fn suspend<T>(action: impl FnOnce() -> T) -> T {
    struct Restore(
        bool,
        bool,
        bool,
        Vec<(FxHashSet<String>, FxHashSet<String>)>,
    );
    impl Drop for Restore {
        fn drop(&mut self) {
            OPEN.set(self.0);
            TIE_ACTIVE.set(self.1);
            TELEMETRY_CAPTURING.set(self.2);
            let outer = std::mem::take(&mut self.3);
            TELEMETRY_CAPTURES.with(|stack| {
                *stack.borrow_mut() = outer;
            });
        }
    }
    let outer_captures = TELEMETRY_CAPTURES.with(|stack| std::mem::take(&mut *stack.borrow_mut()));
    let _restore = Restore(
        OPEN.replace(false),
        TIE_ACTIVE.replace(false),
        TELEMETRY_CAPTURING.replace(false),
        outer_captures,
    );
    telemetry_log_aside(action)
}

/// Run `action` as a speculative same-priority tie check (`note_tie`): normal coverage sets
/// (`applied`, `matched`, `offered`, `committed`, `guards`, `conditions`, `bindings`,
/// `equation_edges`) are suspended, while any axioms matched/applied and any symbols whose
/// definedness was trusted inside `action` are captured into `RunCoverage::tie_matched` and
/// `RunCoverage::definedness_trusted` (and returned sorted for `SiblingMemo` replay).
/// When neither normal nor tie collection is open (e.g., inside an outer [`suspend`]), this
/// simply runs `action` without collecting anything.
pub(crate) fn collect_tie<T>(action: impl FnOnce() -> T) -> (T, Vec<String>, Vec<String>) {
    // Without telemetry the check is suspended, as every site of it was before telemetry
    // existed: nothing it reports reaches the collection.
    if !collecting_telemetry() {
        return (suspend(action), Vec::new(), Vec::new());
    }
    struct Restore {
        was_open: bool,
        was_tie: bool,
        outer: Option<Option<(FxHashSet<String>, FxHashSet<String>)>>,
    }
    impl Restore {
        fn close(mut self) -> (Vec<String>, Vec<String>) {
            let outer = self.outer.take().flatten();
            let inner = TIE_SINK.replace(outer).unwrap_or_default();
            if self.was_tie {
                TIE_SINK.with_borrow_mut(|tie| {
                    if let Some((outer_tie, outer_def)) = tie.as_mut() {
                        outer_tie.extend(inner.0.iter().cloned());
                        outer_def.extend(inner.1.iter().cloned());
                    }
                });
            } else if self.was_open {
                SINK.with_borrow_mut(|sink| {
                    sink.tie_matched.extend(inner.0.iter().cloned());
                    sink.definedness_trusted.extend(inner.1.iter().cloned());
                });
            }
            let mut tie_ids: Vec<String> = inner.0.into_iter().collect();
            tie_ids.sort();
            let mut def_syms: Vec<String> = inner.1.into_iter().collect();
            def_syms.sort();
            (tie_ids, def_syms)
        }
    }
    impl Drop for Restore {
        fn drop(&mut self) {
            OPEN.set(self.was_open);
            TIE_ACTIVE.set(self.was_tie);
            if let Some(outer) = self.outer.take() {
                TIE_SINK.set(outer);
            }
        }
    }
    let restore = Restore {
        was_open: OPEN.replace(false),
        was_tie: TIE_ACTIVE.replace(true),
        outer: Some(TIE_SINK.replace(Some((FxHashSet::default(), FxHashSet::default())))),
    };
    let result = action();
    let (tie_ids, def_syms) = restore.close();
    (result, tie_ids, def_syms)
}

/// Whether either normal coverage collection or speculative tie-check capture is currently open.
/// A tie-check capture opens only under [`with_prune_telemetry`], so without it this is whether a
/// collection is open.
#[inline]
pub(crate) fn collecting_any() -> bool {
    OPEN.get() || TIE_ACTIVE.get()
}

/// Whether a collection that asked for agreement pruning's telemetry is open
/// ([`with_prune_telemetry`]): the one condition under which a site notes, captures or replays
/// [`RunCoverage::tie_matched`] and [`RunCoverage::definedness_trusted`], and under which a
/// stored verdict or value that recorded none is not served (it could not replay them).
#[inline]
pub(crate) fn collecting_telemetry() -> bool {
    PRUNE_TELEMETRY.get() && collecting_any()
}

/// Run `action` with agreement pruning's telemetry asked for (`on`) or not, restoring the
/// setting afterwards, also when `action` unwinds. A run asks for it around its collection
/// (`rewrite::ExecutionOptions::collect_prune_telemetry`), and nested collections inherit it; a
/// solver built under it records its prelude's telemetry (`smt::Z3Solver`). The scope starts
/// with nothing noted incomplete ([`telemetry_complete`]).
pub fn with_prune_telemetry<T>(on: bool, action: impl FnOnce() -> T) -> T {
    struct Restore(bool, bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            PRUNE_TELEMETRY.set(self.0);
            TELEMETRY_INCOMPLETE.set(self.1);
        }
    }
    let _restore = Restore(
        PRUNE_TELEMETRY.replace(on),
        TELEMETRY_INCOMPLETE.replace(false),
    );
    action()
}

/// Whether agreement pruning's telemetry is asked for here ([`with_prune_telemetry`]), whether
/// or not a collection is open.
#[inline]
pub(crate) fn prune_telemetry_asked() -> bool {
    PRUNE_TELEMETRY.get()
}

/// Report that the open collection relied on something whose telemetry was not recorded (a
/// solver whose prelude was built without it): the telemetry of the innermost
/// [`with_prune_telemetry`] scope is incomplete, so no prune may rest on it.
pub(crate) fn note_telemetry_incomplete() {
    if collecting_telemetry() {
        TELEMETRY_INCOMPLETE.set(true);
    }
}

/// Whether nothing in the innermost [`with_prune_telemetry`] scope was reported incomplete so
/// far ([`note_telemetry_incomplete`]).
pub(crate) fn telemetry_complete() -> bool {
    !TELEMETRY_INCOMPLETE.get()
}

/// Report that an axiom `id` was consulted speculatively (e.g. `note_tie` replay or SMT summary).
#[inline]
pub(crate) fn note_tie_matched(id: &str) {
    if !PRUNE_TELEMETRY.get() {
        return;
    }
    if TIE_ACTIVE.get() {
        TIE_SINK.with_borrow_mut(|tie| {
            if let Some((set, _)) = tie.as_mut() {
                insert(set, id);
            }
        });
        capture_tie_id(id);
    } else if OPEN.get() {
        SINK.with_borrow_mut(|sink| insert(&mut sink.tie_matched, id));
        capture_tie_id(id);
    }
}

/// Replay a batch of `tie_matched` axiom ids into the active coverage or tie-check sink.
pub(crate) fn note_tie_matched_many(ids: &[String]) {
    if ids.is_empty() || !PRUNE_TELEMETRY.get() {
        return;
    }
    if TIE_ACTIVE.get() {
        TIE_SINK.with_borrow_mut(|tie| {
            if let Some((set, _)) = tie.as_mut() {
                for id in ids {
                    insert(set, id);
                }
            }
        });
        if TELEMETRY_CAPTURING.get() || TELEMETRY_LOG_ACTIVE.get() {
            for id in ids {
                capture_tie_id(id);
            }
        }
    } else if OPEN.get() {
        SINK.with_borrow_mut(|sink| {
            for id in ids {
                insert(&mut sink.tie_matched, id);
            }
        });
        if TELEMETRY_CAPTURING.get() || TELEMETRY_LOG_ACTIVE.get() {
            for id in ids {
                capture_tie_id(id);
            }
        }
    }
}

/// Report that the run relied on the `total`/`functional` (`!owes_definedness` / one-value)
/// claim of the non-constructor symbol `symbol`.
#[inline]
pub(crate) fn note_definedness_trusted(symbol: &str) {
    if !PRUNE_TELEMETRY.get() {
        return;
    }
    if TIE_ACTIVE.get() {
        TIE_SINK.with_borrow_mut(|tie| {
            if let Some((_, set)) = tie.as_mut() {
                insert(set, symbol);
            }
        });
        capture_def_sym(symbol);
    } else if OPEN.get() {
        SINK.with_borrow_mut(|sink| insert(&mut sink.definedness_trusted, symbol));
        capture_def_sym(symbol);
    }
}

/// Replay a batch of `definedness_trusted` symbol names into the active coverage or tie-check sink.
pub(crate) fn note_definedness_trusted_many(symbols: &[String]) {
    if symbols.is_empty() || !PRUNE_TELEMETRY.get() {
        return;
    }
    if TIE_ACTIVE.get() {
        TIE_SINK.with_borrow_mut(|tie| {
            if let Some((_, set)) = tie.as_mut() {
                for sym in symbols {
                    insert(set, sym);
                }
            }
        });
        if TELEMETRY_CAPTURING.get() || TELEMETRY_LOG_ACTIVE.get() {
            for sym in symbols {
                capture_def_sym(sym);
            }
        }
    } else if OPEN.get() {
        SINK.with_borrow_mut(|sink| {
            for sym in symbols {
                insert(&mut sink.definedness_trusted, sym);
            }
        });
        if TELEMETRY_CAPTURING.get() || TELEMETRY_LOG_ACTIVE.get() {
            for sym in symbols {
                capture_def_sym(sym);
            }
        }
    }
}

/// Report that an instance of the axiom `id` was used ([`RunCoverage::applied`]), once more
/// ([`RunCoverage::applied_counts`]), as a child of the innermost open equation scope's
/// equation, if any ([`RunCoverage::equation_edges`]).
#[inline]
pub(crate) fn note_applied(id: &str) {
    if OPEN.get() {
        PARENTS.with_borrow(|parents| {
            SINK.with_borrow_mut(|sink| {
                add(&mut sink.applied, id, 1);
                sink.child(innermost(parents), id);
            });
        });
        capture_tie_id(id);
    } else if TIE_ACTIVE.get() {
        TIE_SINK.with_borrow_mut(|tie| {
            if let Some((set, _)) = tie.as_mut() {
                insert(set, id);
            }
        });
        capture_tie_id(id);
    }
}

/// Report that a stored evaluation, whose top-level application was an instance of the
/// equation `id`, is served here: `id` becomes a child of the innermost open scope's equation,
/// as an evaluation done anew here would make it ([`RunCoverage::equation_edges`]). Only where
/// the collection already holds `id` applied, so that no edge names a child the collection does
/// not hold; `applied` and its counts are left as they are.
pub(crate) fn note_served(id: &str) {
    if OPEN.get() {
        PARENTS.with_borrow(|parents| {
            SINK.with_borrow_mut(|sink| {
                if sink.applied.contains_key(id) {
                    sink.child(innermost(parents), id);
                }
            });
        });
    }
}

/// Whether an open collection reports committed successors and no [`suspend`] is in effect:
/// only then does a site look up the rule to report ([`note_committed`]), so a run that does not
/// ask pays one flag read per normalized successor.
#[inline]
pub(crate) fn committing() -> bool {
    OPEN.get() && COMMITTING.get()
}

/// Report that the run committed to a successor of the rewrite rule `id`: its own
/// normalization showed it defined ([`RunCoverage::committed`]); nothing unless
/// [`committing`]. One set lookup, and an insert the first time.
#[inline]
pub(crate) fn note_committed(id: &str) {
    if committing() {
        SINK.with_borrow_mut(|sink| insert(&mut sink.committed, id));
    }
}

/// Whether the open collection collects bindings and no [`suspend`] is in effect: only then
/// does a fired instance's site read its substitution ([`read_bindings`], [`note_fired`]), so a
/// run that does not ask pays one flag read per fired instance.
#[inline]
pub(crate) fn records_bindings() -> bool {
    OPEN.get() && bindings::recording()
}

/// What an instance of `rule` bound under `substitution`, the bindings its match produced, that
/// the open collection records (`bindings`): the named heads of its operands, the values of
/// its selected binders, and, for a rule with several alternatives, the one it took (its
/// left-hand side's, and `rhs`, the right-hand side alternative a rewrite step built, `None`
/// for one that is no disjunction and for an equation); `None` when it records none, or when
/// the collection collects no bindings. A rewrite step reads it where it builds a successor and records it where the run
/// commits to it ([`note_bindings`]). Out of line, so that the site's frame holds only the
/// returned reading, boxed (`simplify`'s `tests::recursion_stack`).
#[inline(never)]
pub(crate) fn read_bindings(
    definition: &crate::definition::BackendDefinition,
    rule: &crate::rule::RewriteRule,
    rhs: Option<usize>,
    substitution: &crate::substitution::Substitution,
) -> Option<Box<Fired>> {
    if !records_bindings() {
        return None;
    }
    bindings::read(definition, rule, rhs, substitution).map(Box::new)
}

/// Record `fired`, read from an instance of the axiom `axiom` ([`read_bindings`]), which fired
/// now; nothing unless [`records_bindings`].
#[inline]
pub(crate) fn note_bindings(axiom: &str, fired: &Fired) {
    if records_bindings() {
        bindings::note(axiom, fired);
    }
}

/// Record what an instance of `rule` bound under `substitution`, an instance that gave a result
/// now ([`read_bindings`], [`note_bindings`]); one flag read unless [`records_bindings`].
#[inline]
pub(crate) fn note_fired(
    definition: &crate::definition::BackendDefinition,
    rule: &crate::rule::RewriteRule,
    substitution: &crate::substitution::Substitution,
) {
    if records_bindings()
        && let Some(fired) = read_bindings(definition, rule, None, substitution)
    {
        bindings::note(&rule.attributes.unique_id, &fired);
    }
}

/// Whether the open collection records condition entries or collects guards and no
/// [`suspend`] is in effect: P11 of a rule attempt then calls [`enter_rule_condition`], and P11
/// and P12 report the attempt's verdict ([`rule_condition_verdict`]).
#[inline]
pub(crate) fn records_conditions() -> bool {
    OPEN.get() && (conditions::recording() || guards::recording())
}

/// Record the entry of `rule`'s `requires` under `substitution`, the match's bindings, with the
/// path and match conditions `knowledge`: a condition record when the open collection names the
/// rule for records (`conditions`), and the entry's guard outcomes when it names it for guards
/// (`guards`) and the step has not set the attempt's guard entry aside to make it itself
/// (`guards::rule_entry_aside`), from one evaluation where both ask under the same caps. P11 of
/// a rule attempt calls it where it notes the rule matched, after [`records_conditions`]; the
/// attempt then reports its verdict with the returned handle ([`rule_condition_verdict`]).
#[inline(never)]
pub(crate) fn enter_rule_condition(
    definition: &crate::definition::BackendDefinition,
    rule: &crate::rule::RewriteRule,
    substitution: &crate::substitution::Substitution,
    knowledge: &[crate::rule::Predicate],
    options: crate::simplify::SimplificationOptions,
) -> Option<GuardHandle> {
    let shared = if conditions::recording() {
        conditions::record(definition, rule, substitution, knowledge, options)
    } else {
        None
    };
    if guards::recording() && !guards::rule_entry_set_aside() {
        guards::enter(
            definition,
            &rule.attributes,
            rule.requires.conjuncts(),
            substitution,
            knowledge,
            options,
            shared,
        )
    } else {
        None
    }
}

/// Report what a rule attempt decided about its `requires` to the condition record of its entry
/// and to its guard entry `handle`.
#[inline(never)]
pub(crate) fn rule_condition_verdict(handle: Option<GuardHandle>, decided: Decided) {
    if conditions::recording() {
        conditions::verdict(decided.verdict());
    }
    if let Some(handle) = handle {
        guards::verdict(handle, decided);
    }
}

/// Whether the open collection collects guards and no [`suspend`] is in effect: an equation's
/// condition site then calls [`enter_equation_condition`].
#[inline]
pub(crate) fn records_guards() -> bool {
    OPEN.get() && guards::recording()
}

/// Fold the entry of an equation's written `requires` under `substitution` with the path
/// conditions `knowledge` and the conditions its match holds under, `match_conditions` (the
/// equalities of the subject's variables a set-aside instance matches under), when the open
/// collection names the equation for guards (`guards`). Out of line, so that the site's frame,
/// which a recursion through an equation's `requires` passes through once per level, holds only
/// the returned handle (`simplify`'s `tests::recursion_stack`).
#[inline(never)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn enter_equation_condition(
    definition: &crate::definition::BackendDefinition,
    attributes: &crate::rule::RuleAttributes,
    requires: &[crate::rule::Predicate],
    substitution: &crate::substitution::Substitution,
    knowledge: &[crate::rule::Predicate],
    match_conditions: &[crate::rule::Predicate],
    options: crate::simplify::SimplificationOptions,
) -> Option<GuardHandle> {
    if match_conditions.is_empty() {
        return guards::enter(
            definition,
            attributes,
            requires,
            substitution,
            knowledge,
            options,
            None,
        );
    }
    let mut known = knowledge.to_vec();
    known.extend(match_conditions.iter().cloned());
    guards::enter(
        definition,
        attributes,
        requires,
        substitution,
        &known,
        options,
        None,
    )
}

/// Report what an equation's condition site decided to its guard entry `handle`; nothing
/// without one.
#[inline]
pub(crate) fn guard_verdict(handle: Option<GuardHandle>, decided: Decided) {
    if let Some(handle) = handle {
        guards::verdict(handle, decided);
    }
}

/// Run `evaluation`, work done only to describe the run to its caller (a condition record), so
/// that it changes nothing in the run, and say whether it read a value the definition leaves
/// open.
///
/// As an [`offer`] probe is, it is isolated: it reports to no coverage set, counts no work,
/// emits no diagnostic and leaves the emission positions as they were, notes no path fact into
/// the run, and leaves the counter of renamed-apart names as it was. Besides, it fills none of
/// the memos the run is later served from: the results of pure hooks
/// (`deferred::hook_values_aside`), the records of `Unspecified` evaluations
/// (`simplify::unspecified_values_aside`), the equation-condition verdicts
/// (`simplify::condition_memo_aside`) and the recorded normal forms
/// (`simplify::normal_forms::aside`) are set aside, so a later evaluation of the run
/// computes, emits and notes what it would without this one; and a stop for lack of native stack
/// inside it is counted by no scope (`stop::uncounted_stack_stops`). It takes nothing from the
/// run's `FreshCounter`, which it is not given, and no solver. A stop of its own simplifications
/// is dismissed inside it by its caller (`Stop::forgo_refinement`), which reports what it did not
/// finish as such: a cancellation stays raised and stops the run at its next poll, and a lack of
/// stack or a spent budget is the evaluation's own. It runs off the run's clock
/// (`stop::off_the_clock`): the step deadline does not stop it and is moved later by the time it
/// takes, and a step's moving-average measurement leaves that time out, so the run meets its
/// deadline at the same point of its own work; its own work is bounded by `polls` polls instead,
/// a function of the work alone.
pub(crate) fn isolated<T>(polls: u64, evaluation: impl FnOnce() -> T) -> (T, bool) {
    isolate(|| crate::stop::off_the_clock(polls, evaluation).0)
}

/// [`isolated`], but on the run's count of polls (`stop::off_the_clock_counted`): work the run
/// does to decide something of its own, which must change nothing else in it but whose cost is
/// the run's. Its polls count in the run, so the run's bound of polls stops it and is spent by
/// it; `polls` bounds it besides, as [`isolated`]'s budget does. It is off the run's clock
/// as [`isolated`] is, so the clock does not decide what it finds.
pub(crate) fn isolated_counted<T>(polls: u64, evaluation: impl FnOnce() -> T) -> (T, bool) {
    isolate_counted(|| crate::stop::off_the_clock_counted(polls, evaluation).0)
}

/// [`isolated`], but on the run's clock and with no budget of polls of its own: work done for the
/// caller that the request's time bounds still bound (the state matcher, `rewrite::state_match`).
/// It is off the run's count of polls all the same, so the run's bound of polls does not bound
/// it.
/// A passed step deadline stops it as it stops the step, and the time it takes counts in the
/// step's measurement; a stop of its own is dismissed inside it, and a step deadline stays passed,
/// so the step's next poll publishes it.
pub(crate) fn isolated_on_the_clock<T>(evaluation: impl FnOnce() -> T) -> (T, bool) {
    isolate(evaluation)
}

/// The isolation of [`isolated`] and [`isolated_on_the_clock`] around `evaluation`. Both are
/// off the run's count of polls (`stop::off_the_run_count`), so the run counts the same polls,
/// and its bound of polls stops it at the same point, with or without the work.
fn isolate<T>(evaluation: impl FnOnce() -> T) -> (T, bool) {
    crate::stop::off_the_run_count(|| isolate_counted(evaluation))
}

fn isolate_counted<T>(evaluation: impl FnOnce() -> T) -> (T, bool) {
    suspend(|| {
        measure::without_counting(|| {
            crate::diagnostic::discarded(|| {
                crate::path_facts::discarded(|| {
                    let (value, facts) = crate::path_facts::collect(|| {
                        crate::rule::with_apart_names_restored(|| {
                            crate::deferred::hook_values_aside(|| {
                                crate::simplify::unspecified_values_aside(|| {
                                    crate::simplify::condition_memo_aside(|| {
                                        crate::simplify::normal_forms::aside(|| {
                                            crate::stop::uncounted_stack_stops(evaluation)
                                        })
                                    })
                                })
                            })
                        })
                    });
                    let read_chosen = facts.all().iter().any(|fact| fact.chosen_value().is_some());
                    (value, read_chosen)
                })
            })
        })
    })
}

/// Report that the backend began deciding the condition of a matched instance of the axiom `id`
/// ([`RunCoverage::matched`]).
#[inline]
pub(crate) fn note_matched(id: &str) {
    if OPEN.get() {
        SINK.with_borrow_mut(|sink| insert(&mut sink.matched, id));
        capture_tie_id(id);
    } else if TIE_ACTIVE.get() {
        TIE_SINK.with_borrow_mut(|tie| {
            if let Some((set, _)) = tie.as_mut() {
                insert(set, id);
            }
        });
        capture_tie_id(id);
    }
}

fn insert(set: &mut FxHashSet<String>, id: &str) {
    if !set.contains(id) {
        set.insert(id.to_owned());
    }
}

/// Whether an offering collection is open and no [`suspend`] is in effect: the sites that offer
/// do their probes' work only then.
#[inline]
pub(crate) fn offering() -> bool {
    OPEN.get() && OFFERING.get()
}

/// Report that the left-hand side of the axiom `id` matched the subject of a selection site
/// that did not decide its condition ([`RunCoverage::offered`]); nothing unless [`offering`].
#[inline]
pub(crate) fn note_offered(id: &str) {
    if offering() {
        SINK.with_borrow_mut(|sink| insert(&mut sink.offered, id));
    }
}

/// An axiom a selection site selects as a candidate for a subject, by its coverage id.
pub(crate) trait Candidate {
    /// The id the coverage sets hold for the axiom (`UNIQUE_ID`).
    fn coverage_id(&self) -> &str;
}

impl Candidate for crate::rule::RewriteRule {
    fn coverage_id(&self) -> &str {
        &self.attributes.unique_id
    }
}

impl Candidate for crate::rule::PredicateRewriteRule {
    fn coverage_id(&self) -> &str {
        &self.attributes.unique_id
    }
}

/// The candidates one selection site selected for one subject, by priority group in trial
/// order, which the site takes from here as it tries them. However the site ends (it returns at
/// a group that applied or blocked, it gives up, or an error or stop propagates), every candidate
/// it never took is offered ([`offer`]), matched against the subject by `probe`. Every site that
/// selects by priority group and can stop before trying every candidate takes its candidates
/// from a `Selection`, so that no exit of it leaves a candidate unoffered.
///
/// `groups` are the selected groups, each with its priority, in the order the site tries them.
/// `candidate` says which axioms of a group are this site's candidates (a site may use only some
/// of the axioms selection offers, such as the unconditional ceil equations): only those are
/// taken and only those are offered.
///
/// The site takes the groups in order ([`Self::groups`]) and each group's candidates in order,
/// and takes a later group only once the earlier one is exhausted; it may stop anywhere. A
/// candidate is taken when its group yields it. A site that then ends without trying it gives it
/// back ([`Self::give_back`]).
///
/// Unless the run collects the offered level nothing is probed: taking a candidate writes its
/// position, and the end of the selection reads the thread's flag.
pub(crate) struct Selection<'a, R, G, P>
where
    R: Candidate + 'a,
    G: Iterator<Item = (u64, &'a [Arc<R>])> + Clone,
    P: FnMut(&R) -> bool,
{
    groups: G,
    candidate: fn(&R) -> bool,
    /// The position of a group and the index in it of the first candidate not taken: every
    /// candidate before it was taken.
    taken: Cell<(usize, usize)>,
    probe: P,
}

impl<'a, R, G, P> Selection<'a, R, G, P>
where
    R: Candidate + 'a,
    G: Iterator<Item = (u64, &'a [Arc<R>])> + Clone,
    P: FnMut(&R) -> bool,
{
    pub(crate) fn new(groups: G, candidate: fn(&R) -> bool, probe: P) -> Self {
        Self {
            groups,
            candidate,
            taken: Cell::new((0, 0)),
            probe,
        }
    }

    /// The groups in order, each with its priority and its candidates, which it yields in order.
    pub(crate) fn groups(&self) -> impl Iterator<Item = (u64, Group<'_, 'a, R>)> + '_ {
        self.groups
            .clone()
            .enumerate()
            .map(move |(position, (priority, rules))| {
                debug_assert_eq!(
                    self.taken.get(),
                    (position, 0),
                    "a selection site takes a group only after exhausting the one before"
                );
                (
                    priority,
                    Group {
                        taken: &self.taken,
                        candidate: self.candidate,
                        position,
                        rules: rules.iter().enumerate(),
                    },
                )
            })
    }

    /// The candidate taken last was not tried: it is offered with the candidates not taken.
    pub(crate) fn give_back(&self) {
        let (position, index) = self.taken.get();
        debug_assert!(index > 0, "a candidate of this group was taken");
        self.taken.set((position, index.saturating_sub(1)));
    }
}

impl<'a, R, G, P> Drop for Selection<'a, R, G, P>
where
    R: Candidate + 'a,
    G: Iterator<Item = (u64, &'a [Arc<R>])> + Clone,
    P: FnMut(&R) -> bool,
{
    fn drop(&mut self) {
        if !offering() || std::thread::panicking() {
            return;
        }
        self.offer_untaken();
    }
}

impl<'a, R, G, P> Selection<'a, R, G, P>
where
    R: Candidate + 'a,
    G: Iterator<Item = (u64, &'a [Arc<R>])> + Clone,
    P: FnMut(&R) -> bool,
{
    /// Offer every candidate not taken ([`Selection`]). Out of line, so that the probe's work is
    /// no part of the frame of a selection site, which the simplifier's recursion may pass
    /// through once per level (`simplify`'s `tests::recursion_stack`).
    #[inline(never)]
    fn offer_untaken(&mut self) {
        let (taken_group, taken_index) = self.taken.get();
        for (position, (_, rules)) in self.groups.clone().enumerate().skip(taken_group) {
            let start = if position == taken_group {
                taken_index
            } else {
                0
            };
            for rule in rules.iter().skip(start) {
                if (self.candidate)(rule) {
                    let probe = &mut self.probe;
                    offer(rule.coverage_id(), || probe(rule));
                }
            }
        }
    }
}

/// The candidates of one group of a [`Selection`], in trial order; each one it yields is taken.
pub(crate) struct Group<'s, 'a, R> {
    taken: &'s Cell<(usize, usize)>,
    candidate: fn(&R) -> bool,
    position: usize,
    rules: std::iter::Enumerate<std::slice::Iter<'a, Arc<R>>>,
}

impl<R> Group<'_, '_, R> {
    /// Whether no candidate of the group is left to take.
    pub(crate) fn is_exhausted(&self) -> bool {
        !self.rules.clone().any(|(_, rule)| (self.candidate)(rule))
    }
}

impl<'a, R> Iterator for Group<'_, 'a, R> {
    type Item = &'a Arc<R>;

    fn next(&mut self) -> Option<Self::Item> {
        for (index, rule) in self.rules.by_ref() {
            if (self.candidate)(rule) {
                self.taken.set((self.position, index + 1));
                return Some(rule);
            }
        }
        self.taken.set((self.position + 1, 0));
        None
    }
}

/// The groups of a selection stored by priority, as a [`Selection`] takes them.
pub(crate) fn by_priority<R>(
    groups: &std::collections::BTreeMap<u64, Vec<Arc<R>>>,
) -> impl Iterator<Item = (u64, &[Arc<R>])> + Clone {
    groups
        .iter()
        .map(|(priority, rules)| (*priority, rules.as_slice()))
}

/// Every axiom of the groups is a candidate of the site.
pub(crate) fn every<R>(_: &R) -> bool {
    true
}

/// Offer every candidate of `groups`, which a site never tries: a [`Selection`] from which
/// nothing is taken.
pub(crate) fn offer_all<'a, R, G, P>(groups: G, candidate: fn(&R) -> bool, probe: P)
where
    R: Candidate + 'a,
    G: Iterator<Item = (u64, &'a [Arc<R>])> + Clone,
    P: FnMut(&R) -> bool,
{
    drop(Selection::new(groups, candidate, probe));
}

/// Offer the axiom `id` when `probe`, a match of its left-hand side against a site's subject,
/// says it matched: `probe` runs only while [`offering`] and only for an axiom no set holds yet,
/// once per call, isolated from the run, and counts one `Counter::CoverageOfferMatches`.
///
/// Isolated: whatever `probe` does reports to no coverage set, counts no other work, emits no
/// diagnostic into any collection and leaves the thread's emission positions as they were,
/// notes no path fact, and leaves the counter of renamed-apart names as it was, so that the
/// names it minted are minted again by the run's next renaming exactly as without the probe.
/// Its own renamed terms do not outlive it, so no name is shared. It takes nothing from the
/// run's `FreshCounter`, which it is not given, and counts in no run's polls
/// (`stop::off_the_run_count`).
pub(crate) fn offer(id: &str, probe: impl FnOnce() -> bool) {
    if !offering() || SINK.with_borrow(|sink| sink.holds(id)) {
        return;
    }
    let matched = suspend(|| {
        measure::without_counting(|| {
            crate::diagnostic::discarded(|| {
                crate::path_facts::discarded(|| {
                    crate::stop::off_the_run_count(|| crate::rule::with_apart_names_restored(probe))
                })
            })
        })
    });
    measure::bump(Counter::CoverageOfferMatches);
    if matched {
        note_offered(id);
    }
}
