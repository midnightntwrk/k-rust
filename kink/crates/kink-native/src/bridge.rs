//! Maps adapted executions to kink-pattern paths and collection evidence.
//!
//! A PathSet run records exhaustion only when every leaf completes without a diagnostic.
//! A bounded frontier, failure halt, cancellation, or diagnostic keeps the result open.
//! Diagnostics affect their own path; a clean sibling remains usable evidence.
//!
//! A path's events are evidence for `Match` only when its prefix is real
//! (`PathStop::has_real_prefix`). A symbolic or constrained state may be infeasible. The leaf
//! predicate carries every condition the path's steps relied on, including the definedness of
//! the partial terms in their conditions, right-hand sides and simplified states, so an instance
//! of a feasible leaf state follows the path. A depth-bound
//! leaf keeps its limit stop when its state is one ground term without a path condition, or when
//! the adapter showed it feasible ([`LeafFeasibility::Syntactic`], or
//! [`LeafFeasibility::Solver`] with the Z3 profile); otherwise it is `SolverUnknown`. A
//! breadth-bound leaf is `BackendLimit` and is never discarded: k-rust drains the frontier into
//! such leaves without normalising them, so the last step into one may be undefined on every
//! instance (re-pin finding A-11).
//!
//! A stuck leaf is complete for a ground term without a path condition, or when its state is feasible: its `Stuck` halt says that no instance of its state has a successor.
//! In either case its terminal term must have a definition-independent value (TV-01): free constructors, normal-form injections and domain values with trusted injective codecs, or ground natural collections canonicalized by [`ObservationDecider::terminal_value`] (T-COLL), and, with the definition's data facts ([`ObservationDecider::judging_data`], fz26 KINK-OVERLOAD-VALUE), instance-normal applications of a data head (an overload head, or an `anywhere` head such as SIMPLE's `_[_]`) where k-rust's `is_data` holds (a leaf of another definition than the decider's shared one: under both), under premises A1 (evaluation terminates) and A2 (lemmas are theorems of the executable equations).
//! An unevaluated function, any other anywhere head or an uninterpreted application makes the path `SolverUnknown` before terminal classification.
//! The runner judges each compared end under the other side's definition too (kink-campaign `runner::judge_across`).
//!
//! A stop leaf of a run with stop rules ([`crate::execution::StopRules`]; CF-21) is read as a stuck
//! leaf is: a `CutPoint` leaf, whose one successor is a step of a rule the run stops before, and a
//! `TerminalRule` leaf, the successor of a step of a rule it stops after, are each a final
//! configuration of the truncated system (the system that ends a path at every step of a
//! selected rule), by a fact of the leaf's own path and not of the order the run explored in:
//! k-rust stops a path only where the rule's step is the state's one successor, decided within the
//! step, so every instance of the leaf stops there, and an undecided step keeps a branch, a
//! predicate or a diagnostic instead. The leaf is complete under the stuck leaf's conditions (a
//! decided or feasible state with a terminal value) and its terminal is classified by its term;
//! the halt itself is evidence, never part of the compared end. A state set merges a stop leaf
//! only with leaves whose subtrees in the truncated system are equal (a cut point by its
//! configuration, a terminal leaf only with leaves that say "final"), so whichever of two merged
//! labels survives, the end is the same configuration. The adapter admits a stop halt only for a
//! request that selected such a rule ([`HaltClass::admitted_by`]), and a run that went on past a
//! selected rule's step is excluded before any end is read
//! ([`crate::exclusion::Exclusion::PassedStop`]).
//!
//! A `Trivial` leaf is an undefined step: under its predicate, a rule applies to every instance of
//! its pre-step state and no instance has a defined successor, because the rule's result
//! (`ensures`, right-hand-side definedness) is `\bottom` there. The rule applies, but its result
//! has no value, so it gives the configuration no successor (t02 [ruling.kore] (3)): with the
//! default `applied-blocks` reading (t03) that configuration exists and is final, as a stuck one is
//! (t06; t127 as revised, ruling `30170b6a`), and an end of its side, compared as data (kink
//! R1-UNDEF-REVERT, which retires kink27 R1-UNDEF and R3-UNDEF-BRIDGE). So it completes as a stuck
//! leaf does: a terminal value of a feasible state (TV-01), its kind named by `classify`. Its stop
//! is [`PathStop::UndefinedStep`], which says only which halt it was.
//! Its prefix is real: every earlier step is defined on each instance, and a ground run of an
//! instance performs those steps and emits their events, as `stop(1)` in `symbottom.k` does.
//! The undefined step itself commits no transition, so it adds no event; k-rust names its rule on
//! the leaf instead ([`crate::execution::AdaptedLeaf::undefined_rule`]), and the report states it
//! as the path's `undefined_rule`. That reading holds for
//! ground and symbolic leaves alike. It needs strategy `all`, which the adapter always requests:
//! under `any` a step follows one collection candidate per rule, so another candidate may give an
//! instance of the leaf a defined successor (k-rust KK-73 made `any` relative to the whole
//! priority, which leaves only that difference).
//! Each state-slot path has a `leaf:<ordinal>` key in raw response order.
//!
//! A probe's leaf (`ProbeDifference`, `ProbeDone`) of a run with an in-process probe
//! ([`crate::execution::ExecutionAdapter::execute_result_probed`]) is a path the probe cut at a
//! point: its state is the point's observed state, a state the path reached (the state before a
//! taken step, or that step's normalized and defined successor), and the leaf carries the point
//! and the probe's answer ([`crate::execution::AdaptedLeaf::probe`]). It is never an end of the
//! system: `ProbeDone` says the probe needed nothing more of the path, `ProbeDifference` that it
//! found what ends the request, and neither says that the configuration is final. So the path is
//! incomplete, its stop [`PathStop::ResultLimit`] (the path's consumer stopped it), which keeps
//! a real prefix under the depth bound's condition: a decided or feasible state, and otherwise
//! `SolverUnknown` ([`probed_halt_stop`]). It is never discarded, so a run a probe cut never
//! reads as an exhausted search. Only the probe's own leaf carries an answer, and only a request
//! with a probe yields one, so a probe halt without an answer, or an answer on another halt, is
//! outside the contract.
//!
//! A mark ([`crate::execution::AdaptedMark`]: k-rust's record of a point where the probe latched
//! and the path went on) is never a leaf, so a leaf of halt `ProbeMark` is outside the contract
//! wherever leaves are read ([`halt_stop`], [`leaf_stop`]). A mark is read on its own
//! ([`mark_paths`]): its leaf is the leaf a `ProbeDifference` answer would have made at its
//! point, so it is read as that leaf is, a path the probe cut at the point
//! ([`PathStop::ResultLimit`] under the same conditions), its one path.
//!
//! An `Indeterminate` leaf whose step needed an SMT solver that the build lacks
//! (`SearchFailureOutput::solver_unavailable` of its cause) is `SolverUnknown`; any other
//! indeterminate leaf is `BackendLimit`. Either way the path is incomplete.
//!
//! A leaf proved to have no instance is discarded: no path, no stop, counted by the report. That
//! is a `Vacuous` leaf, or a stuck, trivial or bounded leaf whose predicate the solver refuted
//! ([`LeafFeasibility::Unsat`]). An undecided `Trivial` leaf is `SolverUnknown`, like an
//! undecided stuck leaf. A diagnosed leaf is never discarded. The refutation is about the real
//! leaf: variable identity 3 (T-VI) reads names verbatim (`definition.rs:1046-1066`);
//! injective printing with binder renaming (`term/names.rs:33-61`, `externalize.rs:791-880`)
//! preserves it up to a renaming fixing request names. One growing counter skips every
//! request spelling (`fresh.rs:1082-1099`). Unbound-result equation instances are unused
//! and diagnosed (`docs/compatibility.md:792-815`), hence BackendLimit here.
//! Unsat refutation also rests on k-rust's solver reading each atom with its operands'
//! definedness (T-UNSAT, TB-01; see [`crate::feasibility`]).

use std::collections::{BTreeMap, BTreeSet};

use k_rust::backend::{Backend, SearchFailureOutput};
use k_rust::kore::{
    ast::{Pattern, Sort, VariableKind},
    walk,
};
use k_rust::names::BuiltinSort;
use k_rust_backend::definition::BackendDefinition;
use k_rust_backend::term::Sort as BackendSort;
use kink_pattern::{
    CollectionEvidence, CollectionStop, EmptySearchDecision, Event, EventPresence, ExecutionStop,
    ExecutionTerminal, ExecutionTerminalKind, PathInput, PathStop, PathTree, SymbolSorts,
    TermRelation,
};

use crate::execution::{
    AdaptedExecution, AdaptedLeaf, ExecutionAdapterFailure, HaltClass, SteppedExecution,
};
use crate::feasibility::LeafFeasibility;
use crate::observation::AdaptedBranch;
use crate::step_events::{ObservationDecider, StepObservation, StepPresence, canonical_injection};

/// Checks the definedness premise of a test-written initial constraint before execution.
/// Only `\and`, `\or`, `\exists`, `\forall`, `\ceil`, term-level `\equals`, and `\in`
/// with term operands preserve a positive position. Terms are not connectives. Every other
/// connective marks its subtree as negated, including the notations defined through `\not`
/// (`\implies`, `\iff`, `\floor`, predicate-level `\equals`). Negation is never reset.
/// Non-total applications in negated positions fail closed using declared backend totality;
/// constructors, injections and domain values remain admitted. This checks received syntax,
/// before normalization can introduce or erase negations (TV-01, R2-F1/R3-F1).
/// At any polarity, every sort injection must be in k-rust's normal form
/// ([`canonical_injection`]): an identity, reversed, nested or ill-sorted injection is
/// refused, because the matcher keeps `inj{S,S}(t)` apart from `t` and so runs a test the
/// definition's semantics does not distinguish from a canonical one (TV-01 fix 1, R1-F1).
/// Term equality with non-total applications on both operands is refused: both may be
/// undefined at one valuation, where matching-logic equality holds (`\bottom = \bottom`).
/// This refusal and that of non-total applications in negated positions were made to uphold
/// T-UNSAT while k-rust's solver read an atom without its operands' definedness. Since
/// k-rust's GAP K15 it reads each atom with them, an equality of two possibly undefined sides
/// included (`docs/compatibility.md` "Solver decisions over partial operations", pinned by
/// kink-native `tests/all/trust_base.rs`), so the solver's answers are sound for such a state too.
/// The two refusals are kept as a fail-closed narrowing of what a test may state, which no
/// current test needs widened.
/// Free set variables are refused explicitly; local set binders remain local (TB-02).
/// Every domain value of a sort not hooked `BYTES.Bytes`, and every bare String pattern, must
/// contain valid UTF-8 at any polarity: invalid bytes can satisfy String guards that no K
/// String satisfies (TB-02 review F1), and `STRING.token2string` carries a token's bytes
/// into a String unchanged (TB-02 review 3, F1).
/// Float domain values are refused at any polarity: token spelling and Float equality
/// disagree, even for a hook-produced canonical spelling (TB-02 review 2, F1).
/// MInt domain values, and domain values of an `INT.Int`-hooked sort other than `SortInt`
/// whose text is not canonical decimal, are refused at any polarity (TB-03, review 1 F2).
/// A definition that declares `STRING.token2string` over an argument sort, or
/// `STRING.string2token` into a result sort, that is builtin, hooked or a sort variable is
/// refused for every test state: k-rust's hooks copy bytes between such a sort and String
/// unchanged, which K reads as code points, and the definition reaches them from canonical
/// input (TB-02 review 4, F1). Only unhooked, non-builtin token sorts (`Id`, a user `[token]`
/// sort) keep the hooks.
/// Campaign admission maps failure through its existing baseline oracle refusal gate.
pub fn validate_test_initial_state(
    backend: &mut Backend,
    state: &Pattern,
) -> Result<(), ExecutionAdapterFailure> {
    if let Some(variable) = state
        .free_variables()
        .iter()
        .find(|variable| variable.kind == VariableKind::Set)
    {
        return Err(ExecutionAdapterFailure::InvalidState(format!(
            "test state contains a free set variable: {}",
            variable.name
        )));
    }
    backend.with_solver(None, |definition, _| {
        // The token hooks read any domain value and write any result sort byte for byte, so
        // over Bytes they turn byte 80 into a String no K String equals, or a String's UTF-8
        // into a Bytes token K reads one byte per code point. A canonical test reaches them
        // through the definition's rules, so the whole definition is refused (TB-02 review 4).
        let token_sort = |sort: &BackendSort| {
            matches!(sort.node(), k_rust_backend::term::SortNode::Application { name, arguments }
                if arguments.is_empty()
                    && !BuiltinSort::ALL.iter().any(|builtin| sort.is_builtin(*builtin))
                    && definition.sorts().get(name).is_some_and(|sort| sort.hook.is_none()))
        };
        if let Some(symbol) =
            definition
                .symbols()
                .values()
                .find(|symbol| match symbol.attributes.hook.as_deref() {
                    Some("STRING.token2string") => !symbol.argument_sorts.iter().all(token_sort),
                    Some("STRING.string2token") => !token_sort(&symbol.result_sort),
                    _ => false,
                })
        {
            return Err(ExecutionAdapterFailure::InvalidState(format!(
                "definition declares {} with a token hook over a builtin or hooked sort",
                symbol.name
            )));
        }
        let mut work = vec![(state, false)];
        while let Some((node, negated)) = work.pop() {
            if let Pattern::DomainValue { sort, .. } = node
                && matches!(sort, Sort::Application { name, .. }
                    if definition.sorts().get(name.as_str()).is_some_and(|sort|
                        sort.hook.as_deref() == Some("FLOAT.Float")))
            {
                return Err(ExecutionAdapterFailure::InvalidState(
                    "test state contains a Float domain value, which kink does not admit yet \
                     (R3-FLOAT-VALUES)"
                        .into(),
                ));
            }
            if let Pattern::DomainValue { sort, .. } = node
                && matches!(sort, Sort::Application { name, .. }
                    if definition.sorts().get(name.as_str()).is_some_and(|sort|
                        sort.hook.as_deref() == Some("MINT.MInt")))
            {
                return Err(ExecutionAdapterFailure::InvalidState(
                    "test state contains a MInt domain value, which kink does not admit yet \
                     (R3-FLOAT-VALUES)"
                        .into(),
                ));
            }
            // A test state may hold only the canonical decimal of a renamed INT.Int-hooked sort
            // (TB-03 review 1, F2). k-rust stores every such value as its canonical text
            // (`docs/compatibility.md`, "Domain values"); the refusal is kept pending its review
            // with the Float and MInt refusals above (R3-FLOAT-VALUES).
            if let Pattern::DomainValue { sort, value } = node
                && matches!(sort, Sort::Application { name, .. }
                    if name != "SortInt" && definition.sorts().get(name.as_str()).is_some_and(
                        |sort| sort.hook.as_deref() == Some("INT.Int")))
                && !crate::representation::canonical_decimal(value.as_bytes())
            {
                return Err(ExecutionAdapterFailure::InvalidState(
                    "test state contains a noncanonical Int spelling at a renamed INT.Int sort"
                        .into(),
                ));
            }
            if let Pattern::Application { symbol, .. }
            | Pattern::AssociativeApplication { symbol, .. } = node
                && let Some(declaration) = definition.symbols().get(symbol.name.as_str())
            {
                // Resolve the instantiated result head, including polymorphic constructors
                // and inj's target parameter. Only FLOAT hooks supply the output premise.
                let result_name = match declaration.result_sort.node() {
                    k_rust_backend::term::SortNode::Application { name, .. } => Some(name.as_ref()),
                    k_rust_backend::term::SortNode::Variable(name) => declaration
                        .sort_variables
                        .iter()
                        .zip(&symbol.sort_parameters)
                        .find_map(|(formal, actual)| match actual {
                            Sort::Application {
                                name: actual_name, ..
                            } if formal.as_ref() == name.as_ref() => Some(actual_name.as_ref()),
                            _ => None,
                        }),
                };
                if result_name.is_some_and(|name| {
                    definition.sorts().get(name).is_some_and(|sort| {
                        matches!(sort.hook.as_deref(), Some("FLOAT.Float" | "MINT.MInt"))
                    })
                }) && !declaration
                    .attributes
                    .hook
                    .as_deref()
                    .is_some_and(|hook| hook.starts_with("FLOAT."))
                {
                    return Err(ExecutionAdapterFailure::InvalidState(format!(
                        "test state contains {} with a Float/MInt result outside the FLOAT hook namespace",
                        symbol.name
                    )));
                }
            }
            // Only a Bytes value is a byte sequence. STRING.token2string copies any token
            // sort's bytes into a String, so every other domain value must be UTF-8 text
            // (TB-02 review 3, F1); an unknown or variable sort is not Bytes.
            let invalid_text = match node {
                Pattern::String(value) => value.as_utf8().is_err(),
                Pattern::DomainValue { sort, value } => {
                    value.as_utf8().is_err()
                        && !matches!(sort, Sort::Application { name, .. }
                            if definition.sorts().get(name.as_str()).is_some_and(|sort|
                                sort.hook.as_deref() == Some("BYTES.Bytes")))
                }
                _ => false,
            };
            if invalid_text {
                return Err(ExecutionAdapterFailure::InvalidState(
                    "test state contains a non-Bytes value whose bytes are not valid UTF-8".into(),
                ));
            }
            if let Pattern::Application { symbol, .. }
            | Pattern::AssociativeApplication { symbol, .. } = node
                && symbol.name == "inj"
                && !canonical_injection(definition, node)
            {
                return Err(ExecutionAdapterFailure::InvalidState(format!(
                    "test state contains a sort injection outside k-rust's normal form: {:?}",
                    symbol.sort_parameters
                )));
            }
            if negated
                && let Pattern::Application { symbol, .. }
                | Pattern::AssociativeApplication { symbol, .. } = node
                && symbol.name != "inj"
                && !definition
                    .symbols()
                    .get(symbol.name.as_str())
                    .is_some_and(|symbol| symbol.attributes.exactly_one_value())
            {
                return Err(ExecutionAdapterFailure::InvalidState(format!(
                    "test constraint contains {} in a negated position without declared totality",
                    symbol.name
                )));
            }
            // Term equality also holds when both operands are undefined. The solver's
            // two-valued refutation cannot exclude that instance (TB-02, VI-T10 R4-D1).
            let partial_equality = matches!(node, Pattern::Equals { left, right, .. }
                if term_head(left) && term_head(right)
                    && input_has_non_total_application(definition, left)
                    && input_has_non_total_application(definition, right));
            let negated = negated || partial_equality || !positive_input_position(node);
            work.extend(
                walk::children(node)
                    .into_iter()
                    .map(|child| (child, negated)),
            );
        }
        Ok(())
    })
}

/// Whether a term's definedness is not supplied by the definition's declared totality.
fn input_has_non_total_application(definition: &BackendDefinition, term: &Pattern) -> bool {
    let mut work = vec![term];
    while let Some(node) = work.pop() {
        if let Pattern::Application { symbol, .. } | Pattern::AssociativeApplication { symbol, .. } =
            node
            && symbol.name != "inj"
            && !definition
                .symbols()
                .get(symbol.name.as_str())
                .is_some_and(|symbol| symbol.attributes.exactly_one_value())
        {
            return true;
        }
        work.extend(walk::children(node));
    }
    false
}

/// Term-head classification used by input polarity and state conjunct partitioning.
/// A logical connective, including top or bottom, is never a term operand.
fn term_head(pattern: &Pattern) -> bool {
    matches!(
        pattern,
        Pattern::Application { .. }
            | Pattern::AssociativeApplication { .. }
            | Pattern::DomainValue { .. }
            | Pattern::String(_)
            | Pattern::Variable(_)
    )
}

/// Fail closed for every connective outside the supervisor's positive-position whitelist.
fn positive_input_position(pattern: &Pattern) -> bool {
    match pattern {
        Pattern::And { .. }
        | Pattern::Or { .. }
        | Pattern::Exists { .. }
        | Pattern::Forall { .. }
        | Pattern::Ceil { .. } => true,
        Pattern::Equals { left, right, .. } | Pattern::In { left, right, .. } => {
            term_head(left) && term_head(right)
        }
        _ => term_head(pattern),
    }
}

/// What the bridge needs besides the adapted response.
pub struct BridgeContext<'a> {
    pub test_id: &'a str,
    /// The declaration-owned classifier of a terminal term. The term is ground for a ground
    /// initial state. A complete stuck leaf of a symbolic run may be constrained or symbolic,
    /// and a variable stands for any value of its sort that the path predicate admits; the
    /// classifier must then answer alike for every instance, so it may only read the parts of
    /// the term that no variable can change. It is asked about every final configuration: a stuck
    /// leaf's term and an undefined step's pre-step one alike (t02 [ruling.kore] (3)).
    pub classify: &'a dyn Fn(&Pattern) -> ExecutionTerminalKind,
    /// Symbol sorts of the compiled definition, to find the sort of a bare leaf state.
    pub sorts: &'a SymbolSorts,
}

/// Paths in response order and the evidence of how their collection stopped.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BridgedPaths {
    pub paths: Vec<PathInput>,
    pub collection: CollectionEvidence,
}

/// Why a response cannot be read as paths. Nothing is published.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum BridgeFailure {
    NoLeaves,
    ContractViolation(HaltClass),
    UndecodableState(String),
    UndecidedStateSort,
    /// Two different branches have one identity, so they would share a path key.
    DuplicatePathIdentity(String),
    /// The host refused to map the stack that a judgement of a leaf, or of a subterm of it,
    /// needed ([`ObservationDecider::host_refusal_during`]): a fact about the host, not about the
    /// run, so the run has no paths here.
    HostStackRefused(k_rust_backend::nesting::SegmentRefused),
}

/// How one execution leaf becomes a path.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum LeafPath {
    /// A terminal term that every instance of the path reaches and that is stuck for each.
    Complete(ExecutionTerminal),
    Incomplete(PathStop),
}

/// Why a leaf proved to have no instance adds no path.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum DiscardReason {
    /// k-rust proved the leaf's path condition `\bottom` (`HaltClass::Vacuous`).
    Vacuous,
    /// The solver refuted the leaf's predicate ([`LeafFeasibility::Unsat`]).
    Unsat,
}

impl DiscardReason {
    /// The report name: `"vacuous"` or `"unsat"`.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Vacuous => "vacuous",
            Self::Unsat => "unsat",
        }
    }
}

/// Whether `leaf` is discarded, and why (see the module documentation). A diagnosed leaf is
/// never discarded.
#[must_use]
pub fn discarded(leaf: &crate::execution::AdaptedLeaf) -> Option<DiscardReason> {
    let reason = match (leaf.halt, leaf.feasibility) {
        (HaltClass::Vacuous, _) => DiscardReason::Vacuous,
        // A breadth-bound leaf's state was never normalised (re-pin finding A-11): it is never
        // discarded, so it always keeps its run incomplete.
        (
            HaltClass::Stuck
            | HaltClass::Trivial
            | HaltClass::DepthBound
            | HaltClass::CutPoint
            | HaltClass::TerminalRule,
            LeafFeasibility::Unsat,
        ) => DiscardReason::Unsat,
        _ => return None,
    };
    (!diagnosed(leaf)).then_some(reason)
}

/// Whether `leaf` carries a backend diagnostic that bears on it
/// ([`crate::execution::bears_on_its_leaf`]: any but a withheld claim's record): on its own step,
/// on a candidate (a cut point's proposed successor included) or on its remainder. A diagnosed
/// leaf keeps its run incomplete.
#[must_use]
pub fn diagnosed(leaf: &crate::execution::AdaptedLeaf) -> bool {
    use crate::execution::any_bearing;
    any_bearing(&leaf.diagnostics)
        || leaf
            .candidate_diagnostics
            .iter()
            .any(|diagnostics| any_bearing(diagnostics))
        || any_bearing(&leaf.remainder_diagnostics)
}

/// The stop of a leaf with halt class `halt`, before its state is read, or the contract
/// violation it is. `None` is a stuck, stop (`CutPoint`, `TerminalRule`) or trivial leaf: it is
/// complete as `complete_term` says (a stuck or stop leaf needs a feasible or decided state and a
/// terminal value; a trivial leaf needs a feasible state, or one ground term without a path
/// condition that has a terminal value or is shown to exist), and `SolverUnknown` otherwise,
/// because a symbolic or constrained leaf may be infeasible.
/// An `Indeterminate` leaf is `BackendLimit` here; [`indeterminate_stop`]
/// refines it by its cause. A requested depth bound keeps its limit stop only for a decided or
/// feasible state (see `decided_stop`); a breadth-bound, work-bound or poll-bound leaf is
/// `BackendLimit`, without a real prefix, because its state was never normalised (re-pin findings
/// A-11, A-05; FB45-KINK). A
/// vacuous leaf that is not discarded is `SolverUnknown`.
/// The adapter rejects unrequested bound and stop halts ([`HaltClass::admitted_by`]): a stop leaf
/// reaches the bridge only from a run that selected its rule, and is then a final configuration
/// of that run's truncated system (see the module documentation). Exhaustive over `HaltClass`.
pub const fn halt_stop(halt: HaltClass) -> Result<Option<PathStop>, BridgeFailure> {
    Ok(Some(match halt {
        HaltClass::Stuck | HaltClass::Trivial | HaltClass::CutPoint | HaltClass::TerminalRule => {
            return Ok(None);
        }
        HaltClass::Vacuous => PathStop::SolverUnknown,
        HaltClass::Indeterminate | HaltClass::UnsupportedHook | HaltClass::SimplificationError => {
            PathStop::BackendLimit
        }
        HaltClass::DepthBound => PathStop::DepthLimit,
        // k-rust drains the pending frontier into breadth-bound leaves without normalising them
        // (re-pin finding A-11, KINK-05): the last step into such a state may be undefined on
        // every instance, so its path has no real prefix, and no slot takes a term or a witness
        // from it. `BranchLimit` would vouch for a real prefix.
        HaltClass::BreadthBound => PathStop::BackendLimit,
        // A work-bound leaf is the state as k-rust took it from its worklist, unexpanded and
        // unnormalised, with the pending states dropped (re-pin findings A-05, A-11; L1-1): as
        // for a breadth-bound leaf, its last step may be undefined on every instance, so its
        // path has no real prefix and no slot takes a term or a witness from it. The adapter
        // admits it only for a request that set `max_work`.
        HaltClass::WorkBound => PathStop::BackendLimit,
        // A poll-bound leaf is the state as it stood when the bound of polls stopped its
        // expansion, possibly inside a step, with the pending states dropped (FB45-KINK): as for
        // a work-bound leaf, it is no reached result, its path has no real prefix and no slot
        // takes a term or a witness from it. The adapter admits it only for a request that set
        // `max_polls`.
        HaltClass::PollBound => PathStop::BackendLimit,
        // Every request answers a cancellation with an error (`cancelled_result: error`, re-pin
        // L1-1, finding A-03), and no request stops at a branch, so a cancelled or branch leaf is
        // outside the contract, as the adapter says. A stop-undecided leaf is admitted only for a
        // run with a stop condition, which its caller judges before it bridges the run (a path
        // that ends undecided makes it no evidence, kink-campaign's `stop-condition`), so a
        // bridge given one was given a run outside that contract. A probe's leaf is outside the
        // contract of a request without a probe; one with a probe reads it by
        // [`probed_halt_stop`]. A mark's halt is never a leaf's.
        HaltClass::Branch
        | HaltClass::Timeout
        | HaltClass::Cancelled
        | HaltClass::StopUndecided
        | HaltClass::ProbeDifference
        | HaltClass::ProbeDone
        | HaltClass::ProbeMark => {
            return Err(BridgeFailure::ContractViolation(halt));
        }
    }))
}

/// The stop of a leaf of halt `halt` before its state is read, or the contract violation it is,
/// for a leaf that carries a probe's answer exactly when `probed`
/// ([`crate::execution::AdaptedLeaf::probe`]): a `ProbeDifference` or `ProbeDone` leaf that
/// carries one is a path the probe cut, [`PathStop::ResultLimit`], never an end of the system
/// (see the module documentation); every other leaf is as [`halt_stop`] says. Only a request with
/// a probe yields a probe's leaf, and the adapter records the answer on it, so [`leaf_stop`]
/// takes `probed` from the leaf.
pub const fn probed_halt_stop(
    halt: HaltClass,
    probed: bool,
) -> Result<Option<PathStop>, BridgeFailure> {
    match halt {
        HaltClass::ProbeDifference | HaltClass::ProbeDone if probed => {
            Ok(Some(PathStop::ResultLimit))
        }
        _ => halt_stop(halt),
    }
}

/// The stop of `leaf` before its state is read, or the contract violation it is: as
/// [`probed_halt_stop`] says, with the leaf's own probe answer, which a probe's halt must carry
/// and no other halt may.
pub fn leaf_stop(leaf: &AdaptedLeaf) -> Result<Option<PathStop>, BridgeFailure> {
    let probed = leaf.probe.is_some();
    if probed != leaf.halt.is_probe() {
        return Err(BridgeFailure::ContractViolation(leaf.halt));
    }
    probed_halt_stop(leaf.halt, probed)
}

/// The stop of a mark's leaf ([`crate::execution::AdaptedMark::leaf`]) before its state is read,
/// or the contract violation it is: a leaf of halt [`HaltClass::ProbeMark`] that carries its
/// latch's point and answer is the leaf a `ProbeDifference` answer would have made at the point,
/// read as that leaf is ([`probed_halt_stop`]): a path the probe cut,
/// [`PathStop::ResultLimit`]. Any other halt, or a mark's leaf without its latch, is not a mark.
///
/// # Errors
///
/// [`BridgeFailure::ContractViolation`] with the leaf's halt where the leaf is not a mark's.
pub fn mark_stop(leaf: &AdaptedLeaf) -> Result<Option<PathStop>, BridgeFailure> {
    if leaf.halt != HaltClass::ProbeMark || leaf.probe.is_none() {
        return Err(BridgeFailure::ContractViolation(leaf.halt));
    }
    Ok(Some(PathStop::ResultLimit))
}

/// The stop of an `Indeterminate` leaf with `cause`: `SolverUnknown` when the stopped step needed
/// an SMT solver that the build lacks, and `BackendLimit` for any other cause or none.
#[must_use]
pub fn indeterminate_stop(cause: Option<&SearchFailureOutput<Pattern>>) -> PathStop {
    if cause.is_some_and(SearchFailureOutput::solver_unavailable) {
        PathStop::SolverUnknown
    } else {
        PathStop::BackendLimit
    }
}

/// `stop`, or `SolverUnknown` when `stop` vouches for a real prefix but the state is neither
/// decided nor shown feasible: a symbolic or constrained state may be infeasible without a
/// solver.
pub(crate) const fn decided_stop(stop: PathStop, feasible: bool) -> PathStop {
    if stop.has_real_prefix() && !feasible {
        PathStop::SolverUnknown
    } else {
        stop
    }
}

/// The path of a leaf, or the contract violation it is (see [`probed_halt_stop`], whose `probed`
/// says whether the leaf carries a probe's answer). `decided` is the
/// leaf's state when it is decided (see `SplitState::decided_term`); for a stuck, stop or trivial
/// leaf that is its terminal term. `feasible` says the adapter showed the state feasible; it
/// keeps a limit stop real. `complete_term` is the term of a stuck, stop or trivial leaf that is
/// not decided but complete, by `complete_term`'s contract: a stuck or stop leaf's state is
/// feasible and its term has a terminal value; a trivial leaf's state is feasible, or it is one
/// ground term without a path condition that has a terminal value or that is shown to exist. A
/// stuck or stop leaf's terminal is classified by `classify`; a trivial one is an undefined step.
pub(crate) fn leaf_path(
    halt: HaltClass,
    probed: bool,
    decided: Option<Pattern>,
    feasible: bool,
    complete_term: Option<Pattern>,
    classify: &dyn Fn(&Pattern) -> ExecutionTerminalKind,
) -> Result<LeafPath, BridgeFailure> {
    stopped_leaf_path(
        probed_halt_stop(halt, probed)?,
        decided,
        feasible,
        complete_term,
        classify,
    )
}

/// [`leaf_path`] of a leaf whose stop before its state is read is `stop` ([`leaf_stop`],
/// [`mark_stop`]).
fn stopped_leaf_path(
    stop: Option<PathStop>,
    decided: Option<Pattern>,
    feasible: bool,
    complete_term: Option<Pattern>,
    classify: &dyn Fn(&Pattern) -> ExecutionTerminalKind,
) -> Result<LeafPath, BridgeFailure> {
    Ok(match (stop, decided.or(complete_term)) {
        (Some(stop), decided) => {
            LeafPath::Incomplete(decided_stop(stop, decided.is_some() || feasible))
        }
        (None, Some(term)) => LeafPath::Complete(ExecutionTerminal {
            kind: classify(&term),
            state: term,
        }),
        (None, None) => LeafPath::Incomplete(PathStop::SolverUnknown),
    })
}

/// The complete term of a leaf whose state is `split`, which the adapter showed feasible when
/// `feasible` (see the module documentation); [`leaf_path`] reads it when the state is not
/// decided. Not one term gives `None`. Every complete leaf's term is an end, compared by its
/// terminal value, so it needs one (`value`, TV-01) and a feasible state. That holds for a
/// trivial leaf too: its pre-step configuration exists and has no successor, so it is a final
/// configuration and an end as a stuck one is (t02 [ruling.kore] (3); kink R1-UNDEF-REVERT).
/// Every slot reads a leaf through this one contract.
fn complete_term(
    split: &SplitState,
    feasible: bool,
    value: &dyn Fn(&Pattern) -> Option<Pattern>,
) -> Option<Pattern> {
    let &[term] = split.terms.as_slice() else {
        return None;
    };
    feasible.then(|| value(term)).flatten()
}

/// A leaf state split at its sort into term and predicate conjuncts, borrowed from the state.
struct SplitState<'s> {
    sort: Sort,
    terms: Vec<&'s Pattern>,
    predicates: Vec<&'s Pattern>,
}

/// An application of a function that an end of a run holds unreduced ([`open_applications`]):
/// the definition leaves its value open there.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OpenApplication {
    /// The KORE symbol of the function.
    pub symbol: String,
    /// The first application of the function in the leaf's state, in pre-order of its terms: the
    /// function's arguments there.
    pub application: Pattern,
    /// The leaf's halt: [`HaltClass::Stuck`], [`HaltClass::Trivial`],
    /// [`HaltClass::Indeterminate`], [`HaltClass::CutPoint`] or [`HaltClass::TerminalRule`].
    pub halt: HaltClass,
    /// The leaf's depth.
    pub depth: u64,
}

/// The functions applied in the state of a leaf whose state is an end k-rust normalised, each
/// once with its first application, in pre-order of the state's terms (its path predicates
/// aside), among the symbols of `functions`; empty for every other leaf, or a state without one
/// (kink27 R5-WEAKENING).
///
/// The leaves read are the stuck ones (no rewrite rule applies), the indeterminate ones (the next
/// step could not be decided), a stop's (a final configuration of the truncated system,
/// [`halt_stop`]) and an undefined step's (`Trivial`: its pre-step state, which k-rust normalised
/// before it found the step undefined, and after which no step follows). k-rust's states are
/// normal forms, so a function application left in one of them is an application that no
/// equation reduces: its value is open there. A stuck, indeterminate or stop leaf's state is
/// then no value; an undefined step's pre-step configuration is complete only when it is shown
/// to exist (module documentation), which an application whose value is open keeps from being
/// shown unless its state is shown feasible. A stuck leaf holds it as surely as an indeterminate
/// one: what makes it stuck (no rule matches) does not make the application reducible. A
/// breadth-bound or work-bound leaf is not
/// read, since k-rust never normalised its state, and neither is a depth-bound one, which is no
/// end: its path was cut there, and a later step could rewrite the application's arguments into
/// ones an equation reduces. Which of the
/// applications, if any, blocked the indeterminate step is not read: a reader names the one it
/// can attribute (kink-flow names an application of a function whose equations the mutation
/// edits). `functions` names the function symbols that equations define (a hooked symbol's halt
/// is `unsupported-hook` instead).
#[must_use]
pub fn open_applications(leaf: &AdaptedLeaf, functions: &BTreeSet<String>) -> Vec<OpenApplication> {
    let Some((terms, _)) = final_conjuncts(leaf) else {
        return Vec::new();
    };
    let mut open = Vec::<OpenApplication>::new();
    let mut pending = terms.into_iter().rev().collect::<Vec<_>>();
    while let Some(node) = pending.pop() {
        if let Pattern::Application { symbol, .. } = node
            && functions.contains(&symbol.name)
            && !open
                .iter()
                .any(|application| application.symbol == symbol.name)
        {
            open.push(OpenApplication {
                symbol: symbol.name.clone(),
                application: node.clone(),
                halt: leaf.halt,
                depth: leaf.branch.depth,
            });
        }
        pending.extend(walk::children(node).into_iter().rev());
    }
    open
}

/// The functions applied in a leaf [`open_applications`] reads, among the symbols of
/// `functions`, in its state's terms or in its path predicates; empty for every other leaf.
///
/// k-rust simplifies a leaf's path condition with its state, so an application in a predicate is
/// one no equation reduces too, and the leaf exists only where the predicate holds: when the
/// predicate's truth rests on an application whose value the definition leaves open, so does the
/// leaf's feasibility. An undefined step whose rule's result is undefined exactly where a
/// function's value is, for example, has that function's definedness in its path condition and
/// no application of it in its pre-step state. A reader that ties an undecided leaf to the
/// applications that leave it so reads both; a reader that names what an end holds reads the
/// state alone ([`open_applications`]).
#[must_use]
pub fn open_symbols(leaf: &AdaptedLeaf, functions: &BTreeSet<String>) -> BTreeSet<String> {
    let Some((terms, predicates)) = final_conjuncts(leaf) else {
        return BTreeSet::new();
    };
    let mut open = BTreeSet::new();
    let mut pending = terms.into_iter().chain(predicates).collect::<Vec<_>>();
    while let Some(node) = pending.pop() {
        if let Pattern::Application { symbol, .. } = node
            && functions.contains(&symbol.name)
        {
            open.insert(symbol.name.clone());
        }
        pending.extend(walk::children(node));
    }
    open
}

/// The state's term conjuncts and its predicate conjuncts, each left to right through its top
/// conjunctions, of a leaf [`open_applications`] reads; `None` for every other leaf.
fn final_conjuncts(leaf: &AdaptedLeaf) -> Option<(Vec<&Pattern>, Vec<&Pattern>)> {
    // A marked state's KORE writes a value with a plain symbol (`execution::unwritable_reason`),
    // which would read as an application no equation reduces: none is read of it.
    if leaf.unwritable.is_some() {
        return None;
    }
    if !matches!(
        leaf.halt,
        HaltClass::Stuck
            | HaltClass::Trivial
            | HaltClass::Indeterminate
            | HaltClass::CutPoint
            | HaltClass::TerminalRule
    ) {
        return None;
    }
    let (mut terms, mut predicates) = (Vec::new(), Vec::new());
    let mut conjuncts = vec![leaf.branch.state.strip_exists()];
    while let Some(conjunct) = conjuncts.pop() {
        match conjunct {
            Pattern::And { arguments, .. } => conjuncts.extend(arguments.iter().rev()),
            conjunct if term_head(conjunct) => terms.push(conjunct),
            conjunct => predicates.push(conjunct),
        }
    }
    Some((terms, predicates))
}

/// `state` split at its sort into its term and predicate conjuncts, borrowed from it.
fn split_state<'s>(
    state: &'s Pattern,
    sorts: &SymbolSorts,
) -> Result<SplitState<'s>, BridgeFailure> {
    let sort = sorts
        .sort_of(state)
        .ok_or(BridgeFailure::UndecidedStateSort)?;
    let (terms, predicates) = partition_conjuncts(state.conjuncts_at(&sort));
    Ok(SplitState {
        sort,
        terms,
        predicates,
    })
}

/// Separates term conjuncts from path predicates using the bridge's state classification.
pub(crate) fn partition_conjuncts(conjuncts: Vec<&Pattern>) -> (Vec<&Pattern>, Vec<&Pattern>) {
    conjuncts
        .into_iter()
        .partition(|conjunct| term_head(conjunct))
}

impl SplitState<'_> {
    /// The decided state: one definition-independent term, no predicate, and no free variable.
    /// Anything else is neither complete terminal evidence nor a real prefix.
    /// Whether the leaf whose state this is, of feasibility `feasibility`, is feasible. The
    /// adapter checked the internalized state. A syntactic claim needs the split to agree that no
    /// path condition is left, so such a cut path always has predicate `\top`; a solver claim is
    /// about the predicate conjuncts it found.
    const fn feasible(&self, feasibility: LeafFeasibility) -> bool {
        match feasibility {
            LeafFeasibility::Syntactic => self.predicates.is_empty(),
            LeafFeasibility::Solver => true,
            LeafFeasibility::Unsat | LeafFeasibility::Unknown => false,
        }
    }

    /// The one term `PathSet::push` reads a terminal value of, through [`Self::decided_term`]
    /// or its complete term: the state's only term, when it is decided (no path predicate, no
    /// free variable) or `feasible`.
    fn valued_term(&self, feasible: bool) -> Option<&Pattern> {
        match (self.terms.as_slice(), self.predicates.is_empty()) {
            ([term], true) if term.free_variables().is_empty() => Some(*term),
            ([term], _) if feasible => Some(*term),
            _ => None,
        }
    }

    fn decided_term(&self, value: &dyn Fn(&Pattern) -> Option<Pattern>) -> Option<Pattern> {
        match (self.terms.as_slice(), self.predicates.is_empty()) {
            ([term], true) if term.free_variables().is_empty() => value(term),
            _ => None,
        }
    }

    fn path_predicate(&self) -> Pattern {
        match self.predicates.as_slice() {
            [] => Pattern::Top {
                sort: self.sort.clone(),
            },
            [predicate] => (*predicate).clone(),
            predicates => Pattern::And {
                sort: self.sort.clone(),
                arguments: predicates
                    .iter()
                    .map(|&predicate| predicate.clone())
                    .collect(),
            },
        }
    }
}

/// The path key of each leaf in response order, independent of its derivation.
#[must_use]
pub fn leaf_keys(leaves: &[crate::execution::AdaptedLeaf]) -> Vec<String> {
    (0..leaves.len())
        .map(|ordinal| format!("leaf:{ordinal}"))
        .collect()
}

fn widen(value: usize) -> u64 {
    u64::try_from(value).expect("an ordinal fits in u64")
}

const fn execution_stop(stop: PathStop) -> ExecutionStop {
    match stop {
        PathStop::Terminal => ExecutionStop::Terminal,
        PathStop::Stuck => ExecutionStop::Stuck,
        PathStop::UndefinedStep => ExecutionStop::UndefinedStep,
        PathStop::MatchFound => ExecutionStop::QuerySatisfied,
        PathStop::DepthLimit => ExecutionStop::DepthLimit,
        PathStop::TimeLimit => ExecutionStop::TimeLimit,
        PathStop::BranchLimit => ExecutionStop::BranchLimit,
        PathStop::ResultLimit => ExecutionStop::ResultLimit,
        PathStop::ResourceLimit => ExecutionStop::ResourceLimit,
        PathStop::SolverUnknown => ExecutionStop::SolverUnknown,
        PathStop::BackendLimit => ExecutionStop::BackendLimit,
        PathStop::Error => ExecutionStop::Error,
    }
}

const fn collection_stop(stop: PathStop) -> CollectionStop {
    match stop {
        PathStop::DepthLimit => CollectionStop::DepthLimit,
        PathStop::TimeLimit => CollectionStop::TimeLimit,
        PathStop::BranchLimit => CollectionStop::BranchLimit,
        PathStop::ResultLimit => CollectionStop::ResultLimit,
        PathStop::ResourceLimit => CollectionStop::ResourceLimit,
        PathStop::SolverUnknown => CollectionStop::SolverUnknown,
        PathStop::BackendLimit => CollectionStop::BackendLimit,
        PathStop::Error => CollectionStop::Error,
        // Complete and query-level stops never reach here.
        PathStop::Terminal | PathStop::Stuck | PathStop::UndefinedStep | PathStop::MatchFound => {
            CollectionStop::Error
        }
    }
}

/// The term of a leaf's state that the bridge reads, for a diagnosis of why the leaf is not
/// complete (kink-flow, fz26 KINK-CAUSE-SUBTERM): for a stuck leaf, the term whose terminal value
/// it reads; for a trivial leaf, the term whose terminal value or existence
/// ([`paths_from_execution_values`]) it reads (`complete_term`'s contract).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum LeafTerm {
    /// The leaf adds no path ([`discarded`]).
    Discarded,
    /// The state is not one term that is decided (no path predicate, no free variable) or
    /// feasible, so no value is read from it.
    Undecided,
    /// The state's one term.
    Term(Pattern),
}

/// The [`LeafTerm`] of each of `leaves`, as `PathSet::push` selects it, their symbol sorts read
/// from `definition` (the parsed KORE of the definition that ran them).
///
/// A leaf's entry is an error when its halt is outside the bridge's contract, or its state has
/// no decided sort (as [`paths_from_execution_values`] fails).
#[must_use]
pub fn leaf_terms(
    leaves: &[crate::execution::AdaptedLeaf],
    definition: &k_rust::kore::ast::Definition,
) -> Vec<Result<LeafTerm, BridgeFailure>> {
    let sorts = SymbolSorts::from_definition(definition);
    leaves
        .iter()
        .map(|leaf| {
            leaf_stop(leaf)?;
            if discarded(leaf).is_some() {
                return Ok(LeafTerm::Discarded);
            }
            // A marked state's KORE is not the state (`execution::unwritable_reason`).
            if leaf.unwritable.is_some() {
                return Ok(LeafTerm::Undecided);
            }
            let split = split_state(&leaf.branch.state, &sorts)?;
            Ok(split
                .valued_term(split.feasible(leaf.feasibility))
                .map_or(LeafTerm::Undecided, |term| LeafTerm::Term(term.clone())))
        })
        .collect()
}

/// The [`LeafTerm`] of one leaf known by its `state` and its `halt` alone, its symbol
/// sorts `sorts` read from the definition that ran it: a client that holds a leaf's configuration
/// as KORE text and its halt, without the adapter's feasibility or diagnostics (kink-flow's
/// in-campaign witness filter, fz26 FZ-COMPARABLE-B).
///
/// For a `stuck`, stop (`cut-point`, `terminal`) or `trivial` leaf it gives the term
/// [`leaf_terms`] gives a leaf the adapter did not show feasible: the state's only term when the
/// state is decided (no path predicate, no free variable), and [`LeafTerm::Undecided`] otherwise. Without the feasibility, a constrained leaf
/// the solver shows feasible, whose term the bridge would read, is `Undecided` here; a decided
/// state is never refuted by the solver, so no leaf the bridge discards as `Unsat` gives a term.
/// Without the diagnostics, every `Vacuous` leaf is [`LeafTerm::Discarded`], where the bridge
/// keeps a diagnosed one ([`discarded`]).
///
/// Without the request, a stop halt is read as an end, as the bridge reads it ([`halt_stop`]):
/// whether the run that recorded the leaf selected the rule is the adapter's to check when it
/// admits the leaf ([`HaltClass::admitted_by`]), and the caller's to know of a leaf it holds as
/// text. A stop leaf is a final configuration only of its run's truncated system, so a caller
/// that compares it with another run's leaf must know that both ran with the same stop rules.
///
/// # Errors
///
/// As [`leaf_terms`]: a halt outside the bridge's contract (a branch, timeout or cancelled
/// leaf, which no request admits), or a state with no decided sort.
pub fn leaf_term(
    state: &Pattern,
    halt: HaltClass,
    sorts: &SymbolSorts,
) -> Result<LeafTerm, BridgeFailure> {
    halt_stop(halt)?;
    if halt == HaltClass::Vacuous {
        return Ok(LeafTerm::Discarded);
    }
    let split = split_state(state, sorts)?;
    Ok(split
        .valued_term(false)
        .map_or(LeafTerm::Undecided, |term| LeafTerm::Term(term.clone())))
}

/// State-slot paths under construction, keyed by the raw leaf ordinal. Each entry refers to its
/// leaf's branch, which a later entry of the same key must equal.
struct PathSet<'a, 'e> {
    context: &'a BridgeContext<'a>,
    entries: Vec<(String, &'e AdaptedBranch, PathInput)>,
    /// Incomplete stops of every item, including items that add no path.
    incomplete: Vec<PathStop>,
}

impl<'a, 'e> PathSet<'a, 'e> {
    const fn new(context: &'a BridgeContext<'a>) -> Self {
        Self {
            context,
            entries: Vec::new(),
            incomplete: Vec::new(),
        }
    }

    fn push(
        &mut self,
        leaf: &'e crate::execution::AdaptedLeaf,
        key: String,
        value: &dyn Fn(&Pattern) -> Option<Pattern>,
    ) -> Result<(), BridgeFailure> {
        // Check the contract before anything is dropped.
        let stop = leaf_stop(leaf)?;
        self.push_stopped(leaf, stop, key, value)
    }

    /// [`Self::push`] of a leaf whose stop before its state is read is `stop`, its contract
    /// checked ([`leaf_stop`], [`mark_stop`]).
    fn push_stopped(
        &mut self,
        leaf: &'e crate::execution::AdaptedLeaf,
        stop: Option<PathStop>,
        key: String,
        value: &dyn Fn(&Pattern) -> Option<Pattern>,
    ) -> Result<(), BridgeFailure> {
        let branch = &leaf.branch;
        let halt = leaf.halt;
        if discarded(leaf).is_some() {
            return Ok(());
        }
        let split = split_state(&branch.state, self.context.sorts)?;
        let feasible = split.feasible(leaf.feasibility);
        let completed = complete_term(&split, feasible, value);
        let mapped = match stopped_leaf_path(
            stop,
            split.decided_term(value),
            feasible,
            completed,
            self.context.classify,
        )? {
            // A state k-rust marks `unwritable` is not its KORE (`execution::unwritable_reason`):
            // no slot takes a term or a witness from it, and its path is no end the run shows.
            // Nor is a state whose halt carries an open point (`AdaptedLeaf::open_point`): it is
            // not shown to be the configurations its term writes.
            _ if diagnosed(leaf) || leaf.unwritable.is_some() || leaf.open_point().is_some() => {
                LeafPath::Incomplete(PathStop::BackendLimit)
            }
            LeafPath::Incomplete(_) if halt == HaltClass::Indeterminate => {
                LeafPath::Incomplete(indeterminate_stop(leaf.cause.as_ref()))
            }
            mapped => mapped,
        };
        let (complete, stop, execution_terminal) = match mapped {
            LeafPath::Complete(terminal) => {
                // An undefined step's stop names the halt for the report; its terminal is an end
                // classified as a stuck one is (t02 [ruling.kore] (3)).
                let stop = match terminal.kind {
                    _ if halt == HaltClass::Trivial => PathStop::UndefinedStep,
                    ExecutionTerminalKind::Normal | ExecutionTerminalKind::SemanticCrash => {
                        PathStop::Terminal
                    }
                    ExecutionTerminalKind::Stuck => PathStop::Stuck,
                };
                (true, stop, Some(terminal))
            }
            LeafPath::Incomplete(stop) => {
                self.incomplete.push(stop);
                (false, stop, None)
            }
        };
        self.insert(
            key,
            branch,
            complete,
            stop,
            execution_terminal,
            split.path_predicate(),
        )
    }

    fn insert(
        &mut self,
        key: String,
        branch: &'e AdaptedBranch,
        complete: bool,
        stop: PathStop,
        execution_terminal: Option<ExecutionTerminal>,
        path_predicate: Pattern,
    ) -> Result<(), BridgeFailure> {
        if let Some((_, existing, path)) = self.entries.iter().find(|(other, ..)| *other == key) {
            return if *existing == branch && path.stop == stop {
                Ok(())
            } else {
                Err(BridgeFailure::DuplicatePathIdentity(key))
            };
        }
        let path = PathInput {
            test_id: self.context.test_id.to_owned(),
            path_ordinal: self.entries.len(),
            path_key: Some(key.clone()),
            complete,
            stop,
            execution_stop: execution_stop(stop),
            execution_terminal,
            events: Vec::new(),
            path_predicate,
            equivalences: Vec::new(),
            inequalities: Vec::new(),
        };
        self.entries.push((key, branch, path));
        Ok(())
    }

    /// The most constraining incomplete stop, or exhaustion when all leaves complete. When
    /// every leaf was discarded, exhaustion is an empty search: no instance has a path.
    fn finish(self) -> BridgedPaths {
        let stop = self
            .incomplete
            .iter()
            .min()
            .map_or(CollectionStop::SearchExhausted, |stop| {
                collection_stop(*stop)
            });
        let empty = self.entries.is_empty() && stop == CollectionStop::SearchExhausted;
        BridgedPaths {
            paths: self.entries.into_iter().map(|(.., path)| path).collect(),
            collection: CollectionEvidence {
                stop,
                pending_work: u64::from(stop != CollectionStop::SearchExhausted),
                empty_search_decision: empty.then_some(EmptySearchDecision),
            },
        }
    }
}

/// Reads an adapted execution as paths; see the module documentation.
/// `independent` must check definition independence against this execution's own definition.
/// Unevaluated calls cannot supply terminal values or terminal classes (TV-01).
pub fn paths_from_execution(
    execution: &AdaptedExecution,
    context: &BridgeContext<'_>,
    independent: &dyn Fn(&Pattern) -> bool,
) -> Result<BridgedPaths, BridgeFailure> {
    paths_from_execution_values(execution, context, &|term| {
        independent(term).then(|| term.clone())
    })
}

/// Reads an adapted execution using canonical terminal values.
/// `value` must validate and canonicalize against this execution's own definition. Every leaf,
/// an undefined step's included, completes by a terminal value of a feasible state (see the
/// module documentation).
pub fn paths_from_execution_values(
    execution: &AdaptedExecution,
    context: &BridgeContext<'_>,
    value: &dyn Fn(&Pattern) -> Option<Pattern>,
) -> Result<BridgedPaths, BridgeFailure> {
    if execution.timed_out {
        return Ok(BridgedPaths {
            paths: Vec::new(),
            collection: CollectionEvidence {
                stop: CollectionStop::TimeLimit,
                pending_work: 1,
                empty_search_decision: None,
            },
        });
    }
    if execution.leaves.is_empty() {
        return Err(BridgeFailure::NoLeaves);
    }
    let mut paths = PathSet::new(context);
    for (leaf, key) in execution.leaves.iter().zip(leaf_keys(&execution.leaves)) {
        paths.push(leaf, key, value)?;
    }
    Ok(paths.finish())
}

/// Reads a mark ([`crate::execution::AdaptedMark`]) as the one path of the run its probe would
/// have cut at the mark's point with a `Differs` answer: its leaf is that run's one leaf, halt
/// aside, so it is read as that leaf is ([`paths_from_execution_values`], [`mark_stop`]), with
/// the key `mark:<index>`. The path keeps a real prefix ([`PathStop::ResultLimit`]) when the
/// mark's state has a terminal value (`value`) or the adapter showed it feasible, is
/// `SolverUnknown` otherwise, and `BackendLimit` when the leaf carries a diagnostic; a caller
/// reads whether the mark's state is vouched for as it reads it for that run's one path.
///
/// The mark is read alone, not through the execution beside it: the request may have failed or
/// timed out after the point, which says nothing of the prefix the mark is a fact of.
///
/// # Errors
///
/// A leaf that is not a mark's ([`mark_stop`]), or a state with no decided sort.
pub fn mark_paths(
    mark: &crate::execution::AdaptedMark,
    context: &BridgeContext<'_>,
    value: &dyn Fn(&Pattern) -> Option<Pattern>,
) -> Result<BridgedPaths, BridgeFailure> {
    let stop = mark_stop(&mark.leaf)?;
    let mut paths = PathSet::new(context);
    paths.push_stopped(&mark.leaf, stop, format!("mark:{}", mark.index), value)?;
    Ok(paths.finish())
}

/// The clean, ground, stuck or stopped terminals of a run cut short by its counted bound or
/// stopped at open points (re-pin L1-2, decision 6, finding A-15; stop leaves since CF-21; a bound
/// of polls since FB45-KINK; open points since kink's one-sided v8): the leaves a one-sided kill
/// may read. Empty unless the run is complete but for those stops:
/// - it did not time out (decision 6 rejects cancelled runs), counted no stack stop and went on
///   past no stop rule ([`crate::execution::RunFacts::passed_stops`]: a leaf below a passed stop
///   need not be final in the truncated system);
/// - its incomplete leaves are its last leaf, when that one is `WorkBound` or `PollBound`, and
///   any number of open-point leaves ([`open_point_leaf`]), and it has at least one of them (k-rust
///   checks the work budget before it expands a state, and a bound of polls stops the state it
///   was expanding and makes that state the last leaf, so every earlier leaf is a state whose own
///   expansion finished: k-rust reports the leaves completed before the stop, then the stopped
///   one; an open-point leaf is a state whose own step the run declined, at an undecided
///   parameter or at a reading no registry choice takes (`execution::AdaptedLeaf::of`),
///   while the rest of the run went on, so its position carries no condition);
/// - every other leaf is `Stuck`, `CutPoint`, `TerminalRule`, `Trivial` or `Vacuous`, no leaf
///   carries a diagnostic (a cut point's proposed successor included), and every other path is
///   complete (a depth, breadth or other undecided stop, a diagnosed leaf or a stuck term that
///   is not a value makes the run more than that); a `Trivial` leaf completes as a stuck one
///   does, by a terminal value ([`paths_from_execution_values`]);
/// - a run with an open-point leaf contradicts no claim (`RunFacts::contradicted_claims`):
///   kink's runs read in default mode ([`crate::execution::READING_MODE`]), in which
///   `rule-blocks-with-undefined-result` is decided (`applied-blocks`): wherever an undefined
///   application's instances may be ones a rule of a larger priority number applies to, the step
///   takes that reading and records it on what it gives (k-rust-backend `rewrite/step.rs`
///   `with_blocking_reading`), so a `Trivial` leaf there has no successor under the decided
///   reading it lists, and one where no larger number may apply lists none and has no successor
///   under either reading (kink `trust.md`, "What every verdict holds under"; a strict run, v10,
///   stopped at the first instead). The one route past that decision is a
///   "late bottom": a committed candidate's successor that the step took as defined and whose
///   normalization finds `\bottom`. The step's defined sub-case carries every definedness
///   obligation of the right-hand side that it did not discharge, so its normalization finds
///   `\bottom` only where a claim it trusted is false. A false `total` or
///   `preserves-definedness` claim, or a false unconditional `\ceil` equation that an equation
///   or a builtin of the definition refutes (`ceil-equation`), is listed, and the run is
///   refused; a false conditional `\ceil` equation is not (kink `trust.md`, "Known defects, not
///   hypotheses"), and that defect reaches every side's
///   `Trivial` leaves alike, a complete baseline's included, not this form alone;
/// - no complete terminal is a semantic crash.
///
/// Every step the run completes takes no reading of a parameter it stops at, and at a
/// decided one takes the reading its leaves record, so under those decided readings an
/// open-point leaf's path is the same under every reading of the parameters the run stopped at
/// up to it, and what lies past it can only add final configurations to the run: it takes none
/// of the explored terminals away. A terminal read here holds under the decided readings its
/// leaf lists, as every compared end does.
///
/// A terminal is one leaf's: halt `Stuck` (no rule applies to it: k-rust decides the halt after
/// normalising the state), `Trivial` (a rule applies, but every applied candidate's result has no
/// value, so none gives it a successor, t02 [ruling.kore] (3): its configuration exists and is
/// final, R1-UNDEF-REVERT), `CutPoint` (its one successor is a step of a rule the run stops before)
/// or `TerminalRule` (it is the successor of such a step of a rule the run stops after), no
/// contradicted claim, and a state that is decided (one term, no path predicate, no free variable)
/// with a definition-independent value (`value`, against this execution's own definition, TV-01),
/// classified `Normal` or `Stuck`. Its configuration is reached by the run's initial state and
/// final, in every model of the definition, in the system the run computes (the truncated system of
/// its stop rules, the definition's own without them): a stuck or `Trivial` leaf has no successor,
/// and a stop leaf's stop is a fact of its own path, decided within its step without a diagnostic.
/// So it is a final configuration of every completion of the run. These are the leaf's own-path
/// conditions of the per-path principle for claims (re-pin L1-2-fix-1: a contradiction on the
/// leaf's own path voids it, one on another path does not; kink-campaign `OneSided`).
#[must_use]
pub fn work_bound_stuck_terminals(
    execution: &AdaptedExecution,
    context: &BridgeContext<'_>,
    value: &dyn Fn(&Pattern) -> Option<Pattern>,
) -> Vec<ExecutionTerminal> {
    let leaves = &execution.leaves;
    let bounded = leaves
        .last()
        .is_some_and(|last| matches!(last.halt, HaltClass::WorkBound | HaltClass::PollBound));
    // The leaves before a bound leaf, or every leaf of a run no bound cut.
    let explored = &leaves[..leaves.len() - usize::from(bounded)];
    let open = explored.iter().any(open_point_leaf);
    if execution.timed_out
        || execution.stack_stops != 0
        || !execution.facts.passed_stops.is_empty()
        || !(bounded || open)
        || leaves.iter().any(diagnosed)
        || !explored.iter().all(|leaf| {
            open_point_leaf(leaf)
                || matches!(
                    leaf.halt,
                    HaltClass::Stuck
                        | HaltClass::CutPoint
                        | HaltClass::TerminalRule
                        | HaltClass::Trivial
                        | HaltClass::Vacuous
                )
        })
        // A `Trivial` leaf beside an open point is settled only in a run that contradicts no
        // claim: wherever the readings of `rule-blocks-with-undefined-result` could part, a
        // default-mode run takes and records `applied-blocks`, and the one `Trivial` leaf it
        // gives past that decision, a late bottom, rests on a false claim, which the run lists
        // unless it is a conditional `\ceil` equation (see above).
        // The run-level exclusion refuses a run that lists one already (`exclusion`,
        // contradicted claims); the gate states the condition too.
        || (open && crate::execution::contradicts_a_claim(&execution.facts.contradicted_claims))
    {
        return Vec::new();
    }
    let Ok(bridged) = paths_from_execution_values(execution, context, value) else {
        return Vec::new();
    };
    // The ordinal of a path's leaf, when its key names one.
    let ordinal = |key: Option<&str>| key?.strip_prefix("leaf:")?.parse::<usize>().ok();
    let shaped = bridged.paths.iter().all(|path| {
        let stopped = ordinal(path.path_key.as_deref()).is_some_and(|ordinal| {
            (bounded && ordinal == explored.len())
                || explored.get(ordinal).is_some_and(open_point_leaf)
        });
        if stopped {
            !path.complete && path.stop == PathStop::BackendLimit
        } else {
            path.complete
                && path
                    .execution_terminal
                    .as_ref()
                    .is_some_and(|terminal| terminal.kind != ExecutionTerminalKind::SemanticCrash)
        }
    });
    if !shaped {
        return Vec::new();
    }
    bridged
        .paths
        .into_iter()
        .filter_map(|path| {
            let ordinal = ordinal(path.path_key.as_deref())?;
            let terminal = path.execution_terminal?;
            let leaf = explored.get(ordinal)?;
            // An undefined step's pre-step configuration is final as a stuck one is (t02
            // [ruling.kore] (3)); a `Trivial` leaf beside an open point is refused above.
            if !matches!(
                leaf.halt,
                HaltClass::Stuck
                    | HaltClass::CutPoint
                    | HaltClass::TerminalRule
                    | HaltClass::Trivial
            ) || leaf.contradicted_total.is_some()
                || leaf.unwritable.is_some()
                // A halt that carries an open point is no end the run shows
                // (`AdaptedLeaf::open_point`).
                || leaf.open_point().is_some()
            {
                return None;
            }
            let decided = split_state(&leaf.branch.state, context.sorts)
                .ok()?
                .decided_term(value)?;
            (decided == terminal.state
                && matches!(
                    terminal.kind,
                    ExecutionTerminalKind::Normal | ExecutionTerminalKind::Stuck
                ))
            .then_some(terminal)
        })
        .collect()
}

/// Whether `leaf` stopped at an open point: an `Indeterminate` leaf whose cause is k-rust's
/// `open(<parameter>)` halt, a step whose successors depend on a parameter the run's mode takes
/// no reading of (in kink's default mode an undecided one, or a site k-rust stops at in both
/// modes, such as the `hook-at-declared-sort` overlap), or a state whose own normalization
/// (the starting state's, or a successor's) meets one (cause with no rule, k-rust `f856ca2ab`);
/// either takes no reading of it. A leaf whose path took a reading no registry choice takes is
/// adapted to this shape too (`execution::AdaptedLeaf::of`). Any other `Indeterminate`
/// cause, and a `SimplificationError` halt, is not one. A stopped normalization is as sound a
/// stop as a stopped step: every step before it completed without reading the parameter, and
/// under any reading the state's normalization only ends its own path (a `\bottom`) or goes on
/// past it, so it takes none of the run's other terminals away.
#[must_use]
pub fn open_point_leaf(leaf: &crate::execution::AdaptedLeaf) -> bool {
    leaf.halt == HaltClass::Indeterminate
        && matches!(leaf.cause, Some(SearchFailureOutput::OpenPoint { .. }))
}

/// Turns a stepped run into declaration events using one baseline-owned decider; a host's
/// refusal of a stack the decider's judgements needed is [`BridgeFailure::HostStackRefused`].
pub fn paths_from_steps(
    context: &BridgeContext<'_>,
    execution: &SteppedExecution,
    observation: &StepObservation,
    decider: &ObservationDecider<'_>,
) -> Result<BridgedPaths, BridgeFailure> {
    decider
        .host_refusal_during(|| paths_from_judged_steps(context, execution, observation, decider))
        .unwrap_or_else(|refused| Err(BridgeFailure::HostStackRefused(refused)))
}

/// Refuses a stepped run whose marks ([`SteppedExecution::unwritable`]) are not in the shape of
/// its states: a state without its mark could not be told from an unmarked one.
fn stepped_marks_shaped(execution: &SteppedExecution) -> Result<(), BridgeFailure> {
    let shaped = execution.unwritable.len() == execution.states.len()
        && execution
            .unwritable
            .iter()
            .zip(&execution.states)
            .all(|(marks, states)| marks.len() == states.len());
    if shaped {
        Ok(())
    } else {
        Err(BridgeFailure::UndecodableState(
            "stepped state marks differ in shape from the states".to_owned(),
        ))
    }
}

/// Whether k-rust marks the `at`th state of the `leaf`th leaf's sequence `unwritable`
/// ([`SteppedExecution::unwritable_state`]).
fn stepped_unwritable(execution: &SteppedExecution, leaf: usize, at: usize) -> bool {
    execution.unwritable_state(leaf, at).is_some()
}

fn paths_from_judged_steps(
    context: &BridgeContext<'_>,
    execution: &SteppedExecution,
    observation: &StepObservation,
    decider: &ObservationDecider<'_>,
) -> Result<BridgedPaths, BridgeFailure> {
    if execution.adapted.timed_out {
        return Ok(BridgedPaths {
            paths: Vec::new(),
            collection: CollectionEvidence {
                stop: CollectionStop::TimeLimit,
                pending_work: 1,
                empty_search_decision: None,
            },
        });
    }
    if execution.states.len() != execution.adapted.leaves.len() {
        return Err(BridgeFailure::UndecodableState(format!(
            "stepped state count {} differs from leaf count {}",
            execution.states.len(),
            execution.adapted.leaves.len()
        )));
    }
    stepped_marks_shaped(execution)?;
    if execution.adapted.leaves.is_empty() {
        return Err(BridgeFailure::NoLeaves);
    }
    let mut paths = Vec::new();
    for (index, (leaf, states)) in execution
        .adapted
        .leaves
        .iter()
        .zip(&execution.states)
        .enumerate()
    {
        halt_stop(leaf.halt)?;
        // A marked state's KORE is not the state: no question is asked of it, and it is never
        // discarded as unsatisfiable on that KORE's word.
        let feasibility = if leaf.unwritable.is_some() {
            LeafFeasibility::Unknown
        } else {
            decider.shared_leaf_feasibility(&leaf.branch.state)
        };
        if leaf.halt == HaltClass::Vacuous && !diagnosed(leaf) {
            continue;
        }
        if matches!(
            leaf.halt,
            HaltClass::Stuck
                | HaltClass::Trivial
                | HaltClass::DepthBound
                | HaltClass::CutPoint
                | HaltClass::TerminalRule
        ) && feasibility == LeafFeasibility::Unsat
            && !diagnosed(leaf)
        {
            continue;
        }
        let split = split_state(&leaf.branch.state, context.sorts)?;
        let feasible = match feasibility {
            LeafFeasibility::Syntactic => split.predicates.is_empty(),
            LeafFeasibility::Solver => true,
            LeafFeasibility::Unsat | LeafFeasibility::Unknown => false,
        };
        let completed = complete_term(&split, feasible, &|term| decider.terminal_value(term));
        // A stepped run carries no probe, so no leaf of it is a probe's (`halt_stop` above).
        let mapped = match leaf_path(
            leaf.halt,
            false,
            split.decided_term(&|term| decider.terminal_value(term)),
            feasible,
            completed,
            context.classify,
        )? {
            // A state k-rust marks `unwritable` is not its KORE (`execution::unwritable_reason`):
            // no slot takes a term or a witness from it, and its path is no end the run shows.
            // Nor is a state whose halt carries an open point (`AdaptedLeaf::open_point`): it is
            // not shown to be the configurations its term writes.
            _ if diagnosed(leaf) || leaf.unwritable.is_some() || leaf.open_point().is_some() => {
                LeafPath::Incomplete(PathStop::BackendLimit)
            }
            LeafPath::Incomplete(_) if leaf.halt == HaltClass::Indeterminate => {
                LeafPath::Incomplete(indeterminate_stop(leaf.cause.as_ref()))
            }
            mapped => mapped,
        };
        let (complete, stop, execution_terminal) = match mapped {
            LeafPath::Complete(terminal) => {
                // An undefined step's stop names the halt for the report; its terminal is an end
                // classified as a stuck one is (t02 [ruling.kore] (3)).
                let stop = match terminal.kind {
                    _ if leaf.halt == HaltClass::Trivial => PathStop::UndefinedStep,
                    ExecutionTerminalKind::Normal | ExecutionTerminalKind::SemanticCrash => {
                        PathStop::Terminal
                    }
                    ExecutionTerminalKind::Stuck => PathStop::Stuck,
                };
                (true, stop, Some(terminal))
            }
            LeafPath::Incomplete(stop) => (false, stop, None),
        };
        let mut path = PathInput {
            test_id: context.test_id.to_owned(),
            path_ordinal: 0,
            path_key: None,
            complete,
            stop,
            execution_stop: execution_stop(stop),
            execution_terminal,
            events: Vec::new(),
            path_predicate: split.path_predicate(),
            equivalences: Vec::new(),
            inequalities: Vec::new(),
        };
        for (step, pair) in states.windows(2).enumerate() {
            // A state k-rust marks `unwritable` is not its KORE (`execution::unwritable_reason`):
            // no step it begins or ends is judged on it, so each event there is undecided.
            let term = |at: usize| {
                (!stepped_unwritable(execution, index, at))
                    .then(|| term_conjunct(&pair[at - step], context.sorts))
                    .flatten()
            };
            let (before, after) = (term(step), term(step + 1));
            for spec in observation.specs() {
                let presence = match (&before, &after) {
                    (Some(before), Some(after)) => {
                        decider.classify_step(spec, before, Some(after), &path)
                    }
                    _ => StepPresence::Undecided,
                };
                let (payload, presence) = match presence {
                    StepPresence::Certain(payload) => (payload, EventPresence::Certain),
                    StepPresence::Conditional(payload, relations) => {
                        (payload, EventPresence::Conditional(relations))
                    }
                    StepPresence::Absent => continue,
                    StepPresence::Undecided => (Vec::new(), EventPresence::Undecided),
                };
                path.events.push(Event {
                    index: path.events.len(),
                    constructor: spec.constructor.clone(),
                    payload,
                    presence,
                    step: widen(step),
                    emission_ordinal: widen(
                        path.events
                            .iter()
                            .filter(|event| event.step == widen(step))
                            .count(),
                    ),
                });
            }
        }
        paths.push(path);
    }
    canonicalize_step_paths(&mut paths);
    let stop = paths
        .iter()
        .filter(|path| !path.complete)
        .map(|path| path.stop)
        .min()
        .map_or(CollectionStop::SearchExhausted, collection_stop);
    let empty_search_decision = (paths.is_empty() && stop == CollectionStop::SearchExhausted)
        .then_some(EmptySearchDecision);
    Ok(BridgedPaths {
        paths,
        collection: CollectionEvidence {
            stop,
            pending_work: u64::from(stop != CollectionStop::SearchExhausted),
            empty_search_decision,
        },
    })
}

/// A stepped run's canonical paths on a tree built from branch identities.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BridgedTree {
    pub tree: PathTree,
    pub collection: CollectionEvidence,
    pub stats: StepTreeStats,
}

/// Work done by the structural classification memo, before duplicate leaf paths are merged.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct StepTreeStats {
    pub phase1_classifications: usize,
    pub phase1_cache_hits: usize,
}

// All semantic path fields; canonical ordinals and keys are assigned only after de-duplication.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct StepPathKey {
    events: Vec<Event>,
    stop: PathStop,
    terminal: Option<ExecutionTerminal>,
    predicate: Pattern,
    complete: bool,
    execution_stop: ExecutionStop,
    equivalences: Vec<TermRelation>,
    inequalities: Vec<TermRelation>,
}

impl StepPathKey {
    fn of(path: &PathInput) -> Self {
        Self {
            events: path.events.clone(),
            stop: path.stop,
            terminal: path.execution_terminal.clone(),
            predicate: path.path_predicate.clone(),
            complete: path.complete,
            execution_stop: path.execution_stop,
            equivalences: path.equivalences.clone(),
            inequalities: path.inequalities.clone(),
        }
    }
}

/// Builds shared prefixes while retaining `paths_from_steps`' canonical inputs exactly.
/// The structural phase is memoized by declaration and the exact pre/post terms; every
/// deferred relation and feasibility decision still runs under its own raw leaf predicate. A
/// host's refusal of a stack the decider's judgements needed is
/// [`BridgeFailure::HostStackRefused`].
pub fn tree_from_steps(
    context: &BridgeContext<'_>,
    execution: &SteppedExecution,
    observation: &StepObservation,
    decider: &ObservationDecider<'_>,
) -> Result<BridgedTree, BridgeFailure> {
    decider
        .host_refusal_during(|| tree_from_judged_steps(context, execution, observation, decider))
        .unwrap_or_else(|refused| Err(BridgeFailure::HostStackRefused(refused)))
}

fn tree_from_judged_steps(
    context: &BridgeContext<'_>,
    execution: &SteppedExecution,
    observation: &StepObservation,
    decider: &ObservationDecider<'_>,
) -> Result<BridgedTree, BridgeFailure> {
    if execution.adapted.timed_out {
        return Ok(BridgedTree {
            tree: PathTree::new(),
            stats: StepTreeStats::default(),
            collection: CollectionEvidence {
                stop: CollectionStop::TimeLimit,
                pending_work: 1,
                empty_search_decision: None,
            },
        });
    }
    if execution.states.len() != execution.adapted.leaves.len() {
        return Err(BridgeFailure::UndecodableState(format!(
            "stepped state count {} differs from leaf count {}",
            execution.states.len(),
            execution.adapted.leaves.len()
        )));
    }
    stepped_marks_shaped(execution)?;
    if execution.adapted.leaves.is_empty() {
        return Err(BridgeFailure::NoLeaves);
    }
    let mut paths = Vec::new();
    let mut tree = PathTree::new();
    let mut phase1 = BTreeMap::new();
    let mut term_cache = BTreeMap::<Pattern, Option<Pattern>>::new();
    let mut nodes = BTreeMap::new();
    let mut leaf_nodes = BTreeMap::new();
    let mut stats = StepTreeStats::default();
    for (index, (leaf, states)) in execution
        .adapted
        .leaves
        .iter()
        .zip(&execution.states)
        .enumerate()
    {
        halt_stop(leaf.halt)?;
        // A marked state's KORE is not the state: no question is asked of it, and it is never
        // discarded as unsatisfiable on that KORE's word.
        let feasibility = if leaf.unwritable.is_some() {
            LeafFeasibility::Unknown
        } else {
            decider.shared_leaf_feasibility(&leaf.branch.state)
        };
        if leaf.halt == HaltClass::Vacuous && !diagnosed(leaf) {
            continue;
        }
        if matches!(
            leaf.halt,
            HaltClass::Stuck
                | HaltClass::Trivial
                | HaltClass::DepthBound
                | HaltClass::CutPoint
                | HaltClass::TerminalRule
        ) && feasibility == LeafFeasibility::Unsat
            && !diagnosed(leaf)
        {
            continue;
        }
        let split = split_state(&leaf.branch.state, context.sorts)?;
        let feasible = match feasibility {
            LeafFeasibility::Syntactic => split.predicates.is_empty(),
            LeafFeasibility::Solver => true,
            LeafFeasibility::Unsat | LeafFeasibility::Unknown => false,
        };
        let completed = complete_term(&split, feasible, &|term| decider.terminal_value(term));
        // A stepped run carries no probe, so no leaf of it is a probe's (`halt_stop` above).
        let mapped = match leaf_path(
            leaf.halt,
            false,
            split.decided_term(&|term| decider.terminal_value(term)),
            feasible,
            completed,
            context.classify,
        )? {
            // A state k-rust marks `unwritable` is not its KORE (`execution::unwritable_reason`):
            // no slot takes a term or a witness from it, and its path is no end the run shows.
            // Nor is a state whose halt carries an open point (`AdaptedLeaf::open_point`): it is
            // not shown to be the configurations its term writes.
            _ if diagnosed(leaf) || leaf.unwritable.is_some() || leaf.open_point().is_some() => {
                LeafPath::Incomplete(PathStop::BackendLimit)
            }
            LeafPath::Incomplete(_) if leaf.halt == HaltClass::Indeterminate => {
                LeafPath::Incomplete(indeterminate_stop(leaf.cause.as_ref()))
            }
            mapped => mapped,
        };
        let (complete, stop, execution_terminal) = match mapped {
            LeafPath::Complete(terminal) => {
                // An undefined step's stop names the halt for the report; its terminal is an end
                // classified as a stuck one is (t02 [ruling.kore] (3)).
                let stop = match terminal.kind {
                    _ if leaf.halt == HaltClass::Trivial => PathStop::UndefinedStep,
                    ExecutionTerminalKind::Normal | ExecutionTerminalKind::SemanticCrash => {
                        PathStop::Terminal
                    }
                    ExecutionTerminalKind::Stuck => PathStop::Stuck,
                };
                (true, stop, Some(terminal))
            }
            LeafPath::Incomplete(stop) => (false, stop, None),
        };
        let mut path = PathInput {
            test_id: context.test_id.to_owned(),
            path_ordinal: 0,
            path_key: None,
            complete,
            stop,
            execution_stop: execution_stop(stop),
            execution_terminal,
            events: Vec::new(),
            path_predicate: split.path_predicate(),
            equivalences: Vec::new(),
            inequalities: Vec::new(),
        };
        let identities = leaf
            .branch
            .identity
            .iter()
            .filter(|id| !id.rule.starts_with("remainder:"))
            .collect::<Vec<_>>();
        if identities.len() != states.len().saturating_sub(1) {
            return Err(BridgeFailure::UndecodableState(format!(
                "stepped transition count {} differs from identity count {}",
                states.len().saturating_sub(1),
                identities.len()
            )));
        }
        let mut node = PathTree::ROOT;
        for (step, pair) in states.windows(2).enumerate() {
            // As in `paths_from_judged_steps`: a marked state gives no term, so each event of a
            // step it begins or ends is undecided.
            let mut term = |at: usize| {
                if stepped_unwritable(execution, index, at) {
                    return None;
                }
                let state = &pair[at - step];
                term_cache
                    .entry(state.clone())
                    .or_insert_with(|| term_conjunct(state, context.sorts))
                    .clone()
            };
            let (before, after) = (term(step), term(step + 1));
            let first_event = path.events.len();
            for (declaration, spec) in observation.specs().iter().enumerate() {
                let presence = match (&before, &after) {
                    (Some(before), Some(after)) => {
                        let key = (declaration, before.clone(), after.clone());
                        let structural = match phase1.entry(key) {
                            std::collections::btree_map::Entry::Occupied(entry) => {
                                stats.phase1_cache_hits += 1;
                                entry.into_mut()
                            }
                            std::collections::btree_map::Entry::Vacant(entry) => {
                                stats.phase1_classifications += 1;
                                entry.insert(decider.classify_step_phase1(
                                    spec,
                                    before,
                                    Some(after),
                                ))
                            }
                        };
                        decider.classify_step_phase2(spec, structural, &path)
                    }
                    _ => StepPresence::Undecided,
                };
                let (payload, presence) = match presence {
                    StepPresence::Certain(payload) => (payload, EventPresence::Certain),
                    StepPresence::Conditional(payload, relations) => {
                        (payload, EventPresence::Conditional(relations))
                    }
                    StepPresence::Absent => continue,
                    StepPresence::Undecided => (Vec::new(), EventPresence::Undecided),
                };
                path.events.push(Event {
                    index: path.events.len(),
                    constructor: spec.constructor.clone(),
                    payload,
                    presence,
                    step: widen(step),
                    emission_ordinal: widen(
                        path.events
                            .iter()
                            .filter(|event| event.step == widen(step))
                            .count(),
                    ),
                });
            }
            // Equal identities share a node only when their leaf-specific phase-2 events
            // agree. Different predicates can turn the same structural walk into Absent.
            let events = path.events[first_event..].to_vec();
            let key = (node, identities[step].clone(), events.clone());
            node = *nodes.entry(key).or_insert_with(|| {
                tree.add_child(node, events)
                    .expect("parent belongs to this tree")
            });
        }
        leaf_nodes.entry(StepPathKey::of(&path)).or_insert(node);
        paths.push(path);
    }
    canonicalize_step_paths(&mut paths);
    let stop = paths
        .iter()
        .filter(|path| !path.complete)
        .map(|path| path.stop)
        .min()
        .map_or(CollectionStop::SearchExhausted, collection_stop);
    let empty_search_decision = (paths.is_empty() && stop == CollectionStop::SearchExhausted)
        .then_some(EmptySearchDecision);
    for path in paths {
        let node = leaf_nodes[&StepPathKey::of(&path)];
        tree.add_leaf(node, path)
            .expect("node carries exactly this path's events");
    }
    Ok(BridgedTree {
        tree,
        stats,
        collection: CollectionEvidence {
            stop,
            pending_work: u64::from(stop != CollectionStop::SearchExhausted),
            empty_search_decision,
        },
    })
}

fn canonicalize_step_paths(paths: &mut Vec<PathInput>) {
    paths.sort_by(|left, right| {
        left.events
            .iter()
            .map(|event| {
                (
                    &event.constructor,
                    &event.presence,
                    &event.payload,
                    event.step,
                    event.emission_ordinal,
                )
            })
            .cmp(right.events.iter().map(|event| {
                (
                    &event.constructor,
                    &event.presence,
                    &event.payload,
                    event.step,
                    event.emission_ordinal,
                )
            }))
            .then_with(|| left.stop.cmp(&right.stop))
            .then_with(|| left.execution_terminal.cmp(&right.execution_terminal))
            .then_with(|| left.path_predicate.cmp(&right.path_predicate))
            .then_with(|| left.complete.cmp(&right.complete))
            .then_with(|| left.execution_stop.cmp(&right.execution_stop))
            .then_with(|| left.equivalences.cmp(&right.equivalences))
            .then_with(|| left.inequalities.cmp(&right.inequalities))
    });
    paths.dedup_by(|left, right| {
        left.events == right.events
            && left.stop == right.stop
            && left.execution_terminal == right.execution_terminal
            && left.path_predicate == right.path_predicate
            && left.complete == right.complete
            && left.execution_stop == right.execution_stop
            && left.equivalences == right.equivalences
            && left.inequalities == right.inequalities
    });
    for (ordinal, path) in paths.iter_mut().enumerate() {
        path.path_ordinal = ordinal;
        path.path_key = Some(format!("leaf:{ordinal}"));
    }
}

fn term_conjunct(state: &Pattern, sorts: &SymbolSorts) -> Option<Pattern> {
    let sort = sorts.sort_of(state)?;
    let (terms, _) = partition_conjuncts(state.conjuncts_at(&sort));
    match terms.as_slice() {
        [term] => Some((*term).clone()),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::execution::{AdaptedLeaf, ExecutionBudget, StopRules};
    use crate::feasibility::TestInitialState;
    use k_rust::backend::TransitionIdOutput;
    use k_rust::kore::parser::parse_pattern;
    use kink_pattern::{
        Atom, Constructor, EvaluationContext, EvaluationOptions, EventVocabulary, ExecutionBounds,
        PatternArm, PatternOutcome, PatternPlan, SearchPolicy, evaluate,
    };

    use HaltClass as H;
    use LeafFeasibility::{Syntactic as F, Unknown as U};
    use PathStop as P;

    const GROUND: &str = r"Lbla{}()";
    const CRASH: &str = r"Lblcrash{}()";
    const SYMBOLIC: &str = r"X:SortS{}";
    const CONSTRAINED: &str =
        r#"\and{SortS{}}(Lbla{}(), \equals{SortInt{}, SortS{}}(Y:SortInt{}, \dv{SortInt{}}("1")))"#;
    /// The state k-rust reports for a leaf whose path condition became false.
    const BOTTOM: &str = r"\and{SortS{}}(Lbla{}(), \bottom{SortS{}}())";
    /// The state k-rust reports for an initial state whose constraints are false.
    const BARE_BOTTOM: &str = r"\bottom{SortS{}}()";
    const SYMBOLIC_CONSTRAINED: &str = r#"\and{SortS{}}(X:SortS{}, \equals{SortInt{}, SortS{}}(Y:SortInt{}, \dv{SortInt{}}("1")))"#;
    /// A ground term without a terminal value: `Lblf` is not declared in [`independent`]'s
    /// definition.
    const NONVALUE: &str = r"Lblf{}(Lbla{}())";
    /// [`CONSTRAINED`] over [`NONVALUE`].
    const CONSTRAINED_NONVALUE: &str = r#"\and{SortS{}}(Lblf{}(Lbla{}()), \equals{SortInt{}, SortS{}}(Y:SortInt{}, \dv{SortInt{}}("1")))"#;

    #[test]
    fn canonical_step_paths_keep_every_semantically_distinct_field() {
        let term = parse_pattern(GROUND).expect("ground term");
        let relation = kink_pattern::TermRelation {
            left: parse_pattern(SYMBOLIC).expect("variable"),
            right: term.clone(),
        };
        let base = PathInput {
            test_id: "one".into(),
            path_ordinal: 7,
            path_key: Some("old".into()),
            complete: false,
            stop: PathStop::DepthLimit,
            execution_stop: ExecutionStop::DepthLimit,
            execution_terminal: None,
            events: Vec::new(),
            path_predicate: Pattern::Top {
                sort: sorts().sort_of(&term).expect("sort"),
            },
            equivalences: Vec::new(),
            inequalities: Vec::new(),
        };
        let mut variants = vec![base.clone()];
        let mut changed = base.clone();
        changed.events.push(Event {
            index: 0,
            constructor: "event".into(),
            payload: Vec::new(),
            presence: EventPresence::Certain,
            step: 0,
            emission_ordinal: 0,
        });
        variants.push(changed);
        let mut changed = base.clone();
        changed.stop = PathStop::BranchLimit;
        variants.push(changed);
        let mut changed = base.clone();
        changed.execution_terminal = Some(ExecutionTerminal {
            kind: ExecutionTerminalKind::Normal,
            state: term,
        });
        variants.push(changed);
        let mut changed = base.clone();
        changed.path_predicate = parse_pattern(SYMBOLIC).expect("predicate");
        variants.push(changed);
        let mut changed = base.clone();
        changed.complete = true;
        variants.push(changed);
        let mut changed = base.clone();
        changed.execution_stop = ExecutionStop::BranchLimit;
        variants.push(changed);
        let mut changed = base.clone();
        changed.equivalences.push(relation.clone());
        variants.push(changed);
        let mut changed = base.clone();
        changed.inequalities.push(relation);
        variants.push(changed);
        let mut duplicate = base;
        duplicate.test_id = "other".into();
        duplicate.path_ordinal = 99;
        duplicate.path_key = Some("other".into());
        variants.push(duplicate);
        let mut reversed = variants.clone();
        reversed.reverse();
        canonicalize_step_paths(&mut variants);
        canonicalize_step_paths(&mut reversed);
        assert_eq!(variants.len(), 9, "only the non-semantic duplicate merges");
        for path in variants.iter_mut().chain(reversed.iter_mut()) {
            path.test_id = "one".into();
        }
        assert_eq!(
            variants, reversed,
            "input leaf order cannot affect canonical order"
        );
        assert!(
            variants
                .iter()
                .enumerate()
                .all(|(index, path)| path.path_ordinal == index
                    && path.path_key.as_deref() == Some(format!("leaf:{index}").as_str()))
        );
    }

    #[test]
    fn canonical_step_paths_order_by_constructor_before_event_index() {
        let event = |index, constructor: &str| Event {
            index,
            constructor: constructor.into(),
            payload: Vec::new(),
            presence: EventPresence::Certain,
            step: 0,
            emission_ordinal: 0,
        };
        let path = |event| PathInput {
            test_id: "order".into(),
            path_ordinal: 0,
            path_key: None,
            complete: true,
            stop: PathStop::Terminal,
            execution_stop: ExecutionStop::Terminal,
            execution_terminal: None,
            events: vec![event],
            path_predicate: Pattern::Top {
                sort: Sort::Application {
                    name: "SortS".into(),
                    arguments: Vec::new(),
                },
            },
            equivalences: Vec::new(),
            inequalities: Vec::new(),
        };
        let mut paths = vec![path(event(0, "b")), path(event(1, "a"))];
        canonicalize_step_paths(&mut paths);
        assert_eq!(paths[0].events[0].constructor, "a");
        assert_eq!(paths[1].events[0].constructor, "b");
    }

    fn kore(source: &str) -> Pattern {
        parse_pattern(source).expect("test KORE")
    }

    fn sorts() -> SymbolSorts {
        let s = || Sort::Application {
            name: "SortS".to_owned(),
            arguments: Vec::new(),
        };
        SymbolSorts::new([
            ("Lbla".to_owned(), Vec::new(), s()),
            ("Lblcrash".to_owned(), Vec::new(), s()),
            ("Lblf".to_owned(), vec![s()], s()),
        ])
    }

    fn independent(term: &Pattern) -> bool {
        let definition = k_rust_backend::definition::BackendDefinition::internalize(
            &k_rust::kore::parser::parse_definition(
                r"[]
                module MAIN
                    sort SortS{} []
                    symbol Lbla{}() : SortS{} [constructor{}()]
                    symbol Lblcrash{}() : SortS{} [constructor{}()]
                endmodule []",
            )
            .expect("KORE"),
            "MAIN",
        )
        .expect("definition");
        ObservationDecider::new(
            &definition,
            &k_rust_backend::smt::NoSolver,
            TestInitialState::of_test(term),
        )
        .definition_independent(term)
    }

    fn classify(term: &Pattern) -> ExecutionTerminalKind {
        if *term == parse_pattern(CRASH).expect("crash term") {
            ExecutionTerminalKind::SemanticCrash
        } else {
            ExecutionTerminalKind::Normal
        }
    }

    /// A branch with one committed transition and no declaration events.
    fn branch(marker: usize, state: &str) -> AdaptedBranch {
        AdaptedBranch {
            identity: vec![TransitionIdOutput {
                rule: format!("rule-{marker}"),
                target: format!("target-{marker}"),
            }],
            state: kore(state),
            depth: 1,
            trace: Vec::new(),
        }
    }

    /// Evaluates a plan whose only event never occurs: the outcome is `NoMatch` exactly
    /// when the bridged evidence is complete.
    fn absence(bridged: &BridgedPaths) -> PatternOutcome {
        occurrence(bridged, "never")
    }

    /// Supplies a scripted event to every bridged path to test real-prefix evidence.
    fn presence(bridged: &BridgedPaths) -> PatternOutcome {
        let mut bridged = bridged.clone();
        for path in &mut bridged.paths {
            path.events.push(Event {
                index: 0,
                constructor: "fired".into(),
                payload: Vec::new(),
                presence: EventPresence::Certain,
                step: 0,
                emission_ordinal: 0,
            });
        }
        occurrence(&bridged, "fired")
    }

    fn occurrence(bridged: &BridgedPaths, constructor: &str) -> PatternOutcome {
        let vocabulary = EventVocabulary::new(
            ["never", "fired"]
                .into_iter()
                .map(|name| Constructor {
                    name: name.to_owned(),
                    payload_sorts: Vec::new(),
                })
                .collect(),
        )
        .expect("vocabulary");
        let plan = PatternPlan::new(
            &vocabulary,
            Vec::new(),
            vec![PatternArm {
                atoms: vec![Atom {
                    constructor: constructor.to_owned(),
                    payload: Vec::new(),
                }],
                relations: Vec::new(),
            }],
            None,
        )
        .expect("plan");
        let context = EvaluationContext {
            test_id: "t".to_owned(),
            bounds: ExecutionBounds {
                depth: None,
                time_ms: Some(1000),
                branches: None,
                results: None,
            },
            vocabulary,
            symbol_sorts: sorts(),
        };
        evaluate(
            &context,
            &plan,
            &bridged.paths,
            &bridged.collection,
            None,
            EvaluationOptions {
                stable_path_keys: true,
                search_policy: SearchPolicy::Exhaustive,
                input_error: false,
            },
        )
        .expect("bridged paths evaluate")
        .outcome
    }

    fn bridge_context<'a>(sorts: &'a SymbolSorts) -> BridgeContext<'a> {
        BridgeContext {
            test_id: "t",
            classify: &classify,
            sorts,
        }
    }

    /// One adapted leaf over [`branch`] `0`, with the adapter's evidence.
    fn leaf(halt: HaltClass, state: &str, feasibility: LeafFeasibility, depth: u64) -> AdaptedLeaf {
        let mut branch = branch(0, state);
        branch.depth = depth;
        AdaptedLeaf {
            halt,
            feasibility,
            cause: None,
            branch,
            diagnostics: Vec::new(),
            candidate_diagnostics: Vec::new(),
            remainder_diagnostics: Vec::new(),
            undefined_rule: None,
            contradicted_total: None,
            proposal: None,
            unwritable: None,
            probe: None,
            readings: Vec::new(),
        }
    }

    /// A function application is read from every final leaf whose state k-rust normalised: a
    /// stuck leaf, an undefined step, an indeterminate one and a stop's, each function once with
    /// its first application in pre-order and the leaf's halt; never from a bound or a branch,
    /// whose state may hold an application a later step reduces or was never normalised.
    #[test]
    fn open_applications_read_every_normalised_end() {
        let state = r"Lblg{}(Lblf{}(Lbla{}()), Lblf{}(Lblb{}()), Lblh{}())";
        let functions = BTreeSet::from(["Lblf".to_owned(), "Lblh".to_owned()]);
        let read = [
            H::Stuck,
            H::Trivial,
            H::Indeterminate,
            H::CutPoint,
            H::TerminalRule,
        ];
        for halt in HaltClass::ALL {
            let open = open_applications(&leaf(halt, state, U, 3), &functions);
            if !read.contains(&halt) {
                assert_eq!(open, [], "{halt:?}");
                continue;
            }
            let named = open
                .iter()
                .map(|open| {
                    (
                        open.symbol.as_str(),
                        open.application.to_string(),
                        open.halt,
                        open.depth,
                    )
                })
                .collect::<Vec<_>>();
            assert_eq!(
                named,
                [
                    ("Lblf", r"Lblf{}(Lbla{}())".to_owned(), halt, 3),
                    ("Lblh", r"Lblh{}()".to_owned(), halt, 3),
                ],
                "{halt:?}"
            );
        }
    }

    /// The applications a reader ties an undecided leaf to are read from its path predicates as
    /// well as its state, on the same leaves; the applications named as what the end holds are
    /// read from the state alone.
    #[test]
    fn open_symbols_read_the_path_predicates_too() {
        let state = r"\and{SortGeneratedTopCell{}}(Lblg{}(Lblh{}()), \ceil{SortVal{}, SortGeneratedTopCell{}}(Lblf{}(Lbla{}())))";
        let functions = BTreeSet::from(["Lblf".to_owned(), "Lblh".to_owned()]);
        for halt in HaltClass::ALL {
            let read = leaf(halt, state, U, 0);
            let named = open_applications(&read, &functions)
                .into_iter()
                .map(|open| open.symbol)
                .collect::<Vec<_>>();
            let tied = open_symbols(&read, &functions);
            if open_applications(&leaf(halt, r"Lblh{}()", U, 0), &functions).is_empty() {
                assert_eq!((named, tied), (vec![], BTreeSet::new()), "{halt:?}");
            } else {
                assert_eq!(named, ["Lblh"], "{halt:?}");
                assert_eq!(
                    tied,
                    BTreeSet::from(["Lblf".to_owned(), "Lblh".to_owned()]),
                    "{halt:?}"
                );
            }
        }
    }

    /// What one leaf becomes.
    #[derive(Clone, Copy, Debug)]
    enum Expected {
        /// The adapter's contract excludes the halt.
        Violation,
        /// A complete path with this terminal kind and terminal term.
        Complete(ExecutionTerminalKind, &'static str),
        Incomplete(PathStop),
        /// No path: the leaf is proved to have no instance.
        Discarded(DiscardReason),
    }

    /// One row: halt, leaf state, adapter feasibility, depth, expected path.
    type Row = (HaltClass, &'static str, LeafFeasibility, u64, Expected);

    /// The leaf mapping in both profiles. A decided or feasible `Trivial` leaf is a complete
    /// undefined step whose prefix witnesses a match; an undecided one is `SolverUnknown`; a
    /// refuted leaf adds no path.
    #[test]
    fn execution_leaf_rows_map_to_paths() {
        use ExecutionTerminalKind::{Normal, SemanticCrash};
        use Expected::{Complete, Discarded, Incomplete, Violation};
        use LeafFeasibility::{Solver as Z, Unsat as N};
        #[rustfmt::skip]
        let rows: [Row; 66] = [
            // Halts without solver facts.
            (H::Stuck, GROUND, U, 1, Complete(Normal, GROUND)),
            (H::Stuck, CRASH, U, 1, Complete(SemanticCrash, CRASH)),
            (H::Stuck, SYMBOLIC, U, 1, Incomplete(P::SolverUnknown)),
            (H::Stuck, CONSTRAINED, U, 1, Incomplete(P::SolverUnknown)),
            // An undefined step completes like a stuck leaf, classified as one is.
            (H::Trivial, GROUND, U, 1, Complete(Normal, GROUND)),
            (H::Trivial, CRASH, U, 1, Complete(SemanticCrash, CRASH)),
            (H::Trivial, SYMBOLIC, F, 1, Complete(Normal, SYMBOLIC)),
            (H::Vacuous, GROUND, U, 1, Discarded(DiscardReason::Vacuous)),
            (H::Branch, GROUND, U, 1, Violation),
            // CF-21: a stop leaf (admitted only for a request that selected its rule) is a final
            // configuration of the truncated system, read as a stuck leaf is: complete for a
            // decided or feasible state with a terminal value, classified by its term, and
            // discarded when refuted. Before: a contract violation (kink sent no stop rule).
            (H::CutPoint, GROUND, U, 1, Complete(Normal, GROUND)),
            (H::CutPoint, CRASH, U, 1, Complete(SemanticCrash, CRASH)),
            (H::CutPoint, SYMBOLIC, U, 1, Incomplete(P::SolverUnknown)),
            (H::CutPoint, SYMBOLIC, F, 1, Complete(Normal, SYMBOLIC)),
            (H::CutPoint, CONSTRAINED, Z, 1, Complete(Normal, GROUND)),
            (H::CutPoint, CONSTRAINED, N, 1, Discarded(DiscardReason::Unsat)),
            (H::TerminalRule, GROUND, U, 1, Complete(Normal, GROUND)),
            (H::TerminalRule, CRASH, U, 1, Complete(SemanticCrash, CRASH)),
            (H::TerminalRule, SYMBOLIC, U, 1, Incomplete(P::SolverUnknown)),
            (H::TerminalRule, SYMBOLIC, F, 1, Complete(Normal, SYMBOLIC)),
            (H::TerminalRule, CONSTRAINED, Z, 1, Complete(Normal, GROUND)),
            (H::TerminalRule, CONSTRAINED, N, 1, Discarded(DiscardReason::Unsat)),
            (H::DepthBound, GROUND, U, 1, Incomplete(P::DepthLimit)),
            (H::DepthBound, SYMBOLIC, U, 1, Incomplete(P::SolverUnknown)),
            (H::DepthBound, SYMBOLIC, F, 1, Incomplete(P::DepthLimit)),
            (H::DepthBound, CONSTRAINED, U, 1, Incomplete(P::SolverUnknown)),
            // A syntactic claim over a state that still splits off a path condition is ignored.
            (H::DepthBound, CONSTRAINED, F, 1, Incomplete(P::SolverUnknown)),
            // Re-pin R0b deliverable 4 (finding A-11): a breadth-bound state was never normalised,
            // so it gives no real prefix (no `Match` witness) and no term: `BackendLimit` whatever
            // the adapter showed. Before: `BranchLimit` (a real prefix) when decided or feasible,
            // `SolverUnknown` otherwise.
            (H::BreadthBound, GROUND, U, 1, Incomplete(P::BackendLimit)),
            (H::BreadthBound, SYMBOLIC, U, 1, Incomplete(P::BackendLimit)),
            (H::BreadthBound, SYMBOLIC, F, 1, Incomplete(P::BackendLimit)),
            (H::Indeterminate, GROUND, U, 1, Incomplete(P::BackendLimit)),
            (H::Indeterminate, SYMBOLIC, F, 1, Incomplete(P::BackendLimit)),
            (H::UnsupportedHook, GROUND, U, 1, Incomplete(P::BackendLimit)),
            (H::SimplificationError, GROUND, U, 1, Incomplete(P::BackendLimit)),
            (H::Timeout, GROUND, U, 1, Violation),
            (H::Timeout, CONSTRAINED, U, 1, Violation),
            // Re-pin L1-1 (finding A-03): every request answers a cancellation with an error, so
            // a cancelled leaf is a contract violation. Before: `Error` (incomplete).
            (H::Cancelled, GROUND, U, 1, Violation),
            // Re-pin L1-1 (findings A-05, A-11): a work-bound leaf (admitted only for a request
            // with `max_work`) is unnormalised: no real prefix, no term, never discarded, whatever
            // the adapter showed. Before: a contract violation (kink sent no max_work).
            (H::WorkBound, GROUND, U, 1, Incomplete(P::BackendLimit)),
            (H::WorkBound, GROUND, F, 1, Incomplete(P::BackendLimit)),
            (H::WorkBound, SYMBOLIC, F, 1, Incomplete(P::BackendLimit)),
            (H::WorkBound, CONSTRAINED, N, 1, Incomplete(P::BackendLimit)),
            // FB45-KINK: a poll-bound leaf (admitted only for a request with `max_polls`) is the
            // state its expansion stood at when the bound stopped it, as a work-bound one is no
            // reached result. Before: read as cancelled, a contract violation.
            (H::PollBound, GROUND, U, 1, Incomplete(P::BackendLimit)),
            (H::PollBound, SYMBOLIC, F, 1, Incomplete(P::BackendLimit)),
            (H::Vacuous, BOTTOM, U, 1, Discarded(DiscardReason::Vacuous)),
            // A `Stuck` halt holds for every instance of its state, in both profiles. A
            // constrained or symbolic stuck leaf completes when its state was shown feasible
            // (syntactically, or by an exact solver `Sat`). The symbolic syntactic row was
            // `SolverUnknown` before k-rust
            // offered every rule to a non-rigid top (KK-54) and stated the stuck contract (KK-55).
            (H::Stuck, CONSTRAINED, Z, 1, Complete(Normal, GROUND)),
            (H::Stuck, SYMBOLIC, F, 1, Complete(Normal, SYMBOLIC)),
            (H::Stuck, SYMBOLIC_CONSTRAINED, Z, 1, Complete(Normal, SYMBOLIC)),
            // A solver-feasible cut keeps its limit and real prefix; coverage is not needed.
            (H::DepthBound, CONSTRAINED, Z, 1, Incomplete(P::DepthLimit)),
            // Re-pin R0b (A-11): a breadth-bound leaf keeps no real prefix (was `BranchLimit`).
            (H::BreadthBound, SYMBOLIC_CONSTRAINED, Z, 1, Incomplete(P::BackendLimit)),
            // A refuted predicate discards a stuck, trivial or depth-bound leaf.
            (H::Stuck, CONSTRAINED, N, 1, Discarded(DiscardReason::Unsat)),
            (H::Stuck, CONSTRAINED, N, 0, Discarded(DiscardReason::Unsat)),
            (H::DepthBound, CONSTRAINED, N, 1, Discarded(DiscardReason::Unsat)),
            // Re-pin R0b (A-11): a refuted breadth-bound leaf is kept, so its run stays incomplete
            // (was `Discarded(Unsat)`).
            (H::BreadthBound, CONSTRAINED, N, 1, Incomplete(P::BackendLimit)),
            // Backend-limited leaves are kept; refuted trivial leaves are discarded.
            (H::Indeterminate, CONSTRAINED, N, 1, Incomplete(P::BackendLimit)),
            (H::Trivial, CONSTRAINED, N, 0, Discarded(DiscardReason::Unsat)),
            (H::Trivial, CONSTRAINED, U, 1, Incomplete(P::SolverUnknown)),
            (H::Trivial, CONSTRAINED, Z, 1, Complete(Normal, GROUND)),
            (H::Trivial, GROUND, F, 1, Complete(Normal, GROUND)),
            // A vacuous leaf is discarded at any depth.
            (H::Vacuous, BOTTOM, U, 0, Discarded(DiscardReason::Vacuous)),
            (H::Vacuous, BARE_BOTTOM, U, 0, Discarded(DiscardReason::Vacuous)),
            (H::Vacuous, BARE_BOTTOM, U, 1, Discarded(DiscardReason::Vacuous)),
            // The contract is checked before anything is discarded.
            (H::Timeout, CONSTRAINED, N, 0, Violation),
            (H::Branch, BOTTOM, U, 0, Violation),
            // No request asks a stop condition, so a stop-undecided leaf is outside the contract.
            (H::StopUndecided, CONSTRAINED, N, 0, Violation),
            // A probe's leaf without the probe's answer is of a request without a probe, outside
            // the contract (`a_probe_leaf_is_a_path_the_probe_cut` reads one with its answer).
            (H::ProbeDifference, CONSTRAINED, N, 0, Violation),
            (H::ProbeDone, CONSTRAINED, N, 0, Violation),
            // A mark's halt is never a leaf's.
            (H::ProbeMark, CONSTRAINED, N, 0, Violation),
        ];
        let covered = rows
            .iter()
            .map(|(halt, ..)| *halt)
            .collect::<std::collections::BTreeSet<_>>();
        assert_eq!(covered.into_iter().collect::<Vec<_>>(), HaltClass::ALL);
        let sorts = sorts();
        for row in rows {
            check_row(row, &|execution| {
                paths_from_execution(execution, &bridge_context(&sorts), &independent)
            });
        }
        // The path predicate keeps the constrained leaf's condition.
        let constrained = kore(CONSTRAINED);
        let split = split_state(&constrained, &sorts).expect("split");
        assert_eq!(
            split.decided_term(&|t| independent(t).then(|| t.clone())),
            None
        );
        assert!(matches!(split.path_predicate(), Pattern::Equals { .. }));
    }

    /// KINK-observation-traces T3a: a probe's leaf, which only a request with a probe yields and
    /// which then carries the probe's answer, is a path the probe cut: incomplete, its stop
    /// `ResultLimit` with a real prefix for a decided or feasible state and `SolverUnknown`
    /// otherwise, never discarded (a run a probe cut is no exhausted search), and `BackendLimit`
    /// when diagnosed, as every leaf. A probe's halt without an answer is outside the contract
    /// (the request carried no probe), and so is an answer on another halt; every other halt
    /// maps as without an answer.
    #[test]
    fn a_probe_leaf_is_a_path_the_probe_cut() {
        use Expected::{Incomplete, Violation};
        use LeafFeasibility::{Solver as Z, Unsat as N};
        let answer = |reason: Option<&str>| crate::execution::ProbeEnd {
            rule: "r".to_owned(),
            side: crate::execution::StopSide::After,
            reason: reason.map(str::to_owned),
            cycle: None,
        };
        let sorts = sorts();
        let bridge = |execution: &AdaptedExecution| {
            paths_from_execution(execution, &bridge_context(&sorts), &independent)
        };
        for (halt, reason) in [(H::ProbeDifference, Some("differs")), (H::ProbeDone, None)] {
            #[rustfmt::skip]
            let rows: [Row; 6] = [
                (halt, GROUND, U, 2, Incomplete(P::ResultLimit)),
                (halt, CRASH, U, 2, Incomplete(P::ResultLimit)),
                (halt, SYMBOLIC, U, 2, Incomplete(P::SolverUnknown)),
                (halt, SYMBOLIC, F, 2, Incomplete(P::ResultLimit)),
                (halt, CONSTRAINED, Z, 2, Incomplete(P::ResultLimit)),
                // Refuted, yet kept: never an empty search.
                (halt, CONSTRAINED, N, 2, Incomplete(P::SolverUnknown)),
            ];
            for row in rows {
                check_probed_row(row, Some(answer(reason)), &bridge);
            }
            // Without the answer the request carried no probe.
            check_row((halt, GROUND, U, 2, Violation), &bridge);
            assert_eq!(probed_halt_stop(halt, false), halt_stop(halt));
            assert_eq!(probed_halt_stop(halt, true), Ok(Some(P::ResultLimit)));
            // A diagnosed probe leaf is incomplete without a real prefix.
            let mut diagnosed = leaf(halt, GROUND, U, 2);
            diagnosed.probe = Some(answer(reason));
            diagnosed.diagnostics.push(
                k_rust::backend::BackendDiagnosticOutput::UnsupportedHookUnevaluated {
                    hook: "TEST.hook".into(),
                    reason: "unavailable".into(),
                    resource_bound: false,
                },
            );
            assert_eq!(discarded(&diagnosed), None);
            let execution = AdaptedExecution {
                leaves: vec![diagnosed],
                effects: Vec::new(),
                timed_out: false,
            timeout_phase: None,
                stack_stops: 0,
                modality: crate::execution::ResultModality::PathSet,
                work: 0,
                polls: 0,
                coverage: None,
                facts: crate::execution::RunFacts::default(),
                state_matches: None,
                extra_state_matches: Vec::new(),
            };
            let bridged = bridge(&execution).expect("bridged");
            assert_eq!(bridged.paths[0].stop, P::BackendLimit);
        }
        for halt in HaltClass::ALL {
            if halt.is_probe() {
                continue;
            }
            // An answer on another halt is outside the contract; without one, as before.
            let mut answered = leaf(halt, GROUND, U, 1);
            answered.probe = Some(answer(None));
            assert_eq!(
                leaf_stop(&answered),
                Err(BridgeFailure::ContractViolation(halt)),
                "{halt:?}"
            );
            assert_eq!(
                leaf_stop(&leaf(halt, GROUND, U, 1)),
                halt_stop(halt),
                "{halt:?}"
            );
            assert_eq!(probed_halt_stop(halt, true), halt_stop(halt), "{halt:?}");
        }
    }

    /// R2-1 step 2: a mark ([`crate::execution::AdaptedMark`]) is read alone as the one leaf of
    /// the run a `Differs` answer would have cut at its point: for every state and feasibility a
    /// probe leaf is read with, diagnosed or not, its path is that leaf's path but for its key
    /// (`mark:<index>`), and so is the collection. A mark's leaf without its latch, a leaf of
    /// another halt read as a mark, and a mark's halt read as a leaf, with its latch or without,
    /// are outside the contract.
    #[test]
    fn a_mark_is_read_as_the_difference_leaf_of_its_point() {
        use LeafFeasibility::{Solver as Z, Unsat as N};
        let answer = || crate::execution::ProbeEnd {
            rule: "r".to_owned(),
            side: crate::execution::StopSide::Before,
            reason: Some("seen".to_owned()),
            cycle: None,
        };
        let sorts = sorts();
        let context = bridge_context(&sorts);
        let value = |term: &Pattern| independent(term).then(|| term.clone());
        let execution = |leaf: AdaptedLeaf| AdaptedExecution {
            leaves: vec![leaf],
            effects: Vec::new(),
            timed_out: false,
            timeout_phase: None,
            stack_stops: 0,
            modality: crate::execution::ResultModality::PathSet,
            work: 0,
            polls: 0,
            coverage: None,
            facts: crate::execution::RunFacts::default(),
            state_matches: None,
            extra_state_matches: Vec::new(),
        };
        let mark = |leaf: AdaptedLeaf| crate::execution::AdaptedMark {
            index: 3,
            execution: execution(leaf.clone()),
            leaf,
            facts: crate::execution::RunFacts::default(),
            stack_stops: 0,
            analysis_cut: None,
        };
        for (state, feasibility) in [
            (GROUND, U),
            (CRASH, U),
            (SYMBOLIC, U),
            (SYMBOLIC, F),
            (CONSTRAINED, Z),
            (CONSTRAINED, N),
        ] {
            for diagnosed in [false, true] {
                let id = format!("{state} {feasibility:?} diagnosed={diagnosed}");
                let mut cut = leaf(H::ProbeDifference, state, feasibility, 2);
                cut.probe = Some(answer());
                if diagnosed {
                    cut.diagnostics.push(
                        k_rust::backend::BackendDiagnosticOutput::UnsupportedHookUnevaluated {
                            hook: "TEST.hook".into(),
                            reason: "unavailable".into(),
                            resource_bound: false,
                        },
                    );
                }
                let marked = mark(AdaptedLeaf {
                    halt: H::ProbeMark,
                    ..cut.clone()
                });
                let cut = paths_from_execution_values(&execution(cut), &context, &value)
                    .unwrap_or_else(|failure| panic!("{id}: {failure:?}"));
                let read = mark_paths(&marked, &context, &value)
                    .unwrap_or_else(|failure| panic!("{id}: {failure:?}"));
                let ([cut_path], [read_path]) = (cut.paths.as_slice(), read.paths.as_slice())
                else {
                    panic!("{id}: one path each: {cut:?} {read:?}");
                };
                assert_eq!(read_path.path_key.as_deref(), Some("mark:3"), "{id}");
                assert_eq!(
                    PathInput {
                        path_key: None,
                        ..read_path.clone()
                    },
                    PathInput {
                        path_key: None,
                        ..cut_path.clone()
                    },
                    "{id}"
                );
                assert_eq!(read.collection, cut.collection, "{id}");
                assert_eq!(
                    read_path.stop,
                    match (diagnosed, state, feasibility) {
                        (true, ..) => P::BackendLimit,
                        (false, SYMBOLIC, U) | (false, CONSTRAINED, N) => P::SolverUnknown,
                        _ => P::ResultLimit,
                    },
                    "{id}"
                );
            }
        }
        let mut unlatched = leaf(H::ProbeMark, GROUND, U, 2);
        assert_eq!(
            mark_paths(&mark(unlatched.clone()), &context, &value),
            Err(BridgeFailure::ContractViolation(H::ProbeMark))
        );
        assert_eq!(
            leaf_stop(&unlatched),
            Err(BridgeFailure::ContractViolation(H::ProbeMark))
        );
        unlatched.probe = Some(answer());
        assert_eq!(
            leaf_stop(&unlatched),
            Err(BridgeFailure::ContractViolation(H::ProbeMark))
        );
        assert_eq!(
            paths_from_execution_values(&execution(unlatched), &context, &value),
            Err(BridgeFailure::ContractViolation(H::ProbeMark))
        );
        for halt in HaltClass::ALL
            .into_iter()
            .filter(|halt| *halt != H::ProbeMark)
        {
            let mut other = leaf(halt, GROUND, U, 2);
            other.probe = Some(answer());
            assert_eq!(
                mark_paths(&mark(other), &context, &value),
                Err(BridgeFailure::ContractViolation(halt)),
                "{halt:?}"
            );
        }
    }

    /// EXECUNWRIT-2: a mark whose state k-rust marks `unwritable` (k-rust's probe marks carry
    /// their leaves' marks since `ProbeMark::hooked_symbols`; `AdaptedLeaf::of` keeps the mark)
    /// is no path end: its path is `BackendLimit`, with no terminal and no real prefix, so no
    /// slot reads its state and no kill rests on it. The same mark unmarked, a ground state the
    /// adapter showed feasible, keeps a real prefix (`ResultLimit`).
    #[test]
    fn a_marked_mark_state_is_no_path_end() {
        let sorts = sorts();
        let context = bridge_context(&sorts);
        let value = |term: &Pattern| independent(term).then(|| term.clone());
        let mut point = leaf(H::ProbeMark, GROUND, F, 2);
        point.probe = Some(crate::execution::ProbeEnd {
            rule: "r".to_owned(),
            side: crate::execution::StopSide::Before,
            reason: Some("seen".to_owned()),
            cycle: None,
        });
        let mark = |leaf: AdaptedLeaf| crate::execution::AdaptedMark {
            index: 0,
            execution: AdaptedExecution {
                leaves: vec![leaf.clone()],
                effects: Vec::new(),
                timed_out: false,
            timeout_phase: None,
                stack_stops: 0,
                modality: crate::execution::ResultModality::PathSet,
                work: 0,
                polls: 0,
                coverage: None,
                facts: crate::execution::RunFacts::default(),
                state_matches: None,
                extra_state_matches: Vec::new(),
            },
            leaf,
            facts: crate::execution::RunFacts::default(),
            stack_stops: 0,
            analysis_cut: None,
        };
        let read = |leaf: AdaptedLeaf| {
            let read = mark_paths(&mark(leaf), &context, &value).expect("a mark's path");
            let [path] = read.paths.as_slice() else {
                panic!("one path: {read:?}");
            };
            path.clone()
        };
        let unmarked = read(point.clone());
        assert_eq!(unmarked.stop, P::ResultLimit);
        assert!(unmarked.stop.has_real_prefix());
        point.unwritable = Some(k_rust::backend::UnwritableOutput {
            sort: "SortL{}".to_owned(),
            role: k_rust::backend::CollectionRoleOutput::Unit,
            entry: "kk:t794-collection-sort-keys".to_owned(),
        });
        let marked = read(point);
        assert_eq!(marked.stop, P::BackendLimit);
        assert!(!marked.complete);
        assert!(!marked.stop.has_real_prefix());
        assert_eq!(marked.execution_terminal, None);
    }

    /// Checks that `bridge` maps the one leaf of `row` as the row expects.
    fn check_row(
        row: Row,
        bridge: &dyn Fn(&AdaptedExecution) -> Result<BridgedPaths, BridgeFailure>,
    ) {
        check_probed_row(row, None, bridge);
    }

    /// [`check_row`] with a leaf that carries the probe answer `probe`.
    fn check_probed_row(
        (halt, state, feasibility, depth, expected): Row,
        probe: Option<crate::execution::ProbeEnd>,
        bridge: &dyn Fn(&AdaptedExecution) -> Result<BridgedPaths, BridgeFailure>,
    ) {
        use Expected::{Complete, Discarded, Incomplete, Violation};
        let id = format!("{halt:?} {state} {feasibility:?} depth={depth} probe={probe:?}");
        let mut leaf = leaf(halt, state, feasibility, depth);
        leaf.probe = probe;
        let execution = AdaptedExecution {
            leaves: vec![leaf],
            effects: Vec::new(),
            timed_out: false,
            timeout_phase: None,
            stack_stops: 0,
            modality: crate::execution::ResultModality::PathSet,
            work: 0,
            polls: 0,
            coverage: None,
            facts: crate::execution::RunFacts::default(),
            state_matches: None,
            extra_state_matches: Vec::new(),
        };
        assert_eq!(
            discarded(&execution.leaves[0]),
            match expected {
                Discarded(reason) => Some(reason),
                _ => None,
            },
            "{id}"
        );
        let bridged = bridge(&execution);
        if let Violation = expected {
            assert_eq!(bridged, Err(BridgeFailure::ContractViolation(halt)), "{id}");
            return;
        }
        let bridged = bridged.unwrap_or_else(|failure| panic!("{id}: {failure:?}"));
        if let Discarded(_) = expected {
            assert!(bridged.paths.is_empty(), "{id}");
            assert_eq!(
                bridged.collection,
                CollectionEvidence {
                    stop: CollectionStop::SearchExhausted,
                    pending_work: 0,
                    empty_search_decision: Some(EmptySearchDecision),
                },
                "{id}"
            );
            assert_eq!(absence(&bridged), PatternOutcome::NoMatch, "{id}");
            assert_eq!(presence(&bridged), PatternOutcome::NoMatch, "{id}");
            return;
        }
        let [path] = bridged.paths.as_slice() else {
            panic!("{id}: one path");
        };
        assert_eq!(path.path_key.as_deref(), Some("leaf:0"), "{id}");
        assert_eq!(bridged.collection.empty_search_decision, None, "{id}");
        match expected {
            Complete(kind, term) => {
                assert!(path.complete, "{id}");
                let stop = if halt == H::Trivial {
                    P::UndefinedStep
                } else {
                    P::Terminal
                };
                assert_eq!(path.stop, stop, "{id}");
                let terminal = path.execution_terminal.as_ref().expect("terminal");
                assert_eq!(terminal.kind, kind, "{id}");
                assert_eq!(terminal.state, parse_pattern(term).expect("term"), "{id}");
                assert_eq!(
                    bridged.collection.stop,
                    CollectionStop::SearchExhausted,
                    "{id}"
                );
                assert_eq!(absence(&bridged), PatternOutcome::NoMatch, "{id}");
                assert_eq!(presence(&bridged), PatternOutcome::Match, "{id}");
            }
            Incomplete(stop) => {
                assert!(!path.complete, "{id}");
                assert_eq!(path.stop, stop, "{id}");
                assert_eq!(bridged.collection.stop, collection_stop(stop), "{id}");
                assert_ne!(absence(&bridged), PatternOutcome::NoMatch, "{id}");
                let real = matches!(
                    stop,
                    P::DepthLimit | P::BranchLimit | P::TimeLimit | P::ResultLimit
                );
                assert_eq!(
                    presence(&bridged),
                    if real {
                        PatternOutcome::Match
                    } else {
                        PatternOutcome::Unknown
                    },
                    "{id}"
                );
            }
            Violation | Discarded(_) => unreachable!(),
        }
    }

    /// An undefined step's leaf completes on the bar a stuck leaf does (t02 [ruling.kore] (3);
    /// kink R1-UNDEF-REVERT, which retires kink27 R3-UNDEF-BRIDGE's existence alone): its
    /// pre-step configuration is final and an end, compared as data, so it needs a terminal value
    /// of a feasible state, and `classify` names its kind as it names a stuck leaf's.
    #[test]
    fn an_undefined_step_completes_as_a_stuck_leaf_does() {
        use ExecutionTerminalKind::Normal;
        use Expected::{Complete, Incomplete};
        use LeafFeasibility::Solver as Z;
        #[rustfmt::skip]
        let rows: [(HaltClass, &str, LeafFeasibility, Expected); 8] = [
            // No terminal value: the leaf stays unknown, whether or not its configuration exists.
            (H::Trivial, NONVALUE, U, Incomplete(P::SolverUnknown)),
            (H::Trivial, CONSTRAINED_NONVALUE, Z, Incomplete(P::SolverUnknown)),
            (H::Trivial, CONSTRAINED_NONVALUE, U, Incomplete(P::SolverUnknown)),
            (H::Trivial, SYMBOLIC, U, Incomplete(P::SolverUnknown)),
            // A terminal value completes it, classified.
            (H::Trivial, GROUND, U, Complete(Normal, GROUND)),
            // The same rows for a stuck leaf.
            (H::Stuck, NONVALUE, U, Incomplete(P::SolverUnknown)),
            (H::Stuck, GROUND, U, Complete(Normal, GROUND)),
            (H::DepthBound, NONVALUE, U, Incomplete(P::SolverUnknown)),
        ];
        let sorts = sorts();
        let value = |term: &Pattern| independent(term).then(|| term.clone());
        for (halt, state, feasibility, expected) in rows {
            check_row((halt, state, feasibility, 1, expected), &|execution| {
                paths_from_execution_values(execution, &bridge_context(&sorts), &value)
            });
        }
    }

    /// `leaf_term` reads a leaf known by its state and halt alone (fz26 FZ-COMPARABLE-B): a
    /// decided state's term, `Undecided` for a constrained or symbolic one (no feasibility is
    /// known), `Discarded` for a vacuous leaf, and the bridge's contract refusal for a halt outside
    /// it. Where the adapter showed no feasibility, it agrees with `leaf_terms`.
    #[test]
    fn a_leaf_term_is_read_from_the_state_and_halt_alone() {
        let sorts = sorts();
        let term = |source: &str, halt| {
            leaf_term(&parse_pattern(source).expect("test KORE"), halt, &sorts)
        };
        let ground = parse_pattern(GROUND).expect("ground term");
        for halt in [H::Stuck, H::Trivial, H::DepthBound] {
            assert_eq!(
                term(GROUND, halt),
                Ok(LeafTerm::Term(ground.clone())),
                "{halt:?}"
            );
            assert_eq!(term(CONSTRAINED, halt), Ok(LeafTerm::Undecided), "{halt:?}");
            assert_eq!(term(SYMBOLIC, halt), Ok(LeafTerm::Undecided), "{halt:?}");
        }
        assert_eq!(term(GROUND, H::Vacuous), Ok(LeafTerm::Discarded));
        assert_eq!(
            term(GROUND, H::Timeout),
            Err(BridgeFailure::ContractViolation(H::Timeout))
        );
        // The bridge's own reading of the same leaves, with no feasibility shown.
        let definition = k_rust::kore::parser::parse_definition(
            r"[]
            module MAIN
                sort SortS{} []
                sort SortInt{} []
                symbol Lbla{}() : SortS{} [constructor{}()]
            endmodule []",
        )
        .expect("test definition");
        let leaves = [GROUND, CONSTRAINED]
            .map(|source| leaf(H::Stuck, source, U, 1))
            .to_vec();
        assert_eq!(
            leaf_terms(&leaves, &definition),
            vec![Ok(LeafTerm::Term(ground)), Ok(LeafTerm::Undecided)]
        );
    }

    /// A diagnosed leaf is never discarded, whatever the adapter proved about it.
    #[test]
    fn diagnosed_infeasible_leaf_is_a_backend_limit() {
        use k_rust::backend::BackendDiagnosticOutput;
        let sorts = sorts();
        for (halt, feasibility, depth) in [
            (H::Vacuous, U, 0),
            (H::Stuck, LeafFeasibility::Unsat, 0),
            (H::DepthBound, LeafFeasibility::Unsat, 1),
        ] {
            let mut diagnosed = leaf(halt, CONSTRAINED, feasibility, depth);
            diagnosed
                .diagnostics
                .push(BackendDiagnosticOutput::UnsupportedHookUnevaluated {
                    hook: "TEST.hook".into(),
                    reason: "unavailable".into(),
                    resource_bound: false,
                });
            let execution = AdaptedExecution {
                leaves: vec![diagnosed],
                effects: Vec::new(),
                timed_out: false,
            timeout_phase: None,
                stack_stops: 0,
                modality: crate::execution::ResultModality::PathSet,
                work: 0,
                polls: 0,
                coverage: None,
                facts: crate::execution::RunFacts::default(),
                state_matches: None,
                extra_state_matches: Vec::new(),
            };
            assert_eq!(discarded(&execution.leaves[0]), None);
            let bridged =
                paths_from_execution(&execution, &bridge_context(&sorts), &independent).unwrap();
            assert_eq!(bridged.paths.len(), 1, "{halt:?}");
            assert_eq!(bridged.paths[0].stop, P::BackendLimit, "{halt:?}");
        }
    }

    /// e1's T400-END: a depth-bound leaf whose state's claim a strict run stopped at an open
    /// point keeps its halt and carries the point (`AdaptedLeaf::open_point`); its state is not
    /// shown to be what the path reached, so the path is a `BackendLimit`, vouching for no real
    /// prefix and giving no slot its term, where without the point it is a `DepthLimit`.
    ///
    /// T400-END-6 (INTEG9, T400-END (C)): every end site carries the point the same way, at the
    /// wire's `at: end` (a terminal and a cut-point leaf here), and is a `BackendLimit` with it.
    /// The stop is open at t400 and t397 together, as a strict end at a selected constructor
    /// declared `functional{}()` is.
    #[test]
    fn a_depth_bound_leaf_open_at_a_point_is_a_backend_limit() {
        let sorts = sorts();
        let open = SearchFailureOutput::OpenPoint {
            parameter: None,
            parameters: Some(vec![
                "constructor-term-value-count".to_owned(),
                "functional-axiom".to_owned(),
            ]),
            points_kind: Some(k_rust::backend::OpenPointsKindOutput::Alternatives),
            rule: Some("r".to_owned()),
            term: None,
            at: Some(k_rust::backend::OpenPointAtOutput::End),
        };
        let open_ends = [H::TerminalRule, H::CutPoint].map(|halt| (halt, Some(open.clone())));
        for (halt, cause, stop) in [
            (H::DepthBound, None, Some(P::DepthLimit)),
            (H::DepthBound, Some(open.clone()), Some(P::BackendLimit)),
        ]
        .into_iter()
        .chain(open_ends.map(|(halt, cause)| (halt, cause, Some(P::BackendLimit))))
        {
            let mut bound = leaf(halt, GROUND, U, 1);
            bound.cause = cause.clone();
            assert_eq!(bound.open_point(), cause.as_ref());
            let stop = stop.unwrap();
            let execution = AdaptedExecution {
                leaves: vec![bound],
                effects: Vec::new(),
                timed_out: false,
            timeout_phase: None,
                stack_stops: 0,
                modality: crate::execution::ResultModality::PathSet,
                work: 0,
                polls: 0,
                coverage: None,
                facts: crate::execution::RunFacts::default(),
                state_matches: None,
                extra_state_matches: Vec::new(),
            };
            let bridged =
                paths_from_execution(&execution, &bridge_context(&sorts), &independent).unwrap();
            assert_eq!(bridged.paths.len(), 1, "{cause:?}");
            assert_eq!(bridged.paths[0].stop, stop, "{cause:?}");
        }
        // A halt that carries no open point reads its cause as before.
        let mut indeterminate = leaf(H::Indeterminate, GROUND, U, 1);
        indeterminate.cause = Some(open);
        assert_eq!(indeterminate.open_point(), None);
    }

    /// An indeterminate leaf is `SolverUnknown` exactly when its step needed a solver the build
    /// lacks, and `BackendLimit` otherwise; a diagnostic still makes it `BackendLimit`.
    #[test]
    fn indeterminate_leaves_map_by_their_cause() {
        use k_rust::backend::{BackendDiagnosticOutput, SmtFailureOutput};
        let sorts = sorts();
        let requires = SearchFailureOutput::Requires {
            rule: "r".to_owned(),
            predicates: Vec::new(),
        };
        let narrowing = SearchFailureOutput::Smt {
            rule: Some("r".to_owned()),
            error: SmtFailureOutput::Unavailable,
        };
        let matching = SearchFailureOutput::Match {
            rule: "r".to_owned(),
            bindings: Vec::new(),
            remainder: Vec::new(),
        };
        for (cause, diagnosed, expected) in [
            (Some(requires.clone()), false, P::SolverUnknown),
            (Some(narrowing), false, P::SolverUnknown),
            (Some(matching), false, P::BackendLimit),
            (None, false, P::BackendLimit),
            (Some(requires), true, P::BackendLimit),
        ] {
            let mut indeterminate = leaf(H::Indeterminate, SYMBOLIC, F, 1);
            indeterminate.cause = cause.clone();
            if diagnosed {
                indeterminate.diagnostics.push(
                    BackendDiagnosticOutput::UnsupportedHookUnevaluated {
                        hook: "TEST.hook".into(),
                        reason: "unavailable".into(),
                        resource_bound: false,
                    },
                );
            }
            let execution = AdaptedExecution {
                leaves: vec![indeterminate],
                effects: Vec::new(),
                timed_out: false,
            timeout_phase: None,
                stack_stops: 0,
                modality: crate::execution::ResultModality::PathSet,
                work: 0,
                polls: 0,
                coverage: None,
                facts: crate::execution::RunFacts::default(),
                state_matches: None,
                extra_state_matches: Vec::new(),
            };
            let bridged =
                paths_from_execution(&execution, &bridge_context(&sorts), &independent).unwrap();
            assert_eq!(bridged.paths[0].stop, expected, "{cause:?} {diagnosed}");
            assert!(!bridged.paths[0].complete);
            assert_eq!(presence(&bridged), PatternOutcome::Unknown);
            assert_eq!(absence(&bridged), PatternOutcome::Unknown);
        }
    }

    /// A discarded leaf leaves its siblings as they are: a complete sibling alone gives clean
    /// exhaustion without an empty-search decision.
    #[test]
    fn discarded_leaf_keeps_its_siblings() {
        let sorts = sorts();
        let mut vacuous = leaf(H::Vacuous, BOTTOM, U, 2);
        vacuous.branch = branch(1, BOTTOM);
        vacuous.branch.depth = 2;
        let execution = AdaptedExecution {
            leaves: vec![leaf(H::Stuck, GROUND, U, 1), vacuous],
            effects: Vec::new(),
            timed_out: false,
            timeout_phase: None,
            stack_stops: 0,
            modality: crate::execution::ResultModality::PathSet,
            work: 0,
            polls: 0,
            coverage: None,
            facts: crate::execution::RunFacts::default(),
            state_matches: None,
            extra_state_matches: Vec::new(),
        };
        let bridged =
            paths_from_execution(&execution, &bridge_context(&sorts), &independent).unwrap();
        assert_eq!(bridged.paths.len(), 1);
        assert!(bridged.paths[0].complete);
        assert_eq!(
            bridged.collection,
            CollectionEvidence {
                stop: CollectionStop::SearchExhausted,
                pending_work: 0,
                empty_search_decision: None,
            }
        );
        assert_eq!(absence(&bridged), PatternOutcome::NoMatch);
        assert_eq!(presence(&bridged), PatternOutcome::Match);
    }

    /// EXECUNWRIT: a stuck leaf whose state k-rust marks `unwritable` (its KORE writes a value
    /// with a plain symbol, kk:t794-collection-sort-keys) gives no complete path, so no slot takes
    /// its KORE as an end and neither a match nor a refutation rests on it; the same leaf
    /// unmarked is the complete path it was. No open application is read of the marked KORE.
    #[test]
    fn a_marked_leaf_is_no_end() {
        let sorts = sorts();
        let run = |leaf: AdaptedLeaf| AdaptedExecution {
            leaves: vec![leaf],
            effects: Vec::new(),
            timed_out: false,
            timeout_phase: None,
            stack_stops: 0,
            modality: crate::execution::ResultModality::PathSet,
            work: 0,
            polls: 0,
            coverage: None,
            facts: crate::execution::RunFacts::default(),
            state_matches: None,
            extra_state_matches: Vec::new(),
        };
        let written = leaf(H::Stuck, GROUND, U, 1);
        let mut marked = written.clone();
        marked.unwritable = Some(k_rust::backend::UnwritableOutput {
            sort: "SortL{}".to_owned(),
            role: k_rust::backend::CollectionRoleOutput::Unit,
            entry: "kk:t794-collection-sort-keys".to_owned(),
        });
        let functions = BTreeSet::from(["Lbla".to_owned()]);
        assert_eq!(open_symbols(&written, &functions), functions);
        assert!(open_symbols(&marked, &functions).is_empty());
        let bridged =
            paths_from_execution(&run(written), &bridge_context(&sorts), &independent).unwrap();
        assert!(bridged.paths.iter().all(|path| path.complete));
        assert_eq!(presence(&bridged), PatternOutcome::Match);
        assert_eq!(absence(&bridged), PatternOutcome::NoMatch);
        let bridged =
            paths_from_execution(&run(marked), &bridge_context(&sorts), &independent).unwrap();
        assert!(bridged.paths.iter().all(|path| !path.complete));
        assert_ne!(presence(&bridged), PatternOutcome::Match);
        assert_ne!(absence(&bridged), PatternOutcome::NoMatch);
    }

    #[test]
    fn halt_stop_rejects_exactly_the_classes_the_adapter_excludes() {
        let unbounded = ExecutionBudget {
            time: std::time::Duration::from_secs(1),
            max_simplification_iterations: 1,
            max_depth: None,
            max_breadth: None,
        };
        let bounded = ExecutionBudget {
            max_depth: Some(1),
            max_breadth: Some(std::num::NonZeroUsize::new(1).unwrap()),
            ..unbounded
        };
        // Re-pin L1-1: a work budget is a request option beside the budget (`ResultRun`), and
        // every request answers a cancellation with an error. CF-21: stop rules are a request
        // option too, each direction admitting its own halt.
        // FB45-KINK: a bound of polls is one too, beside the work budget.
        let excluded = |budget: &ExecutionBudget, bound: Option<u64>, stop: &StopRules| {
            let bounds = crate::execution::RunBounds {
                max_work: bound,
                max_polls: bound,
            };
            HaltClass::ALL
                .into_iter()
                .filter(|halt| !halt.admitted_by(budget, bounds, stop))
                .collect::<std::collections::BTreeSet<_>>()
        };
        let before = StopRules {
            before: vec!["r".to_owned()],
            after: Vec::new(),
        };
        let after = StopRules {
            before: Vec::new(),
            after: vec!["r".to_owned()],
        };
        let both = StopRules {
            before: vec!["r".to_owned()],
            after: vec!["s".to_owned()],
        };
        // No wire request asks a stop condition or a probe, so no budget or stop rule admits a
        // stop-undecided leaf or a probe's leaf; only the in-process request that asks one does
        // (kink-native `Requested::admits`), and a request without one refuses them. No request
        // admits a leaf with a mark's halt.
        let always_excluded = [
            H::Branch,
            H::Timeout,
            H::Cancelled,
            H::StopUndecided,
            H::ProbeDifference,
            H::ProbeDone,
            H::ProbeMark,
        ]
        .into_iter()
        .collect::<std::collections::BTreeSet<_>>();
        let with = |extra: &[HaltClass]| {
            always_excluded
                .iter()
                .chain(extra)
                .copied()
                .collect::<std::collections::BTreeSet<_>>()
        };
        assert_eq!(
            excluded(&unbounded, None, &StopRules::NONE),
            with(&[
                H::CutPoint,
                H::TerminalRule,
                H::DepthBound,
                H::BreadthBound,
                H::WorkBound,
                H::PollBound,
            ])
        );
        for halt in HaltClass::ALL {
            assert_eq!(
                halt.adapter_admits(&unbounded),
                halt.admitted_by(
                    &unbounded,
                    crate::execution::RunBounds::NONE,
                    &StopRules::NONE
                )
            );
        }
        assert_eq!(
            excluded(&bounded, Some(1), &StopRules::NONE),
            with(&[H::CutPoint, H::TerminalRule])
        );
        assert_eq!(
            excluded(&bounded, Some(1), &before),
            with(&[H::TerminalRule])
        );
        assert_eq!(excluded(&bounded, Some(1), &after), with(&[H::CutPoint]));
        assert_eq!(excluded(&bounded, Some(1), &both), always_excluded);
        assert_eq!(
            HaltClass::ALL
                .into_iter()
                .filter(|halt| halt_stop(*halt).is_err())
                .collect::<std::collections::BTreeSet<_>>(),
            always_excluded
        );
    }

    #[test]
    fn clean_sibling_survives_diagnosed_path() {
        use k_rust::backend::BackendDiagnosticOutput;
        let sorts = sorts();
        let clean = AdaptedLeaf {
            halt: H::Stuck,
            feasibility: U,
            cause: None,
            branch: branch(0, GROUND),
            diagnostics: Vec::new(),
            candidate_diagnostics: Vec::new(),
            remainder_diagnostics: Vec::new(),
            undefined_rule: None,
            contradicted_total: None,
            proposal: None,
            unwritable: None,
            probe: None,
            readings: Vec::new(),
        };
        let diagnostic = BackendDiagnosticOutput::UnsupportedHookUnevaluated {
            hook: "TEST.hook".into(),
            reason: "unavailable".into(),
            resource_bound: false,
        };
        for source in 0..3 {
            let mut diagnosed = clean.clone();
            diagnosed.branch = branch(1, GROUND);
            match source {
                0 => diagnosed.diagnostics.push(diagnostic.clone()),
                1 => diagnosed
                    .candidate_diagnostics
                    .push(vec![diagnostic.clone()]),
                2 => diagnosed.remainder_diagnostics.push(diagnostic.clone()),
                _ => unreachable!(),
            }
            let execution = AdaptedExecution {
                leaves: vec![clean.clone(), diagnosed],
                effects: Vec::new(),
                timed_out: false,
            timeout_phase: None,
                stack_stops: 0,
                modality: crate::execution::ResultModality::PathSet,
                work: 0,
                polls: 0,
                coverage: None,
                facts: crate::execution::RunFacts::default(),
                state_matches: None,
                extra_state_matches: Vec::new(),
            };
            let bridged =
                paths_from_execution(&execution, &bridge_context(&sorts), &independent).unwrap();
            assert_eq!(bridged.collection.stop, CollectionStop::BackendLimit);
            assert!(bridged.paths[0].complete);
            assert_eq!(bridged.paths[1].stop, P::BackendLimit);
            assert_eq!(presence(&bridged), PatternOutcome::Match);
            assert_eq!(absence(&bridged), PatternOutcome::Unknown);
        }
    }

    /// A trivial leaf commits no transition, so the undefined sub-cases of one step share their
    /// branch. Each gets its own leaf ordinal and path.
    #[test]
    fn undefined_sub_cases_of_one_step_are_distinct_paths() {
        let sorts = sorts();
        let trivial = |state| leaf(H::Trivial, state, F, 1);
        let execution = AdaptedExecution {
            leaves: vec![
                trivial(GROUND),
                trivial(CRASH),
                leaf(H::Stuck, GROUND, U, 1),
            ],
            effects: Vec::new(),
            timed_out: false,
            timeout_phase: None,
            stack_stops: 0,
            modality: crate::execution::ResultModality::PathSet,
            work: 0,
            polls: 0,
            coverage: None,
            facts: crate::execution::RunFacts::default(),
            state_matches: None,
            extra_state_matches: Vec::new(),
        };
        assert_eq!(leaf_keys(&execution.leaves), ["leaf:0", "leaf:1", "leaf:2"]);
        let bridged =
            paths_from_execution(&execution, &bridge_context(&sorts), &independent).unwrap();
        assert_eq!(
            bridged
                .paths
                .iter()
                .map(|path| path.stop)
                .collect::<Vec<_>>(),
            [P::UndefinedStep, P::UndefinedStep, P::Terminal]
        );
        assert_eq!(bridged.collection.stop, CollectionStop::SearchExhausted);
        let mut root = trivial(GROUND);
        root.branch.identity.clear();
        assert_eq!(leaf_keys(&[root]), ["leaf:0"]);
    }

    #[test]
    fn a_shared_identity_of_different_branches_has_distinct_leaf_keys() {
        let sorts = sorts();
        let execution = AdaptedExecution {
            leaves: vec![
                AdaptedLeaf {
                    halt: H::Stuck,
                    feasibility: U,
                    cause: None,
                    branch: branch(0, GROUND),
                    diagnostics: Vec::new(),
                    candidate_diagnostics: Vec::new(),
                    remainder_diagnostics: Vec::new(),
                    undefined_rule: None,
                    contradicted_total: None,
                    proposal: None,
                    unwritable: None,
                    probe: None,
                    readings: Vec::new(),
                },
                AdaptedLeaf {
                    halt: H::Stuck,
                    feasibility: U,
                    cause: None,
                    branch: branch(0, CRASH),
                    diagnostics: Vec::new(),
                    candidate_diagnostics: Vec::new(),
                    remainder_diagnostics: Vec::new(),
                    undefined_rule: None,
                    contradicted_total: None,
                    proposal: None,
                    unwritable: None,
                    probe: None,
                    readings: Vec::new(),
                },
            ],
            effects: Vec::new(),
            timed_out: false,
            timeout_phase: None,
            stack_stops: 0,
            modality: crate::execution::ResultModality::PathSet,
            work: 0,
            polls: 0,
            coverage: None,
            facts: crate::execution::RunFacts::default(),
            state_matches: None,
            extra_state_matches: Vec::new(),
        };
        let bridged =
            paths_from_execution(&execution, &bridge_context(&sorts), &independent).unwrap();
        assert_eq!(bridged.paths.len(), 2);
        assert_eq!(bridged.paths[0].path_key.as_deref(), Some("leaf:0"));
        assert_eq!(bridged.paths[1].path_key.as_deref(), Some("leaf:1"));
        assert_ne!(
            bridged.paths[0].execution_terminal,
            bridged.paths[1].execution_terminal
        );
    }

    /// Re-pin L1-2 (decision 6, finding A-15): the terminals a one-sided kill may read. Only a
    /// run whose sole incompleteness is its last, work-bound leaf gives any, and only its clean,
    /// decided, ground, stuck, non-crash leaves.
    #[test]
    fn work_bound_stuck_terminals_are_the_clean_ground_stuck_leaves_of_a_work_bound_run() {
        use ExecutionTerminalKind::Normal;
        use LeafFeasibility::Solver as Z;
        use k_rust::backend::{BackendDiagnosticOutput, ContradictedTotalOutput};
        let sorts = sorts();
        let value = |term: &Pattern| independent(term).then(|| term.clone());
        let ground = || leaf(H::Stuck, GROUND, U, 1);
        let bound = || leaf(H::WorkBound, GROUND, U, 2);
        let diagnosed = |mut leaf: AdaptedLeaf| {
            leaf.diagnostics
                .push(BackendDiagnosticOutput::UnsupportedHookUnevaluated {
                    hook: "TEST.hook".into(),
                    reason: "unavailable".into(),
                    resource_bound: false,
                });
            leaf
        };
        let contradicted = || {
            let mut leaf = ground();
            leaf.contradicted_total = Some(ContradictedTotalOutput {
                symbol: "Lblf".into(),
                k_label: None,
                rule_id: "f-eq".into(),
                rule_label: None,
                origin: None,
                application: kore(GROUND),
                undefined: kore(BARE_BOTTOM),
                one_value: None,
            });
            leaf
        };
        let terminal = |state: &str| ExecutionTerminal {
            kind: Normal,
            state: parse_pattern(state).expect("term"),
        };
        let proposal_diagnosed = || {
            let mut leaf = leaf(H::CutPoint, GROUND, U, 1);
            leaf.candidate_diagnostics =
                vec![vec![BackendDiagnosticOutput::UnsupportedHookUnevaluated {
                    hook: "TEST.hook".into(),
                    reason: "unavailable".into(),
                    resource_bound: false,
                }]];
            leaf
        };
        let open = || {
            let mut leaf = leaf(H::Indeterminate, GROUND, U, 1);
            leaf.cause = Some(SearchFailureOutput::OpenPoint {
                parameter: Some("bytes-negative-start".into()),
                parameters: None,
                points_kind: None,
                rule: None,
                term: None,
                at: None,
            });
            leaf
        };
        let execution = |leaves: Vec<AdaptedLeaf>| AdaptedExecution {
            leaves,
            effects: Vec::new(),
            timed_out: false,
            timeout_phase: None,
            stack_stops: 0,
            modality: crate::execution::ResultModality::StateSet,
            work: 3,
            polls: 0,
            coverage: None,
            facts: crate::execution::RunFacts::default(),
            state_matches: None,
            extra_state_matches: Vec::new(),
        };
        #[rustfmt::skip]
        let rows: Vec<(&str, AdaptedExecution, Vec<ExecutionTerminal>)> = vec![
            ("a ground stuck leaf before the work bound", execution(vec![ground(), bound()]), vec![terminal(GROUND)]),
            // R1-UNDEF-REVERT: a decided undefined step's pre-step configuration is final and read
            // as a stuck leaf's is. kink27 R1-UNDEF: no terminal.
            ("beside a decided undefined step and a vacuous leaf",
                execution(vec![leaf(H::Trivial, GROUND, U, 1), leaf(H::Vacuous, BOTTOM, U, 1), ground(), bound()]),
                vec![terminal(GROUND), terminal(GROUND)]),
            ("an undefined step is read as a stuck leaf is", execution(vec![leaf(H::Trivial, GROUND, U, 1), bound()]), vec![terminal(GROUND)]),
            ("a complete run is not work-bound", execution(vec![ground()]), vec![]),
            ("the work-bound leaf must be last", execution(vec![bound(), ground()]), vec![]),
            ("one work-bound leaf", execution(vec![ground(), bound(), bound()]), vec![]),
            ("only the work-bound leaf", execution(vec![bound()]), vec![]),
            ("a diagnostic on the leaf", execution(vec![diagnosed(ground()), bound()]), vec![]),
            ("a diagnostic on another leaf", execution(vec![ground(), diagnosed(leaf(H::Stuck, CRASH, U, 1)), bound()]), vec![]),
            ("a diagnostic on the work-bound leaf", execution(vec![ground(), diagnosed(bound())]), vec![]),
            ("a contradicted claim", execution(vec![contradicted(), bound()]), vec![]),
            ("a free variable (complete through feasibility)", execution(vec![leaf(H::Stuck, SYMBOLIC, F, 1), bound()]), vec![]),
            ("a path predicate (complete through the solver)", execution(vec![leaf(H::Stuck, CONSTRAINED, Z, 1), bound()]), vec![]),
            ("a crash", execution(vec![leaf(H::Stuck, CRASH, U, 1), bound()]), vec![]),
            ("an explored crash beside it", execution(vec![ground(), leaf(H::Stuck, CRASH, U, 1), bound()]), vec![]),
            ("another explored path undecided", execution(vec![leaf(H::Stuck, SYMBOLIC, U, 1), ground(), bound()]), vec![]),
            ("a depth bound too", execution(vec![leaf(H::DepthBound, GROUND, U, 1), ground(), bound()]), vec![]),
            ("a breadth bound too", execution(vec![leaf(H::BreadthBound, GROUND, U, 1), ground(), bound()]), vec![]),
            ("an indeterminate leaf too", execution(vec![leaf(H::Indeterminate, GROUND, U, 1), ground(), bound()]), vec![]),
            ("an unsupported hook too", execution(vec![leaf(H::UnsupportedHook, GROUND, U, 1), ground(), bound()]), vec![]),
            ("a simplification error too", execution(vec![leaf(H::SimplificationError, GROUND, U, 1), ground(), bound()]), vec![]),
            ("no leaf", execution(vec![]), vec![]),
            // CF-21: a clean ground stop leaf is final in the truncated system by a fact of its
            // own path, so it is read as a stuck leaf is.
            ("a ground cut-point leaf before the work bound",
                execution(vec![leaf(H::CutPoint, GROUND, U, 1), bound()]), vec![terminal(GROUND)]),
            ("a ground terminal leaf before the work bound",
                execution(vec![leaf(H::TerminalRule, GROUND, U, 1), bound()]), vec![terminal(GROUND)]),
            ("stop leaves beside a stuck leaf",
                execution(vec![leaf(H::CutPoint, GROUND, U, 1), ground(), leaf(H::TerminalRule, GROUND, U, 1), bound()]),
                vec![terminal(GROUND), terminal(GROUND), terminal(GROUND)]),
            ("a symbolic stop leaf (complete through feasibility)",
                execution(vec![leaf(H::CutPoint, SYMBOLIC, F, 1), bound()]), vec![]),
            ("a crashed stop leaf", execution(vec![leaf(H::TerminalRule, CRASH, U, 1), bound()]), vec![]),
            ("a diagnosed proposal", execution(vec![proposal_diagnosed(), bound()]), vec![]),
            // One-sided v8: a run whose other incompleteness is open-point leaves, anywhere and
            // any number of them, with or without a bound leaf last.
            ("a ground stuck leaf beside an open point", execution(vec![open(), ground()]), vec![terminal(GROUND)]),
            ("the killing leaf last, after an open point", execution(vec![open(), open(), ground()]), vec![terminal(GROUND)]),
            ("open points and a bound leaf last", execution(vec![open(), ground(), open(), bound()]), vec![terminal(GROUND)]),
            ("only open points", execution(vec![open(), open()]), vec![]),
            // G1 lifted: wherever an undefined step's readings could part, a default-mode run
            // takes and records `applied-blocks` (a strict one stops), so a `Trivial` leaf beside
            // an open point is settled under the readings it lists (the run contradicts no claim).
            ("an open point beside an undefined step", execution(vec![open(), leaf(H::Trivial, GROUND, U, 1), ground()]), vec![terminal(GROUND), terminal(GROUND)]),
            ("an open point and a depth bound", execution(vec![open(), leaf(H::DepthBound, GROUND, U, 1), ground()]), vec![]),
            ("an open point and an indeterminate leaf of another cause", execution(vec![open(), leaf(H::Indeterminate, GROUND, U, 1), ground()]), vec![]),
            ("an indeterminate leaf of another cause alone", execution(vec![leaf(H::Indeterminate, GROUND, U, 1), ground()]), vec![]),
            ("a diagnosed open point", execution(vec![diagnosed(open()), ground()]), vec![]),
            ("an open point and a crash", execution(vec![open(), leaf(H::Stuck, CRASH, U, 1), ground()]), vec![]),
            ("an open point beside a contradicted claim", execution(vec![open(), contradicted()]), vec![]),
        ];
        for (id, execution, expected) in rows {
            assert_eq!(
                work_bound_stuck_terminals(&execution, &bridge_context(&sorts), &value),
                expected,
                "{id}"
            );
        }
        let mut stopped = execution(vec![ground(), bound()]);
        stopped.stack_stops = 1;
        assert_eq!(
            work_bound_stuck_terminals(&stopped, &bridge_context(&sorts), &value),
            Vec::new(),
            "a stack stop"
        );
        let mut timed_out = execution(vec![ground(), bound()]);
        timed_out.timed_out = true;
        assert_eq!(
            work_bound_stuck_terminals(&timed_out, &bridge_context(&sorts), &value),
            Vec::new(),
            "a timed-out run"
        );
        // CF-21: a run that went on past a stop rule gives none, its stuck leaves included: a
        // leaf below the passed step need not be final in the truncated system.
        for leaves in [
            vec![ground(), bound()],
            vec![leaf(H::CutPoint, GROUND, U, 1), bound()],
        ] {
            let mut passed = execution(leaves);
            passed.facts.passed_stops = vec![k_rust::backend::PassedStopOutput {
                rule: "r".into(),
                depth: 0,
            }];
            assert_eq!(
                work_bound_stuck_terminals(&passed, &bridge_context(&sorts), &value),
                Vec::new(),
                "a passed stop"
            );
        }
        // One-sided v8: a run with an open point that lists a contradicted claim gives none,
        // and one without an open point is read as before (the run-level exclusion refuses it
        // first; G1's "late bottom").
        for (leaves, expected) in [
            (vec![open(), ground()], Vec::new()),
            (vec![ground(), bound()], vec![terminal(GROUND)]),
        ] {
            let mut contradicting = execution(leaves.clone());
            let record = |withheld_claim| k_rust::backend::ContradictedClaimOutput {
                claim: k_rust::backend::ContradictedClaimKind::Total,
                symbol: Some("Lblf".into()),
                k_label: None,
                rule_id: "f-eq".into(),
                rule_label: None,
                origin: None,
                application: kore(GROUND),
                undefined: kore(BARE_BOTTOM),
                rewrite_rule_id: None,
                rewrite_rule_label: None,
                rewrite_rule_origin: None,
                ground: true,
                observed_in: k_rust::backend::ObservedInOutput::Run,
                tie: None,
                withheld_claim,
                axiom: false,
                one_value: None,
            };
            contradicting.facts.contradicted_claims.push(record(false));
            assert_eq!(
                work_bound_stuck_terminals(&contradicting, &bridge_context(&sorts), &value),
                expected,
                "a contradicted claim on the run"
            );
            // A withheld claim's record (a8 ruling A) is a diagnostic: the run reads as one
            // that lists none.
            let mut withheld = execution(leaves.clone());
            withheld.facts.contradicted_claims.push(record(true));
            assert_eq!(
                work_bound_stuck_terminals(&withheld, &bridge_context(&sorts), &value),
                work_bound_stuck_terminals(&execution(leaves), &bridge_context(&sorts), &value),
                "a withheld claim's record on the run"
            );
        }
        // A term that is not a definition-independent value.
        assert_eq!(
            work_bound_stuck_terminals(
                &execution(vec![ground(), bound()]),
                &bridge_context(&sorts),
                &|_| None,
            ),
            Vec::new(),
            "not a value"
        );
        // An undefined step's ground pre-step configuration is final (t02 [ruling.kore] (3)): one
        // with a terminal value is a one-sided terminal as a stuck one is; one with none leaves
        // the run more than work-bound.
        let beside_undefined = execution(vec![leaf(H::Trivial, GROUND, U, 1), ground(), bound()]);
        assert_eq!(
            work_bound_stuck_terminals(&beside_undefined, &bridge_context(&sorts), &value),
            vec![terminal(GROUND), terminal(GROUND)],
            "an undefined step's end"
        );
        let beside_undefined = execution(vec![leaf(H::Trivial, NONVALUE, U, 1), ground(), bound()]);
        assert_eq!(
            work_bound_stuck_terminals(&beside_undefined, &bridge_context(&sorts), &value),
            Vec::new(),
            "an undefined step whose configuration is no value"
        );
    }
}
