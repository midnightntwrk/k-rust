//! Mutation switches for the verification of the check (the design's V7): each turns one rule of
//! the check, the closure, the gate, the instance-normal scan or the ground-instance search off,
//! so that a test can show the oracle test meant to catch that class fails without it. Outside
//! test builds every switch is off and [`active`] is a constant, so the checks that read it
//! compile away.

/// The switches; all off by default.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
#[allow(
    clippy::struct_excessive_bools,
    reason = "independent test-only mutation flags"
)]
#[cfg_attr(
    not(test),
    allow(
        dead_code,
        reason = "the definition reads two switches in test builds only"
    )
)]
pub(crate) struct Switches {
    /// Enumerate root pairs only.
    pub(crate) drop_inner_positions: bool,
    /// Unify two sorts' variables only at their common sort, never at maximal common subsorts.
    pub(crate) drop_glb_branches: bool,
    /// Unify without the overload axioms.
    pub(crate) drop_lifting: bool,
    /// Bind a variable against a greater application only to that application.
    pub(crate) drop_lesser_productions: bool,
    /// Pair an inner position only with equations of the outer equation's priority.
    pub(crate) separate_inner_by_priority: bool,
    /// Call every conditional overlap refuted.
    pub(crate) refute_every_condition: bool,
    /// Do not compare the two equations' `ensures`.
    pub(crate) ignore_ensures: bool,
    /// Let the join take a step that erases a residual not shown defined.
    pub(crate) erase_partial_residuals: bool,
    /// Let the join step past a redex it refused.
    pub(crate) decompose_refused_redex: bool,
    /// Let the join apply an equation without refuting the higher priority groups.
    pub(crate) ignore_higher_groups: bool,
    /// Offer the join `symbolic` equations as steps.
    pub(crate) join_with_symbolic: bool,
    /// Do not rename the second equation apart from the first.
    pub(crate) no_rename_apart: bool,
    /// Run the check with every claim admitted.
    pub(crate) claims_during_check: bool,
    /// Discharge the rewrite rules' definedness with every claim admitted, before the check.
    pub(crate) discharge_before_check: bool,
    /// Closure: no T1.
    pub(crate) drop_t1: bool,
    /// Closure: T-sym ignores right-hand sides.
    pub(crate) drop_tsym_rhs: bool,
    /// Closure: no T-obs.
    pub(crate) drop_tobs: bool,
    /// Closure: T0 taints the pairs' root symbols only, not their equations.
    pub(crate) seed_heads_only: bool,
    /// Gate: admit every index at the scan's equation-head site (the scanned application, and an
    /// equation head read by its root in a scanned left-hand side).
    pub(crate) admit_equation_heads: bool,
    /// Gate: admit every index at the certificate.
    pub(crate) admit_certificates: bool,
    /// Scan: read an overloaded production written in an equation's left-hand side by its root
    /// where the gate admits it, as an equation head that is not overloaded is read.
    pub(crate) root_read_overloaded_patterns: bool,
    /// Normal-form sorts: no supersort closure (an overlap whose variable's sort gets its
    /// elements only from a subsort is said to range over a sort with no normal form, which its
    /// non-joined reason then names, and whose stuck partial applications open mode reads as
    /// atoms; such a pair withdraws like any other since FZ-EMPTYJOIN-CLAIMS, so the switch moves
    /// the reason and the proposals, not the closure).
    pub(crate) drop_supersort_inhabitation: bool,
    /// Set aside every overlap over a sort with no normal form, as neither refuted, joined nor
    /// listed (vacuity restored: the check before FZ-EMPTYSORT, which read the equations in the
    /// normal-form model, where such a sort is empty, while every model has an element of it).
    pub(crate) separate_uninhabited: bool,
    /// Witnesses: keep pass 1 (no witness equation) whatever pass 2 finds, as the check did
    /// before FZ-EMPTYJOIN-WITNESS.
    pub(crate) adopt_pass_1: bool,
    /// Witnesses: the load's second pass seeds its witness equations into its closure, as a
    /// witness pair only that scope leaves unjoined would (the two scopes classifying a pair
    /// differently, which compat allows).
    pub(crate) gate_taints_witnesses: bool,
    /// Witnesses: adopt every proposal of pass 1 as it stands, without dropping conflicting
    /// ones and without pass 2: each proposing pair counts as joined by its own proposal (the
    /// per-pair choice the design rejects as unsound).
    pub(crate) adopt_unvalidated_witnesses: bool,
    /// Witnesses: validate a witness only at the pairs that proposed it: in pass 2 every other
    /// pair, and every pair of a witness, keeps its pass-1 classification, and condition 4 is not
    /// read on pass 2's own closure (`witness::heads_untainted`).
    pub(crate) witnesses_only_at_their_pair: bool,
    /// Witnesses: drop the condition that a witness's left-hand side holds a variable of a sort
    /// with no normal form: open mode reads every stuck partial application holding a variable
    /// as an open atom, and every non-joined overlap proposes.
    pub(crate) witness_without_empty_variable: bool,
    /// Witnesses: drop adoption condition 4 (no witness head tainted in the full check's
    /// closure), and its second reading on the load's own second pass.
    pub(crate) adopt_with_tainted_witness_head: bool,
    /// Join: read every function application as never a normal form, and a stuck one as
    /// `\bottom` (revision 2's 3.13 (c) before R1.5).
    pub(crate) stuck_total_is_bottom: bool,
    /// Join (F1): close every case a split made whose conditions, re-read under its
    /// substitution, are not shown to hold, instead of only those they refute.
    pub(crate) close_case_without_refutation: bool,
    /// Join (F2): drop a split's complement whenever every unifier binds one variable to a
    /// constructor application, without asking whether those constructors cover its sort.
    pub(crate) drop_complement_without_coverage: bool,
    /// Coverage (F2): count only the proper subsorts with a normal form, so that a sort whose
    /// subsorts are empty counts as covered by its constructors (the reading before
    /// P7-EMPTYJOIN, which forgot that `M+` gives an empty subsort a constant).
    pub(crate) coverage_ignores_empty_subsorts: bool,
    /// `SortReach`: collapse every non-injective total symbol and every uninterpreted symbol,
    /// whether or not its sort is surely inhabited (revision 2's 3.13 (l) before R1.3).
    pub(crate) collapse_every_total: bool,
    /// Conditions: read `a <=Int b` as `notBool (a <Int b)` instead of `notBool (b <Int a)`.
    pub(crate) misread_int_le: bool,
    /// Conditions: read `a <Int b` as `a <=Int b` when bounding one integer term.
    pub(crate) misread_interval_bound: bool,
    /// Never pair an equation with itself at the root (before the revision after review 2).
    pub(crate) drop_several_matches: bool,
    /// `SortReach`: no edges from a collection sort to its element, key and value sorts.
    pub(crate) drop_collection_edges: bool,
    /// Drop every inner pair whose second equation has a sort below the position's (review 2's
    /// seeded defect D9).
    pub(crate) drop_injected_inner: bool,
    /// Self pairs: read only the right-hand side, not the `ensures` (review 3's seed S1).
    pub(crate) self_pair_ignores_ensures: bool,
    /// Self pairs: read a right-hand side the check does not read (a disjunction, `\top`,
    /// predicates) as reading no variable (review 3's seed S5).
    pub(crate) self_pair_reads_opaque_rhs_as_nothing: bool,
    /// Relevance (`CheckScope::Gate`): ignore T-obs, so that an equation is relevant only through
    /// the symbols it mentions.
    pub(crate) relevance_ignores_tobs: bool,
    /// Relevance (`CheckScope::Gate`): classify a pair only when both its equations are relevant
    /// (review 1's seed S2), instead of when one is.
    pub(crate) relevance_needs_both: bool,
    /// Simplify every condition of the check, reusing no answer (`ConditionMemo::Off` at every
    /// load, so that the oracle runs on definitions loaded without the memo).
    pub(crate) no_condition_memo: bool,
    /// Hook gap: pair no equation at an evaluated hook with the hook's written meaning.
    pub(crate) skip_hook_pairs: bool,
    /// Conditions: merge the operands of a negative equality into one class, as a positive one.
    pub(crate) misread_literal_classes: bool,
    /// Conditions: substitute a class's literal through classes that also merge the operands of
    /// negative equalities.
    pub(crate) substitute_without_class: bool,
    /// Conditions: use every linear constraint in the difference bounds, also a `\not` one whose
    /// atoms are not shown defined.
    pub(crate) drop_dbm_definedness_guard: bool,
    /// Conditions: read the lengths, sizes and absolute values as at least 1.
    pub(crate) misread_range_fact: bool,
    /// Unifier: accept a relaxed solution (an equation of an undecided shape dropped) as fine,
    /// without refuting the conditions at it.
    pub(crate) defer_without_refutation: bool,
    /// Conditions: refute a conjunction when one case of its disjunctions is contradictory,
    /// instead of every case.
    pub(crate) misread_disjunction: bool,
    /// Conditions: do not read the conditions as written, before simplification, for
    /// complementary guards.
    pub(crate) drop_guards_as_written: bool,
    /// Conditions: read `INT.min` as at least its operands and `INT.max` as at most them.
    pub(crate) misread_min_max: bool,
    /// Conditions: give each member of an equality class the literal of another class.
    pub(crate) misplace_class_literal: bool,
    /// Conditions: read an ML `\equals` between integer terms as showing its atoms defined, also
    /// when neither side is `ceil_free` (both sides undefined satisfy it).
    pub(crate) misread_equals_definedness: bool,
    /// Unifier: decompose two maps on their first entries when no key is written alike on both
    /// sides, committing to the case where those keys are equal.
    pub(crate) decompose_unifiable_keys: bool,
    /// Unifier (maps): count a map's rest as one entry in the size test.
    pub(crate) size_counts_rest: bool,
    /// Unifier (maps): clash two maps of different entry counts whatever their rests.
    pub(crate) size_clash_ignores_rest: bool,
    /// Unifier (maps): clash when one side has no entry left after the shared keys, whatever its
    /// rest.
    pub(crate) empty_clash_ignores_rest: bool,
    /// Unifier (maps): bind a side's variable rest to the other side's remaining entries without
    /// the other side's rest.
    pub(crate) rest_binding_drops_rest: bool,
    /// Unifier (maps): clash where a side with no entry left has an opaque (non-variable) rest.
    pub(crate) raw_rest_clashes: bool,
    /// Unifier (maps): clash a map equation left undecided at the last resort.
    pub(crate) last_resort_clashes: bool,
    /// Conditions: read two sorts an item is required to lie in as disjoint unless one is below
    /// the other, ignoring their common subsorts.
    pub(crate) disjoint_incomparable_memberships: bool,
    /// Conditions: read a membership literal under `\not` also where its item is not shown
    /// defined.
    pub(crate) membership_not_without_definedness: bool,
    /// Conditions: recognize as the membership predicate of `S` any symbol with an equation whose
    /// result is `true` at a sequence starting with an injection from `S`, whatever its other
    /// equations, conditions, priorities and argument shape.
    pub(crate) loose_membership_recognition: bool,
    /// Conditions: read a collection membership also in a list with a middle or a collection with
    /// a rest, against its known members.
    pub(crate) collection_membership_reads_open: bool,
    /// Ground instances (`data_term/instance.rs`): read a stuck application of a declared partial
    /// function as a defined value, as a stuck total one is, instead of as `\bottom`.
    pub(crate) stuck_partial_is_value: bool,
    /// AC self pairs (`ac_self_pairs.rs`): allow non-key-preserving `MAP.update` in commutative
    /// homomorphisms (unsound on colliding keys).
    pub(crate) ac_self_pair_ignores_key_preservation: bool,
    /// AC self pairs (`ac_self_pairs.rs`): skip checking that a commutative homomorphism sits in
    /// its symbol's minimum-rank (highest-priority) group (unsound when a higher-priority equation
    /// such as a singleton pattern intercepts `f(R)`).
    pub(crate) ac_self_pair_ignores_priority_rank: bool,
    /// AC self pairs (`ac_self_pairs.rs`): allow `rest_var` / `acc_var` to leak into conditions or
    /// action payloads (unsound order dependence).
    pub(crate) ac_self_pair_ignores_rest_leak: bool,
    /// AC self pairs (`ac_self_pairs.rs`): skip checking that the universal guard helper `P` has
    /// no extra overlapping equations.
    pub(crate) ac_guard_ignores_helper_uniqueness: bool,
}

#[cfg(test)]
thread_local! {
    static ACTIVE: std::cell::Cell<Switches> = const {
        std::cell::Cell::new(Switches {
            drop_inner_positions: false,
            drop_glb_branches: false,
            drop_lifting: false,
            drop_lesser_productions: false,
            separate_inner_by_priority: false,
            refute_every_condition: false,
            ignore_ensures: false,
            erase_partial_residuals: false,
            decompose_refused_redex: false,
            ignore_higher_groups: false,
            join_with_symbolic: false,
            no_rename_apart: false,
            claims_during_check: false,
            discharge_before_check: false,
            drop_t1: false,
            drop_tsym_rhs: false,
            drop_tobs: false,
            seed_heads_only: false,
            admit_equation_heads: false,
            admit_certificates: false,
            root_read_overloaded_patterns: false,
            drop_supersort_inhabitation: false,
            separate_uninhabited: false,
            adopt_pass_1: false,
            gate_taints_witnesses: false,
            adopt_unvalidated_witnesses: false,
            witnesses_only_at_their_pair: false,
            witness_without_empty_variable: false,
            adopt_with_tainted_witness_head: false,
            stuck_total_is_bottom: false,
            close_case_without_refutation: false,
            drop_complement_without_coverage: false,
            coverage_ignores_empty_subsorts: false,
            collapse_every_total: false,
            misread_int_le: false,
            misread_interval_bound: false,
            drop_several_matches: false,
            drop_collection_edges: false,
            drop_injected_inner: false,
            self_pair_ignores_ensures: false,
            self_pair_reads_opaque_rhs_as_nothing: false,
            relevance_ignores_tobs: false,
            relevance_needs_both: false,
            no_condition_memo: false,
            skip_hook_pairs: false,
            misread_literal_classes: false,
            substitute_without_class: false,
            drop_dbm_definedness_guard: false,
            misread_range_fact: false,
            defer_without_refutation: false,
            misread_disjunction: false,
            drop_guards_as_written: false,
            misread_min_max: false,
            misplace_class_literal: false,
            misread_equals_definedness: false,
            decompose_unifiable_keys: false,
            size_counts_rest: false,
            size_clash_ignores_rest: false,
            empty_clash_ignores_rest: false,
            rest_binding_drops_rest: false,
            raw_rest_clashes: false,
            last_resort_clashes: false,
            disjoint_incomparable_memberships: false,
            membership_not_without_definedness: false,
            loose_membership_recognition: false,
            collection_membership_reads_open: false,
            stuck_partial_is_value: false,
            ac_self_pair_ignores_key_preservation: false,
            ac_self_pair_ignores_priority_rank: false,
            ac_self_pair_ignores_rest_leak: false,
            ac_guard_ignores_helper_uniqueness: false,
        })
    };
}

/// The switches in force on this thread.
#[inline]
pub(crate) fn active() -> Switches {
    #[cfg(test)]
    {
        ACTIVE.get()
    }
    #[cfg(not(test))]
    {
        Switches::default()
    }
}

/// Runs `run` with `switches` in force on this thread.
#[cfg(test)]
pub(crate) fn with<R>(switches: Switches, run: impl FnOnce() -> R) -> R {
    let previous = ACTIVE.replace(switches);
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(run));
    ACTIVE.set(previous);
    result.unwrap_or_else(|panic| std::panic::resume_unwind(panic))
}
