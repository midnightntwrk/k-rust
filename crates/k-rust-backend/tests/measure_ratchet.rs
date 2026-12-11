//! Work-counter ratchets for the backend families of `k_rust_kore::measure`.
//!
//! Each family pins a bound on a small KORE-text definition and a growth shape on a
//! parameterised run of the same definition. Bounds are measured values with headroom, recorded
//! next to the assertion; a bound that trips after a deliberate algorithm change is re-pinned
//! with the new value and the reason. Every test measures a `Snapshot::delta` around the call
//! under test, so tests never depend on the counters being zero when they start.

// The counters only count in `measure` builds; the crate's dev-dependencies enable the feature.
const _: () = assert!(cfg!(feature = "measure"));

#[cfg(feature = "z3")]
use k_rust_backend::rewrite::{ExecutionBranchMode, ExecutionMode, execute_with_solver};
use k_rust_backend::{
    definition::BackendDefinition,
    proof::{ProofOptions, ProofStatus, prove_claim},
    rewrite::{
        ExecutionLeaf, ExecutionOptions, ExecutionResult, HaltReason, IndeterminateReason, Pattern,
        execute,
    },
    search::{SearchOptions, SearchType, search_graph},
    smt::{NoSolver, SmtError},
    substitution::Substitution,
    term::HeadRole,
    unification::{UnificationResult, unify_term_pairs},
};
use k_rust_kore::{
    kore::parser::{parse_definition, parse_pattern},
    measure::{Counter, Snapshot, snapshot},
};

/// `inc(N) => inc(f(N))` with `f(N) = N + 1` as a function equation.
const COUNTING: &str = r#"[]
module MAIN
    hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
    sort SortS{} []
    hooked-symbol plusInt{}(SortInt{}, SortInt{}) : SortInt{}
        [function{}(), total{}(), hook{}("INT.add"), smt-hook{}("+")]
    symbol inc{}(SortInt{}) : SortS{} [constructor{}()]
    symbol f{}(SortInt{}) : SortInt{} [function{}(), total{}()]
    alias weakAlwaysFinally{S}(S) : S where weakAlwaysFinally{S}(@X:S) := @X:S []
    axiom{R} \implies{R}(
        \top{R}(),
        \equals{SortInt{}, R}(
            f{}(N:SortInt{}),
            \and{SortInt{}}(plusInt{}(N:SortInt{}, \dv{SortInt{}}("1")), \top{SortInt{}}())
        )
    ) [label{}("f"), simplification{}()]
    axiom{} \rewrites{SortS{}}(
        \and{SortS{}}(inc{}(N:SortInt{}), \top{SortS{}}()),
        inc{}(f{}(N:SortInt{}))
    ) [label{}("step")]
    claim{} \implies{SortS{}}(
        \and{SortS{}}(inc{}(\dv{SortInt{}}("0")), \top{SortS{}}()),
        weakAlwaysFinally{SortS{}}(inc{}(\dv{SortInt{}}("10")))
    ) [label{}("ten")]
    claim{} \implies{SortS{}}(
        \and{SortS{}}(inc{}(\dv{SortInt{}}("0")), \top{SortS{}}()),
        weakAlwaysFinally{SortS{}}(inc{}(\dv{SortInt{}}("20")))
    ) [label{}("twenty")]
endmodule []"#;

/// Two rules that both step `inc(N)` to `inc(N + 1)`, so every depth reaches one state twice.
const BRANCHING: &str = r#"[]
module MAIN
    hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
    sort SortS{} []
    hooked-symbol plusInt{}(SortInt{}, SortInt{}) : SortInt{}
        [function{}(), total{}(), hook{}("INT.add"), smt-hook{}("+")]
    symbol inc{}(SortInt{}) : SortS{} [constructor{}()]
    axiom{} \rewrites{SortS{}}(
        \and{SortS{}}(inc{}(N:SortInt{}), \top{SortS{}}()),
        inc{}(plusInt{}(N:SortInt{}, \dv{SortInt{}}("1")))
    ) [label{}("left")]
    axiom{} \rewrites{SortS{}}(
        \and{SortS{}}(inc{}(N:SortInt{}), \top{SortS{}}()),
        inc{}(plusInt{}(\dv{SortInt{}}("1"), N:SortInt{}))
    ) [label{}("right")]
endmodule []"#;

/// A SIMPLE-shaped heating rule whose normalized anywhere head cannot match the rigid program
/// head.  The lower-priority program rule must run without symbolic recovery or SMT work.
const GROUND_ANYWHERE_HEATING: &str = r#"[]
module MAIN
    sort SortS{} []
    symbol state{}(SortS{}) : SortS{} [constructor{}(), total{}()]
    symbol anywhereHead{}(SortS{}, SortS{}) : SortS{} [anywhere{}()]
    axiom{R} \exists{R}(Val:SortS{}, \equals{SortS{}, R}(anywhereHead{}(X0:SortS{}, X1:SortS{}), Val:SortS{})) []
    symbol programHead{}(SortS{}) : SortS{} [constructor{}(), total{}()]
    symbol value{}() : SortS{} [constructor{}(), total{}()]
    symbol done{}() : SortS{} [constructor{}(), total{}()]
    axiom{} \rewrites{SortS{}}(
        \and{SortS{}}(
            state{}(anywhereHead{}(HOLE:SortS{}, REST:SortS{})),
            \top{SortS{}}()
        ),
        state{}(HOLE:SortS{})
    ) [label{}("heat"), priority{}("40")]
    axiom{} \rewrites{SortS{}}(
        \and{SortS{}}(state{}(programHead{}(X:SortS{})), \top{SortS{}}()),
        done{}()
    ) [label{}("program"), priority{}("50")]
endmodule []"#;

/// `inc(N) => inc(N + 1)` with three rules below its priority group, each of whose left-hand
/// side matches every state: a step skips three matching-capable candidates.
const OFFERING: &str = r#"[]
module MAIN
    hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
    sort SortS{} []
    hooked-symbol plusInt{}(SortInt{}, SortInt{}) : SortInt{}
        [function{}(), total{}(), hook{}("INT.add"), smt-hook{}("+")]
    symbol inc{}(SortInt{}) : SortS{} [constructor{}()]
    symbol done{}() : SortS{} [constructor{}()]
    axiom{} \rewrites{SortS{}}(
        \and{SortS{}}(inc{}(N:SortInt{}), \top{SortS{}}()),
        inc{}(plusInt{}(N:SortInt{}, \dv{SortInt{}}("1")))
    ) [label{}("step")]
    axiom{} \rewrites{SortS{}}(
        \and{SortS{}}(inc{}(N:SortInt{}), \top{SortS{}}()), done{}()
    ) [label{}("low60"), priority{}("60")]
    axiom{} \rewrites{SortS{}}(
        \and{SortS{}}(inc{}(N:SortInt{}), \top{SortS{}}()), done{}()
    ) [label{}("low70"), priority{}("70")]
    axiom{} \rewrites{SortS{}}(
        \and{SortS{}}(inc{}(N:SortInt{}), \top{SortS{}}()), done{}()
    ) [label{}("low80"), priority{}("80")]
endmodule []"#;

const CELL_MAP_COVERAGE: &str = include_str!("fixtures/cell-map-coverage.kore");
const CELL_SET_COVERAGE: &str = include_str!("fixtures/cell-set-coverage.kore");

const GROUND_OVERLOAD: &str = include_str!("fixtures/ground-overload.kore");
const SIMPLIFIER_GROWTH: &str = include_str!("fixtures/simplifier-growth.kore");

fn definition(source: &str) -> BackendDefinition {
    let syntax = parse_definition(source).expect("definition should parse");
    BackendDefinition::internalize(&syntax, "MAIN").expect("definition should internalize")
}

fn definition_in(source: &str, module: &str) -> BackendDefinition {
    let syntax = parse_definition(source).expect("definition should parse");
    BackendDefinition::internalize(&syntax, module).expect("definition should internalize")
}

fn pattern(definition: &BackendDefinition, source: &str) -> Pattern {
    definition
        .admit_unverified(&parse_pattern(source).expect("pattern should parse"), &[])
        .internalize_pattern()
        .expect("pattern should internalize")
}

/// The counters a run touched, for the measurement line a ratchet prints.
fn nonzero(snapshot: &Snapshot) -> Vec<(&'static str, u64)> {
    snapshot.iter().filter(|(_, value)| *value > 0).collect()
}

fn report(snapshot: &Snapshot) -> String {
    snapshot
        .iter()
        .filter(|(_, value)| *value > 0)
        .map(|(name, value)| format!("{name} = {value}"))
        .collect::<Vec<_>>()
        .join("\n")
}

fn snapshot_report(name: &str, snapshot: &Snapshot, description: &'static str) {
    insta::with_settings!({
        description => description,
        omit_expression => true,
        prepend_module_to_snapshot => true,
    }, {
        insta::assert_snapshot!(name, report(snapshot));
    });
}

fn measured<T>(work: impl FnOnce() -> T) -> (T, Snapshot) {
    let before = snapshot();
    let result = work();
    (result, snapshot().delta(&before))
}

/// A Z3 solver whose checks the clock never cuts off: the default, clock-free one.
///
/// The SMT counters these tests pin must be a function of the queries. Under a wall-clock
/// timeout, a check the scheduler delays is cut off and retried: the cut-off attempt's work is
/// added to `smt.rlimit_count` without another solver run, and a check cut off on its last retry
/// answers unknown, which changes the rules that apply. Under resource units no check is cut off
/// by the clock, and every query these tests ask is decided by its first attempt.
#[cfg(feature = "z3")]
fn unclocked_solver(definition: &BackendDefinition) -> k_rust_backend::smt::Z3Solver {
    k_rust_backend::smt::Z3Solver::new(definition).unwrap()
}

/// The BE08 rules rewrite `wrap(X)` to `done(n)`, both constructors into a sort without domain
/// values, so every left side matches `wrap(X)` exactly by `X`. A function-headed `wrap` would
/// match by one instance only (kk:t493): its priority group's remainder is then undecided and
/// handed to no lower priority, so no step would complete a remainder to measure.
#[cfg(feature = "z3")]
fn be08_measure_definition(rules: &str) -> BackendDefinition {
    definition(
        &r#"[]
        module MAIN
            hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
            hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
            sort SortC{} []
            symbol wrap{}(SortInt{}) : SortC{}
                [constructor{}(), functional{}(), injective{}()]
            symbol done{}(SortInt{}) : SortC{}
                [constructor{}(), functional{}(), injective{}()]
            symbol lt{}(SortInt{}, SortInt{}) : SortBool{}
                [function{}(), total{}(), smt-hook{}("<")]
            $RULES
        endmodule []"#
            .replace("$RULES", rules),
    )
}

#[cfg(feature = "z3")]
fn be08_measure_s0() -> BackendDefinition {
    be08_measure_definition(
        r#"
        axiom{} \rewrites{SortC{}}(
            \and{SortC{}}(
                wrap{}(X:SortInt{}),
                \equals{SortBool{}, SortC{}}(
                    lt{}(X:SortInt{}, \dv{SortInt{}}("0")),
                    \dv{SortBool{}}("true")
                )
            ),
            done{}(\dv{SortInt{}}("-1"))
        ) [label{}("negative"), priority{}("10")]
        axiom{} \rewrites{SortC{}}(
            \and{SortC{}}(
                wrap{}(X:SortInt{}),
                \equals{SortBool{}, SortC{}}(
                    lt{}(\dv{SortInt{}}("0"), X:SortInt{}),
                    \dv{SortBool{}}("true")
                )
            ),
            done{}(\dv{SortInt{}}("1"))
        ) [label{}("positive"), priority{}("10")]
        axiom{} \rewrites{SortC{}}(
            \and{SortC{}}(wrap{}(X:SortInt{}), \top{SortC{}}()),
            done{}(\dv{SortInt{}}("2"))
        ) [label{}("zero-a"), priority{}("50")]
        axiom{} \rewrites{SortC{}}(
            \and{SortC{}}(wrap{}(X:SortInt{}), \top{SortC{}}()),
            done{}(\dv{SortInt{}}("3"))
        ) [label{}("zero-b"), priority{}("50")]
        "#,
    )
}

#[cfg(feature = "z3")]
fn be08_measure_s1() -> BackendDefinition {
    let mut rules = String::new();
    for index in 0..8 {
        rules.push_str(&format!(
            r#"
            axiom{{}} \rewrites{{SortC{{}}}}(
                \and{{SortC{{}}}}(
                    wrap{{}}(X:SortInt{{}}),
                    \equals{{SortBool{{}}, SortC{{}}}}(
                        lt{{}}(X:SortInt{{}}, \dv{{SortInt{{}}}}("{index}")),
                        \dv{{SortBool{{}}}}("true")
                    )
                ),
                done{{}}(\dv{{SortInt{{}}}}("{}"))
            ) [label{{}}("be08-symbolic-{index}"), priority{{}}("{}")]
            "#,
            100 + index,
            10 + index * 10,
        ));
    }
    rules.push_str(
        r#"
        axiom{} \rewrites{SortC{}}(
            \and{SortC{}}(wrap{}(X:SortInt{}), \top{SortC{}}()),
            done{}(\dv{SortInt{}}("200"))
        ) [label{}("be08-fallback-a"), priority{}("90")]
        axiom{} \rewrites{SortC{}}(
            \and{SortC{}}(wrap{}(X:SortInt{}), \top{SortC{}}()),
            done{}(\dv{SortInt{}}("201"))
        ) [label{}("be08-fallback-b"), priority{}("90")]
        "#,
    );
    be08_measure_definition(&rules)
}

#[cfg(feature = "z3")]
fn be08_measure_any() -> BackendDefinition {
    be08_measure_definition(
        r#"
        axiom{} \rewrites{SortC{}}(
            \and{SortC{}}(
                wrap{}(X:SortInt{}),
                \equals{SortBool{}, SortC{}}(
                    lt{}(X:SortInt{}, \dv{SortInt{}}("10")),
                    \dv{SortBool{}}("true")
                )
            ),
            done{}(\dv{SortInt{}}("100"))
        ) [label{}("conditional"), priority{}("10")]
        "#,
    )
}

#[cfg(feature = "z3")]
fn be08_measure_stopped(definition: &BackendDefinition, mode: ExecutionMode) -> Snapshot {
    let initial = pattern(definition, "wrap{}(X:SortInt{})");
    let solver = unclocked_solver(definition);
    let (result, delta) = measured(|| {
        execute_with_solver(
            definition,
            initial,
            ExecutionOptions {
                mode,
                branch_mode: ExecutionBranchMode::StopAtBranch,
                ..ExecutionOptions::default()
            },
            &solver,
        )
    });
    assert!(matches!(
        result.leaves.as_slice(),
        [k_rust_backend::rewrite::ExecutionLeaf {
            halt_reason: HaltReason::Branch { .. },
            ..
        }]
    ));
    delta
}

/// The cache split is reported, not pinned (EB-RULE-5); solver runs and resource units stay
/// pinned.
#[cfg(feature = "z3")]
fn assert_be08_snapshot(name: &str, actual: Snapshot) {
    const CACHE_SPLIT: [&str; 4] = [
        "smt.queries",
        "smt.typed_cache_hits",
        "smt.typed_cache_misses",
        "smt.prepared_queries",
    ];
    let full = report(&actual);
    eprintln!("{name}: {}", full.replace('\n', ", "));
    let pinned = full
        .lines()
        .filter(|line| {
            !CACHE_SPLIT
                .iter()
                .any(|counter| line.split(" = ").next() == Some(*counter))
        })
        .collect::<Vec<_>>()
        .join("\n");
    insta::with_settings!({
        description => "BE08 backend counter report",
        omit_expression => true,
        prepend_module_to_snapshot => true,
    }, {
        insta::assert_snapshot!(name, pinned);
    });
}

/// All and Any complete each remainder in one step and attempt every candidate at most once.
#[cfg(feature = "z3")]
#[test]
fn complete_steps_attempt_each_candidate_rule_once() {
    let s0 = be08_measure_stopped(&be08_measure_s0(), ExecutionMode::All);
    let s1 = be08_measure_stopped(&be08_measure_s1(), ExecutionMode::All);
    let any = be08_measure_stopped(&be08_measure_any(), ExecutionMode::Any);

    assert_eq!(s0.get(Counter::RewriteRuleAttempts), 4);
    assert_eq!(s0.get(Counter::RewriteRulesApplied), 4);
    assert_eq!(s0.get(Counter::RewriteMatchFailures), 0);
    assert_eq!(s0.get(Counter::RewriteSteps), 1);
    assert_eq!(s1.get(Counter::RewriteRuleAttempts), 10);
    assert_eq!(s1.get(Counter::RewriteRulesApplied), 10);
    assert_eq!(s1.get(Counter::RewriteMatchFailures), 0);
    assert_eq!(s1.get(Counter::RewriteSteps), 1);
    assert_eq!(any.get(Counter::RewriteRuleAttempts), 1);
    assert_eq!(any.get(Counter::RewriteRulesApplied), 1);
    assert_eq!(any.get(Counter::RewriteMatchFailures), 0);
    assert_eq!(any.get(Counter::RewriteSteps), 1);
    assert_be08_snapshot("be08_s0_all", s0);
    assert_be08_snapshot("be08_s1_all", s1);
    assert_be08_snapshot("be08_any", any);
}

/// ExploreAll queues the complete remainder through its normal pipeline without retrying rules.
#[cfg(feature = "z3")]
#[test]
fn queued_complete_remainder_does_not_reattempt_rules() {
    let definition = be08_measure_any();
    let solver = unclocked_solver(&definition);
    let (result, delta) = measured(|| {
        execute_with_solver(
            &definition,
            pattern(&definition, "wrap{}(X:SortInt{})"),
            ExecutionOptions::default(),
            &solver,
        )
    });

    assert_eq!(result.leaves.len(), 2);
    assert_eq!(delta.get(Counter::RewriteRuleAttempts), 1);
    assert_eq!(delta.get(Counter::RewriteSteps), 3);
}

fn execute_counting(definition: &BackendDefinition, depth: u64) -> Snapshot {
    let initial = pattern(definition, r#"inc{}(\dv{SortInt{}}("0"))"#);
    let (result, delta) = measured(|| {
        execute(
            definition,
            initial,
            ExecutionOptions {
                max_depth: depth,
                ..ExecutionOptions::default()
            },
        )
    });
    assert_eq!(result.leaves.len(), 1, "{result:#?}");
    assert_eq!(result.leaves[0].depth, depth);
    assert_eq!(
        result.leaves[0].pattern.term,
        pattern(
            definition,
            &format!(r#"inc{{}}(\dv{{SortInt{{}}}}("{depth}"))"#)
        )
        .term
    );
    delta
}

// ---------- rewrite, simplify, term ----------

#[test]
fn counting_execution_to_depth_100_stays_within_the_pinned_rewrite_work() {
    let definition = definition(COUNTING);
    let delta = execute_counting(&definition, 100);
    eprintln!("rewrite/simplify/term at depth 100: {:?}", nonzero(&delta));
    snapshot_report(
        "counting_depth_100",
        &delta,
        "rewrite/simplification counters at depth 100",
    );
    // The initial state plus one pop per step.
    assert_eq!(delta.get(Counter::RewriteSteps), STEPS_100);
    assert_eq!(delta.get(Counter::RewriteRulesApplied), 100);
    assert!(delta.get(Counter::RewriteRuleAttempts) <= RULE_ATTEMPTS_100);
    assert!(
        delta.get(Counter::RewriteMatchFailures) * 2 <= delta.get(Counter::RewriteRuleAttempts)
    );
    assert_eq!(delta.get(Counter::RewriteIndeterminateRecoveries), 0);
    assert_eq!(delta.get(Counter::MatchingCollectionProblems), 0);
    assert!(delta.get(Counter::MatchingPairs) >= delta.get(Counter::MatchingProblems));
    assert!(delta.get(Counter::MatchingProblems) >= 100);
    assert!(
        delta.get(Counter::SimplifyRounds)
            <= STEPS_100 * k_rust_backend::simplify::DEFAULT_MAX_SIMPLIFICATION_ITERATIONS as u64
    );
    assert!(delta.get(Counter::SimplifyEquationAttempts) >= 100);
    assert!(delta.get(Counter::SimplifyBuiltinEvaluations) >= 100);
    assert_eq!(delta.get(Counter::SmtQueries), 0);
}

/// A sequential (`Any`) step whose rule applies with applicability `True` leaves the remaining
/// subject `False`. Nothing reads that subject further, so the step does not simplify it again,
/// and the step's simplifier entries are those of the rule's attempt and of the successor.
#[test]
fn sequential_steps_do_not_resimplify_a_subject_left_false() {
    let definition = definition(COUNTING);
    let execute_any = |depth: u64| {
        let initial = pattern(&definition, r#"inc{}(\dv{SortInt{}}("0"))"#);
        let (result, delta) = measured(|| {
            execute(
                &definition,
                initial,
                ExecutionOptions {
                    max_depth: depth,
                    mode: k_rust_backend::rewrite::ExecutionMode::Any,
                    ..ExecutionOptions::default()
                },
            )
        });
        assert_eq!(result.leaves.len(), 1, "{result:#?}");
        delta
    };
    let step = execute_any(11).delta(&execute_any(10));
    eprintln!("one sequential counting step: {:?}", nonzero(&step));
    assert_eq!(step.get(Counter::RewriteSteps), 1);
    assert_eq!(step.get(Counter::RewriteRulesApplied), 1);
    assert_eq!(
        step.get(Counter::SimplifyInvocations),
        SEQUENTIAL_STEP_SIMPLIFY_INVOCATIONS
    );
}

#[test]
fn counting_execution_work_grows_linearly_with_depth() {
    let definition = definition(COUNTING);
    let at_100 = execute_counting(&definition, 100);
    let at_200 = execute_counting(&definition, 200);
    eprintln!("rewrite/simplify/term at depth 200: {:?}", nonzero(&at_200));
    for counter in [
        Counter::RewriteSteps,
        Counter::RewriteRuleAttempts,
        Counter::MatchingProblems,
        Counter::MatchingPairs,
        Counter::SimplifyRounds,
        Counter::SimplifyEquationAttempts,
        Counter::SimplifyBuiltinEvaluations,
        Counter::TermConstructed,
    ] {
        assert!(
            at_200.get(counter) <= 2 * at_100.get(counter) + LINEAR_SLACK,
            "{}: {} at depth 200 versus {} at depth 100",
            counter.name(),
            at_200.get(counter),
            at_100.get(counter)
        );
    }
}

/// The heating head each ground heating fixture declares plain: `[anywhere{}()]` (beside
/// `injective{}()` in the cell fixtures) next to a one-value sentence, neither `function` nor
/// `functional`.
const PLAIN_HEATING_HEAD: &str = "[anywhere{}()";

/// The rigid contrast of a ground heating fixture: `source` with its one heating head declared
/// with `functional{}()` beside `anywhere{}()`, nothing else changed, internalized in `module`.
///
/// The fixtures' heating heads are plain, and `anywhere{}()` adds no sentence (`kk:t490`), so
/// under the never-rigid ruling their normal forms are not rigid. With `functional{}()` beside
/// `anywhere{}()` the head is the rigid equation head, whose cheap ground refutation these
/// ratchets measure; the fixture texts stay as they are, since other tests read them.
fn rigid_heating_definition(source: &str, module: &str, head: &str) -> BackendDefinition {
    assert_eq!(source.matches(PLAIN_HEATING_HEAD).count(), 1, "{module}");
    let source = source.replace(PLAIN_HEATING_HEAD, "[functional{}(), anywhere{}()");
    let definition = definition_in(&source, module);
    assert_rigid_head(&definition, head, true);
    definition
}

/// Asserts that `head` is an equation head with rigid normal forms exactly when `rigid`.
fn assert_rigid_head(definition: &BackendDefinition, head: &str, rigid: bool) {
    let attributes = &definition.symbols()[head].attributes;
    assert_eq!(attributes.head_role(), HeadRole::EquationHead, "{head}");
    assert_eq!(attributes.has_rigid_normal_forms(), rigid, "{head}");
}

/// One step of `execute` from `initial`, measured.
fn execute_one_step(definition: &BackendDefinition, initial: &str) -> (ExecutionResult, Snapshot) {
    let initial = pattern(definition, initial);
    measured(|| {
        execute(
            definition,
            initial,
            ExecutionOptions {
                max_depth: 1,
                ..ExecutionOptions::default()
            },
        )
    })
}

/// The plain-head side of a ground heating ratchet, re-expected under the never-rigid ruling
/// (`anywhere{}()` adds no sentence, `kk:t490`): the plain heating head's normal forms are not
/// rigid, so the heating pattern rooted at it is neither refuted against the program's head nor
/// decomposed. The step enters symbolic recovery once, unifies the two, and leaves an equality
/// only a solver could decide, which `execute`'s `NoSolver` does not: the run halts at the
/// heating rule on the state it started from, applies no rule, and asks no SMT query.
fn assert_left_open_at_heating(
    definition: &BackendDefinition,
    initial: &str,
    result: &ExecutionResult,
    delta: &Snapshot,
) {
    let [
        ExecutionLeaf {
            pattern: leaf,
            halt_reason,
            ..
        },
    ] = result.leaves.as_slice()
    else {
        panic!("one leaf: {result:#?}");
    };
    assert!(
        matches!(
            halt_reason,
            HaltReason::Indeterminate(IndeterminateReason::Smt {
                rule_id,
                error: SmtError::Unavailable,
            }) if rule_id == "heat"
        ),
        "{halt_reason:?}"
    );
    assert_eq!(leaf.term, pattern(definition, initial).term);
    assert_eq!(delta.get(Counter::RewriteRulesApplied), 0);
    assert_eq!(delta.get(Counter::RewriteIndeterminateRecoveries), 1);
    assert_eq!(delta.get(Counter::UnificationProblems), 1);
    assert_eq!(delta.get(Counter::SmtQueries), 0);
}

/// The rigid side of a ground cell heating ratchet, re-expected under ruling a8 (b) (APARTSTEP):
/// the rigid heating head is not refuted against an injected head, so collection matching leaves
/// the match undecided, the step enters symbolic recovery once and unifies once, and the step is
/// withheld at the heating rule on the state it started from. It applies no rule and asks no SMT
/// query.
fn assert_withheld_at_rigid_heating(
    definition: &BackendDefinition,
    initial: &str,
    result: &ExecutionResult,
    delta: &Snapshot,
) {
    let [
        ExecutionLeaf {
            pattern: leaf,
            halt_reason,
            ..
        },
    ] = result.leaves.as_slice()
    else {
        panic!("one leaf: {result:#?}");
    };
    assert!(
        matches!(
            halt_reason,
            HaltReason::Indeterminate(IndeterminateReason::Match { rule_id, .. })
                if rule_id == "heat"
        ),
        "{halt_reason:?}"
    );
    assert_eq!(leaf.term, pattern(definition, initial).term);
    assert_eq!(delta.get(Counter::RewriteRulesApplied), 0);
    assert!(delta.get(Counter::MatchingCollectionProblems) >= 1);
    assert_eq!(delta.get(Counter::RewriteIndeterminateRecoveries), 1);
    assert_eq!(delta.get(Counter::UnificationProblems), 1);
    assert_eq!(delta.get(Counter::SmtQueries), 0);
}

/// With the rigid `anywhereHead` the heating pattern meets `programHead` without symbolic
/// recovery or SMT work. Re-expected for the fixture's plain head: see
/// [`assert_left_open_at_heating`].
///
/// Moved: the pattern was refuted against `programHead` and the program rule applied, to
/// `done()` (cause: RIGIDROUTE part 1, f5b15bf0db; ruling a8). A constructor against an
/// `anywhere{}()` head that no equation applies at is not refuted by `constructor{}()` alone
/// (kk:t396): the hand-written `anywhereHead`'s apartness from `programHead` is unstated
/// (KK-KRUST-L3-UNSTATED-APARTNESS), so the step is withheld at the heating rule on the state
/// it started from.
#[test]
fn ground_anywhere_heating_does_not_enter_symbolic_recovery() {
    const INITIAL: &str = "state{}(programHead{}(value{}()))";
    let definition = rigid_heating_definition(GROUND_ANYWHERE_HEATING, "MAIN", "anywhereHead");
    let (result, delta) = execute_one_step(&definition, INITIAL);
    eprintln!("ground anywhere heating: {:?}", nonzero(&delta));
    assert_eq!(result.leaves.len(), 1, "{result:#?}");
    assert!(
        matches!(
            &result.leaves[0].halt_reason,
            HaltReason::Indeterminate(IndeterminateReason::UnstatedFact { rule_id, .. })
                if rule_id == "heat"
        ),
        "{:?}",
        result.leaves[0].halt_reason
    );
    assert_eq!(
        result.leaves[0].pattern.term,
        pattern(&definition, INITIAL).term
    );
    assert_eq!(delta.get(Counter::RewriteRulesApplied), 0);
    assert_eq!(delta.get(Counter::RewriteIndeterminateRecoveries), 0);
    assert_eq!(delta.get(Counter::SmtQueries), 0);

    let plain = definition_in(GROUND_ANYWHERE_HEATING, "MAIN");
    assert_rigid_head(&plain, "anywhereHead", false);
    let (result, delta) = execute_one_step(&plain, INITIAL);
    assert_left_open_at_heating(&plain, INITIAL, &result, &delta);
}

/// With the rigid `heat` the heating step is withheld at the heating rule: the step enters
/// symbolic recovery once and unifies once, and asks no SMT query. Re-expected for the fixture's
/// plain `heat`: see [`assert_left_open_at_heating`].
///
/// Moved: the heating pattern was refuted against both threads' heads by ground collection
/// matching alone, with no unification, and the fallback applied (cause: APARTSTEP, 2be01777ca;
/// ruling a8 (b)). `heat` is an `anywhere{}()` head, outside kk:t401-inj-ctor-distinct's scope,
/// so the rigid `heat(HOLE, K1)` is not refuted against the injected heads
/// `inj{SortInt{}, SortKItem{}}(..)` and `inj{SortStmt{}, SortKItem{}}(..)`. The twin
/// `cell_map_heating_withholds_rigid_heads_against_injected_heads` (`tests/backend/rewrite.rs`)
/// was re-recorded for the same cause.
#[test]
fn ground_cell_map_heating_withholds_rigid_heads_against_injected_heads() {
    const INITIAL: &str = r#"cellState{}(mapConcat{}(
            mapItem{}(
                \dv{SortKey{}}("first"),
                thread{}(
                    \dv{SortKey{}}("first"),
                    kseq{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("0")), dotk{}())
                )
            ),
            mapItem{}(
                \dv{SortKey{}}("second"),
                thread{}(
                    \dv{SortKey{}}("second"),
                    kseq{}(inj{SortStmt{}, SortKItem{}}(stmt{}()), dotk{}())
                )
            )
        ))"#;
    let definition = rigid_heating_definition(CELL_MAP_COVERAGE, "CELL-MAP-COVERAGE", "heat");
    let (result, delta) = execute_one_step(&definition, INITIAL);
    eprintln!("ground cell-map heating: {:?}", nonzero(&delta));
    assert_withheld_at_rigid_heating(&definition, INITIAL, &result, &delta);

    let definition = definition_in(CELL_MAP_COVERAGE, "CELL-MAP-COVERAGE");
    assert_rigid_head(&definition, "heat", false);
    let (result, delta) = execute_one_step(&definition, INITIAL);
    assert_left_open_at_heating(&definition, INITIAL, &result, &delta);
}

/// The Set-cell form of the cell-map ratchet above, with the same contrast and the same move
/// (cause: APARTSTEP, 2be01777ca; ruling a8 (b)); its twin is
/// `cell_set_heating_withholds_rigid_heads_and_a_constructor_beside_the_literal_head`.
#[test]
fn ground_cell_set_heating_withholds_rigid_heads_against_injected_heads() {
    const INITIAL: &str = r#"cellState{}(setConcat{}(
            setItem{}(task{}(kseq{}(
                inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("0")),
                dotk{}()
            ))),
            setItem{}(task{}(kseq{}(
                inj{SortStmt{}, SortKItem{}}(stmt{}()),
                dotk{}()
            )))
        ))"#;
    let definition = rigid_heating_definition(CELL_SET_COVERAGE, "CELL-SET-COVERAGE", "heat");
    let (result, delta) = execute_one_step(&definition, INITIAL);
    eprintln!("ground cell-set heating: {:?}", nonzero(&delta));
    assert_withheld_at_rigid_heating(&definition, INITIAL, &result, &delta);

    let definition = definition_in(CELL_SET_COVERAGE, "CELL-SET-COVERAGE");
    assert_rigid_head(&definition, "heat", false);
    let (result, delta) = execute_one_step(&definition, INITIAL);
    assert_left_open_at_heating(&definition, INITIAL, &result, &delta);
}

#[test]
fn ground_overload_heating_does_not_branch_or_query_smt() {
    let definition = definition_in(GROUND_OVERLOAD, "GROUND-OVERLOAD");
    let initial = pattern(
        &definition,
        "state{}(exps{}(fun{}(), inj{SortVals{}, SortExps{}}(dotVals{}())))",
    );
    let (result, delta) = measured(|| {
        execute(
            &definition,
            initial,
            ExecutionOptions {
                max_depth: 1,
                ..ExecutionOptions::default()
            },
        )
    });
    eprintln!("ground overload heating: {:?}", nonzero(&delta));
    assert_eq!(result.leaves.len(), 1, "{result:#?}");
    assert_eq!(
        result.leaves[0].pattern.term,
        pattern(&definition, "heated{}()").term
    );
    assert_eq!(delta.get(Counter::RewriteRulesApplied), 1);
    assert_eq!(delta.get(Counter::RewriteIndeterminateRecoveries), 0);
    assert_eq!(delta.get(Counter::SmtQueries), 0);
}

fn execute_simplifier_growth(definition: &BackendDefinition, depth: u64) -> Snapshot {
    let initial = pattern(
        definition,
        r#"state{}(\dv{SortInt{}}("0"), listUnit{}(), mapUnit{}())"#,
    );
    let (result, delta) = measured(|| {
        execute(
            definition,
            initial,
            ExecutionOptions {
                max_depth: depth,
                ..ExecutionOptions::default()
            },
        )
    });
    assert_eq!(result.leaves.len(), 1, "{result:#?}");
    assert_eq!(result.leaves[0].depth, depth);
    delta
}

fn one_simplifier_growth_step(definition: &BackendDefinition, depth: u64) -> Snapshot {
    execute_simplifier_growth(definition, depth + 1)
        .delta(&execute_simplifier_growth(definition, depth))
}

#[test]
fn simplifier_work_per_step_stays_flat_with_cached_closed_collections() {
    let definition = definition(SIMPLIFIER_GROWTH);
    let early = one_simplifier_growth_step(&definition, 8);
    let late = one_simplifier_growth_step(&definition, 64);
    eprintln!("simplifier growth at step 8: {:?}", nonzero(&early));
    eprintln!("simplifier growth at step 64: {:?}", nonzero(&late));
    snapshot_report(
        "simplifier_growth_step_8",
        &early,
        "simplifier work at step 8",
    );
    snapshot_report(
        "simplifier_growth_step_64",
        &late,
        "simplifier work at step 64",
    );
    assert_eq!(early.get(Counter::RewriteSteps), 1);
    assert_eq!(late.get(Counter::RewriteSteps), 1);
    // The simplifier caches each closed anywhere head after its inapplicable equation scan.
    // The measured steps 8/64 used 7/7 rounds, 9/9 public entries, and 15/15 constructed terms.
    assert!(early.get(Counter::SimplifyRounds) <= 10);
    assert!(late.get(Counter::SimplifyRounds) <= 10);
    assert_eq!(early.get(Counter::SimplifyInvocations), 9);
    assert_eq!(late.get(Counter::SimplifyInvocations), 9);
    assert!(early.get(Counter::SimplifyNodesSkippedEvaluated) > 0);
    assert!(late.get(Counter::SimplifyRounds) <= early.get(Counter::SimplifyRounds) + 2);
    assert!(early.get(Counter::TermConstructed) <= 20);
    assert!(late.get(Counter::TermConstructed) <= 20);
    for counter in [Counter::SimplifyInvocations, Counter::TermConstructed] {
        assert!(
            late.get(counter) <= early.get(counter) + LINEAR_SLACK,
            "{}: {} at step 64 versus {} at step 8",
            counter.name(),
            late.get(counter),
            early.get(counter)
        );
    }
}

// ---------- search ----------

fn search_branching(definition: &BackendDefinition, depth: u64) -> Snapshot {
    let initial = pattern(definition, r#"inc{}(\dv{SortInt{}}("0"))"#);
    let (result, delta) = measured(|| {
        search_graph(
            definition,
            initial,
            SearchOptions {
                search_type: SearchType::Final,
                max_depth: depth,
                ..SearchOptions::default()
            },
        )
    });
    assert_eq!(result.states.len(), 1, "{result:#?}");
    delta
}

#[test]
fn branching_search_deduplicates_the_state_both_rules_reach() {
    let definition = definition(BRANCHING);
    let delta = search_branching(&definition, 4);
    eprintln!("search at depth 4: {:?}", nonzero(&delta));
    snapshot_report(
        "branching_search_depth_4",
        &delta,
        "branching search counters at depth 4",
    );
    // Both rules take inc(N) to inc(N + 1); the second arrival at every depth is dropped.
    assert!(delta.get(Counter::SearchStatesDeduplicated) >= 1);
    assert!(delta.get(Counter::SearchStatesDeduplicated) <= DEDUPLICATED_4);
    // The search takes every state it queues from its frontier: the initial state and one
    // successor per applied rule (the rules leave no remainder), dropped arrivals included.
    assert_eq!(
        delta.get(Counter::SearchStatesVisited),
        delta.get(Counter::RewriteRulesApplied) + 1
    );
}

#[test]
fn branching_search_deduplication_grows_linearly_with_depth() {
    let definition = definition(BRANCHING);
    let at_4 = search_branching(&definition, 4);
    let at_8 = search_branching(&definition, 8);
    assert!(
        at_8.get(Counter::SearchStatesDeduplicated)
            <= 2 * at_4.get(Counter::SearchStatesDeduplicated) + LINEAR_SLACK,
        "{} deduplicated at depth 8 versus {} at depth 4",
        at_8.get(Counter::SearchStatesDeduplicated),
        at_4.get(Counter::SearchStatesDeduplicated)
    );
    assert!(
        at_8.get(Counter::SearchStatesVisited)
            <= 2 * at_4.get(Counter::SearchStatesVisited) + LINEAR_SLACK
    );
}

// ---------- proof, unification ----------

fn prove_counting(definition: &BackendDefinition, label: &str) -> Snapshot {
    let claim = definition
        .reachability_claims()
        .iter()
        .find(|claim| claim.attributes.label.as_deref() == Some(label))
        .expect("claim should exist");
    let circularities = definition.reachability_claims().iter().collect::<Vec<_>>();
    let (result, delta) = measured(|| {
        prove_claim(
            definition,
            claim,
            &circularities,
            ProofOptions::default(),
            &NoSolver,
        )
    });
    let result = result.expect("claim should execute");
    assert_eq!(result.status, ProofStatus::Proven, "{result:#?}");
    delta
}

#[test]
fn counting_proof_checks_the_implication_once_per_explored_state() {
    let definition = definition(COUNTING);
    let delta = prove_counting(&definition, "ten");
    eprintln!("proof to 10: {:?}", nonzero(&delta));
    assert_eq!(delta.get(Counter::ProofStatesExplored), EXPLORED_10);
    assert_eq!(
        delta.get(Counter::ProofImplicationChecks),
        delta.get(Counter::ProofStatesExplored)
    );
}

#[test]
fn counting_proof_work_grows_linearly_with_claim_depth() {
    let definition = definition(COUNTING);
    let to_10 = prove_counting(&definition, "ten");
    let to_20 = prove_counting(&definition, "twenty");
    for counter in [
        Counter::ProofStatesExplored,
        Counter::ProofImplicationChecks,
        Counter::UnificationProblems,
    ] {
        assert!(
            to_20.get(counter) <= 2 * to_10.get(counter) + 1,
            "{}: {} to 20 versus {} to 10",
            counter.name(),
            to_20.get(counter),
            to_10.get(counter)
        );
    }
}

// ---------- unification ----------

#[test]
fn unification_counts_one_problem_per_unify_call() {
    let definition = definition(COUNTING);
    let pattern_term = |source: &str| pattern(&definition, source).term;
    for calls in [1_u64, 4] {
        let (_, delta) = measured(|| {
            for _ in 0..calls {
                let result = unify_term_pairs(
                    &definition,
                    Substitution::new(),
                    [(
                        pattern_term("inc{}(N:SortInt{})"),
                        pattern_term(r#"inc{}(\dv{SortInt{}}("7"))"#),
                    )],
                );
                assert!(
                    matches!(result, UnificationResult::Unified(_)),
                    "{result:?}"
                );
            }
        });
        assert_eq!(delta.get(Counter::UnificationProblems), calls);
    }
}

// ---------- matching over collections ----------

/// A map store with `entries` keys; the one rule removes an entry whose key is a free variable,
/// so matching must choose among the entries (an AC collection problem) and branches per key.
fn map_definition(entries: usize) -> String {
    let mut keys = String::new();
    for index in 0..entries {
        keys.push_str(&format!(
            "    symbol key{index}{{}}() : SortKey{{}} [constructor{{}}()]\n"
        ));
    }
    format!(
        r#"[]
module MAIN
    sort SortKey{{}} []
    sort SortS{{}} []
    hooked-sort SortMap{{}}
        [hook{{}}("MAP.Map"), unit{{}}(dot{{}}()), element{{}}(item{{}}()), concat{{}}(concat{{}}())]
    hooked-symbol dot{{}}() : SortMap{{}} [function{{}}(), functional{{}}(), hook{{}}("MAP.unit")]
    hooked-symbol item{{}}(SortKey{{}}, SortKey{{}}) : SortMap{{}}
        [function{{}}(), functional{{}}(), hook{{}}("MAP.element")]
    hooked-symbol concat{{}}(SortMap{{}}, SortMap{{}}) : SortMap{{}}
        [function{{}}(), assoc{{}}(), hook{{}}("MAP.concat")]
    symbol cfg{{}}(SortMap{{}}) : SortS{{}} [constructor{{}}()]
{keys}    axiom{{}} \rewrites{{SortS{{}}}}(
        \and{{SortS{{}}}}(
            cfg{{}}(concat{{}}(item{{}}(K:SortKey{{}}, V:SortKey{{}}), Rest:SortMap{{}})),
            \top{{SortS{{}}}}()
        ),
        cfg{{}}(Rest:SortMap{{}})
    ) [label{{}}("drop")]
endmodule []"#
    )
}

fn map_initial(entries: usize) -> String {
    let mut store = "dot{}()".to_owned();
    for index in (0..entries).rev() {
        store = format!("concat{{}}(item{{}}(key{index}{{}}(), key{index}{{}}()), {store})");
    }
    format!("cfg{{}}({store})")
}

/// One step over a store of `entries` keys: one rule attempt, `entries` successors.
fn execute_map(entries: usize) -> Snapshot {
    let definition = definition(&map_definition(entries));
    let initial = pattern(&definition, &map_initial(entries));
    let (result, delta) = measured(|| {
        execute(
            &definition,
            initial,
            ExecutionOptions {
                max_depth: 1,
                ..ExecutionOptions::default()
            },
        )
    });
    assert_eq!(result.leaves.len(), entries, "{result:#?}");
    delta
}

#[test]
fn map_matching_with_a_free_key_stays_within_the_pinned_collection_work() {
    let delta = execute_map(4);
    eprintln!("map step with 4 entries: {:?}", nonzero(&delta));
    snapshot_report(
        "map_step_4_entries",
        &delta,
        "map matching counters with four entries",
    );
    assert!(delta.get(Counter::MatchingCollectionProblems) >= 1);
    assert!(delta.get(Counter::MatchingCollectionProblems) <= COLLECTION_PROBLEMS_4);
    assert!(delta.get(Counter::MatchingCollectionProblems) <= delta.get(Counter::MatchingProblems));
    assert_eq!(delta.get(Counter::RewriteRulesApplied), 1);
}

#[test]
fn map_matching_collection_problems_grow_at_most_linearly_with_the_store() {
    let at_4 = execute_map(4);
    let at_8 = execute_map(8);
    assert!(
        at_8.get(Counter::MatchingCollectionProblems)
            <= 2 * at_4.get(Counter::MatchingCollectionProblems) + LINEAR_SLACK,
        "{} collection problems with 8 entries versus {} with 4",
        at_8.get(Counter::MatchingCollectionProblems),
        at_4.get(Counter::MatchingCollectionProblems)
    );
}

// ---------- smt ----------

#[cfg(feature = "z3")]
mod smt {
    use k_rust_backend::{
        rule::Predicate,
        smt::{Satisfiability, SmtSolver},
        substitution::Substitution,
        term::{Sort, Term, Variable},
    };
    use k_rust_kore::measure::{Counter, snapshot};

    use super::{COUNTING, definition, measured};

    fn positive(name: &str) -> Predicate {
        let int = Sort::simple("SortInt");
        Predicate::Equals(
            Term::variable(Variable::new(name, int)),
            Term::raw_domain_value(int, "1"),
        )
    }

    /// Constructing a solver runs nothing, and two identical queries run the solver exactly once
    /// between them: the first query runs it (the lower bound keeps this a cache test) and no
    /// repeat does, so there is no separate prelude check and no second run. How a repeat is
    /// answered (the typed-input cache before preparation, or the script result cache after it)
    /// is reported, not pinned (EB-RULE-5).
    #[test]
    fn identical_sat_queries_need_no_prelude_check() {
        let definition = definition(COUNTING);
        let (solver, construction) = measured(|| super::unclocked_solver(&definition));
        assert_eq!(construction.get(Counter::SmtSolverRuns), 0);
        assert_eq!(construction.get(Counter::SmtQueries), 0);

        let (_, delta) = measured(|| {
            for _ in 0..2 {
                assert_eq!(
                    solver.is_sat(&[positive("X")], &Substitution::new()),
                    Ok(Ok(Satisfiability::Sat))
                );
            }
        });
        eprintln!("two identical queries: {:?}", super::nonzero(&delta));
        assert!(
            delta.get(Counter::SmtSolverRuns) >= 1,
            "the first query reaches the solver, else this is no cache test: {:?}",
            super::nonzero(&delta)
        );
        assert!(
            delta.get(Counter::SmtSolverRuns) <= 1,
            "{:?}",
            super::nonzero(&delta)
        );
    }

    /// A blow-up detector: sixteen identical queries run the solver exactly once, where a solver
    /// without a result cache would run it sixteen times: the first query runs it (the lower
    /// bound keeps this a cache test) and no repeat does; how a repeat is answered is reported,
    /// not pinned (EB-RULE-5).
    #[test]
    fn repeated_queries_never_run_the_solver_again() {
        let definition = definition(COUNTING);
        let solver = super::unclocked_solver(&definition);
        let before = snapshot();
        for _ in 0..16 {
            assert_eq!(
                solver.is_sat(&[positive("Y")], &Substitution::new()),
                Ok(Ok(Satisfiability::Sat))
            );
        }
        let delta = snapshot().delta(&before);
        eprintln!("sixteen identical queries: {:?}", super::nonzero(&delta));
        assert!(
            delta.get(Counter::SmtSolverRuns) >= 1,
            "the first query reaches the solver, else this is no cache test: {:?}",
            super::nonzero(&delta)
        );
        assert!(
            delta.get(Counter::SmtSolverRuns) <= 1,
            "{:?}",
            super::nonzero(&delta)
        );
    }
}

// ---------- pinned values ----------
// Measured at the commit that added this file, then rounded up by about 10 %. The measured
// values are in that commit's message; re-pin in a commit that says why the value moved.

/// Counting execution to depth 100: the initial state plus one pop per step.
const STEPS_100: u64 = 101;
/// Counting execution to depth 100: 100 rule attempts, one per step.
const RULE_ATTEMPTS_100: u64 = 110;
/// Branching search to depth 4: 4 states dropped, one per depth.
const DEDUPLICATED_4: u64 = 5;
/// Counting proof to 10: 11 states, inc(0) through inc(10).
const EXPLORED_10: u64 = 11;
/// One map step with a free key over 4 entries: 1 collection problem.
const COLLECTION_PROBLEMS_4: u64 = 2;
/// Additive slack of the `f(2n) <= 2 f(n) + c` growth assertions.
const LINEAR_SLACK: u64 = 16;

/// Simplifier entries of one sequential step of `COUNTING`, measured: 7 while the step still
/// resimplified the remaining subject an applied rule leaves `False`.
const SEQUENTIAL_STEP_SIMPLIFY_INVOCATIONS: u64 = 6;

/// The offered level costs at most one `Counter::CoverageOfferMatches` per skipped candidate
/// and step, and nothing else: with `k = 3` matching-capable candidates below the productive
/// group of every step, a run of `D` steps counts at most `3 * D`, and in fact 3, since an axiom
/// already offered is not probed again. Every other counter is the same as without the option.
#[test]
fn offered_costs_at_most_one_match_per_skipped_candidate() {
    const SKIPPED: u64 = 3;
    const DEPTH: u64 = 20;
    let definition = definition(OFFERING);
    let run = |offered: bool| {
        let initial = pattern(&definition, r#"inc{}(\dv{SortInt{}}("0"))"#);
        measured(|| {
            execute(
                &definition,
                initial,
                ExecutionOptions {
                    max_depth: DEPTH,
                    collect_coverage: true,
                    collect_offered: offered,
                    ..ExecutionOptions::default()
                },
            )
        })
    };
    let (mut with, on) = run(true);
    let (mut without, off) = run(false);
    let offered = with.coverage.take().unwrap();
    let plain = without.coverage.take().unwrap();
    assert_eq!(with, without);
    assert_eq!(offered.applied, plain.applied);
    assert_eq!(offered.matched, plain.matched);
    let names = |list: &[&str]| list.iter().map(|name| (*name).to_owned()).collect();
    assert_eq!(
        offered.offered,
        Some(names(&["low60", "low70", "low80", "step"]))
    );
    let matches = on.get(Counter::CoverageOfferMatches);
    eprintln!("coverage.offer_matches over {DEPTH} steps: {matches}");
    assert!(matches <= SKIPPED * DEPTH);
    assert_eq!(matches, SKIPPED);
    assert_eq!(off.get(Counter::CoverageOfferMatches), 0);
    let others = |snapshot: &Snapshot| {
        snapshot
            .iter()
            .filter(|(name, _)| *name != Counter::CoverageOfferMatches.name())
            .collect::<Vec<_>>()
    };
    assert_eq!(others(&on), others(&off));
}

/// `loop(N, A) => loop(N - 1, A + f(0)) requires N > 0`, with the function `f` given by twenty
/// ground equations `f(K) = K`, `K` in 0 to 19, one priority group in declaration order.
fn non_matching_candidates() -> String {
    let mut equations = String::new();
    for value in 0..20 {
        equations.push_str(&format!(
            r#"
    axiom{{R}} \implies{{R}}(
        \and{{R}}(
            \top{{R}}(),
            \and{{R}}(\in{{SortInt{{}}, R}}(X0:SortInt{{}}, \dv{{SortInt{{}}}}("{value}")), \top{{R}}())
        ),
        \equals{{SortInt{{}}, R}}(
            f{{}}(X0:SortInt{{}}),
            \and{{SortInt{{}}}}(\dv{{SortInt{{}}}}("{value}"), \top{{SortInt{{}}}}())
        )
    ) [label{{}}("f{value}")]"#
        ));
    }
    format!(
        r#"[]
module MAIN
    hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
    hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
    sort SortS{{}} []
    hooked-symbol plusInt{{}}(SortInt{{}}, SortInt{{}}) : SortInt{{}}
        [function{{}}(), total{{}}(), hook{{}}("INT.add"), smt-hook{{}}("+")]
    hooked-symbol minusInt{{}}(SortInt{{}}, SortInt{{}}) : SortInt{{}}
        [function{{}}(), total{{}}(), hook{{}}("INT.sub"), smt-hook{{}}("-")]
    hooked-symbol gtInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
        [function{{}}(), total{{}}(), hook{{}}("INT.gt"), smt-hook{{}}(">")]
    symbol loop{{}}(SortInt{{}}, SortInt{{}}) : SortS{{}} [constructor{{}}()]
    symbol done{{}}(SortInt{{}}) : SortS{{}} [constructor{{}}()]
    symbol f{{}}(SortInt{{}}) : SortInt{{}} [function{{}}()]{equations}
    axiom{{}} \rewrites{{SortS{{}}}}(
        \and{{SortS{{}}}}(
            loop{{}}(N:SortInt{{}}, A:SortInt{{}}),
            \equals{{SortBool{{}}, SortS{{}}}}(
                gtInt{{}}(N:SortInt{{}}, \dv{{SortInt{{}}}}("0")),
                \dv{{SortBool{{}}}}("true")
            )
        ),
        loop{{}}(
            minusInt{{}}(N:SortInt{{}}, \dv{{SortInt{{}}}}("1")),
            plusInt{{}}(A:SortInt{{}}, f{{}}(\dv{{SortInt{{}}}}("0")))
        )
    ) [label{{}}("step")]
    axiom{{}} \rewrites{{SortS{{}}}}(
        \and{{SortS{{}}}}(loop{{}}(\dv{{SortInt{{}}}}("0"), A:SortInt{{}}), \top{{SortS{{}}}}()),
        done{{}}(A:SortInt{{}})
    ) [label{{}}("stop")]
endmodule []"#
    )
}

/// The offered level's cost where the skipped candidates do not match: a candidate is probed
/// again at every scan that skips it while it has not matched, so the cost grows with the scans
/// times the skipped candidates, and it adds nothing to the list.
///
/// Each of the 30 steps evaluates `f(0)`: its scan applies `f0`, the first equation of the group,
/// and skips the 19 others, none of which matches `f(0)`. So `coverage.offer_matches` is exactly
/// 19 per step, 570 over the run, while `matching.problems` of the run itself is 662 (measured);
/// `offered` equals `matched`, and every other counter is the same as without the option.
///
/// The run's 662 holds 570 of the tie check (TIEPICK, kk:t836 (a)): where `f0` applies at the
/// ground `f(0)`, the check tries each of the group's 19 later siblings once, to find one that
/// also applies with an apart value, at each of the 30 applications: one matching problem per
/// sibling, none of which applies. That work is the run's own, with the option or without it; it
/// was 92 before the check.
#[test]
fn offered_costs_one_match_per_skipped_candidate_and_scan_while_it_does_not_match() {
    const SKIPPED: u64 = 19;
    const STEPS: u64 = 30;
    let definition = definition(&non_matching_candidates());
    let run = |offered: bool| {
        let initial = pattern(
            &definition,
            r#"loop{}(\dv{SortInt{}}("30"), \dv{SortInt{}}("0"))"#,
        );
        measured(|| {
            execute(
                &definition,
                initial,
                ExecutionOptions {
                    collect_coverage: true,
                    collect_offered: offered,
                    ..ExecutionOptions::default()
                },
            )
        })
    };
    let (mut with, on) = run(true);
    let (mut without, off) = run(false);
    let offered = with.coverage.take().unwrap();
    let plain = without.coverage.take().unwrap();
    assert_eq!(with, without);
    assert_eq!(offered.applied, plain.applied);
    assert_eq!(offered.matched, plain.matched);
    assert_eq!(offered.offered.as_ref(), Some(&plain.matched));
    let matches = on.get(Counter::CoverageOfferMatches);
    eprintln!(
        "coverage.offer_matches over {STEPS} steps with {SKIPPED} skipped candidates: {matches}; matching.problems {}",
        off.get(Counter::MatchingProblems)
    );
    assert_eq!(matches, SKIPPED * STEPS);
    assert_eq!(off.get(Counter::MatchingProblems), 662);
    assert_eq!(off.get(Counter::CoverageOfferMatches), 0);
    let others = |snapshot: &Snapshot| {
        snapshot
            .iter()
            .filter(|(name, _)| *name != Counter::CoverageOfferMatches.name())
            .collect::<Vec<_>>()
    };
    assert_eq!(others(&on), others(&off));
}
