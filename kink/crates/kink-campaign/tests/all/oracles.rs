//! Oracle projection, operand-eligibility and failure rows over hand-built runs.
//!
//! Sides are computed the way the runner computes them, from bridged paths
//! (`state_side`) and pattern evaluations (`pattern_side`), and compared with
//! `slot_outcome`. The E2 row IDs are those of the former
//! `oracle-semantics-vectors.json` (`evidenceCases`) for the kept oracle kinds;
//! its `concrete-output` rows wait for that kind. The E6 rows include its
//! `incompleteCases`.

use crate::support;

use k_rust::kompile::CompileError;
use k_rust::kompile::initial_configuration::{kore_application, kore_sort};
use k_rust::kore::ast::{Pattern, Variable, VariableKind};
use kink_campaign::{
    CellProjection, CrashPolicy, ExecutionFailureKind, ExitStop, FinalResult, ManifestTest,
    MutantId, MutantPlan, MutantScopeFailure, MutantStatus, OracleDeclaration, OracleFailureKind,
    OracleKind, OracleOutcome, OracleSide, OracleValue, PatternValue, Projection, ScheduleMode,
    StateProjection, TerminalClass, TestPlan, TestRun, UnobservedPosition, compare_supplied,
    derive_mutant_report, pattern_side, slot_outcome, state_side,
};
use kink_native::MutantRejection;
use kink_native::bridge::{BridgeFailure, BridgedPaths, halt_stop, probed_halt_stop};
use kink_native::execution::{ExecutionAdapterFailure, HaltClass};
use kink_patch::{Edit, Patch, PatchFailureKind, TermRef, Withdrawal, apply};
use kink_pattern::{
    Atom, Binding, CollectionEvidence, CollectionStop, Constructor, Evaluation, EvaluationContext,
    EvaluationOptions, EventVocabulary, ExecutionBounds, ExecutionStop, ExecutionTerminal,
    ExecutionTerminalKind, PathInput, PathStop, PatternArm, PatternFailure, PatternOutcome,
    PatternPlan, SearchPolicy, SymbolSorts, Witness, evaluate,
};
use std::collections::BTreeSet;

use CrashPolicy::{CompareIdentity, Distinguish as Distinguishes, Reject};
use ExecutionTerminalKind::{Normal, SemanticCrash, Stuck};
use OracleOutcome::{Agree, Distinguish, Incomparable};

const POLICIES: [CrashPolicy; 3] = [Reject, CompareIdentity, Distinguishes];

fn app(name: &str, arguments: Vec<Pattern>) -> Pattern {
    kore_application(&format!("Lbl{name}"), Vec::new(), arguments)
}

fn constant(name: &str) -> Pattern {
    app(name, Vec::new())
}

fn int(value: &str) -> Pattern {
    Pattern::DomainValue {
        sort: kore_sort("SortInt"),
        value: value.into(),
    }
}

/// `top(k(program), counter(count))`: the program at path `[0, 0]`.
fn configuration(program: &str, count: &str) -> Pattern {
    app(
        "top",
        vec![
            app("k", vec![constant(program)]),
            app("counter", vec![int(count)]),
        ],
    )
}

fn top() -> Pattern {
    Pattern::Top {
        sort: kore_sort("SortGeneratedTopCell"),
    }
}

fn path(
    ordinal: usize,
    complete: bool,
    stop: PathStop,
    terminal: Option<(ExecutionTerminalKind, Pattern)>,
) -> PathInput {
    PathInput {
        test_id: "t".to_owned(),
        path_ordinal: ordinal,
        path_key: Some(format!("p{ordinal}")),
        complete,
        stop,
        execution_stop: match stop {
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
        },
        execution_terminal: terminal.map(|(kind, state)| ExecutionTerminal { kind, state }),
        events: Vec::new(),
        path_predicate: top(),
        equivalences: Vec::new(),
        inequalities: Vec::new(),
    }
}

/// A complete path ending in `state`, classified `kind`.
fn terminal(ordinal: usize, kind: ExecutionTerminalKind, state: Pattern) -> PathInput {
    let stop = match kind {
        Stuck => PathStop::Stuck,
        Normal | SemanticCrash => PathStop::Terminal,
    };
    path(ordinal, true, stop, Some((kind, state)))
}

/// A complete path that ends at an undefined step whose pre-step configuration is `state`,
/// classified `kind` as a stuck term is (t02 [ruling.kore] (3)).
fn undefined_step(ordinal: usize, kind: ExecutionTerminalKind, state: Pattern) -> PathInput {
    path(ordinal, true, PathStop::UndefinedStep, Some((kind, state)))
}

fn incomplete(ordinal: usize, stop: PathStop) -> PathInput {
    path(ordinal, false, stop, None)
}

fn collection(stop: CollectionStop) -> CollectionEvidence {
    CollectionEvidence {
        stop,
        pending_work: u64::from(stop != CollectionStop::SearchExhausted),
        empty_search_decision: None,
    }
}

/// Paths of a synthetic PathSet run: the collection is exhausted exactly when they are all
/// complete, and otherwise stops at the first incomplete path's stop.
fn run(paths: Vec<PathInput>) -> BridgedPaths {
    let stop =
        paths
            .iter()
            .find(|path| !path.complete)
            .map_or(CollectionStop::SearchExhausted, |path| match path.stop {
                PathStop::TimeLimit => CollectionStop::TimeLimit,
                PathStop::Error => CollectionStop::Error,
                PathStop::DepthLimit => CollectionStop::DepthLimit,
                PathStop::BranchLimit => CollectionStop::BranchLimit,
                PathStop::BackendLimit => CollectionStop::BackendLimit,
                _ => CollectionStop::SolverUnknown,
            });
    BridgedPaths {
        paths,
        collection: collection(stop),
    }
}

/// One complete path ending in `state`.
fn single(kind: ExecutionTerminalKind, state: Pattern) -> BridgedPaths {
    run(vec![terminal(0, kind, state)])
}

fn declaration(crash_policy: CrashPolicy, projection: Projection) -> OracleDeclaration {
    OracleDeclaration::new(crash_policy, projection).expect("declaration")
}

fn state(projection: StateProjection) -> OracleDeclaration {
    declaration(CompareIdentity, Projection::State(projection))
}

fn exit_stop(cell: Option<&str>) -> StateProjection {
    StateProjection::ExitStop {
        exit_code_cell: cell.map(str::to_owned),
    }
}

fn vocabulary() -> EventVocabulary {
    EventVocabulary::new(vec![Constructor {
        name: "write".to_owned(),
        payload_sorts: Vec::new(),
    }])
    .expect("vocabulary")
}

fn plan() -> PatternPlan {
    PatternPlan::new(
        &vocabulary(),
        Vec::new(),
        vec![PatternArm {
            atoms: vec![Atom {
                constructor: "write".to_owned(),
                payload: Vec::new(),
            }],
            relations: Vec::new(),
        }],
        None,
    )
    .expect("plan")
}

fn pattern(with_bindings: bool) -> OracleDeclaration {
    declaration(
        CompareIdentity,
        Projection::Pattern {
            plan: plan(),
            with_bindings,
        },
    )
}

/// An evaluation with one witness per binding tuple, in the given order.
fn evaluation(
    outcome: PatternOutcome,
    complete_coverage: bool,
    search_policy: SearchPolicy,
    tuples: &[&[(&str, &str)]],
) -> Result<Evaluation, PatternFailure> {
    Ok(Evaluation {
        outcome,
        complete_coverage,
        witnesses: tuples
            .iter()
            .enumerate()
            .map(|(ordinal, tuple)| Witness {
                path_ordinal: ordinal,
                path_key: Some(format!("p{ordinal}")),
                arm_ordinal: 0,
                event_indices: vec![0],
                events: Vec::new(),
                bindings: tuple
                    .iter()
                    .map(|(name, term)| Binding {
                        name: (*name).to_owned(),
                        term: constant(term),
                    })
                    .collect(),
                assumptions: Vec::new(),
                path_predicate: top(),
                stop_reason: PathStop::Terminal,
                execution_stop_reason: ExecutionStop::Terminal,
            })
            .collect(),
        primary_witness: (!tuples.is_empty()).then_some(0),
        failure: None,
        search_policy,
        bounds: ExecutionBounds {
            depth: None,
            time_ms: Some(1000),
            branches: None,
            results: None,
        },
    })
}

fn complete(
    outcome: PatternOutcome,
    tuples: &[&[(&str, &str)]],
) -> Result<Evaluation, PatternFailure> {
    evaluation(outcome, true, SearchPolicy::Exhaustive, tuples)
}

/// A real pattern failure: a path of another test than the evaluation context's.
fn pattern_failure() -> Result<Evaluation, PatternFailure> {
    let context = EvaluationContext {
        test_id: "other".to_owned(),
        bounds: ExecutionBounds {
            depth: None,
            time_ms: Some(1000),
            branches: None,
            results: None,
        },
        vocabulary: vocabulary(),
        symbol_sorts: SymbolSorts::default(),
    };
    let bridged = single(Normal, constant("done"));
    let result = evaluate(
        &context,
        &plan(),
        &bridged.paths,
        &bridged.collection,
        None,
        EvaluationOptions {
            stable_path_keys: true,
            search_policy: SearchPolicy::Exhaustive,
            input_error: false,
        },
    );
    assert!(result.is_err(), "a path of another test is rejected");
    result
}

fn normal(value: OracleValue) -> OracleSide {
    OracleSide::Normal(value)
}

/// (id, declaration, baseline, mutant, expected)
type ComparisonRow = (
    &'static str,
    OracleDeclaration,
    OracleSide,
    OracleSide,
    OracleOutcome,
);

/// E2: each comparator looks only at its own projection.
#[test]
fn e2_comparators_look_only_at_their_projection() {
    use PatternOutcome::{Match, NoMatch};
    let exit = || state(exit_stop(None));
    let whole = || state(StateProjection::WholeTerm);
    let paths = || state(StateProjection::TermPaths(vec![vec![0, 0]]));
    let side = |declaration: &OracleDeclaration, run: &BridgedPaths| match declaration.projection()
    {
        Projection::State(projection) => state_side(projection, run),
        Projection::Pattern { .. } => panic!("a state declaration"),
    };
    let done = configuration("done", "1");
    let rows: Vec<ComparisonRow> = vec![
        (
            // The terms differ; the terminal class and the absent exit code do not.
            "exit-stop-terminal-class-and-declared-exit-agree",
            exit(),
            side(&exit(), &single(Normal, done.clone())),
            side(&exit(), &single(Normal, configuration("distinct", "1"))),
            Agree,
        ),
        (
            "exit-stop-terminal-class-and-declared-exit-distinguish",
            exit(),
            side(&exit(), &single(Normal, done.clone())),
            side(&exit(), &single(Stuck, done.clone())),
            Distinguish,
        ),
        (
            "final-result-whole-portable-term-agree",
            whole(),
            side(&whole(), &single(Normal, done.clone())),
            side(&whole(), &single(Normal, done.clone())),
            Agree,
        ),
        (
            "final-result-whole-portable-term-distinguish",
            whole(),
            side(&whole(), &single(Normal, done.clone())),
            side(&whole(), &single(Normal, configuration("distinct", "1"))),
            Distinguish,
        ),
        (
            // The whole terms differ outside `[0, 0]`, as a counter cell would.
            "final-result-selected-term-paths-agree",
            paths(),
            side(&paths(), &single(Normal, done.clone())),
            side(&paths(), &single(Normal, configuration("done", "2"))),
            Agree,
        ),
        (
            "final-result-selected-term-paths-distinguish",
            paths(),
            side(&paths(), &single(Normal, done.clone())),
            side(&paths(), &single(Normal, configuration("distinct", "1"))),
            Distinguish,
        ),
        (
            "execution-pattern-pattern-outcome-agree",
            pattern(false),
            pattern_side(&complete(NoMatch, &[]), false),
            pattern_side(&complete(NoMatch, &[]), false),
            Agree,
        ),
        (
            "execution-pattern-pattern-outcome-distinguish",
            pattern(false),
            pattern_side(&complete(Match, &[&[]]), false),
            pattern_side(&complete(NoMatch, &[]), false),
            Distinguish,
        ),
        (
            // A binding set does not depend on witness order.
            "execution-pattern-pattern-outcome-bindings-agree",
            pattern(true),
            pattern_side(
                &complete(
                    Match,
                    &[&[("A", "a"), ("V", "v")], &[("A", "b"), ("V", "v")]],
                ),
                true,
            ),
            pattern_side(
                &complete(
                    Match,
                    &[&[("A", "b"), ("V", "v")], &[("A", "a"), ("V", "v")]],
                ),
                true,
            ),
            Agree,
        ),
        (
            "execution-pattern-pattern-outcome-bindings-distinguish",
            pattern(true),
            pattern_side(&complete(Match, &[&[("A", "a")]]), true),
            pattern_side(&complete(NoMatch, &[]), true),
            Distinguish,
        ),
        (
            "incomparable-baseline-normal",
            whole(),
            side(&whole(), &single(Normal, done.clone())),
            side(&whole(), &single(SemanticCrash, constant("crash"))),
            Incomparable,
        ),
        (
            "incomparable-baseline-crash",
            whole(),
            side(&whole(), &single(SemanticCrash, constant("crash"))),
            side(&whole(), &single(Normal, done.clone())),
            Incomparable,
        ),
    ];
    assert_eq!(rows.len(), 12);
    for (id, declaration, baseline, mutant, expected) in rows {
        for side in [&baseline, &mutant] {
            assert!(
                matches!(side, OracleSide::Normal(_) | OracleSide::SemanticCrash(_)),
                "{id}: {side:?} is complete evidence"
            );
        }
        assert_eq!(
            slot_outcome(&declaration, &baseline, &mutant),
            expected,
            "{id}"
        );
    }
}

/// `top(k(program), regs(w(w), z(z)), counter(1))`: the cell `w` at path `[1, 0]`.
fn registers(program: &str, w: &str, z: &str) -> Pattern {
    app(
        "top",
        vec![
            app("k", vec![constant(program)]),
            app("regs", vec![app("w", vec![int(w)]), app("z", vec![int(z)])]),
            app("counter", vec![int("1")]),
        ],
    )
}

fn position(cell: &str, path: Vec<u32>, symbols: &[&str], sort: &str) -> UnobservedPosition {
    UnobservedPosition {
        path,
        symbols: symbols
            .iter()
            .map(|symbol| format!("Lbl{symbol}"))
            .collect(),
        cell: cell.to_owned(),
        sort: kore_sort(sort),
        heads: vec![format!("Lbl{cell}")],
        through: Vec::new(),
    }
}

/// The projection leaving out `<w>` of [`registers`].
fn without_w() -> CellProjection {
    CellProjection::new(vec![position(
        "w",
        vec![1, 0],
        &["top", "regs"],
        "SortWCell",
    )])
    .unwrap()
}

/// A cell projection compares the whole configuration except the uncompared cells' content: ends
/// that differ only there agree under it and distinguish under the whole term; ends that differ
/// in a compared cell distinguish under both. It is total: an end without the position projects
/// unchanged and the slot is a value, never `Error`; so is an end whose subterm at the path has
/// another sort (another cell put where `<w>` was), so a reshape there distinguishes. Its crash
/// side leaves the cells out too. It replaces the position, not other applications of the cell's
/// symbol, so a `w(_)` held as data inside `<k>` stays compared.
#[test]
fn a_cell_projection_compares_everything_but_its_uncompared_cells() {
    let cells = || state(StateProjection::Cells(without_w()));
    let whole = || state(StateProjection::WholeTerm);
    assert_eq!(cells().kind(), OracleKind::FinalResult);
    let side = |declaration: &OracleDeclaration, run: &BridgedPaths| match declaration.projection()
    {
        Projection::State(projection) => state_side(projection, run),
        Projection::Pattern { .. } => panic!("a state declaration"),
    };
    let outcome = |declaration: OracleDeclaration, kind, baseline: Pattern, mutant: Pattern| {
        slot_outcome(
            &declaration,
            &side(&declaration, &single(kind, baseline)),
            &side(&declaration, &single(kind, mutant)),
        )
    };
    let base = registers("done", "1", "2");
    // No `<regs>` at all, and a `<regs>` reshaped to one argument: the walk finds no position.
    let without_regs = app(
        "top",
        vec![
            app("k", vec![constant("done")]),
            app("counter", vec![int("1")]),
        ],
    );
    let short_regs = app(
        "top",
        vec![
            app("k", vec![constant("done")]),
            app("regs", vec![]),
            app("counter", vec![int("1")]),
        ],
    );
    // `<x>` put where `<w>` was: the walk reaches the path, but `x(_)` is not of `SortWCell`.
    let x_for_w = |x: &str| {
        app(
            "top",
            vec![
                app("k", vec![constant("done")]),
                app(
                    "regs",
                    vec![app("x", vec![int(x)]), app("z", vec![int("2")])],
                ),
                app("counter", vec![int("1")]),
            ],
        )
    };
    let in_k = |w: &str| {
        app(
            "top",
            vec![
                app("k", vec![app("w", vec![int(w)])]),
                app(
                    "regs",
                    vec![app("w", vec![int("1")]), app("z", vec![int("2")])],
                ),
                app("counter", vec![int("1")]),
            ],
        )
    };
    #[rustfmt::skip]
    let rows: [(&str, Pattern, Pattern, OracleOutcome, OracleOutcome); 9] = [
        ("only-w-differs", base.clone(), registers("done", "9", "2"), Agree, Distinguish),
        ("z-differs", base.clone(), registers("done", "1", "9"), Distinguish, Distinguish),
        ("k-differs", base.clone(), registers("other", "1", "2"), Distinguish, Distinguish),
        ("equal", base.clone(), base.clone(), Agree, Agree),
        ("no-position", base.clone(), without_regs.clone(), Distinguish, Distinguish),
        ("reshaped-position", base.clone(), short_regs.clone(), Distinguish, Distinguish),
        ("another-cell-at-the-position", base.clone(), x_for_w("1"), Distinguish, Distinguish),
        ("inside-the-other-cell", x_for_w("1"), x_for_w("9"), Distinguish, Distinguish),
        ("the-symbol-elsewhere", in_k("1"), in_k("9"), Distinguish, Distinguish),
    ];
    for (id, baseline, mutant, under_cells, under_whole) in rows {
        assert_eq!(
            outcome(cells(), Normal, baseline.clone(), mutant.clone()),
            under_cells,
            "{id}: cells"
        );
        assert_eq!(
            outcome(whole(), Normal, baseline, mutant),
            under_whole,
            "{id}: whole term"
        );
    }

    // Totality: an end without the position is a value, projected unchanged.
    for end in [without_regs.clone(), short_regs.clone(), x_for_w("5")] {
        assert_eq!(
            side(&cells(), &single(Normal, end.clone())),
            normal(OracleValue::FinalResult(FinalResult::WholeTerm(
                BTreeSet::from([end])
            )))
        );
    }
    // The placeholder is `\top` of the position's sort, and nothing else changes.
    let placeholder = Pattern::Top {
        sort: kore_sort("SortWCell"),
    };
    let expected = app(
        "top",
        vec![
            app("k", vec![constant("done")]),
            app("regs", vec![placeholder, app("z", vec![int("2")])]),
            app("counter", vec![int("1")]),
        ],
    );
    assert_eq!(*without_w().project(&base), expected);
    assert_eq!(*without_w().project(&expected), expected, "idempotent");
    // Every subterm of the position's sort is replaced: a variable of the sort and an injection
    // into it as well as an application of one of its heads.
    let with_w = |w: Pattern| {
        app(
            "top",
            vec![
                app("k", vec![constant("done")]),
                app("regs", vec![w, app("z", vec![int("2")])]),
                app("counter", vec![int("1")]),
            ],
        )
    };
    let variable = Pattern::Variable(Variable {
        kind: VariableKind::Element,
        name: "VarW".to_owned(),
        sort: kore_sort("SortWCell"),
    });
    let injection = kore_application(
        "inj",
        vec![kore_sort("SortSubCell"), kore_sort("SortWCell")],
        vec![constant("sub")],
    );
    for w in [variable, injection] {
        assert_eq!(*without_w().project(&with_w(w)), expected);
    }
    // A subterm of another sort is not: a variable of another sort, an injection into another
    // sort, and an application of a symbol that is not a head of the sort.
    let elsewhere = [
        Pattern::Variable(Variable {
            kind: VariableKind::Element,
            name: "VarX".to_owned(),
            sort: kore_sort("SortXCell"),
        }),
        kore_application(
            "inj",
            vec![kore_sort("SortWCell"), kore_sort("SortKItem")],
            vec![app("w", vec![int("1")])],
        ),
        app("x", vec![int("1")]),
    ];
    for w in elsewhere {
        let end = with_w(w);
        assert_eq!(*without_w().project(&end), end);
    }

    // Crash sides: compared by their term, without the uncompared cells' content.
    for (mutant, under_cells, under_whole) in [
        (registers("done", "9", "2"), Agree, Distinguish),
        (registers("done", "1", "9"), Distinguish, Distinguish),
    ] {
        assert_eq!(
            outcome(cells(), SemanticCrash, base.clone(), mutant.clone()),
            under_cells
        );
        assert_eq!(
            outcome(whole(), SemanticCrash, base.clone(), mutant),
            under_whole
        );
    }
}

/// A cell projection's positions are below the top cell, name one symbol per step, and are sorted
/// and prefix-free, as term paths are.
#[test]
fn cell_projection_positions_are_sorted_and_prefix_free() {
    let w = || position("w", vec![1, 0], &["top", "regs"], "SortWCell");
    let z = || position("z", vec![1, 1], &["top", "regs"], "SortZCell");
    let regs = || position("regs", vec![1], &["top"], "SortRegsCell");
    let rows: [(&str, Vec<UnobservedPosition>, bool); 8] = [
        ("one", vec![w()], true),
        ("siblings", vec![w(), z()], true),
        ("none", Vec::new(), false),
        (
            "empty-path",
            vec![position("top", Vec::new(), &[], "SortTopCell")],
            false,
        ),
        (
            "symbol-count",
            vec![position("w", vec![1, 0], &["top"], "SortWCell")],
            false,
        ),
        ("unsorted", vec![z(), w()], false),
        ("duplicate", vec![w(), w()], false),
        ("prefix", vec![regs(), w()], false),
    ];
    for (id, positions, valid) in rows {
        match CellProjection::new(positions) {
            Ok(projection) => {
                assert!(valid, "{id}");
                let declaration = OracleDeclaration::new(
                    CompareIdentity,
                    Projection::State(StateProjection::Cells(projection)),
                )
                .unwrap();
                assert_eq!(declaration.kind(), OracleKind::FinalResult, "{id}");
            }
            Err(failure) => {
                assert!(!valid, "{id}");
                assert_eq!(
                    failure.kind(),
                    OracleFailureKind::InvalidDeclaration,
                    "{id}"
                );
            }
        }
    }
}

/// E3: selected term paths are nonempty, sorted and prefix-free.
#[test]
fn e3_term_path_declarations_are_sorted_and_prefix_free() {
    let rows: [(&str, Vec<Vec<u32>>, bool); 7] = [
        ("one-path", vec![vec![0, 0]], true),
        ("sorted-siblings", vec![vec![0, 0], vec![1]], true),
        ("no-paths", Vec::new(), false),
        ("empty-path", vec![Vec::new()], false),
        ("unsorted", vec![vec![1], vec![0, 0]], false),
        ("duplicate", vec![vec![0], vec![0]], false),
        ("prefix-overlap", vec![vec![0], vec![0, 1]], false),
    ];
    for (id, paths, valid) in rows {
        let declared = OracleDeclaration::new(
            CompareIdentity,
            Projection::State(StateProjection::TermPaths(paths)),
        );
        match declared {
            Ok(declaration) => {
                assert!(valid, "{id}");
                assert_eq!(declaration.kind(), OracleKind::FinalResult, "{id}");
            }
            Err(failure) => {
                assert!(!valid, "{id}");
                assert_eq!(
                    failure.kind(),
                    OracleFailureKind::InvalidDeclaration,
                    "{id}"
                );
            }
        }
    }
}

/// `result` with every witness moved onto a path that stopped at `stop`.
fn witnessed_on(
    stop: PathStop,
    result: Result<Evaluation, PatternFailure>,
) -> Result<Evaluation, PatternFailure> {
    result.map(|mut evaluation| {
        for witness in &mut evaluation.witnesses {
            witness.stop_reason = stop;
            witness.execution_stop_reason = path(0, false, stop, None).execution_stop;
        }
        evaluation
    })
}

/// E4: only a match or a complete no-match is an operand, bindings only come from
/// complete exhaustive coverage (critique C5), and a match only from witnesses on real
/// prefixes (review P1).
#[test]
fn e4_operand_eligibility() {
    use PatternOutcome::{Error, Match, NoMatch, Unknown};
    use SearchPolicy::{Exhaustive, ExistentialFirst};
    let matched = |bindings| normal(OracleValue::Pattern(PatternValue::Match { bindings }));
    #[rustfmt::skip]
    let rows: [(&str, Result<Evaluation, PatternFailure>, bool, OracleSide); 14] = [
        ("unknown-evaluation-is-unknown", evaluation(Unknown, false, Exhaustive, &[]), false, OracleSide::Unknown),
        ("error-evaluation-is-error", evaluation(Error, false, Exhaustive, &[]), false, OracleSide::Error),
        ("pattern-failure-is-error", pattern_failure(), false, OracleSide::Error),
        ("complete-no-match", complete(NoMatch, &[]), true, normal(OracleValue::Pattern(PatternValue::NoMatch))),
        ("incomplete-match-without-bindings-is-a-match", evaluation(Match, false, Exhaustive, &[&[]]), false, matched(None)),
        ("complete-bindings", complete(Match, &[&[("A", "a")]]), true, matched(Some([vec![Binding { name: "A".to_owned(), term: constant("a") }]].into()))),
        // An explore-all collection has no exhaustion record.
        ("bindings-without-complete-coverage-are-unknown", evaluation(Match, false, Exhaustive, &[&[("A", "a")]]), true, OracleSide::Unknown),
        ("bindings-from-existential-first-are-unknown", evaluation(Match, true, ExistentialFirst, &[&[("A", "a")]]), true, OracleSide::Unknown),
        // `evaluate` never returns it; the side still refuses it.
        ("incomplete-no-match-is-unknown", evaluation(NoMatch, false, Exhaustive, &[]), false, OracleSide::Unknown),
        ("match-on-a-depth-limited-prefix-is-a-match", witnessed_on(PathStop::DepthLimit, evaluation(Match, false, Exhaustive, &[&[]])), false, matched(None)),
        // `evaluate` never returns these; the side still refuses them.
        ("match-without-witness-is-unknown", evaluation(Match, false, Exhaustive, &[]), false, OracleSide::Unknown),
        ("match-on-an-undecided-path-is-unknown", witnessed_on(PathStop::SolverUnknown, evaluation(Match, false, Exhaustive, &[&[]])), false, OracleSide::Unknown),
        ("match-on-a-diagnosed-run-is-unknown", witnessed_on(PathStop::BackendLimit, evaluation(Match, false, Exhaustive, &[&[]])), false, OracleSide::Unknown),
        ("bindings-on-an-errored-path-are-unknown", witnessed_on(PathStop::Error, complete(Match, &[&[("A", "a")]])), true, OracleSide::Unknown),
    ];
    for (id, evaluation, with_bindings, expected) in rows {
        assert_eq!(pattern_side(&evaluation, with_bindings), expected, "{id}");
    }

    // A match without bindings never meets one with them: the values are of different
    // shapes, and the slot is an error rather than a distinction.
    let without = matched(None);
    let with = matched(Some([Vec::new()].into()));
    for (baseline, mutant) in [(&without, &with), (&with, &without)] {
        assert_eq!(
            compare_supplied(
                OracleKind::ExecutionPattern,
                CompareIdentity,
                baseline,
                mutant
            )
            .expect_err("mismatched shapes")
            .kind(),
            OracleFailureKind::InvalidKindValue
        );
        assert_eq!(
            slot_outcome(&pattern(true), baseline, mutant),
            OracleOutcome::Error
        );
    }

    // The terminal class comes from the classified trace terminal, not from a label.
    let term = configuration("done", "1");
    assert_eq!(
        state_side(&exit_stop(None), &single(Stuck, term.clone())),
        normal(OracleValue::ExitStop(
            [ExitStop {
                class: TerminalClass::Stuck,
                code: None,
            }]
            .into()
        ))
    );
    assert_eq!(
        state_side(&exit_stop(None), &single(Normal, term)),
        normal(OracleValue::ExitStop(
            [ExitStop {
                class: TerminalClass::Normal,
                code: None,
            }]
            .into()
        ))
    );
}

#[test]
fn symbolic_binding_values_are_unknown() {
    use PatternOutcome::Match;

    let mut symbolic = witnessed_on(PathStop::Terminal, complete(Match, &[&[("A", "a")]]));
    let variable = Pattern::Variable(k_rust::kore::ast::Variable {
        kind: k_rust::kore::ast::VariableKind::Element,
        name: "X".to_owned(),
        sort: kore_sort("SortInt"),
    });
    symbolic.as_mut().expect("evaluation").witnesses[0].bindings[0].term = variable;
    assert_eq!(pattern_side(&symbolic, true), OracleSide::Unknown);
    assert_eq!(
        pattern_side(&symbolic, false),
        normal(OracleValue::Pattern(PatternValue::Match { bindings: None }))
    );

    let mut assumed = complete(Match, &[&[("A", "a")]]);
    assumed.as_mut().expect("evaluation").witnesses[0]
        .assumptions
        .push(kink_pattern::TermRelation {
            left: constant("a"),
            right: constant("a"),
        });
    assert_eq!(pattern_side(&assumed, true), OracleSide::Unknown);

    let ground_bindings = [vec![Binding {
        name: "A".to_owned(),
        term: constant("a"),
    }]]
    .into();
    assert_eq!(
        pattern_side(&complete(Match, &[&[("A", "a")]]), true),
        normal(OracleValue::Pattern(PatternValue::Match {
            bindings: Some(ground_bindings),
        }))
    );
}

/// A row of `an_undefined_step_is_no_end_to_any_state_slot`: its id, the baseline's and the mutant's
/// terminals, and the outcome under the exit stop and under the two final results.
type UndefinedRow = (
    &'static str,
    Vec<PathInput>,
    Vec<PathInput>,
    [OracleOutcome; 2],
);

/// An undefined step's pre-step configuration is an end (t02 [ruling.kore] (3); kink R1-UNDEF-
/// REVERT, which retires kink27 R1-UNDEF): it exists and has no successor, so it is final as a
/// stuck one is, and no state slot, the single-crash rule or the free-variable rule tells it
/// from a stuck end at the same configuration. `stuck-against-undefined` is kink-campaign
/// `coupled.rs`'s `div-zero`, which R1-UNDEF killed.
#[test]
fn an_undefined_step_is_an_end_to_every_state_slot() {
    let cell = "Lbl'-LT-'exit-code'-GT-'";
    let at = |program: &str| {
        app(
            "top",
            vec![
                app("k", vec![constant(program)]),
                kore_application(cell, Vec::new(), vec![int("7")]),
            ],
        )
    };
    let paths = StateProjection::TermPaths(vec![vec![0]]);
    let slots = [
        (exit_stop(None), OracleKind::ExitStop),
        (exit_stop(Some(cell)), OracleKind::ExitStop),
        (StateProjection::WholeTerm, OracleKind::FinalResult),
        (paths.clone(), OracleKind::FinalResult),
    ];
    let empty = |projection: &StateProjection| {
        normal(match projection {
            StateProjection::ExitStop { .. } => OracleValue::ExitStop(BTreeSet::new()),
            StateProjection::WholeTerm => {
                OracleValue::FinalResult(FinalResult::WholeTerm(BTreeSet::new()))
            }
            StateProjection::TermPaths(_) => {
                OracleValue::FinalResult(FinalResult::TermPaths(BTreeSet::new()))
            }
            StateProjection::Cells(_) => {
                OracleValue::FinalResult(FinalResult::WholeTerm(BTreeSet::new()))
            }
        })
    };
    let undefined = |program| undefined_step(9, Stuck, at(program));
    for (projection, _) in &slots {
        assert_eq!(
            state_side(projection, &run(vec![undefined("divide")])),
            state_side(projection, &single(Stuck, at("divide"))),
            "{projection:?}"
        );
        assert_ne!(
            state_side(projection, &run(vec![undefined("divide")])),
            empty(projection),
            "{projection:?}"
        );
    }

    // Each row: the baseline's and the mutant's terminals, and the outcome under the exit stop
    // (either cell) and the two final results.
    let stuck = |program| terminal(0, Stuck, at(program));
    #[rustfmt::skip]
    let rows: [UndefinedRow; 8] = [
        // Both final at `divide`: kink27 R1-UNDEF killed this (`div-zero`); it agrees.
        ("stuck-against-undefined", vec![stuck("divide")], vec![undefined("divide")], [Agree, Agree]),
        ("normal-against-undefined", vec![terminal(0, Normal, at("done"))], vec![undefined_step(9, Normal, at("done"))], [Agree, Agree]),
        // Two different final configurations, both classified stuck: the exit stops agree.
        ("undefined-both", vec![undefined("divide")], vec![undefined("other")], [Agree, Distinguish]),
        ("undefined-path-removed", vec![stuck("done"), undefined("divide")], vec![stuck("done")], [Agree, Distinguish]),
        ("undefined-path-added", vec![stuck("done")], vec![stuck("done"), undefined("divide")], [Agree, Distinguish]),
        ("partly-undefined-both", vec![stuck("done"), undefined("divide")], vec![stuck("done"), undefined("other")], [Agree, Distinguish]),
        // The same ends, one reached by an undefined step: nothing tells them apart.
        ("end-removed-beside-undefined", vec![stuck("done"), terminal(1, Stuck, at("other"))], vec![stuck("done"), undefined("other")], [Agree, Agree]),
        ("end-added-beside-undefined", vec![stuck("done"), undefined("other")], vec![stuck("done"), terminal(1, Stuck, at("other"))], [Agree, Agree]),
    ];
    for (id, baseline, mutant, expected) in rows {
        let (baseline, mutant) = (run(baseline), run(mutant));
        for (projection, kind) in &slots {
            let expected = expected[usize::from(*kind == OracleKind::FinalResult)];
            for policy in POLICIES {
                assert_eq!(
                    compare_supplied(
                        *kind,
                        policy,
                        &state_side(projection, &baseline),
                        &state_side(projection, &mutant)
                    ),
                    Ok(expected),
                    "{id} {projection:?} under {policy:?}"
                );
            }
        }
    }

    // The single-crash rule counts every end: a crash beside an undefined step's end is a mixed
    // set, as a crash beside a stuck end is.
    let crash = constant("crash");
    let crash_and_undefined = run(vec![
        terminal(0, SemanticCrash, crash.clone()),
        undefined("divide"),
    ]);
    let crash_and_stuck = run(vec![
        terminal(0, SemanticCrash, crash.clone()),
        terminal(9, Stuck, at("divide")),
    ]);
    for (projection, _) in &slots {
        assert_eq!(
            state_side(projection, &crash_and_undefined),
            state_side(projection, &crash_and_stuck),
            "{projection:?}"
        );
        assert_eq!(
            state_side(projection, &crash_and_undefined),
            OracleSide::Unknown,
            "{projection:?}"
        );
    }

    // The free-variable rule reads every end: a symbolic pre-step term is unknown, as a symbolic
    // stuck term is.
    let symbolic = app(
        "top",
        vec![app(
            "k",
            vec![Pattern::Variable(k_rust::kore::ast::Variable {
                kind: k_rust::kore::ast::VariableKind::Element,
                name: "X".to_owned(),
                sort: kore_sort("SortInt"),
            })],
        )],
    );
    let symbolic_and_end = run(vec![
        stuck("done"),
        undefined_step(1, Stuck, symbolic.clone()),
    ]);
    for (projection, _) in &slots {
        assert_eq!(
            state_side(
                projection,
                &run(vec![undefined_step(0, Stuck, symbolic.clone())])
            ),
            OracleSide::Unknown,
            "{projection:?}"
        );
        assert_eq!(
            state_side(projection, &symbolic_and_end),
            OracleSide::Unknown,
            "{projection:?}"
        );
    }
}

/// A complete terminal term with a free variable stands for every instance of a symbolic run,
/// not for one value: no state projection reads it, whatever the class of the end, an undefined
/// step's pre-step term included (`an_undefined_step_is_an_end_to_every_state_slot`).
#[test]
fn symbolic_terminal_terms_are_unknown_to_state_oracles() {
    let symbolic = app(
        "top",
        vec![
            app("k", vec![constant("done")]),
            app(
                "counter",
                vec![Pattern::Variable(k_rust::kore::ast::Variable {
                    kind: k_rust::kore::ast::VariableKind::Element,
                    name: "X".to_owned(),
                    sort: kore_sort("SortInt"),
                })],
            ),
        ],
    );
    for projection in [
        exit_stop(None),
        exit_stop(Some("counter")),
        StateProjection::WholeTerm,
        StateProjection::TermPaths(vec![vec![0, 0]]),
    ] {
        for kind in [Normal, Stuck, SemanticCrash] {
            assert_eq!(
                state_side(&projection, &single(kind, symbolic.clone())),
                OracleSide::Unknown,
                "{projection:?} {kind:?}"
            );
        }
    }
}

/// The side of a single leaf that halted with `halt`, as the bridge reads it: a stuck or stop
/// leaf is a ground normal terminal, and so is a trivial leaf, whose stop alone says it was an
/// undefined step.
fn halt_side(
    projection: &StateProjection,
    halt: HaltClass,
) -> Result<OracleSide, ExecutionFailureKind> {
    stop_side(projection, halt, halt_stop(halt))
}

/// [`halt_side`] of a leaf of a run with an observation probe, which carries the probe's answer
/// exactly on a probe's halt (`probed_halt_stop`).
fn probed_halt_side(
    projection: &StateProjection,
    halt: HaltClass,
) -> Result<OracleSide, ExecutionFailureKind> {
    stop_side(projection, halt, probed_halt_stop(halt, halt.is_probe()))
}

fn stop_side(
    projection: &StateProjection,
    halt: HaltClass,
    stop: Result<Option<PathStop>, BridgeFailure>,
) -> Result<OracleSide, ExecutionFailureKind> {
    match stop {
        Ok(Some(stop)) => Ok(state_side(projection, &run(vec![incomplete(0, stop)]))),
        Ok(None) => Ok(state_side(
            projection,
            &run(vec![if halt == HaltClass::Trivial {
                undefined_step(0, Normal, configuration("done", "1"))
            } else {
                terminal(0, Normal, configuration("done", "1"))
            }]),
        )),
        Err(failure) => Err(ExecutionFailureKind::from(&failure)),
    }
}

fn mutant_status(run: TestRun) -> MutantStatus {
    let plan = MutantPlan {
        selection: None,
        mutant_id: MutantId(0),
        tests: vec![TestPlan {
            test_id: "t".to_owned(),
            run,
        }],
        mutant_failure: None,
        claims: Withdrawal::default(),
        inconsistent_pairs: Vec::new(),
    };
    let manifest = [ManifestTest {
        test_id: "t".to_owned(),
        slot_count: 1,
    }];
    derive_mutant_report(&plan, &manifest, ScheduleMode::Full)
        .expect("report")
        .status
}

/// E6: a failure never distinguishes. Leaf rows go through the bridge's halt mapping.
#[test]
fn e6_failures_never_distinguish() {
    enum Expected {
        Side(OracleSide, MutantStatus),
        Failed(ExecutionFailureKind, MutantStatus),
    }
    let cell = "Lbl'-LT-'exit-code'-GT-'";
    let with_code = |code: Pattern| {
        single(
            Normal,
            app(
                "top",
                vec![
                    app("k", vec![constant("done")]),
                    kore_application(cell, Vec::new(), vec![code]),
                ],
            ),
        )
    };
    let exit = exit_stop(Some(cell));
    let leaf = |halt| halt_side(&StateProjection::WholeTerm, halt).expect("a leaf side");
    let backend = ExecutionFailureKind::from(&ExecutionAdapterFailure::Backend("lost".to_owned()));
    #[rustfmt::skip]
    let rows: [(&str, Result<OracleSide, ExecutionFailureKind>, Expected); 6] = [
        // Re-pin L1-1 (finding A-03): every request answers a cancellation with an error, so a
        // cancelled leaf is a contract violation (Infrastructure); before, an `Error` side. Both
        // give the status Error.
        ("cancelled-leaf-is-infrastructure", halt_side(&StateProjection::WholeTerm, HaltClass::Cancelled), Expected::Failed(ExecutionFailureKind::Infrastructure, MutantStatus::Error)),
        ("backend-error-is-infrastructure", Err(backend), Expected::Failed(ExecutionFailureKind::Infrastructure, MutantStatus::Error)),
        ("solver-indeterminate", Ok(leaf(HaltClass::Indeterminate)), Expected::Side(OracleSide::Unknown, MutantStatus::Unknown)),
        ("missing-output-bytes", Ok(state_side(&exit, &single(Normal, constant("done")))), Expected::Side(OracleSide::Error, MutantStatus::Error)),
        ("projection-invalid-utf8", Ok(state_side(&exit, &with_code(Pattern::DomainValue { sort: kore_sort("SortInt"), value: vec![0xff, 0xfe].into() }))), Expected::Side(OracleSide::Error, MutantStatus::Error)),
        ("non-int-exit-code", Ok(state_side(&exit, &with_code(Pattern::DomainValue { sort: kore_sort("SortString"), value: "0".into() }))), Expected::Side(OracleSide::Error, MutantStatus::Error)),
    ];
    let baseline = normal(OracleValue::FinalResult(FinalResult::WholeTerm(
        [configuration("done", "1")].into(),
    )));
    for (id, actual, expected) in rows {
        match (actual, expected) {
            (Ok(side), Expected::Side(expected, status)) => {
                assert_eq!(side, expected, "{id}");
                for policy in POLICIES {
                    let outcome =
                        compare_supplied(OracleKind::FinalResult, policy, &baseline, &side)
                            .expect("a failed side compares");
                    assert_ne!(outcome, Distinguish, "{id} under {policy:?}");
                    assert_eq!(
                        mutant_status(TestRun::Compared(vec![outcome])),
                        status,
                        "{id}"
                    );
                }
            }
            (Err(kind), Expected::Failed(expected, status)) => {
                assert_eq!(kind, expected, "{id}");
                assert_eq!(mutant_status(TestRun::Failed(kind)), status, "{id}");
            }
            (actual, _) => panic!("{id}: {actual:?}"),
        }
    }
    // The watchdog-fired run is `Failed(TimeLimit)` in the runner (end_to_end.rs).
    assert_eq!(
        mutant_status(TestRun::Compared(vec![Incomparable])),
        MutantStatus::Error,
        "an incomparable slot is an error"
    );
    // A well-formed exit code is a value.
    assert_eq!(
        state_side(&exit, &with_code(int("3"))),
        normal(OracleValue::ExitStop(
            [ExitStop {
                class: TerminalClass::Normal,
                code: Some(3),
            }]
            .into()
        ))
    );
}

/// Re-pin R0a (findings E-02, E-05), L1-1 (findings A-05, A-11): a `work-bound` leaf can never
/// yield Distinguish. A request without `max_work` never admits one: the adapter answers a
/// contract violation, the runner an infrastructure failure with no operand, and the mutant's
/// status is Error (kink-native execution.rs
/// `work_bound_leaf_is_a_contract_violation_under_every_budget`). A request with `max_work`
/// admits it, and the bridge maps it to `BackendLimit`: an incomplete path without a real prefix
/// and without a term, so every state slot is Unknown, on its own or beside a complete leaf.
#[test]
fn work_bound_leaf_never_yields_distinguish() {
    assert_eq!(
        halt_stop(HaltClass::WorkBound),
        Ok(Some(PathStop::BackendLimit))
    );
    assert!(!PathStop::BackendLimit.has_real_prefix());
    let failure = ExecutionAdapterFailure::ContractViolation(HaltClass::WorkBound);
    assert_eq!(
        ExecutionFailureKind::from(&failure),
        ExecutionFailureKind::Infrastructure
    );
    for projection in [
        StateProjection::WholeTerm,
        StateProjection::TermPaths(vec![vec![0]]),
    ] {
        assert_eq!(
            halt_side(&projection, HaltClass::WorkBound),
            Ok(OracleSide::Unknown)
        );
        // A complete leaf beside the work-bound one does not complete the run.
        assert_eq!(
            state_side(
                &projection,
                &run(vec![
                    terminal(0, Normal, configuration("done", "1")),
                    incomplete(1, PathStop::BackendLimit),
                ])
            ),
            OracleSide::Unknown
        );
    }
    assert_eq!(
        mutant_status(TestRun::Failed(ExecutionFailureKind::Infrastructure)),
        MutantStatus::Error
    );
    let plan = MutantPlan {
        selection: None,
        mutant_id: MutantId(0),
        tests: vec![
            TestPlan {
                test_id: "agrees".to_owned(),
                run: TestRun::Compared(vec![Agree]),
            },
            TestPlan {
                test_id: "work-bound".to_owned(),
                run: TestRun::Failed(ExecutionFailureKind::Infrastructure),
            },
        ],
        mutant_failure: None,
        claims: Withdrawal::default(),
        inconsistent_pairs: Vec::new(),
    };
    let manifest = ["agrees", "work-bound"].map(|test_id| ManifestTest {
        test_id: test_id.to_owned(),
        slot_count: 1,
    });
    for schedule in [ScheduleMode::Full, ScheduleMode::FirstKill] {
        let report = derive_mutant_report(&plan, &manifest, schedule).expect("report");
        assert_eq!(report.status, MutantStatus::Error, "{schedule:?}");
        assert!(report.killing_test_ids.is_empty(), "{schedule:?}");
    }
}

/// Formerly `incomplete_normal_side_is_unknown_even_against_a_crash` (critique C6): a
/// bounded or indeterminate run is `Unknown` against any other side, including a crash
/// and under every crash policy, so a bounded baseline that might crash beyond its bound
/// never kills a crashing mutant.
#[test]
fn bounded_or_indeterminate_sides_are_unknown_even_against_a_crash() {
    let projection = StateProjection::WholeTerm;
    let done = configuration("done", "1");
    let mut bounded = [
        HaltClass::Vacuous,
        HaltClass::Indeterminate,
        HaltClass::UnsupportedHook,
        HaltClass::SimplificationError,
    ]
    .map(|halt| {
        (
            format!("{halt:?}"),
            run(vec![incomplete(
                0,
                halt_stop(halt).expect("mapped").expect("incomplete"),
            )]),
        )
    })
    .to_vec();
    bounded.extend([
        // A symbolic or constrained stuck leaf.
        (
            "symbolic-stuck".to_owned(),
            run(vec![incomplete(0, PathStop::SolverUnknown)]),
        ),
        // Complete leaves, but a backend diagnostic was collected.
        (
            "backend-diagnostic".to_owned(),
            BridgedPaths {
                paths: vec![terminal(0, Normal, done.clone())],
                collection: collection(CollectionStop::BackendLimit),
            },
        ),
        // A crash beside an unfinished branch.
        (
            "crash-beside-a-bounded-branch".to_owned(),
            run(vec![
                terminal(0, SemanticCrash, constant("crash")),
                incomplete(1, PathStop::DepthLimit),
            ]),
        ),
    ]);
    let crash = state_side(&projection, &single(SemanticCrash, constant("crash")));
    let complete = state_side(&projection, &single(Normal, done));
    for (id, bridged) in bounded {
        let side = state_side(&projection, &bridged);
        assert_eq!(side, OracleSide::Unknown, "{id}");
        #[rustfmt::skip]
        let rows = [
            ("bounded-baseline-against-crash", &side, &crash),
            ("crash-against-bounded-mutant", &crash, &side),
            ("bounded-baseline-against-complete", &side, &complete),
            ("complete-against-bounded-mutant", &complete, &side),
        ];
        for (row, baseline, mutant) in rows {
            for policy in POLICIES {
                assert_eq!(
                    compare_supplied(OracleKind::FinalResult, policy, baseline, mutant)
                        .expect("bounded evidence always compares"),
                    OracleOutcome::Unknown,
                    "{id} {row} under {policy:?}"
                );
            }
        }
    }
}

fn exhaustive_adapter_failure(failure: &ExecutionAdapterFailure) {
    // Fails to compile when a variant is added without a row.
    match failure {
        ExecutionAdapterFailure::SolverProfileMismatch
        | ExecutionAdapterFailure::InvalidState(_)
        | ExecutionAdapterFailure::Backend(_)
        | ExecutionAdapterFailure::ContractViolation(_)
        | ExecutionAdapterFailure::UninhabitedVariable(_)
        | ExecutionAdapterFailure::StopCondition(_)
        | ExecutionAdapterFailure::UndecidedText { .. }
        | ExecutionAdapterFailure::Cancelled => {}
    }
}

fn exhaustive_bridge_failure(failure: &BridgeFailure) {
    match failure {
        BridgeFailure::NoLeaves
        | BridgeFailure::ContractViolation(_)
        | BridgeFailure::UndecodableState(_)
        | BridgeFailure::UndecidedStateSort
        | BridgeFailure::DuplicatePathIdentity(_)
        | BridgeFailure::HostStackRefused(_) => {}
    }
}

/// Complete paths are a state value only when PathSet ran out of work.
/// An unrecorded stop does not certify a complete state value.

#[test]
fn state_values_need_a_collection_that_ran_out_of_work() {
    use CollectionStop::{ExhaustionUnrecorded, SearchExhausted};
    let done = configuration("done", "1");
    let value = normal(OracleValue::FinalResult(FinalResult::WholeTerm(
        [done.clone()].into_iter().collect(),
    )));
    #[rustfmt::skip]
    let rows = [
        ("exhausted", SearchExhausted, value.clone()),
        ("unrecorded", ExhaustionUnrecorded, OracleSide::Unknown),
    ];
    for (id, stop, expected) in rows {
        let bridged = BridgedPaths {
            paths: vec![terminal(0, Normal, done.clone())],
            collection: collection(stop),
        };
        assert_eq!(
            state_side(&StateProjection::WholeTerm, &bridged),
            expected,
            "{id}"
        );
    }
}

/// One row per `HaltClass`, `ExecutionAdapterFailure`, `BridgeFailure`,
/// `MutantRejection` and `PatternOutcome` variant, plus the terminal-set shapes and the
/// comparison failures.
#[test]
fn runner_mapping_is_exhaustive() {
    use HaltClass as H;
    let whole = StateProjection::WholeTerm;
    let done = configuration("done", "1");
    let value = |terms: &[Pattern]| {
        normal(OracleValue::FinalResult(FinalResult::WholeTerm(
            terms.iter().cloned().collect(),
        )))
    };
    let infrastructure = Err(ExecutionFailureKind::Infrastructure);
    #[rustfmt::skip]
    let halts: [(HaltClass, Result<OracleSide, ExecutionFailureKind>); 19] = [
        (H::Stuck, Ok(value(std::slice::from_ref(&done)))),
        // kink R1-UNDEF-REVERT: an undefined step's pre-step configuration is an end, its whole
        // term that configuration, as a stuck leaf's is. kink27 R1-UNDEF: the empty set.
        (H::Trivial, Ok(value(std::slice::from_ref(&done)))),
        (H::Vacuous, Ok(OracleSide::Unknown)),
        (H::Branch, infrastructure.clone()),
        // A stop leaf is final in its run's truncated system and compared as a stuck leaf is.
        // Before: a contract violation (kink sent no stop rule); the adapter still refuses it
        // without a stop (`HaltClass::admitted_by`).
        (H::CutPoint, Ok(value(std::slice::from_ref(&done)))),
        (H::TerminalRule, Ok(value(std::slice::from_ref(&done)))),
        // Requested bounds are incomplete paths; the adapter rejects an unrequested one first.
        (H::DepthBound, Ok(OracleSide::Unknown)),
        (H::BreadthBound, Ok(OracleSide::Unknown)),
        (H::Indeterminate, Ok(OracleSide::Unknown)),
        (H::UnsupportedHook, Ok(OracleSide::Unknown)),
        (H::SimplificationError, Ok(OracleSide::Unknown)),
        (H::Timeout, infrastructure.clone()),
        // Re-pin L1-1 (finding A-03): every request answers a cancellation with an error, so a
        // cancelled leaf is a contract violation. Before: an `Error` side.
        (H::Cancelled, infrastructure.clone()),
        // Re-pin L1-1: admitted only under `max_work`, and then an incomplete path without a
        // real prefix (`BackendLimit`). Before: a contract violation (kink sent no max_work).
        (H::WorkBound, Ok(OracleSide::Unknown)),
        // FB45-KINK: admitted only under `max_polls` (a mutant's work budget), and then an
        // incomplete path without a real prefix (`BackendLimit`), as a work-bound one.
        (H::PollBound, Ok(OracleSide::Unknown)),
        // Only a request with a stop condition has it, and kink asks none: a contract violation.
        (H::StopUndecided, infrastructure.clone()),
        // Only a request with a probe has them: without one, a contract violation (a run with
        // an observation probe reads them below).
        (H::ProbeDifference, infrastructure.clone()),
        (H::ProbeDone, infrastructure.clone()),
        // A mark's halt is never a leaf's, with a probe or without: a contract violation.
        (H::ProbeMark, infrastructure.clone()),
    ];
    assert_eq!(
        halts.iter().map(|(halt, _)| *halt).collect::<Vec<_>>(),
        HaltClass::ALL
    );
    for (halt, expected) in &halts {
        assert_eq!(halt_side(&whole, *halt), *expected, "{halt:?}");
    }
    // KINK-observation-traces T3b: a run with an observation probe (`RunOptions::observe`) reads
    // a probe's leaf, which carries its answer, as a path the probe cut: incomplete, so every end
    // slot is `Unknown`, and the observation slot reads the probe's comparison instead. Every
    // other halt maps as without a probe.
    for (halt, expected) in halts {
        let expected = if halt.is_probe() {
            Ok(OracleSide::Unknown)
        } else {
            expected
        };
        assert_eq!(probed_halt_side(&whole, halt), expected, "probed {halt:?}");
    }

    // Terminal sets.
    let crash = constant("crash");
    #[rustfmt::skip]
    let shapes = [
        ("single-crash-is-its-terminal-term", single(SemanticCrash, crash.clone()), OracleSide::SemanticCrash(crash.clone())),
        ("crash-among-terminals-is-unknown", run(vec![terminal(0, Normal, done.clone()), terminal(1, SemanticCrash, crash.clone())]), OracleSide::Unknown),
        ("explore-all-final-states", BridgedPaths { paths: vec![terminal(0, Normal, done.clone()), terminal(1, Normal, configuration("done", "2"))], collection: collection(CollectionStop::SearchExhausted) }, value(&[done.clone(), configuration("done", "2")])),
        ("error-over-timeout", run(vec![incomplete(0, PathStop::TimeLimit), incomplete(1, PathStop::Error)]), OracleSide::Error),
        ("timeout-over-unknown", run(vec![incomplete(0, PathStop::DepthLimit), incomplete(1, PathStop::TimeLimit)]), OracleSide::Timeout),
        ("no-paths-is-error", run(Vec::new()), OracleSide::Error),
        ("complete-path-without-terminal-is-error", run(vec![path(0, true, PathStop::Terminal, None)]), OracleSide::Error),
        ("missing-term-path-is-error", single(Normal, constant("done")), OracleSide::Error),
    ];
    for (id, bridged, expected) in shapes {
        let projection = if id == "missing-term-path-is-error" {
            StateProjection::TermPaths(vec![vec![0, 0]])
        } else {
            whole.clone()
        };
        assert_eq!(state_side(&projection, &bridged), expected, "{id}");
    }

    // Adapter and bridge failures produce no operand.
    let adapter = [
        ExecutionAdapterFailure::SolverProfileMismatch,
        ExecutionAdapterFailure::InvalidState(String::new()),
        ExecutionAdapterFailure::Backend(String::new()),
        ExecutionAdapterFailure::ContractViolation(H::Branch),
        ExecutionAdapterFailure::UninhabitedVariable(k_rust::kore::ast::Variable {
            kind: k_rust::kore::ast::VariableKind::Element,
            name: "VarX".to_owned(),
            sort: kore_sort("SortEmpty"),
        }),
    ];
    for failure in &adapter {
        exhaustive_adapter_failure(failure);
        assert_eq!(
            ExecutionFailureKind::from(failure),
            ExecutionFailureKind::Infrastructure,
            "{failure:?}"
        );
    }
    // A stop condition that refused, or could not be asked, leaves the run no evidence: the
    // program is unknown, never an infrastructure error.
    let refused = ExecutionAdapterFailure::StopCondition(String::new());
    exhaustive_adapter_failure(&refused);
    assert_eq!(
        ExecutionFailureKind::from(&refused),
        ExecutionFailureKind::StopCondition
    );
    // A run stopped from outside is its own failure, never a time limit or an error.
    let cancelled = ExecutionAdapterFailure::Cancelled;
    exhaustive_adapter_failure(&cancelled);
    assert_eq!(
        ExecutionFailureKind::from(&cancelled),
        ExecutionFailureKind::Cancelled
    );
    // A refusal of the run's watch at a sentence k-rust does not decide is no failure of the
    // harness: unknown, as a short-circuit reading where it is met only at ends that carry an
    // open deferred-definedness atom, and as an undecided text carrying its ticket otherwise.
    let ticket = "KK-KRUST-L3-NOJUNK-COUNT";
    for (open_definedness, expected) in [
        (true, ExecutionFailureKind::ShortCircuitReading),
        (false, ExecutionFailureKind::UndecidedText { ticket }),
    ] {
        let undecided = ExecutionAdapterFailure::UndecidedText {
            ticket,
            open_definedness,
            message: String::new(),
        };
        exhaustive_adapter_failure(&undecided);
        let kind = ExecutionFailureKind::from(&undecided);
        assert_eq!(kind, expected, "{open_definedness}");
        assert_eq!(kind.status(), MutantStatus::Unknown, "{open_definedness}");
        assert!(kind.exclusion().is_some(), "{open_definedness}");
    }
    let bridge = [
        BridgeFailure::NoLeaves,
        BridgeFailure::ContractViolation(H::Branch),
        BridgeFailure::UndecodableState(String::new()),
        BridgeFailure::UndecidedStateSort,
        BridgeFailure::DuplicatePathIdentity("root".to_owned()),
    ];
    for failure in &bridge {
        exhaustive_bridge_failure(failure);
        assert_eq!(
            ExecutionFailureKind::from(failure),
            ExecutionFailureKind::Infrastructure,
            "{failure:?}"
        );
    }

    // A rejected mutant is invalid and never runs.
    let counter = support::load("counter.k");
    let at = TermRef::new(support::rule(&counter, "COUNTER.increment"), [0, 1, 0]);
    let stale = Patch::new(vec![Edit::ReplaceTerm {
        expected: counter
            .term(&TermRef::new(at.sentence.clone(), [0, 0]))
            .expect("lhs")
            .clone(),
        replacement: counter
            .term(&TermRef::new(at.sentence.clone(), [0, 1, 0, 0]))
            .expect("cast argument")
            .clone(),
        at,
    }])
    .expect("one edit");
    let patch_failure = apply(&counter, &stale).expect_err("the precondition is stale");
    assert_eq!(patch_failure.kind(), PatchFailureKind::StalePrecondition);
    // New row (VI-03F): a loaded-stage relink refusal is Rejected / NotAdmitted.
    let rejections = [
        MutantRejection::Relink(k_rust::outer::LoadError::MissingSyntaxModule(
            "missing".into(),
        )),
        MutantRejection::Patch(patch_failure),
        MutantRejection::Compilation(CompileError {
            stage: "definition checks",
            message: String::new(),
            diagnostics: Vec::new(),
        }),
    ];
    for rejection in &rejections {
        let failure = MutantScopeFailure::from(rejection);
        assert_eq!(failure, MutantScopeFailure::Rejected, "{rejection:?}");
        assert_eq!(failure.status(), MutantStatus::NotAdmitted, "{rejection:?}");
    }

    // Pattern outcomes.
    #[rustfmt::skip]
    let outcomes = [
        (PatternOutcome::Match, normal(OracleValue::Pattern(PatternValue::Match { bindings: None }))),
        (PatternOutcome::NoMatch, normal(OracleValue::Pattern(PatternValue::NoMatch))),
        (PatternOutcome::Unknown, OracleSide::Unknown),
        (PatternOutcome::Error, OracleSide::Error),
    ];
    for (outcome, expected) in outcomes {
        let evaluation = complete(outcome, &[&[]]);
        assert_eq!(pattern_side(&evaluation, false), expected, "{outcome:?}");
    }

    // A comparison failure is an error slot, never a dropped one.
    let crash_side = OracleSide::SemanticCrash(crash);
    let complete_side = value(&[configuration("done", "1")]);
    let reject = declaration(Reject, Projection::State(StateProjection::WholeTerm));
    let exit_side = normal(OracleValue::ExitStop(
        [ExitStop {
            class: TerminalClass::Stuck,
            code: None,
        }]
        .into(),
    ));
    // An empty exit stop or final result is a value (a mutant's run with no start, `no_start`;
    // under kink27 R1-UNDEF also a run whose every terminal is an undefined step), which a side
    // with an end distinguishes. Before R1-UNDEF's fix round an empty exit stop was
    // `InvalidKindValue`.
    assert_eq!(
        slot_outcome(
            &state(StateProjection::WholeTerm),
            &complete_side,
            &value(&[])
        ),
        Distinguish
    );
    let empty_exit = normal(OracleValue::ExitStop(BTreeSet::new()));
    assert_eq!(
        slot_outcome(&state(exit_stop(None)), &exit_side, &empty_exit),
        Distinguish
    );
    assert_eq!(
        slot_outcome(&state(exit_stop(None)), &empty_exit, &empty_exit),
        Agree
    );
    #[rustfmt::skip]
    let failures = [
        ("crash-rejected-by-policy", &reject, &complete_side, &crash_side),
        ("value-of-another-kind", &state(exit_stop(None)), &complete_side, &complete_side),
    ];
    for (id, declaration, baseline, mutant) in failures {
        assert!(
            compare_supplied(
                declaration.kind(),
                declaration.crash_policy(),
                baseline,
                mutant
            )
            .is_err(),
            "{id}"
        );
        assert_eq!(
            slot_outcome(declaration, baseline, mutant),
            OracleOutcome::Error,
            "{id}"
        );
    }
}
