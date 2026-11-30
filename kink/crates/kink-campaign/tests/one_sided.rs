//! Re-pin L1-2 (ANALYSIS.md section 4 decision 6, finding A-15): the one-sided early kill
//! (`RunOptions::one_sided`).
//!
//! A mutant's state slot whose run ended at its work budget distinguishes when the explored part
//! of the run holds a clean, ground, stuck final configuration whose projection the baseline's
//! complete set lacks: every completion of the run holds that configuration, so the mutant's
//! projected set differs from the baseline's whatever the unexplored part holds. The fixture
//! `testdata/k/l1/onesided.k` finishes its early branch before the work budget cuts its loop.
//!
//! Each test pins the verdict with the rule off and on, and checks it against the two-sided
//! verdict of the unbounded run: a one-sided kill only where the unbounded run distinguishes, and
//! no other verdict than the unbounded one or `Unknown` under any budget.
//!
//! The principle is per path (Sebastien, 2026-10-17; kink's `trust.md`, "What a kill trusts"): a
//! contradicted claim or a terminal that is not a value on another path of the mutant run does
//! not void the killing leaf, one on its own path does. The L1-2 review's probes
//! `testdata/k/l1/l12ct.k` and `l12cs.k` pin it (re-pin L1-2-fix-1): their unbounded mutant runs
//! are `Unknown` (a contradicted claim, a non-value terminal on the late branch), and the
//! one-sided rule kills them from the early branch, each kill explained leaf by leaf
//! (`testdata/k/one_sided_support.rs`). The fixture differential runs them too.

#[path = "../../../testdata/k/support.rs"]
mod support;

#[path = "../../../testdata/k/one_sided_support.rs"]
mod one_sided_support;

use std::path::Path;
use std::time::Duration;

use k_rust::kast::{Sort, Term};
use k_rust::kompile::CompileOptions;
use k_rust::kore::{ast::Pattern, walk};
use kink_campaign::{
    BaselineSession, Campaign, CampaignOptions, CampaignRun, CellLayout, CellProjection,
    CrashPolicy, ExecutionFailureKind, MutantStatus, OneSided, OracleDeclaration, OracleOutcome,
    OracleSide, Projection, RunOptions, ScheduleMode, SelectionPolicy as Sel, SideRun,
    StateProjection, TestCase, TestRun, WorkBudget, run_campaign_multi_with,
};
use kink_native::execution::{ExecutionBudget, ResultModality};
use kink_native::{NativeValidator, ValidatedDefinition};
use kink_patch::{
    Baseline, CandidateGeneration, ClaimSupport, Edit, Patch, SelectionPolicy, SiteSelector,
    TermRef, derive_sites, select,
};
use kink_pattern::ExecutionTerminalKind;

use OracleOutcome::{Agree, Distinguish, Unknown};

const BUDGET: ExecutionBudget = ExecutionBudget {
    time: Duration::from_secs(20),
    max_simplification_iterations: 10_000,
    max_depth: None,
    max_breadth: None,
};

const START: i64 = 10;

fn normal(_: &Pattern) -> ExecutionTerminalKind {
    ExecutionTerminalKind::Normal
}

/// The argument of the first application of `symbol` in `term`, as its domain-value text.
fn argument_of(term: &Pattern, symbol: &str) -> Option<String> {
    if let Pattern::Application {
        symbol: head,
        arguments,
    } = term
        && head.name == symbol
    {
        return match arguments.as_slice() {
            [Pattern::DomainValue { value, .. }] => value.as_utf8().ok().map(str::to_owned),
            _ => None,
        };
    }
    walk::children(term)
        .into_iter()
        .find_map(|child| argument_of(child, symbol))
}

/// The child-index path to the first application of `symbol` in `term`.
fn path_to(term: &Pattern, symbol: &str) -> Option<Vec<u32>> {
    if matches!(term, Pattern::Application { symbol: head, .. } if head.name == symbol) {
        return Some(Vec::new());
    }
    walk::children(term)
        .into_iter()
        .enumerate()
        .find_map(|(index, child)| {
            let mut path = path_to(child, symbol)?;
            path.insert(0, u32::try_from(index).ok()?);
            Some(path)
        })
}

fn validator() -> NativeValidator {
    validator_of("onesided", "ONESIDED")
}

/// The validator of `testdata/k/l1/<name>.k`, main module `module`.
fn validator_of(name: &str, module: &str) -> NativeValidator {
    NativeValidator::bind(
        support::load_path(
            &Path::new(support::DIR).join(format!("l1/{name}.k")),
            module,
        ),
        CompileOptions::default(),
    )
}

fn initial(argument: i64) -> Pattern {
    support::initial_state(
        support::app("Lblstart", vec![support::int(argument)]),
        "SortProg",
    )
}

/// The test `t` of `start(START)` with the given state projections, crash policy `Reject`.
fn test(projections: Vec<StateProjection>) -> Vec<TestCase> {
    vec![TestCase {
        start_readings: Vec::new(),
        id: "t".into(),
        initial_state: initial(START),
        oracles: projections
            .into_iter()
            .map(|p| OracleDeclaration::new(CrashPolicy::Reject, Projection::State(p)).unwrap())
            .collect(),
    }]
}

/// kink-flow's two slots: the exit stop without an exit-code cell, and the whole term.
fn flow_slots() -> Vec<TestCase> {
    test(vec![
        StateProjection::ExitStop {
            exit_code_cell: None,
        },
        StateProjection::WholeTerm,
    ])
}

fn campaign<'a>(
    validator: &'a NativeValidator,
    tests: &'a [TestCase],
    classify: &'a dyn Fn(&Pattern) -> ExecutionTerminalKind,
) -> Campaign<'a> {
    campaign_of("ONESIDED", validator, tests, classify)
}

fn campaign_of<'a>(
    module: &'a str,
    validator: &'a NativeValidator,
    tests: &'a [TestCase],
    classify: &'a dyn Fn(&Pattern) -> ExecutionTerminalKind,
) -> Campaign<'a> {
    Campaign {
        validator,
        module,
        observation: &[],
        classify,
        tests,
        budget: BUDGET,
    }
}

/// The one-candidate generation whose patch replaces the only Int token `from` of `rule` by `to`.
fn replace<'b>(
    baseline: &'b Baseline,
    rule: &str,
    from: &str,
    to: &str,
) -> CandidateGeneration<'b> {
    let patch = token_patch(baseline, rule, from, to);
    let discovery = derive_sites(
        baseline,
        rule,
        &[
            SiteSelector::RuleLabel(rule.into()),
            SiteSelector::Path(vec![0]),
        ],
    )
    .unwrap();
    select(&discovery, SelectionPolicy::Each, 1)
        .unwrap()
        .fold(rule, |_| patch.clone())
        .unwrap()
}

/// The claim-free mutant of `patch`, as the campaign runner builds it (kink-patch
/// `ClaimSupport::withdraw`), with the claims it withdrew.
fn claim_free(validator: &NativeValidator, patch: &Patch) -> (ValidatedDefinition, usize) {
    let baseline = validator.baseline();
    let withdrawal = ClaimSupport::new(baseline)
        .withdraw(baseline, patch)
        .unwrap();
    assert!(withdrawal.trusted(), "{withdrawal:?}");
    let compiled = validator
        .validate(withdrawal.patch().unwrap_or(patch))
        .unwrap();
    (compiled, withdrawal.withdrawn.len())
}

/// The patch that replaces the only Int token `from` of `rule` by `to`.
fn token_patch(baseline: &Baseline, rule: &str, from: &str, to: &str) -> Patch {
    fn tokens(
        baseline: &Baseline,
        at: &kink_patch::SentenceRef,
        path: &mut Vec<u32>,
        token: &str,
    ) -> Vec<TermRef> {
        let here = TermRef::new(at.clone(), path.as_slice());
        let Some(term) = baseline.term(&here) else {
            return Vec::new();
        };
        let mut found = Vec::new();
        if matches!(term.unannotated(), Term::Token { token: t, .. } if t == token) {
            found.push(here);
        }
        for index in 0.. {
            path.push(index);
            if baseline
                .term(&TermRef::new(at.clone(), path.as_slice()))
                .is_none()
            {
                path.pop();
                break;
            }
            found.extend(tokens(baseline, at, path, token));
            path.pop();
        }
        found
    }
    let sentence = support::rule(baseline, rule);
    let [at] = (0..3)
        .flat_map(|part| tokens(baseline, &sentence, &mut vec![part], from))
        .collect::<Vec<_>>()
        .try_into()
        .unwrap_or_else(|found: Vec<_>| panic!("{rule}: {} tokens {from}", found.len()));
    Patch::new(vec![Edit::ReplaceTerm {
        expected: baseline.term(&at).unwrap().clone(),
        at,
        replacement: Term::Token {
            token: to.into(),
            sort: Sort::new("Int"),
        },
    }])
    .unwrap()
}

/// A state-set run with the mutants' work budget `max_polls` (none: unbounded; FB45-KINK: a bound
/// of polls, where it bounded states before) and the rule on or off.
const fn options(max_polls: Option<u64>, one_sided: OneSided) -> RunOptions {
    RunOptions {
        result_modality: ResultModality::StateSet,
        work: match max_polls {
            None => WorkBudget::Unbounded,
            Some(floor) => WorkBudget::Calibrated { factor: 0, floor },
        },
        one_sided,
        baseline_max_work: None,
        baseline_max_polls: None,
        smt_resource_limit: kink_native::SMT_RESOURCE_LIMIT,
        stop: kink_campaign::Stop::NONE,
        observe: kink_campaign::Observe::NONE,
        determinacy: false,
    }
}

const ON: OneSided = OneSided::NoCrashClassifier;
const OFF: OneSided = OneSided::Off;

/// The campaign run, and the work of the mutant's run of `t`: its polls (FB45-KINK, the unit the
/// work budget bounds).
fn run(
    campaign: &Campaign<'_>,
    generation: &CandidateGeneration<'_>,
    schedule: ScheduleMode,
    run: RunOptions,
) -> (CampaignRun, Option<u64>) {
    let mut session = BaselineSession::new(campaign.validator);
    let result = run_campaign_multi_with(
        campaign,
        std::slice::from_ref(generation),
        &CampaignOptions {
            schedule,
            selection: Sel::None,
            share_evidence: true,
            run,
            compile_workers: 1,
        },
        &mut session,
    )
    .unwrap();
    let work = result.mutants[0]
        .evidence
        .iter()
        .find(|evidence| evidence.test_id == "t")
        .and_then(|evidence| evidence.notes.polls);
    (result, work)
}

/// The test's run and status of the only mutant.
fn verdict(run: &CampaignRun) -> (TestRun, MutantStatus) {
    let [mutant] = run.mutants.as_slice() else {
        panic!("one mutant")
    };
    (mutant.plan.tests[0].run.clone(), mutant.report.status)
}

/// Whether the mutant's run of `t` ended at its bound of polls (FB45-KINK). A bound below a run's
/// count cuts it unless the count's last polls were charged after its last interruption point
/// (k-rust, "Poll budget"), so a bounded run that did not end there is the unbounded run, and
/// compares as it does.
fn cut(run: &CampaignRun) -> bool {
    run.mutants[0]
        .evidence
        .iter()
        .find(|evidence| evidence.test_id == "t")
        .is_some_and(|evidence| evidence.notes.poll_bound)
}

/// The kink tier's budgets below the mutant's polls `work`: 0, 1, 2, every eighth of it and
/// `work - 1`, in increasing order. The budget counts polls (FB45-KINK), finer than the states it
/// counted before, so the ladder samples the run where it once took every small count.
fn ladder(work: u64) -> Vec<u64> {
    let mut budgets = std::collections::BTreeSet::from([0, 1, 2, work - 1]);
    budgets.extend((1..8).map(|eighth| work * eighth / 8));
    budgets
        .into_iter()
        .filter(|budget| *budget < work)
        .collect()
}

fn on_a_big_stack(work: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(work)
        .unwrap()
        .join()
        .unwrap();
}

/// The fixture's differential (A-15's test, as the IMP one in kink-flow `tests/one_sided.rs`):
/// for every mutant and every budget of `budgets(work)` (each below the mutant's work), each slot
/// is the unbounded run's outcome or `Unknown`, and a slot distinguishes only where the unbounded
/// run's distinguishes. The early mutant is killed one-sidedly from the first budget that lets it
/// finish the early branch on (budget 2 when the budget counted states; FB45-KINK: it counts
/// polls, so the first such budget is the run's own, and a bounded run that did not end at its
/// bound is the unbounded run). The kink tier runs [`ladder`], the heavy tier every budget below
/// the work.
fn one_sided_kills_agree_with_the_unbounded_verdict(budgets: fn(u64) -> Vec<u64>) {
    on_a_big_stack(move || {
        let validator = validator();
        let tests = flow_slots();
        let campaign = campaign(&validator, &tests, &normal);
        let baseline = validator.baseline();
        let mut one_sided_kills = Vec::new();
        for (rule, from, to) in [
            ("ONESIDED.early", "7", "8"),
            ("ONESIDED.stop", "5", "6"),
            ("ONESIDED.late", "2", "3"),
        ] {
            let generation = replace(baseline, rule, from, to);
            let (unbounded, work) = run(
                &campaign,
                &generation,
                ScheduleMode::Full,
                options(None, ON),
            );
            let TestRun::Compared(reference) = verdict(&unbounded).0 else {
                panic!("{rule}: the unbounded run compares")
            };
            let work = work.expect("the mutant's work");
            for budget in budgets(work) {
                assert!(
                    budget < work,
                    "{rule}: budget {budget} below the work {work}"
                );
                let (on, _) = run(
                    &campaign,
                    &generation,
                    ScheduleMode::Full,
                    options(Some(budget), ON),
                );
                if !cut(&on) {
                    assert_eq!(verdict(&on), verdict(&unbounded), "{rule} budget {budget}");
                    continue;
                }
                let TestRun::Compared(outcomes) = verdict(&on).0 else {
                    panic!("{rule} budget {budget}: compares")
                };
                for (slot, (outcome, expected)) in outcomes.iter().zip(&reference).enumerate() {
                    assert!(
                        outcome == expected || *outcome == Unknown,
                        "{rule} budget {budget} slot {slot}: {outcome:?} against {expected:?}"
                    );
                    if *outcome == Distinguish {
                        one_sided_kills.push((rule, budget, slot));
                    }
                }
            }
        }
        // Visiting start(10) and done(18) finishes the early branch, from some budget on.
        assert!(
            one_sided_kills
                .iter()
                .all(|(rule, _, slot)| *rule == "ONESIDED.early" && *slot == 1),
            "{one_sided_kills:?}"
        );
        assert!(!one_sided_kills.is_empty(), "no budget kills one-sidedly");
    });
}

/// The review's probes (re-pin L1-2-fix-1): the mutant, init's 7 becomes 6, and the unbounded
/// verdict of its run of `start(10)`, which does not compare, with the leaf that makes it so.
const PROBES: [(&str, &str, &str, Expected, &str); 2] = [
    // f(0) on the late branch: k-rust names the contradicted `total` of f, so the test is no
    // evidence (decision 2, per test).
    (
        "l12ct",
        "L12CT",
        "L12CT.init",
        Expected::Failed(ExecutionFailureKind::ContradictedClaim),
        "contradicted",
    ),
    // f(-1) on the late branch: no equation applies and k-rust names nothing, so the stuck
    // configuration done(f(-1)) is not a value and both slots are unknown.
    (
        "l12cs",
        "L12CS",
        "L12CS.init",
        Expected::Compared([Unknown, Unknown]),
        "not a value",
    ),
];

#[derive(Clone, Copy)]
enum Expected {
    Failed(ExecutionFailureKind),
    Compared([OracleOutcome; 2]),
}

impl Expected {
    fn run(self) -> TestRun {
        match self {
            Self::Failed(kind) => TestRun::Failed(kind),
            Self::Compared(outcomes) => TestRun::Compared(outcomes.to_vec()),
        }
    }
}

/// The differential beyond clean unbounded runs (L1-2 review minor 2): on the probes, whose
/// unbounded run does not compare, every budget of `budgets(work)` (each below the mutant's work)
/// gives `Unknown` on every slot or a one-sided `Distinguish`, and every one-sided kill is
/// explained: the unbounded run is unknown only because of a contradicted claim or a non-value
/// terminal on a leaf other than the killing one (`one_sided_support::explain_one_sided_kill`);
/// anything else fails the test. The kills are exactly the cut budgets from the first that lets
/// the run finish the early branch on (3 when the budget counted states; FB45-KINK: polls). The
/// kink tier runs [`ladder`], the heavy tier every budget below the work.
fn one_sided_kills_beside_an_unclean_unbounded_run_are_explained(budgets: fn(u64) -> Vec<u64>) {
    on_a_big_stack(move || {
        for (name, module, rule, expected, _) in PROBES {
            let validator = validator_of(name, module);
            let tests = flow_slots();
            let campaign = campaign_of(module, &validator, &tests, &normal);
            let patch = token_patch(validator.baseline(), rule, "7", "6");
            let generation = replace(validator.baseline(), rule, "7", "6");
            let (compiled, _) = claim_free(&validator, &patch);
            let encoded = k_rust::kast::identifier::encode(module);
            let (unbounded, work) = run(
                &campaign,
                &generation,
                ScheduleMode::Full,
                options(None, ON),
            );
            let reference = verdict(&unbounded).0;
            assert_eq!(reference, expected.run(), "{name}");
            let work = work.expect("the mutant's work");
            let mut kills = Vec::new();
            let mut cuts = Vec::new();
            let budgets = budgets(work);
            for &budget in &budgets {
                assert!(
                    budget < work,
                    "{name}: budget {budget} below the work {work}"
                );
                let (on, _) = run(
                    &campaign,
                    &generation,
                    ScheduleMode::Full,
                    options(Some(budget), ON),
                );
                if !cut(&on) {
                    assert_eq!(verdict(&on).0, reference, "{name} budget {budget}");
                    continue;
                }
                // A cut late enough to explore the late branch's contradicted leaf makes the run
                // no evidence, as the unbounded run is (decision 2, applied before the rule).
                if matches!(reference, TestRun::Failed(_)) && verdict(&on).0 == reference {
                    continue;
                }
                cuts.push(budget);
                let TestRun::Compared(outcomes) = verdict(&on).0 else {
                    panic!("{name} budget {budget}: compares")
                };
                for (slot, outcome) in outcomes.iter().enumerate() {
                    match outcome {
                        Unknown => {}
                        Distinguish => {
                            let explanation = one_sided_support::explain_one_sided_kill(
                                &compiled,
                                &encoded,
                                &initial(START),
                                BUDGET,
                                budget,
                                (&reference, slot),
                                &normal,
                            )
                            .unwrap_or_else(|why| {
                                panic!("{name} budget {budget} slot {slot}: unexplained: {why}")
                            });
                            eprintln!("{name} budget {budget} slot {slot}: {explanation:?}");
                            kills.push((budget, slot));
                        }
                        other => panic!("{name} budget {budget} slot {slot}: {other:?}"),
                    }
                }
            }
            // start(10), go(10, 6), done(16): the early branch is finished from some budget on,
            // and only the whole-term slot can see it (its exit stop is the baseline's).
            let first = kills.first().map_or(work, |(budget, _)| *budget);
            assert_eq!(
                kills,
                cuts.iter()
                    .filter(|budget| **budget >= first)
                    .map(|budget| (*budget, 1))
                    .collect::<Vec<_>>(),
                "{name}"
            );
            assert!(!kills.is_empty(), "{name}: no budget kills one-sidedly");
        }
    });
}

/// The fixture `testdata/k/l1/onesidedcell.k`: `onesided.k` with the unobservable cell
/// `<scratch>`, which the early branch writes.
fn cell_validator() -> NativeValidator {
    validator_of("onesidedcell", "ONESIDEDCELL")
}

/// The projection leaving out `onesidedcell.k`'s unobservable cells, read from the compiled
/// baseline's configuration: `<scratch>`, the top cell's second argument.
fn unobservable(validator: &NativeValidator) -> CellProjection {
    let compiled = validator.compile_baseline().unwrap();
    let projection = CellLayout::of(&compiled)
        .unwrap()
        .unobservable_projection()
        .unwrap()
        .expect("an unobservable cell");
    let [position] = projection.positions() else {
        panic!("one position: {projection:?}")
    };
    assert_eq!(
        (position.cell.as_str(), position.path.as_slice()),
        ("scratch", [1].as_slice())
    );
    assert_eq!(position.symbols, ["Lbl'-LT-'generatedTop'-GT-'"]);
    projection
}

/// `start(START)` in `onesidedcell.k`'s configuration: `<k>`, `<scratch> 0 </scratch>`, the
/// counter.
fn cell_initial() -> Pattern {
    let initial = initial(START);
    let Pattern::Application { symbol, arguments } = &initial else {
        panic!("an application")
    };
    let [k, counter] = arguments.as_slice() else {
        panic!("<k> and the counter")
    };
    Pattern::Application {
        symbol: symbol.clone(),
        arguments: vec![
            k.clone(),
            support::app("Lbl'-LT-'scratch'-GT-'", vec![support::int(0)]),
            counter.clone(),
        ],
    }
}

/// The test `t` of `onesidedcell.k`'s `start(START)` with the given state projections.
fn cell_test(projections: Vec<StateProjection>) -> Vec<TestCase> {
    vec![TestCase {
        start_readings: Vec::new(),
        id: "t".into(),
        initial_state: cell_initial(),
        oracles: projections
            .into_iter()
            .map(|p| OracleDeclaration::new(CrashPolicy::Reject, Projection::State(p)).unwrap())
            .collect(),
    }]
}

/// The exit stop, the whole term, and the configuration without its unobservable cells.
fn cell_slots(validator: &NativeValidator) -> Vec<TestCase> {
    cell_test(vec![
        StateProjection::ExitStop {
            exit_code_cell: None,
        },
        StateProjection::WholeTerm,
        StateProjection::Cells(unobservable(validator)),
    ])
}

/// The mutations of `onesidedcell.k`: early's 7 becomes 8 (`<k>` differs), early's 1 becomes 2
/// (only the unobservable `<scratch>` differs).
const CELL_MUTANTS: [(&str, &str, &str); 2] = [
    ("ONESIDEDCELL.early", "7", "8"),
    ("ONESIDEDCELL.early", "1", "2"),
];

/// The fixture differential over the cell slot: for both mutants and every budget of
/// `budgets(work)` (each below the mutant's work), each slot is the unbounded run's outcome or
/// `Unknown`, and a slot distinguishes only where the unbounded run's does. Exactly: before
/// budget 2 the early branch is not finished and every slot is `Unknown`; from budget 2 on, the
/// early leaf kills the `<k>` mutant one-sidedly on the whole-term and the cell slots, and the
/// `<scratch>` mutant on the whole-term slot only; the exit stop stays `Unknown` (the leaf's is the
/// baseline's).
fn cell_one_sided_kills_agree_with_the_unbounded_verdict(budgets: fn(u64) -> Vec<u64>) {
    on_a_big_stack(move || {
        let validator = cell_validator();
        let tests = cell_slots(&validator);
        let campaign = campaign_of("ONESIDEDCELL", &validator, &tests, &normal);
        for ((rule, from, to), early_leaf) in CELL_MUTANTS.into_iter().zip([
            [Unknown, Distinguish, Distinguish],
            [Unknown, Distinguish, Unknown],
        ]) {
            let generation = replace(validator.baseline(), rule, from, to);
            let (unbounded, work) = run(
                &campaign,
                &generation,
                ScheduleMode::Full,
                options(None, ON),
            );
            let TestRun::Compared(reference) = verdict(&unbounded).0 else {
                panic!("{rule} {from}: the unbounded run compares")
            };
            let work = work.expect("the mutant's work");
            let mut reached = false;
            for budget in budgets(work) {
                assert!(budget < work, "{rule} {from}: budget {budget}");
                let (on, _) = run(
                    &campaign,
                    &generation,
                    ScheduleMode::Full,
                    options(Some(budget), ON),
                );
                if !cut(&on) {
                    assert_eq!(verdict(&on), verdict(&unbounded), "{rule} {from} {budget}");
                    continue;
                }
                let TestRun::Compared(outcomes) = verdict(&on).0 else {
                    panic!("{rule} {from} budget {budget}: compares")
                };
                for (slot, (outcome, expected)) in outcomes.iter().zip(&reference).enumerate() {
                    assert!(
                        outcome == expected || *outcome == Unknown,
                        "{rule} {from} budget {budget} slot {slot}: {outcome:?} against \
                         {expected:?}"
                    );
                }
                // Unknown until the early leaf is explored (budget 2 when the budget counted
                // states), then the early leaf's verdict for every larger budget.
                let expected = if reached {
                    early_leaf.to_vec()
                } else if outcomes == early_leaf {
                    reached = true;
                    early_leaf.to_vec()
                } else {
                    vec![Unknown; 3]
                };
                assert_eq!(outcomes, expected, "{rule} {from} budget {budget}");
            }
            assert!(reached, "{rule} {from}: no budget reaches the early leaf");
        }
    });
}

/// Every budget below the mutant's work: the full sweep.
fn every_budget(work: u64) -> Vec<u64> {
    (0..work).collect()
}

mod kink_tier {
    use super::*;

    #[test]
    #[ignore = "kink"]
    fn every_one_sided_kill_agrees_with_the_unbounded_verdict() {
        one_sided_kills_agree_with_the_unbounded_verdict(ladder);
    }

    #[test]
    #[ignore = "kink"]
    fn every_one_sided_kill_beside_an_unclean_unbounded_run_is_explained() {
        one_sided_kills_beside_an_unclean_unbounded_run_are_explained(ladder);
    }

    #[test]
    #[ignore = "kink"]
    fn every_one_sided_kill_over_the_cell_slot_agrees_with_the_unbounded_verdict() {
        cell_one_sided_kills_agree_with_the_unbounded_verdict(ladder);
    }

    /// A mutant that changes only an unobservable cell: early's 1 becomes 2, so the early final
    /// configuration differs from the baseline's only in `<scratch>`. The whole-term slot kills
    /// it, unbounded and, from the early leaf, one-sidedly under half its work; the slot that
    /// leaves out the unobservable cells agrees unbounded and is `Unknown` under the budget, never
    /// `Distinguish`. With kink-flow's two slots over the cells (the exit stop and the cell slot),
    /// it survives. early's 7 becomes 8 changes `<k>`: the cell slot kills it, unbounded and
    /// one-sidedly.
    #[test]
    #[ignore = "kink"]
    fn a_mutant_of_an_unobservable_cell_survives_the_cell_slot_and_dies_to_the_whole_term() {
        on_a_big_stack(|| {
            let validator = cell_validator();
            let tests = cell_slots(&validator);
            let campaign = campaign_of("ONESIDEDCELL", &validator, &tests, &normal);
            let declared = cell_test(vec![
                StateProjection::ExitStop {
                    exit_code_cell: None,
                },
                StateProjection::Cells(unobservable(&validator)),
            ]);
            let declared = campaign_of("ONESIDEDCELL", &validator, &declared, &normal);
            for ((rule, from, to), unbounded_expected, bounded_expected, declared_expected) in
                CELL_MUTANTS
                    .into_iter()
                    .zip([
                        (
                            [Agree, Distinguish, Distinguish],
                            [Unknown, Distinguish, Distinguish],
                            (vec![Agree, Distinguish], MutantStatus::Killed),
                        ),
                        (
                            [Agree, Distinguish, Agree],
                            [Unknown, Distinguish, Unknown],
                            (vec![Agree, Agree], MutantStatus::Survived),
                        ),
                    ])
                    .map(|(mutant, (unbounded, bounded, declared))| {
                        (mutant, unbounded, bounded, declared)
                    })
            {
                let generation = replace(validator.baseline(), rule, from, to);
                let (unbounded, work) = run(
                    &campaign,
                    &generation,
                    ScheduleMode::Full,
                    options(None, ON),
                );
                assert_eq!(
                    verdict(&unbounded),
                    (
                        TestRun::Compared(unbounded_expected.to_vec()),
                        MutantStatus::Killed
                    ),
                    "{rule} {from}"
                );
                let budget = work.map(|work| work / 2);
                let (on, _) = run(
                    &campaign,
                    &generation,
                    ScheduleMode::Full,
                    options(budget, ON),
                );
                assert_eq!(
                    verdict(&on),
                    (
                        TestRun::Compared(bounded_expected.to_vec()),
                        MutantStatus::Killed
                    ),
                    "{rule} {from} budget {budget:?}"
                );
                let (declared_unbounded, _) = run(
                    &declared,
                    &generation,
                    ScheduleMode::Full,
                    options(None, ON),
                );
                let (outcomes, status) = declared_expected;
                assert_eq!(
                    verdict(&declared_unbounded),
                    (TestRun::Compared(outcomes.clone()), status),
                    "{rule} {from}: the declared cells"
                );
                let (declared_bounded, _) = run(
                    &declared,
                    &generation,
                    ScheduleMode::Full,
                    options(budget, ON),
                );
                let bounded = (
                    TestRun::Compared(vec![Unknown, bounded_expected[2]]),
                    if bounded_expected[2] == Distinguish {
                        MutantStatus::Killed
                    } else {
                        MutantStatus::Unknown
                    },
                );
                assert_eq!(
                    verdict(&declared_bounded),
                    bounded,
                    "{rule} {from} budget {budget:?}: the declared cells"
                );
            }
        });
    }

    /// early's 7 becomes 8: the early final configuration `done(18)` is not among the baseline's
    /// `{done(17), done(5)}`. Without a budget both runs are complete and the whole-term slot
    /// distinguishes. Under a budget smaller than the mutant's work, its run has finished the early
    /// branch and is cut in the loop: with the rule off the test is `Unknown`, with it on the
    /// whole-term slot distinguishes one-sidedly. The exit-stop slot stays `Unknown`: the leaf's exit
    /// stop (normal, no code) is the baseline's. The mutant's sides stay `Unknown`; only the outcome
    /// of the whole-term slot changes.
    #[test]
    #[ignore = "kink"]
    fn a_clean_ground_stuck_leaf_outside_the_baseline_set_kills_a_work_bound_mutant() {
        on_a_big_stack(|| {
            let validator = validator();
            let tests = flow_slots();
            let campaign = campaign(&validator, &tests, &normal);
            let generation = replace(validator.baseline(), "ONESIDED.early", "7", "8");
            for schedule in [ScheduleMode::Full, ScheduleMode::FirstKill] {
                let (unbounded, work) = run(&campaign, &generation, schedule, options(None, ON));
                assert_eq!(
                    verdict(&unbounded),
                    (
                        TestRun::Compared(vec![Agree, Distinguish]),
                        MutantStatus::Killed
                    )
                );
                let work = work.expect("the mutant's work");
                assert!(work > 2 * START as u64, "{work}");
                assert_eq!(
                    run(&campaign, &generation, schedule, options(None, OFF)).0,
                    unbounded
                );
                let budget = Some(work / 2);
                let (off, _) = run(&campaign, &generation, schedule, options(budget, OFF));
                assert_eq!(
                    verdict(&off),
                    (
                        TestRun::Compared(vec![Unknown, Unknown]),
                        MutantStatus::Unknown
                    )
                );
                let (on, _) = run(&campaign, &generation, schedule, options(budget, ON));
                assert_eq!(
                    verdict(&on),
                    (
                        TestRun::Compared(vec![Unknown, Distinguish]),
                        MutantStatus::Killed
                    )
                );
                assert_eq!(on.mutants[0].report.killing_test_ids, ["t"]);
                assert_eq!(
                    on.mutants[0].evidence[0].run,
                    SideRun::Sides {
                        sides: vec![OracleSide::Unknown, OracleSide::Unknown]
                    },
                    "the mutant's sides stay unknown"
                );
                // The baseline is never bounded, and the rule does not touch it.
                assert_eq!(on.baseline, unbounded.baseline);
            }
        });
    }

    /// A leaf inside the baseline's set kills nothing. stop's 5 becomes 6: only the late final
    /// configuration changes, so the explored early leaf `done(17)` is the baseline's, and a
    /// work-bound run is `Unknown` although the unbounded run distinguishes. late's 2 becomes 3: a
    /// longer loop to the same final configurations, so the mutant survives unbounded and is
    /// `Unknown`, never killed, under every budget.
    #[test]
    #[ignore = "kink"]
    fn a_leaf_in_the_baseline_set_kills_nothing() {
        on_a_big_stack(|| {
            let validator = validator();
            let tests = flow_slots();
            let campaign = campaign(&validator, &tests, &normal);
            let baseline = validator.baseline();
            for (rule, from, to, unbounded_expected) in [
                (
                    "ONESIDED.stop",
                    "5",
                    "6",
                    (
                        TestRun::Compared(vec![Agree, Distinguish]),
                        MutantStatus::Killed,
                    ),
                ),
                (
                    "ONESIDED.late",
                    "2",
                    "3",
                    (
                        TestRun::Compared(vec![Agree, Agree]),
                        MutantStatus::Survived,
                    ),
                ),
            ] {
                let generation = replace(baseline, rule, from, to);
                let (unbounded, work) = run(
                    &campaign,
                    &generation,
                    ScheduleMode::Full,
                    options(None, ON),
                );
                assert_eq!(verdict(&unbounded), unbounded_expected, "{rule}");
                let work = work.expect("the mutant's work");
                for budget in ladder(work) {
                    let (on, _) = run(
                        &campaign,
                        &generation,
                        ScheduleMode::Full,
                        options(Some(budget), ON),
                    );
                    if !cut(&on) {
                        assert_eq!(verdict(&on), unbounded_expected, "{rule} budget {budget}");
                        continue;
                    }
                    assert_eq!(
                        verdict(&on),
                        (
                            TestRun::Compared(vec![Unknown, Unknown]),
                            MutantStatus::Unknown
                        ),
                        "{rule} budget {budget}"
                    );
                }
            }
        });
    }

    /// The per-path principle on the review's probes (Sebastien, 2026-10-17, "Land per-path, on";
    /// re-pin L1-2-fix-1). The mutant's claim-free definition keeps f's false `total` (the edit is
    /// in a rewrite rule, which removes no claim of f). Unbounded, the two-sided per-test rule makes
    /// the test unknown: l12ct's late branch contradicts the claim (the test is no evidence), l12cs's
    /// ends in done(f(-1)), which is not a value. Under every cut budget from the one at which the
    /// run has finished the early branch, done(16), which the baseline's complete set lacks, the
    /// rule kills one-sidedly in both schedules; with it off the test is `Unknown`, as at budget 0,
    /// where done(16) is not yet reached. (When the budget counted states these were 14, 7 and 3 of
    /// the mutant's 15, and 2; FB45-KINK: it counts polls, and [`ladder`] samples them.) The killing leaf's own path carries no
    /// contradiction: it is a clean stuck leaf of the unbounded run, distinct from the late branch's
    /// offending leaf, which is the only one. So the two-sided per-test rule is the conservative one
    /// here: a budget gives `Killed` where the unbounded run gives `Unknown`.
    #[test]
    #[ignore = "kink"]
    fn a_contradiction_on_another_path_does_not_void_the_killing_leaf() {
        on_a_big_stack(|| {
            for (name, module, rule, expected, offence) in PROBES {
                let validator = validator_of(name, module);
                let tests = flow_slots();
                let campaign = campaign_of(module, &validator, &tests, &normal);
                let patch = token_patch(validator.baseline(), rule, "7", "6");
                let generation = replace(validator.baseline(), rule, "7", "6");
                let (compiled, withdrawn) = claim_free(&validator, &patch);
                assert_eq!(withdrawn, 0, "{name}: f keeps its `total`");
                let mut killing = Vec::new();
                for schedule in [ScheduleMode::Full, ScheduleMode::FirstKill] {
                    let (unbounded, work) =
                        run(&campaign, &generation, schedule, options(None, ON));
                    assert_eq!(
                        verdict(&unbounded),
                        (expected.run(), MutantStatus::Unknown),
                        "{name}"
                    );
                    // 15 states when the budget counted them (FB45-KINK: it counts polls).
                    let work = work.expect("the mutant's work");
                    assert_eq!(
                        run(&campaign, &generation, schedule, options(None, OFF)).0,
                        unbounded
                    );
                    let mut kills = Vec::new();
                    for budget in ladder(work) {
                        let (on, _) =
                            run(&campaign, &generation, schedule, options(Some(budget), ON));
                        // A run not cut is the unbounded run, and one cut late enough to explore
                        // the late branch's contradicted leaf is no evidence, as the unbounded
                        // run is (decision 2, applied before the rule).
                        if !cut(&on)
                            || (matches!(expected, Expected::Failed(_))
                                && verdict(&on) == verdict(&unbounded))
                        {
                            assert_eq!(verdict(&on), verdict(&unbounded), "{name} {budget}");
                            continue;
                        }
                        // Before done(16) is reached the cut run kills nothing; from there on it
                        // kills one-sidedly.
                        if kills.is_empty()
                            && verdict(&on)
                                == (
                                    TestRun::Compared(vec![Unknown, Unknown]),
                                    MutantStatus::Unknown,
                                )
                        {
                            continue;
                        }
                        kills.push(budget);
                        assert_eq!(
                            verdict(&on),
                            (
                                TestRun::Compared(vec![Unknown, Distinguish]),
                                MutantStatus::Killed
                            ),
                            "{name} budget {budget}"
                        );
                        assert_eq!(
                            on.mutants[0].evidence[0].run,
                            SideRun::Sides {
                                sides: vec![OracleSide::Unknown, OracleSide::Unknown]
                            },
                            "{name} budget {budget}: the mutant's sides stay unknown"
                        );
                        assert_eq!(on.baseline, unbounded.baseline);
                        let (off, _) =
                            run(&campaign, &generation, schedule, options(Some(budget), OFF));
                        assert_eq!(
                            verdict(&off),
                            (
                                TestRun::Compared(vec![Unknown, Unknown]),
                                MutantStatus::Unknown
                            ),
                            "{name} budget {budget} off"
                        );
                    }
                    assert!(!kills.is_empty(), "{name}: no budget kills one-sidedly");
                    killing = kills;
                    let (early, _) = run(&campaign, &generation, schedule, options(Some(0), ON));
                    assert_eq!(
                        verdict(&early),
                        (
                            TestRun::Compared(vec![Unknown, Unknown]),
                            MutantStatus::Unknown
                        ),
                        "{name} budget 0"
                    );
                }
                let encoded = k_rust::kast::identifier::encode(module);
                for budget in killing {
                    let explanation = one_sided_support::explain_one_sided_kill(
                        &compiled,
                        &encoded,
                        &initial(START),
                        BUDGET,
                        budget,
                        (&expected.run(), 1),
                        &normal,
                    )
                    .unwrap_or_else(|why| panic!("{name} budget {budget}: {why}"));
                    let [offender] = explanation.offenders.as_slice() else {
                        panic!("{name}: one offending leaf: {explanation:?}")
                    };
                    assert!(offender.contains(offence), "{name}: {offender}");
                    let [killing] = explanation.killing.as_slice() else {
                        panic!("{name}: one killing leaf: {explanation:?}")
                    };
                    assert!(!offender.starts_with(&format!("{killing} ")), "{name}");
                }
            }
        });
    }

    /// fz26 KINK-PATHSET-FALLBACK: the rule on a work-bound state set that holds an undefined step
    /// (`testdata/k/stateset/onesidedz.k`, START = 10; the baseline's complete run holds the
    /// undefined step at `zm(10)`, which is no end, kink27 R1-UNDEF). With early's 7 made 8 the run, cut in the loop, holds
    /// the clean leaf `done(18)` the baseline lacks beside the `Trivial` leaf, and kills
    /// one-sidedly, as its unbounded run kills. With zc's 0 made 1 the cut run holds the clean
    /// `done(111)` the baseline lacks, but the undefined step `td(11)` on another explored path
    /// contradicts td's `total` (a leaf contradiction, and a record on the run's list, which every
    /// leaf of a work-bound run also carries): the run is excluded, so the fact voids the kill and
    /// the test is `Unknown`, as the unbounded run is.
    #[test]
    #[ignore = "kink"]
    fn a_work_bound_state_set_with_an_undefined_step_kills_one_sidedly_unless_a_fact_voids_it() {
        on_a_big_stack(|| {
            let validator = NativeValidator::bind(
                support::load_path(
                    &Path::new(support::DIR).join("stateset/onesidedz.k"),
                    "ONESIDEDZ",
                ),
                CompileOptions::default(),
            );
            let tests = flow_slots();
            let campaign = campaign_of("ONESIDEDZ", &validator, &tests, &normal);
            let baseline = validator.baseline();
            for (rule, from, to, unbounded_expected, bounded_expected) in [
                (
                    "ONESIDEDZ.early",
                    "7",
                    "8",
                    (
                        TestRun::Compared(vec![Agree, Distinguish]),
                        MutantStatus::Killed,
                    ),
                    (
                        TestRun::Compared(vec![Unknown, Distinguish]),
                        MutantStatus::Killed,
                    ),
                ),
                (
                    "ONESIDEDZ.zc",
                    "0",
                    "1",
                    (
                        TestRun::Failed(ExecutionFailureKind::ContradictedClaim),
                        MutantStatus::Unknown,
                    ),
                    (
                        TestRun::Failed(ExecutionFailureKind::ContradictedClaim),
                        MutantStatus::Unknown,
                    ),
                ),
            ] {
                let generation = replace(baseline, rule, from, to);
                let (unbounded, work) = run(
                    &campaign,
                    &generation,
                    ScheduleMode::Full,
                    options(None, ON),
                );
                assert_eq!(verdict(&unbounded), unbounded_expected, "{rule}");
                let work = work.expect("the mutant's work");
                // The loop counts 40 steps down, after every other branch: 10 short of the work
                // cuts it there.
                let budget = work - 10;
                let (on, _) = run(
                    &campaign,
                    &generation,
                    ScheduleMode::Full,
                    options(Some(budget), ON),
                );
                assert_eq!(verdict(&on), bounded_expected, "{rule} budget {budget}");
                assert_eq!(
                    on.mutants[0].evidence[0].notes.leaf_contradiction,
                    rule == "ONESIDEDZ.zc",
                    "{rule}"
                );
            }
        });
    }

    /// The rule's other conditions, each pinned by a slot or a classifier that breaks it, with the
    /// early mutant under half its work.
    /// - A term-path slot: a projection that can fail on an unexplored configuration is refused
    ///   (the unbounded run distinguishes on it).
    /// - A classifier that calls the early leaf `done(18)` a crash: the explored crash refuses the
    ///   rule, and the unbounded mutant's set mixes a crash with a normal terminal, which the state
    ///   slot does not compare (`Unknown`).
    #[test]
    #[ignore = "kink"]
    fn the_rule_needs_a_total_projection_and_no_crash() {
        on_a_big_stack(|| {
            let validator = validator();
            let baseline = validator.baseline();
            let generation = replace(baseline, "ONESIDED.early", "7", "8");

            // The path to `done(_)` in a final configuration of the baseline.
            let compiled = validator.compile_baseline().unwrap();
            let mut backend = k_rust::backend::Backend::from_definition(
                k_rust::kore::parser::parse_definition(&compiled.artifacts().definition_kore)
                    .unwrap(),
                "ONESIDED",
                k_rust::backend::BackendOptions::default(),
            )
            .unwrap();
            let execution = kink_native::execution::ExecutionAdapter::with_profile(
                kink_native::execution::SolverProfile::BUILD,
            )
            .execute(&mut backend, &initial(START), BUDGET)
            .unwrap();
            let state: Pattern = execution.leaves()[0].branch.state.clone();
            let done = path_to(&state, "Lbldone").expect("a done(_) subterm");
            let tests = test(vec![StateProjection::TermPaths(vec![done])]);
            let term_paths = campaign(&validator, &tests, &normal);
            let (unbounded, work) = run(
                &term_paths,
                &generation,
                ScheduleMode::Full,
                options(None, ON),
            );
            assert_eq!(
                verdict(&unbounded),
                (TestRun::Compared(vec![Distinguish]), MutantStatus::Killed)
            );
            let (on, _) = run(
                &term_paths,
                &generation,
                ScheduleMode::Full,
                options(work.map(|work| work / 2), ON),
            );
            assert_eq!(
                verdict(&on),
                (TestRun::Compared(vec![Unknown]), MutantStatus::Unknown)
            );

            let crash_18 = |term: &Pattern| {
                if argument_of(term, "Lbldone").as_deref() == Some("18") {
                    ExecutionTerminalKind::SemanticCrash
                } else {
                    ExecutionTerminalKind::Normal
                }
            };
            let tests = flow_slots();
            let campaign = campaign(&validator, &tests, &crash_18);
            let (unbounded, work) = run(
                &campaign,
                &generation,
                ScheduleMode::Full,
                options(None, ON),
            );
            assert_eq!(
                verdict(&unbounded),
                (
                    TestRun::Compared(vec![Unknown, Unknown]),
                    MutantStatus::Unknown
                )
            );
            let (on, _) = run(
                &campaign,
                &generation,
                ScheduleMode::Full,
                options(work.map(|work| work / 2), ON),
            );
            assert_eq!(
                verdict(&on),
                (
                    TestRun::Compared(vec![Unknown, Unknown]),
                    MutantStatus::Unknown
                )
            );
        });
    }
}

mod heavy {
    use super::*;

    #[test]
    #[ignore = "heavy"]
    fn every_one_sided_kill_agrees_with_the_unbounded_verdict() {
        one_sided_kills_agree_with_the_unbounded_verdict(every_budget);
    }

    #[test]
    #[ignore = "heavy"]
    fn every_one_sided_kill_beside_an_unclean_unbounded_run_is_explained() {
        one_sided_kills_beside_an_unclean_unbounded_run_are_explained(every_budget);
    }

    #[test]
    #[ignore = "heavy"]
    fn every_one_sided_kill_over_the_cell_slot_agrees_with_the_unbounded_verdict() {
        cell_one_sided_kills_agree_with_the_unbounded_verdict(every_budget);
    }
}
