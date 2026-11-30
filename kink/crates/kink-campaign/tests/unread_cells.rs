//! A return up to a cell no step reads (k-rust-backend `rewrite::unread_cells`), on
//! `testdata/k/unread/buslog.k`: a machine whose `<bus>` log the rules only append to, and a
//! mutant that jumps back and loops forever while its log grows, so that no state of its path
//! recurs. k-rust compares the states with the log blanked, since no step reads it, unless the
//! declaration reads it (module documentation of `observation`, "Cycles").

#[path = "../../../testdata/k/support.rs"]
mod support;

use std::collections::BTreeSet;
use std::path::Path;
use std::time::Duration;

use k_rust::kast::{Sort, Term};
use k_rust::kompile::CompileOptions;
use k_rust::kore::ast::Pattern;
use kink_campaign::{
    Campaign, CampaignOptions, CampaignRun, CrashPolicy, MutantStatus, Observation,
    ObservationVerdict, Observe, OracleDeclaration, OracleOutcome, PointClass, Position,
    Projection, RunOptions, ScheduleMode, SelectionPolicy as Sel, StateProjection, Stutter,
    TestCase, run_campaign_with,
};
use kink_native::NativeValidator;
use kink_native::execution::ExecutionBudget;
use kink_patch::{
    Baseline, CandidateGeneration, Edit, Patch, SelectionPolicy, SiteSelector, TermRef,
    derive_sites, select,
};
use kink_pattern::ExecutionTerminalKind;

const JUMP: &str = "BUSLOG.jump";
const FINISH: &str = "BUSLOG.finish";
const STEP: &str = "BUSLOG.step";

fn normal(_: &Pattern) -> ExecutionTerminalKind {
    ExecutionTerminalKind::Normal
}

fn validator() -> NativeValidator {
    NativeValidator::bind(
        support::load_path(&Path::new(support::DIR).join("unread/buslog.k"), "BUSLOG"),
        CompileOptions::default(),
    )
}

/// The configuration `<k> run </k> <pc> 0 </pc> <bus> .List </bus>`.
fn initial() -> Pattern {
    let initial = support::initial_state(support::app("Lblrun", Vec::new()), "SortCmd");
    let Pattern::Application { symbol, arguments } = &initial else {
        unreachable!("a configuration is an application");
    };
    let cell = |name: &str, content: Pattern| {
        support::app(&format!("Lbl'-LT-'{name}'-GT-'"), vec![content])
    };
    let [k, counter] = [arguments[0].clone(), arguments[1].clone()];
    Pattern::Application {
        symbol: symbol.clone(),
        arguments: vec![
            k,
            cell("pc", support::int(0)),
            cell("bus", support::app("Lbl'Stop'List", Vec::new())),
            counter,
        ],
    }
}

fn tests() -> [TestCase; 1] {
    [TestCase {
        start_readings: Vec::new(),
        id: "bus".into(),
        initial_state: initial(),
        oracles: vec![
            OracleDeclaration::new(
                CrashPolicy::Reject,
                Projection::State(StateProjection::WholeTerm),
            )
            .unwrap(),
        ],
    }]
}

/// The time bound of every run: the depth bound decides every passing run.
const NO_CLOCK: Duration = Duration::from_secs(600);

/// Each path's depth bound: the baseline ends after 6 steps.
const DEPTH: u64 = 40;

fn campaign<'a>(validator: &'a NativeValidator, tests: &'a [TestCase]) -> Campaign<'a> {
    Campaign {
        validator,
        module: "BUSLOG",
        observation: &[],
        classify: &normal,
        tests,
        budget: ExecutionBudget {
            time: NO_CLOCK,
            max_simplification_iterations: 10_000,
            max_depth: Some(DEPTH),
            max_breadth: None,
        },
    }
}

/// The point class `name`: the cells `cells` after each finish.
fn finished(name: &str, cells: &[&str]) -> PointClass {
    PointClass {
        name: name.into(),
        before: BTreeSet::new(),
        after: BTreeSet::from([FINISH.to_owned()]),
        cells: cells.iter().map(|cell| (*cell).into()).collect(),
        stutter: Stutter::Collapse,
    }
}

/// jump's Int token 4 becomes 1.
fn jumps_back(baseline: &Baseline) -> CandidateGeneration<'_> {
    fn walk(baseline: &Baseline, at: &TermRef, out: &mut Vec<TermRef>) {
        let Some(term) = baseline.term(at) else {
            return;
        };
        if matches!(term.unannotated(), Term::Token { token, .. } if token == "4") {
            out.push(at.clone());
        }
        for index in 0.. {
            let mut path = at.path.0.clone();
            path.push(index);
            let child = TermRef::new(at.sentence.clone(), path);
            if baseline.term(&child).is_none() {
                break;
            }
            walk(baseline, &child, out);
        }
    }
    let sentence = support::rule(baseline, JUMP);
    let mut found = Vec::new();
    for part in 0..3 {
        walk(
            baseline,
            &TermRef::new(sentence.clone(), [part]),
            &mut found,
        );
    }
    let [at] = found
        .try_into()
        .unwrap_or_else(|found: Vec<_>| panic!("{} tokens 4 in jump", found.len()));
    let patch = Patch::new(vec![Edit::ReplaceTerm {
        expected: baseline.term(&at).unwrap().clone(),
        at: at.clone(),
        replacement: Term::Token {
            token: "1".into(),
            sort: Sort::new("Int"),
        },
    }])
    .unwrap();
    let discovery = derive_sites(
        baseline,
        "site",
        &[
            SiteSelector::RuleLabel(JUMP.into()),
            SiteSelector::Path(at.path.0.clone()),
        ],
    )
    .unwrap();
    let generation = select(&discovery, SelectionPolicy::Each, 1)
        .unwrap()
        .fold("observe", |_| patch.clone())
        .unwrap();
    assert_eq!(generation.candidates().len(), 1);
    generation
}

fn run(
    campaign: &Campaign<'_>,
    generation: &CandidateGeneration<'_>,
    points: Vec<PointClass>,
) -> CampaignRun {
    run_observing(
        campaign,
        generation,
        Observe::new(points, Vec::new()).unwrap(),
    )
}

fn run_observing(
    campaign: &Campaign<'_>,
    generation: &CandidateGeneration<'_>,
    observe: Observe,
) -> CampaignRun {
    run_campaign_with(
        campaign,
        generation,
        &CampaignOptions {
            schedule: ScheduleMode::Full,
            selection: Sel::None,
            share_evidence: true,
            run: RunOptions {
                observe,
                ..RunOptions::default()
            },
            compile_workers: 1,
        },
    )
    .unwrap()
}

fn on_a_big_stack(work: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(work)
        .unwrap()
        .join()
        .unwrap();
}

/// The one mutant's verdict on the one test's observation slot.
fn verdict(run: &CampaignRun) -> ObservationVerdict {
    match &run.mutants[0].evidence[0].notes.observation {
        Some(Observation::Compared(comparison)) => comparison
            .verdict
            .clone()
            .expect("the pair judged the slot"),
        other => panic!("no comparison: {other:?}"),
    }
}

/// The baseline runs 0, 1, 2, 3, 4, 5 and finishes, its `finished` channel holding 5. The mutant
/// jumps from 3 back to 1 and runs forever, appending to `<bus>` at every step and emitting on no
/// channel: no state of its path recurs. No rule reads `<bus>`, and the declaration reads only
/// `<pc>`, so k-rust compares the states with the log blanked: the path returns at depth 4 to its
/// state at depth 1, the channel is closed by the cycle with no element against the baseline's
/// 5, and the mutant is killed there rather than run to its depth bound. A second class that
/// reads `<bus>` at finish, which the mutant never reaches, makes the probe read the log, which is
/// then compared as it is: no state recurs, and the mutant is `unknown` at its depth bound.
#[test]
fn a_mutant_looping_while_it_appends_to_an_unread_log_is_killed_by_its_return() {
    on_a_big_stack(|| {
        let validator = validator();
        let tests = tests();
        let campaign = campaign(&validator, &tests);
        let generation = jumps_back(validator.baseline());
        let killed = run(&campaign, &generation, vec![finished("finished", &["pc"])]);
        assert_eq!(killed.mutants[0].report.status, MutantStatus::Killed);
        let verdict_ = verdict(&killed);
        assert_eq!(verdict_.cycle, Some((1, 4)));
        assert_eq!(
            verdict_.position,
            Some(Position {
                channel: "finished".into(),
                index: 0,
                at_end: false,
                outside: None,
            })
        );
        let reading = run(
            &campaign,
            &generation,
            vec![finished("finished", &["pc"]), finished("logged", &["bus"])],
        );
        assert_eq!(reading.mutants[0].report.status, MutantStatus::Unknown);
        let verdict_ = verdict(&reading);
        assert_eq!(verdict_.outcome, OracleOutcome::Unknown);
        assert_eq!(verdict_.cycle, None);
    });
}

/// The point class `stepped`: `<pc>` after each `step` and each `jump`, every event an element
/// (`count`). The baseline's channel holds 1, 2, 3, 4, 5, closed by its end.
fn stepped() -> PointClass {
    PointClass {
        name: "stepped".into(),
        before: BTreeSet::new(),
        after: BTreeSet::from([STEP.to_owned(), JUMP.to_owned()]),
        cells: vec!["pc".into()],
        stutter: Stutter::Count,
    }
}

/// Foldiboy round 3, R3-4: a loop that emits only on settled channels returns. The mutant emits
/// 1, 2, 3, 1, 2, 3, ... on `stepped` while its `<bus>` grows. Under an empty stop set (a
/// judgement that reads the run's end, as an `end` projection reading no channel or a count
/// does), its request goes on past `stepped`'s first difference (1 against 4 at index 3, mark 0)
/// and past its count (its sixth element passes the baseline's five, mark 1, R3-1): from there
/// every judgement of `stepped` is settled, its further elements are no part of the probe's
/// progress, and with `<bus>` blanked the path returns to an earlier state of itself. The
/// return proves the run has no end: its end slot compares the empty set of ends with the
/// baseline's end and distinguishes. `stepped`, which emits inside the loop, is not closed by the
/// return (its count stays the one decided at the pass); `finished`, silent in the loop, is,
/// with no element against the baseline's 5. Without the progress change the elements of
/// `stepped` would keep the progress moving, and the request would run to its depth bound with
/// its end unknown.
#[test]
fn a_loop_that_emits_only_on_settled_channels_returns() {
    on_a_big_stack(|| {
        let validator = validator();
        let tests = tests();
        let campaign = campaign(&validator, &tests);
        let generation = jumps_back(validator.baseline());
        let observe = Observe::new(vec![finished("finished", &["pc"]), stepped()], Vec::new())
            .unwrap()
            .with_test_stops("bus", Vec::new());
        let settled = run_observing(&campaign, &generation, observe);
        let mutant = &settled.mutants[0];
        assert_eq!(mutant.report.status, MutantStatus::Killed);
        let outcome = mutant.evidence[0]
            .notes
            .outcome
            .as_deref()
            .expect("an outcome record");
        assert!(outcome.diverged, "{outcome:?}");
        assert_eq!(
            outcome.outcomes,
            [OracleOutcome::Distinguish],
            "{outcome:?}"
        );
        assert!(outcome.evidence.is_some(), "the request went past mark 0");
        let channel = |name: &str| {
            outcome
                .channels
                .iter()
                .find(|channel| channel.name == name)
                .unwrap_or_else(|| panic!("{outcome:?}"))
        };
        let stepped = channel("stepped");
        assert_eq!(
            stepped
                .difference
                .map(|difference| (difference.index, difference.mark)),
            Some((3, Some(0)))
        );
        assert_eq!(
            stepped.passed,
            Some(kink_campaign::CountPassed {
                baseline: 5,
                mark: Some(1),
                decided: true,
            })
        );
        assert_eq!(stepped.count.map(|(_, closure)| closure), Some(None));
        let finished_ = channel("finished");
        assert_eq!(
            finished_.count,
            Some((0, Some(kink_campaign::Closure::Cycle)))
        );
        assert_eq!(finished_.verdict.outcome, OracleOutcome::Distinguish);
    });
}
