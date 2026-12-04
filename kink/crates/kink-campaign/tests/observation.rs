//! The observation slot (`RunOptions::observe`): a campaign over a definition that never ends
//! compares its runs by declared observation channels, and kills a mutant at the first decided
//! difference of a finite prefix (`testdata/k/console.k`, a free-running console whose `tick`
//! advances the count `<n>`, whose `emit` appends to the `<out>` log every third step, and whose
//! `<phase>` is bookkeeping).
//!
//! Every run of `run` is cut by the depth bound, so the baseline is a prefix program: its end
//! slots compare nothing, and each channel is compared up to its horizon. A front end's functions
//! of an observer give a class's contents and filter its events (`Halved`).

#[path = "../../../testdata/k/support.rs"]
mod support;

use std::collections::BTreeSet;
use std::time::Duration;

use k_rust::definition::{AttributeKey, Attributes, Sentence};
use k_rust::kast::{Sort, Term};
use k_rust::kompile::CompileOptions;
use k_rust::kore::ast::Pattern;
use kink_campaign::{
    Campaign, CampaignFailureKind, CampaignOptions, CampaignRun, ChannelEnd, CrashPolicy, Element,
    Evaluated, Log, MutantScopeFailure, MutantStatus, Observation, ObservationEvaluator,
    ObservationFunctions, ObservationVerdict, Observe, ObserveFunctions, OracleDeclaration,
    OracleOutcome, PointClass, Position, Projection, RunOptions, ScheduleMode,
    SelectionPolicy as Sel, StateProjection, Stutter, TestCase, TestRun, WorkBudget,
    run_campaign_with,
};
use kink_native::NativeValidator;
use kink_native::execution::{ExecutionBudget, ProbeState};
use kink_patch::{
    Baseline, CandidateGeneration, Edit, InsertPosition, Patch, SelectionPolicy, SiteSelector,
    TermRef, derive_sites, select,
};
use kink_pattern::ExecutionTerminalKind;

fn normal(_: &Pattern) -> ExecutionTerminalKind {
    ExecutionTerminalKind::Normal
}

fn validator() -> NativeValidator {
    NativeValidator::bind(
        support::load_path(&support::dir().join("console.k"), "CONSOLE"),
        CompileOptions::default(),
    )
}

/// The configuration `<k> run </k> <n> count </n> <phase> 0 </phase> <out> .List </out>`.
fn console_from(count: i64) -> Pattern {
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
            cell("n", support::int(count)),
            cell("phase", support::int(0)),
            cell("out", support::app("Lbl'Stop'List", Vec::new())),
            counter,
        ],
    }
}

/// The configuration `console_from(0)` whose `<phase>` holds `phase` and whose `<out>` holds
/// `out`, each written in KORE.
fn console_holding(phase: &str, out: &str) -> Pattern {
    let initial = console_from(0);
    let Pattern::Application { symbol, arguments } = &initial else {
        unreachable!("a configuration is an application");
    };
    let cell = |name: &str, content: &str| {
        support::app(
            &format!("Lbl'-LT-'{name}'-GT-'"),
            vec![k_rust::kore::parser::parse_pattern(content).unwrap()],
        )
    };
    let mut arguments = arguments.clone();
    arguments[2] = cell("phase", phase);
    arguments[3] = cell("out", out);
    Pattern::Application {
        symbol: symbol.clone(),
        arguments,
    }
}

fn test(id: &str) -> TestCase {
    test_from(id, 0, CrashPolicy::Reject)
}

/// The test `id` from the count `count`, whose one whole-term slot declares `crashes`.
fn test_from(id: &str, count: i64, crashes: CrashPolicy) -> TestCase {
    TestCase {
        start_readings: Vec::new(),
        id: id.into(),
        initial_state: console_from(count),
        oracles: vec![
            OracleDeclaration::new(crashes, Projection::State(StateProjection::WholeTerm)).unwrap(),
        ],
    }
}

/// The time bound of every run: nextest stops a test after ten minutes, so this clock fires only
/// on a test that fails anyway, and the depth bound or the work budget decides every passing run.
const NO_CLOCK: Duration = Duration::from_secs(600);

/// Each path's depth bound: 24 steps are 16 ticks and 8 emits.
const DEPTH: u64 = 24;

fn campaign<'a>(validator: &'a NativeValidator, tests: &'a [TestCase], depth: u64) -> Campaign<'a> {
    Campaign {
        validator,
        module: "CONSOLE",
        observation: &[],
        classify: &normal,
        tickets: None,
        tests,
        budget: ExecutionBudget {
            time: NO_CLOCK,
            max_simplification_iterations: 10_000,
            max_depth: Some(depth),
            max_breadth: None,
        },
    }
}

const TICK: &str = "CONSOLE.tick";
const EMIT: &str = "CONSOLE.emit";
const HALT: &str = "CONSOLE.halt";
const STALL: &str = "CONSOLE.stall";
const IDLE: &str = "CONSOLE.idle";

/// An end at `done` is a crash; every other end is normal.
fn done_crashes(end: &Pattern) -> ExecutionTerminalKind {
    if k_rust::kore::printer::Printer::compact()
        .print_pattern(end)
        .contains("Lbldone")
    {
        ExecutionTerminalKind::SemanticCrash
    } else {
        ExecutionTerminalKind::Normal
    }
}

/// The point class `clock`: `<n>` before each tick.
fn clock(stutter: Stutter) -> PointClass {
    PointClass {
        name: "clock".into(),
        before: BTreeSet::from([TICK.to_owned()]),
        after: BTreeSet::new(),
        cells: vec!["n".into()],
        stutter,
    }
}

/// The point class `emitted`: after each emit, with no content.
fn emitted() -> PointClass {
    PointClass {
        name: "emitted".into(),
        before: BTreeSet::new(),
        after: BTreeSet::from([EMIT.to_owned()]),
        cells: Vec::new(),
        stutter: Stutter::Collapse,
    }
}

/// The point class `stalled`: `<phase>` before each stall, counted.
fn stalled() -> PointClass {
    PointClass {
        name: "stalled".into(),
        before: BTreeSet::from([STALL.to_owned()]),
        after: BTreeSet::new(),
        cells: vec!["phase".into()],
        stutter: Stutter::Count,
    }
}

/// The point class `control`: `<k>` before each tick.
fn control() -> PointClass {
    PointClass {
        name: "control".into(),
        before: BTreeSet::from([TICK.to_owned()]),
        after: BTreeSet::new(),
        cells: vec!["k".into()],
        stutter: Stutter::Collapse,
    }
}

/// The log `out`, read at the events of `at`.
fn out(at: &str) -> Log {
    out_at(&[at])
}

/// The log `out`, read at the events of each class of `at` and where the path ends.
fn out_at(at: &[&str]) -> Log {
    Log {
        name: "out".into(),
        cell: "out".into(),
        at: at.iter().map(|class| (*class).into()).collect(),
    }
}

fn observe(points: Vec<PointClass>, logs: Vec<Log>) -> RunOptions {
    RunOptions {
        observe: Observe::new(points, logs).unwrap(),
        ..RunOptions::default()
    }
}

/// The reference to the only Int token `token` of rule `rule` whose operation also reads the
/// variable `beside` (`N +Int 1` beside `N`, not `P +Int 1`), or of the rule anywhere without it.
fn token(baseline: &Baseline, rule: &str, token: &str, beside: Option<&str>) -> TermRef {
    fn walk(b: &Baseline, at: &TermRef, token: &str, out: &mut Vec<TermRef>) {
        let Some(term) = b.term(at) else {
            return;
        };
        if matches!(term.unannotated(), Term::Token { token: t, .. } if t == token) {
            out.push(at.clone());
        }
        for index in 0.. {
            let mut path = at.path.0.clone();
            path.push(index);
            let child = TermRef::new(at.sentence.clone(), path);
            if b.term(&child).is_none() {
                break;
            }
            walk(b, &child, token, out);
        }
    }
    let sentence = support::rule(baseline, rule);
    let mut found = Vec::new();
    for part in 0..3 {
        walk(
            baseline,
            &TermRef::new(sentence.clone(), [part]),
            token,
            &mut found,
        );
    }
    // A variable operand is read through its sort cast (`#SemanticCastToInt(N)`).
    fn reads(term: &Term, variable: &str) -> bool {
        match term.unannotated() {
            Term::Variable { name, .. } => name == variable,
            Term::Apply { arguments, .. } => arguments.iter().any(|a| reads(a, variable)),
            _ => false,
        }
    }
    found.retain(|at| {
        beside.is_none_or(|beside| {
            let parent = TermRef::new(at.sentence.clone(), &at.path.0[..at.path.0.len() - 1]);
            baseline
                .term(&parent)
                .is_some_and(|operation| reads(operation, beside))
        })
    });
    let [at] = found
        .try_into()
        .unwrap_or_else(|found: Vec<_>| panic!("{rule}: {} tokens {token}", found.len()));
    at
}

/// The one-candidate generation of `patch` at the site `site` of the rule labelled `label`.
fn generation<'b>(
    baseline: &'b Baseline,
    label: &str,
    (site, patch): (TermRef, Patch),
) -> CandidateGeneration<'b> {
    let discovery = derive_sites(
        baseline,
        "site",
        &[
            SiteSelector::RuleLabel(label.into()),
            SiteSelector::Path(site.path.0.clone()),
        ],
    )
    .unwrap();
    let generation = select(&discovery, SelectionPolicy::Each, 1)
        .unwrap()
        .fold("observe", |_| patch.clone())
        .unwrap();
    assert_eq!(
        generation.candidates().len(),
        1,
        "{:?}",
        generation.dispositions()
    );
    generation
}

/// The Int token `from` of rule `rule` becomes `to` (the one beside `N` in `tick`).
fn replaced<'b>(
    baseline: &'b Baseline,
    rule: &str,
    from: &str,
    to: &str,
) -> CandidateGeneration<'b> {
    let at = token(baseline, rule, from, (rule == TICK).then_some("N"));
    let patch = Patch::new(vec![Edit::ReplaceTerm {
        expected: baseline.term(&at).unwrap().clone(),
        at: at.clone(),
        replacement: Term::Token {
            token: to.into(),
            sort: Sort::new("Int"),
        },
    }])
    .unwrap();
    generation(baseline, rule, (at, patch))
}

/// `done` is no constructor: a rule `done => run [anywhere]` is inserted at the module's end, so
/// the compiled mutant declares `Lbldone` without `constructor` where the baseline declares a
/// constructor. No run of `run` reaches `done`. The site is halt's, whose right-hand side is it.
fn done_anywhere(baseline: &Baseline) -> CandidateGeneration<'_> {
    fn find<'t>(term: &'t Term, label: &str) -> Option<&'t Term> {
        match term.unannotated() {
            Term::Apply {
                label: head,
                arguments,
            } => (head.name == label)
                .then_some(term)
                .or_else(|| arguments.iter().find_map(|argument| find(argument, label))),
            Term::Rewrite { left, right } => find(left, label).or_else(|| find(right, label)),
            _ => None,
        }
    }
    let halt = support::rule(baseline, HALT);
    let Some(Sentence::Rule { body, .. }) = baseline.sentence(&halt) else {
        panic!("halt is a rule");
    };
    let done = find(body, "done").expect("halt rewrites to done").clone();
    let run = find(body, "run").expect("halt rewrites run").clone();
    let truth = || Term::Token {
        token: "true".into(),
        sort: Sort::new("Bool"),
    };
    // `anywhere` takes no value, as `function` does: the value `show`'s production gives it.
    let (_, show) = baseline
        .authored_sentences()
        .find(|(_, sentence)| sentence.attributes().has(AttributeKey::Function))
        .expect("show's production");
    let mut attributes = Attributes::default();
    attributes.set(
        AttributeKey::Anywhere,
        show.attributes()
            .value(AttributeKey::Function)
            .unwrap()
            .clone(),
    );
    let patch = Patch::new(vec![Edit::InsertSentence {
        position: InsertPosition::ModuleEnd("CONSOLE".into()),
        ordinal: 0,
        sentence: Sentence::Rule {
            body: Term::Rewrite {
                left: Box::new(done),
                right: Box::new(run),
            },
            requires: truth(),
            ensures: truth(),
            attributes,
        },
    }])
    .unwrap();
    generation(baseline, HALT, (TermRef::new(halt, [0]), patch))
}

/// tick is deleted.
fn tick_deleted(baseline: &Baseline) -> CandidateGeneration<'_> {
    let tick = support::rule(baseline, TICK);
    let patch = Patch::new(vec![Edit::DeleteSentence { at: tick.clone() }]).unwrap();
    generation(baseline, TICK, (TermRef::new(tick, [0]), patch))
}

fn run(
    campaign: &Campaign<'_>,
    generation: &CandidateGeneration<'_>,
    run: RunOptions,
) -> CampaignRun {
    run_campaign_with(
        campaign,
        generation,
        &CampaignOptions {
            schedule: ScheduleMode::Full,
            selection: Sel::None,
            share_evidence: true,
            run,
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

fn position(channel: &str, index: usize, at_end: bool) -> Option<Position> {
    Some(Position {
        channel: channel.into(),
        index,
        at_end,
        outside: None,
    })
}

/// tick's count step 1 becomes 2: before each tick the count is 0, 2, 4, ... where the
/// baseline's is 0, 1, 2, ..., so the mutant is killed at the clock's element 1, within the
/// baseline's prefix (16 ticks before its depth bound); the prefix program's end slot compares
/// nothing. The baseline's record is the prefix it explored.
#[test]
fn a_faster_tick_is_killed_at_element_one_of_a_prefix_program() {
    on_a_big_stack(|| {
        let validator = validator();
        let tests = [test("console")];
        let campaign = campaign(&validator, &tests, DEPTH);
        let generation = replaced(validator.baseline(), TICK, "1", "2");
        let run = run(
            &campaign,
            &generation,
            observe(vec![clock(Stutter::Collapse)], Vec::new()),
        );
        let Some(Observation::Recorded(record)) = &run.baseline[0].notes.observation else {
            panic!("the baseline records its channels");
        };
        assert!(record.prefix);
        assert_eq!(record.channels[0].elements.len(), 16);
        assert!(matches!(record.channels[0].end, ChannelEnd::Open(_)));
        assert_eq!(run.mutants[0].report.status, MutantStatus::Killed);
        assert_eq!(
            run.mutants[0].plan.tests[0].run,
            TestRun::Compared(vec![OracleOutcome::Agree, OracleOutcome::Distinguish])
        );
        assert_eq!(verdict(&run).position, position("clock", 1, false));
    });
}

/// tick's count step 1 becomes 0: the count never moves, while the phase still runs and the
/// mutant emits a 0 where the baseline emits 2.
/// - Under `collapse` the clock channel goes silent after its first element (every later
///   content equals it), so nothing distinguishes it within the bound: `unknown`.
/// - Under `count` each tick is an element, and element 1 is 0 against 1: killed.
/// - With the out log, the mutant's first item 0 differs from the baseline's 2: killed by the
///   log, but only where the baseline emits within its prefix; under a depth bound of 2 the
///   baseline emits nothing, the log agrees up to its horizon 0, and the silent clock leaves the
///   mutant `unknown`.
#[test]
fn an_idle_mutant_is_unknown_under_collapse_and_killed_under_count_or_by_the_log() {
    on_a_big_stack(|| {
        let validator = validator();
        let tests = [test("console")];
        let generation = replaced(validator.baseline(), TICK, "1", "0");
        let long = campaign(&validator, &tests, DEPTH);
        let collapsed = run(
            &long,
            &generation,
            observe(vec![clock(Stutter::Collapse)], Vec::new()),
        );
        assert_eq!(collapsed.mutants[0].report.status, MutantStatus::Unknown);
        assert_eq!(verdict(&collapsed).outcome, OracleOutcome::Unknown);
        let counted = run(
            &long,
            &generation,
            observe(vec![clock(Stutter::Count)], Vec::new()),
        );
        assert_eq!(counted.mutants[0].report.status, MutantStatus::Killed);
        assert_eq!(verdict(&counted).position, position("clock", 1, false));
        let logged = observe(vec![clock(Stutter::Collapse)], vec![out("clock")]);
        let by_log = run(&long, &generation, logged);
        assert_eq!(by_log.mutants[0].report.status, MutantStatus::Killed);
        assert_eq!(verdict(&by_log).position, position("out", 0, false));
        let short = campaign(&validator, &tests, 2);
        let unseen = run(&short, &generation, logged);
        assert_eq!(unseen.mutants[0].report.status, MutantStatus::Unknown);
        let unseen = verdict(&unseen);
        assert_eq!(unseen.outcome, OracleOutcome::Unknown);
        assert!(unseen.cause.unwrap().contains("clock"));
    });
}

/// halt's bound becomes 2: the mutant ends (`done`, a clean ground stuck end) where the
/// baseline's clock has its element 3, so END distinguishes against that content element.
#[test]
fn a_mutant_that_ends_early_is_killed_by_its_end() {
    on_a_big_stack(|| {
        let validator = validator();
        let tests = [test("console")];
        let campaign = campaign(&validator, &tests, DEPTH);
        let generation = replaced(validator.baseline(), "CONSOLE.halt", "1000000", "2");
        let run = run(
            &campaign,
            &generation,
            observe(vec![clock(Stutter::Collapse)], Vec::new()),
        );
        assert_eq!(run.mutants[0].report.status, MutantStatus::Killed);
        assert_eq!(verdict(&run).position, position("clock", 3, true));
    });
}

/// stall's bound becomes 2: after the clock's elements 0, 1 and 2, which agree, the mutant
/// runs on without another tick and never ends. No finite prefix of its observation differs
/// from the baseline's, so it is `unknown` under either stuttering mode: a bound never kills.
#[test]
fn silent_divergence_after_agreement_is_unknown() {
    on_a_big_stack(|| {
        let validator = validator();
        let tests = [test("console")];
        let campaign = campaign(&validator, &tests, DEPTH);
        let generation = replaced(validator.baseline(), "CONSOLE.stall", "1000000", "2");
        for stutter in [Stutter::Collapse, Stutter::Count] {
            let run = run(
                &campaign,
                &generation,
                observe(vec![clock(stutter)], Vec::new()),
            );
            assert_eq!(
                run.mutants[0].report.status,
                MutantStatus::Unknown,
                "{stutter:?}"
            );
            assert_eq!(verdict(&run).outcome, OracleOutcome::Unknown, "{stutter:?}");
        }
    });
}

/// idle's -1000 becomes 3: after its third tick the mutant's count is 3, where `idle` sets the
/// phase to 7 and then rewrites 7 to 7. Its path returns at depth 6 to its state at depth 5 with
/// nothing new observed, so it runs forever and its clock never has another element; a run to the
/// bound alone could only say `unknown`, as for a silent divergence. The baseline's clock has its
/// element 3 within its prefix, a decided difference: killed at clock 3 under either stuttering
/// mode. A declaration of the out log alone, read where the path ends, is decided alike: the
/// return reads the log once more, its one item 2 agrees, and the baseline's item 1 is a decided
/// difference. With room for one state only the state at depth 4 is kept, the return to depth 5
/// is past the room, no cycle is claimed, and the mutant is `unknown`.
#[test]
fn an_idle_forever_mutant_is_killed_by_its_return_where_the_baseline_still_emits() {
    on_a_big_stack(|| {
        let validator = validator();
        let tests = [test("console")];
        let campaign = campaign(&validator, &tests, DEPTH);
        let generation = replaced(validator.baseline(), IDLE, "-1000", "3");
        for stutter in [Stutter::Collapse, Stutter::Count] {
            let run = run(
                &campaign,
                &generation,
                observe(vec![clock(stutter)], Vec::new()),
            );
            assert_eq!(
                run.mutants[0].report.status,
                MutantStatus::Killed,
                "{stutter:?}"
            );
            let verdict = verdict(&run);
            assert_eq!(verdict.position, position("clock", 3, false), "{stutter:?}");
            assert_eq!(verdict.cycle, Some((5, 6)), "{stutter:?}");
        }
        let logged = run(
            &campaign,
            &generation,
            observe(Vec::new(), vec![out_at(&[])]),
        );
        assert_eq!(logged.mutants[0].report.status, MutantStatus::Killed);
        assert_eq!(verdict(&logged).position, position("out", 1, false));
        let roomless = RunOptions {
            observe: Observe::new(vec![clock(Stutter::Collapse)], Vec::new())
                .unwrap()
                .with_cycle_states(1),
            ..RunOptions::default()
        };
        let run = run(&campaign, &generation, roomless);
        assert_eq!(run.mutants[0].report.status, MutantStatus::Unknown);
        let verdict = verdict(&run);
        assert_eq!(verdict.outcome, OracleOutcome::Unknown);
        assert_eq!(verdict.cycle, None);
    });
}

/// From -1003 the baseline's count reaches -1000 after three ticks and idles there: its path
/// returns at depth 6 to its state at depth 5 with nothing new observed, so its clock is complete
/// and silent after -1003, -1002 and -1001, though its run goes on to its depth bound as without
/// the probe, a prefix program.
/// - emit's phase reset 0 becomes 1: the mutant ticks at the same counts, idles alike and returns
///   too, so it agrees on everything and survives with no horizon.
/// - idle's -1000 becomes 3: the mutant ticks on, and its clock's element 3 against the
///   baseline's silence is a decided difference.
#[test]
fn a_baseline_that_returns_closes_its_channels_complete_and_silent() {
    on_a_big_stack(|| {
        let validator = validator();
        let tests = [test_from("idle", -1003, CrashPolicy::Reject)];
        let campaign = campaign(&validator, &tests, DEPTH);
        let options = observe(vec![clock(Stutter::Collapse)], Vec::new());
        let alike = run(
            &campaign,
            &replaced(validator.baseline(), EMIT, "0", "1"),
            options,
        );
        let Some(Observation::Recorded(record)) = &alike.baseline[0].notes.observation else {
            panic!("the baseline records its channels");
        };
        assert!(record.prefix);
        assert_eq!(record.channels[0].elements.len(), 3);
        assert_eq!(
            record.channels[0].end,
            ChannelEnd::Closed(kink_campaign::Closure::Cycle)
        );
        assert_eq!(alike.mutants[0].report.status, MutantStatus::Survived);
        let agreed = verdict(&alike);
        assert_eq!(agreed.outcome, OracleOutcome::Agree);
        assert!(agreed.horizon.is_empty());
        assert_eq!(agreed.cycle, Some((5, 6)));
        let onwards = run(
            &campaign,
            &replaced(validator.baseline(), IDLE, "-1000", "3"),
            options,
        );
        assert_eq!(onwards.mutants[0].report.status, MutantStatus::Killed);
        assert_eq!(verdict(&onwards).position, position("clock", 3, false));
    });
}

/// tick is deleted: the point class names no rewrite rule of the mutant, so the mutant is not
/// admitted (`point-unresolved`) before any test runs; no kill rests on an edit of a label.
#[test]
fn a_mutant_without_a_point_rule_is_not_admitted() {
    on_a_big_stack(|| {
        let validator = validator();
        let tests = [test("console")];
        let campaign = campaign(&validator, &tests, DEPTH);
        let generation = tick_deleted(validator.baseline());
        let run = run(
            &campaign,
            &generation,
            observe(vec![clock(Stutter::Collapse)], Vec::new()),
        );
        let mutant = &run.mutants[0];
        assert_eq!(
            mutant.plan.mutant_failure,
            Some(MutantScopeFailure::PointUnresolved)
        );
        assert_eq!(mutant.report.status, MutantStatus::NotAdmitted);
        assert!(mutant.plan.tests.is_empty());
    });
}

/// The baseline's third item `show(6)` is no value (`show` has a value only below 5), so its
/// log opens there, at horizon 2. tick's count step 2 makes the mutant's first item 4 against
/// the baseline's 2: a decided difference before the undecided element still kills. tick's count
/// step 3 makes the mutant's own first item `show(6)`, no value: its log opens at 0, before any
/// difference, and the mutant is `unknown`.
#[test]
fn an_undecided_element_opens_the_channel_while_an_earlier_difference_still_kills() {
    on_a_big_stack(|| {
        let validator = validator();
        let tests = [test("console")];
        let campaign = campaign(&validator, &tests, DEPTH);
        let options = observe(vec![emitted()], vec![out("emitted")]);
        let faster = replaced(validator.baseline(), TICK, "1", "2");
        let killed = run(&campaign, &faster, options);
        let Some(Observation::Recorded(record)) = &killed.baseline[0].notes.observation else {
            panic!("the baseline records its channels");
        };
        assert_eq!(record.channels[1].horizon(), Some(2));
        assert_eq!(killed.mutants[0].report.status, MutantStatus::Killed);
        assert_eq!(verdict(&killed).position, position("out", 0, false));
        let residue = replaced(validator.baseline(), TICK, "1", "3");
        let unknown = run(&campaign, &residue, options);
        assert_eq!(unknown.mutants[0].report.status, MutantStatus::Unknown);
        let cause = verdict(&unknown).cause.unwrap();
        assert!(cause.contains("out"), "{cause}");
    });
}

/// jump's -1 becomes 1: at the second tick both tick and jump apply, so the mutant's run splits
/// there (kink-campaign `observation`, "Several paths"). Its tick path agrees with the baseline's
/// one path, and its jump path's clock prefix [0, 101] is no prefix of the baseline, which is
/// explored to its horizon of 16 on its one path: the mutant's prefix is outside the baseline's
/// set at clock index 1, and the mutant is killed there. A branch where the baseline is not
/// explored to the index stays unknown (`several_paths::incomplete_exploration_stays_unknown`).
#[test]
fn a_branching_mutants_path_outside_the_baseline_set_kills() {
    on_a_big_stack(|| {
        let validator = validator();
        let tests = [test("console")];
        let campaign = campaign(&validator, &tests, DEPTH);
        let generation = replaced(validator.baseline(), "CONSOLE.jump", "-1", "1");
        let run = run(
            &campaign,
            &generation,
            observe(vec![clock(Stutter::Count)], Vec::new()),
        );
        assert_eq!(run.mutants[0].report.status, MutantStatus::Killed);
        let verdict = verdict(&run);
        assert_eq!(verdict.outcome, OracleOutcome::Distinguish);
        assert_eq!(
            verdict.position,
            Some(Position {
                channel: "clock".into(),
                index: 1,
                at_end: false,
                outside: Some(kink_campaign::Outside::Mutant),
            })
        );
    });
}

/// tick's count step 2 under a mutant work budget: with room for the run up to the mutant's
/// first difference (element 1, its second tick), where the probe ends the request, the mutant
/// is killed there; with less the budget ends the run first, and a bound never kills. FB45-KINK:
/// the budget counts polls, where it counted states (8 then had room, 1 had none), and the probe
/// ends the request at the difference, so the run's own count is the least bound with room: every
/// bound below it cuts the run before the difference.
#[test]
fn a_work_bound_mutant_is_killed_on_its_explored_prefix() {
    on_a_big_stack(|| {
        let validator = validator();
        let tests = [test("console")];
        let campaign = campaign(&validator, &tests, DEPTH);
        let generation = replaced(validator.baseline(), TICK, "1", "2");
        let budget = |floor| RunOptions {
            work: WorkBudget::Calibrated { factor: 0, floor },
            ..observe(vec![clock(Stutter::Collapse)], Vec::new())
        };
        let unbounded = run(
            &campaign,
            &generation,
            observe(vec![clock(Stutter::Collapse)], Vec::new()),
        );
        let polls = unbounded.mutants[0].evidence[0].notes.polls.unwrap();
        let cut = |run: &kink_campaign::CampaignRun| run.mutants[0].evidence[0].notes.poll_bound;
        let killed = run(&campaign, &generation, budget(polls));
        assert!(!cut(&killed));
        assert_eq!(killed.mutants[0].report.status, MutantStatus::Killed);
        assert_eq!(verdict(&killed).position, position("clock", 1, false));
        for floor in [1, polls / 2, polls - 1] {
            let bounded = run(&campaign, &generation, budget(floor));
            assert!(cut(&bounded), "{floor} of {polls}");
            assert_eq!(
                bounded.mutants[0].report.status,
                MutantStatus::Unknown,
                "{floor} of {polls}"
            );
        }
    });
}

/// Without a declaration nothing moves: the console never ends, so its baseline has no end to
/// compare and the campaign is refused as it was before observations existed; the run options'
/// record names no `observe`.
#[test]
fn without_a_declaration_the_console_is_refused_as_before() {
    on_a_big_stack(|| {
        assert!(RunOptions::default().value().get("observe").is_none());
        let validator = validator();
        let tests = [test("console")];
        let campaign = campaign(&validator, &tests, DEPTH);
        let generation = replaced(validator.baseline(), TICK, "1", "2");
        let refused = run_campaign_with(
            &campaign,
            &generation,
            &CampaignOptions {
                schedule: ScheduleMode::Full,
                selection: Sel::None,
                share_evidence: true,
                run: RunOptions::default(),
                compile_workers: 1,
            },
        )
        .unwrap_err();
        assert_eq!(refused.kind(), CampaignFailureKind::BaselineOracleFailed);
        let observed = observe(vec![clock(Stutter::Collapse)], Vec::new());
        assert!(observed.value().get("observe").is_some());
    });
}

/// The campaign's refusal of its baseline.
fn refusal(
    campaign: &Campaign<'_>,
    generation: &CandidateGeneration<'_>,
    run: RunOptions,
) -> kink_campaign::CampaignFailure {
    run_campaign_with(
        campaign,
        generation,
        &CampaignOptions {
            schedule: ScheduleMode::Full,
            selection: Sel::None,
            share_evidence: true,
            run,
            compile_workers: 1,
        },
    )
    .map(|_| ())
    .unwrap_err()
}

/// Eight steps are four ticks and two emits: the out log, read only where the path ends, holds
/// 2 and 4 at the baseline's depth bound, its horizon. A log item the last step appended, read
/// where the mutant's path ended (its own depth bound, so its end is not determined), that differs
/// from the baseline's at the index is a decided difference on a settled leaf, never an
/// agreement up to the horizon:
/// - emit's phase reset 0 becomes 1: the mutant's items are 2, 3, 4, so its item 1, the
///   baseline's last recorded one, is 3 against 4;
/// - tick's count step 1 becomes 2: its first item is 4 against 2.
#[test]
fn a_log_item_read_where_a_bounded_path_ended_is_killed() {
    on_a_big_stack(|| {
        let validator = validator();
        let tests = [test("console")];
        let campaign = campaign(&validator, &tests, 8);
        let logged = observe(Vec::new(), vec![out_at(&[])]);
        let late = replaced(validator.baseline(), EMIT, "0", "1");
        let killed = run(&campaign, &late, logged);
        let Some(Observation::Recorded(record)) = &killed.baseline[0].notes.observation else {
            panic!("the baseline records its channels");
        };
        assert!(record.prefix);
        assert_eq!(record.channels[0].horizon(), Some(2));
        assert_eq!(killed.mutants[0].report.status, MutantStatus::Killed);
        assert_eq!(verdict(&killed).position, position("out", 1, true));
        let faster = replaced(validator.baseline(), TICK, "1", "2");
        let killed = run(&campaign, &faster, logged);
        assert_eq!(killed.mutants[0].report.status, MutantStatus::Killed);
        assert_eq!(verdict(&killed).position, position("out", 0, true));
    });
}

/// Two steps are two ticks: the out log, read where the path ends, is empty at the baseline's
/// depth bound, so its only channel's horizon is 0. A mutant that agrees with it agrees on
/// nothing: `unknown`, naming the empty horizon, never `survived`.
#[test]
fn a_prefix_that_observed_nothing_leaves_its_mutant_unknown() {
    on_a_big_stack(|| {
        let validator = validator();
        let tests = [test("console")];
        let campaign = campaign(&validator, &tests, 2);
        let generation = replaced(validator.baseline(), TICK, "1", "2");
        let run = run(
            &campaign,
            &generation,
            observe(Vec::new(), vec![out_at(&[])]),
        );
        assert_eq!(run.mutants[0].report.status, MutantStatus::Unknown);
        let verdict = verdict(&run);
        assert_eq!(verdict.outcome, OracleOutcome::Unknown);
        assert!(verdict.cause.unwrap().contains("horizon is 0"));
    });
}

/// emit's phase reset 0 becomes 1: the mutant emits every second step where the baseline emits
/// every third. Counting emits with no content, the baseline's prefix has 8; the mutant's ninth
/// emit reaches that horizon, its probe ends the request (`Done`), and it survives with the
/// horizon 8: no difference within what the baseline observed.
#[test]
fn a_mutant_that_agrees_up_to_the_horizon_survives_with_it() {
    on_a_big_stack(|| {
        let validator = validator();
        let tests = [test("console")];
        let campaign = campaign(&validator, &tests, DEPTH);
        let generation = replaced(validator.baseline(), EMIT, "0", "1");
        let counted = PointClass {
            stutter: Stutter::Count,
            ..emitted()
        };
        let run = run(&campaign, &generation, observe(vec![counted], Vec::new()));
        assert_eq!(run.mutants[0].report.status, MutantStatus::Survived);
        assert_eq!(
            run.mutants[0].plan.tests[0].run,
            TestRun::Compared(vec![OracleOutcome::Agree, OracleOutcome::Agree])
        );
        let verdict = verdict(&run);
        assert_eq!(verdict.outcome, OracleOutcome::Agree);
        assert_eq!(
            verdict.horizon,
            std::collections::BTreeMap::from([(
                "emitted".to_owned(),
                kink_campaign::Horizon {
                    elements: 8,
                    opening: kink_campaign::Opening::Bound,
                }
            )])
        );
    });
}

/// From a count of 1000001 the baseline halts at once (`done`, a clean ground end), closing
/// every channel with END before any element. halt's bound 1000000 becomes 999999: the mutant
/// halts alike, every channel agrees to its end, and it survives with no horizon. It becomes
/// 1000001: the mutant stalls instead, and its first stall's content is distinguished from the
/// baseline's END.
#[test]
fn a_baseline_that_ends_closes_its_channels_with_end() {
    on_a_big_stack(|| {
        let validator = validator();
        let tests = [test_from("halted", 1_000_001, CrashPolicy::Reject)];
        let campaign = campaign(&validator, &tests, DEPTH);
        let options = observe(vec![clock(Stutter::Collapse), stalled()], Vec::new());
        let alike = replaced(validator.baseline(), HALT, "1000000", "999999");
        let survived = run(&campaign, &alike, options);
        let Some(Observation::Recorded(record)) = &survived.baseline[0].notes.observation else {
            panic!("the baseline records its channels");
        };
        assert!(!record.prefix);
        for channel in &record.channels {
            assert!(channel.elements.is_empty());
            assert_eq!(channel.end, ChannelEnd::Closed(kink_campaign::Closure::End));
        }
        assert_eq!(survived.mutants[0].report.status, MutantStatus::Survived);
        let agreed = verdict(&survived);
        assert_eq!(agreed.outcome, OracleOutcome::Agree);
        assert!(agreed.horizon.is_empty());
        let stalling = replaced(validator.baseline(), HALT, "1000000", "1000001");
        let killed = run(&campaign, &stalling, options);
        assert_eq!(killed.mutants[0].report.status, MutantStatus::Killed);
        assert_eq!(verdict(&killed).position, position("stalled", 0, false));
    });
}

/// `done` is no constructor on the mutant: an inserted `anywhere` rule heads it, so the mutant
/// declares the symbol `Lbldone`, which the `<k>` cell reaches through `KItem`, otherwise than
/// the baseline. A content that reads `<k>` would be read with the baseline's declarations, so
/// the mutant is not admitted (`observation-incompatible`) before any test runs.
#[test]
fn a_mutant_declaring_a_read_constructor_otherwise_is_not_admitted() {
    on_a_big_stack(|| {
        let validator = validator();
        let tests = [test("console")];
        let campaign = campaign(&validator, &tests, DEPTH);
        let generation = done_anywhere(validator.baseline());
        let refused = run(&campaign, &generation, observe(vec![control()], Vec::new()));
        let mutant = &refused.mutants[0];
        assert_eq!(
            mutant.plan.mutant_failure,
            Some(MutantScopeFailure::ObservationIncompatible)
        );
        assert_eq!(mutant.report.status, MutantStatus::NotAdmitted);
        assert!(mutant.plan.tests.is_empty());
    });
}

/// From a count of -50 the run has two paths at once: `fall` ends at `done`, which this
/// campaign classifies as a crash, and `tick` runs on to the depth bound. The baseline is a
/// prefix program, whose end sides admission does not read, but its crashing path still meets
/// the slot's crash policy: a slot that rejects a crash refuses the baseline, and one that
/// compares crashes admits it.
#[test]
fn a_prefix_program_with_a_crashing_path_meets_the_crash_policy() {
    on_a_big_stack(|| {
        let validator = validator();
        let generation = replaced(validator.baseline(), TICK, "1", "2");
        let options = observe(vec![clock(Stutter::Collapse)], Vec::new());
        let rejecting = [test_from("fall", -50, CrashPolicy::Reject)];
        let rejected = Campaign {
            classify: &done_crashes,
            tickets: None,
            ..campaign(&validator, &rejecting, DEPTH)
        };
        let refused = refusal(&rejected, &generation, options);
        assert_eq!(refused.kind(), CampaignFailureKind::BaselineOracleFailed);
        let comparing = [test_from("fall", -50, CrashPolicy::CompareIdentity)];
        let compared = Campaign {
            classify: &done_crashes,
            tickets: None,
            ..campaign(&validator, &comparing, DEPTH)
        };
        let admitted = run(&compared, &generation, options);
        let Some(Observation::Recorded(record)) = &admitted.baseline[0].notes.observation else {
            panic!("the baseline records its channels");
        };
        assert!(record.prefix && record.crashed);
    });
}

/// From a count of -22 the first emit appends -20, which `rewrite` then replaces by 0: the
/// out log, read after each emit, holds 0 where it held -20, so its cell did not only grow by
/// appending. Its channel is no concatenation of appended items, and the baseline's campaign
/// is refused (`log-not-appended`).
#[test]
fn a_baseline_log_that_is_rewritten_refuses_the_campaign() {
    on_a_big_stack(|| {
        let validator = validator();
        let tests = [test_from("rewritten", -22, CrashPolicy::Reject)];
        let campaign = campaign(&validator, &tests, DEPTH);
        let generation = replaced(validator.baseline(), TICK, "1", "2");
        let refused = refusal(
            &campaign,
            &generation,
            observe(vec![emitted()], vec![out("emitted")]),
        );
        assert_eq!(refused.kind(), CampaignFailureKind::BaselineOracleFailed);
        let message = refused.to_string();
        assert!(message.contains("log-not-appended"), "{message}");
    });
}

/// From `<phase> f(h(0)) </phase>` and `<out> ListItem(h(0)) </out>` the baseline runs as from a
/// count of 0 with the log's first item 1: eight steps hold 1, 2 and 4, read where the path ends.
/// h's step 1 becomes 20: the mutant's initial configuration holds `f(20)`, which `fundef` equates
/// with `20 /Int 0`, a division by zero that has no instance, so k-rust refutes the
/// configuration's own definedness facts and gives one `Vacuous` leaf, whose state is the
/// configuration with no `\bottom` added and its log's item 20. The probe is told that the path ended there and reads 20 against the baseline's
/// 1, but no model of the mutant has an instance of that state, so no path of it reads that log.
/// The mutant has no start (the runner's `no_start`):
/// an end undefined after 0 steps, which closes the log by UNDEF at 0.
/// The baseline's item 1 there distinguishes, and the 20 read at the vacuous leaf is no element:
/// the mutant is killed by its missing start, never by what its vacuous leaf holds.
#[test]
fn a_vacuous_leaf_kills_nothing_by_what_it_holds() {
    on_a_big_stack(|| {
        let validator = validator();
        let tests = [TestCase {
            start_readings: Vec::new(),
            id: "vacuous".into(),
            initial_state: console_holding(
                r#"Lblf{}(Lblh{}(\dv{SortInt{}}("0")))"#,
                r#"LblListItem{}(inj{SortInt{}, SortKItem{}}(Lblh{}(\dv{SortInt{}}("0"))))"#,
            ),
            oracles: vec![
                OracleDeclaration::new(
                    CrashPolicy::Reject,
                    Projection::State(StateProjection::WholeTerm),
                )
                .unwrap(),
            ],
        }];
        let campaign = campaign(&validator, &tests, 8);
        let generation = replaced(validator.baseline(), "CONSOLE.h", "1", "20");
        let run = run(
            &campaign,
            &generation,
            observe(Vec::new(), vec![out_at(&[])]),
        );
        let Some(Observation::Recorded(record)) = &run.baseline[0].notes.observation else {
            panic!("the baseline records its channels");
        };
        assert!(record.prefix);
        assert_eq!(record.channels[0].horizon(), Some(3));
        let verdict = verdict(&run);
        assert_eq!(verdict.outcome, OracleOutcome::Distinguish, "{verdict:?}");
        assert_eq!(verdict.position, position("out", 0, true), "{verdict:?}");
        assert_eq!(verdict.element, Some(Element::Undefined), "{verdict:?}");
        assert_eq!(run.mutants[0].report.status, MutantStatus::Killed);
    });
}

/// Twenty-four steps from a count of 0 append 2, 4 and `show(6)`, ...: `show` is total, so its
/// irreducible application owes no definedness, and the baseline's leaf state, though it holds
/// it, is shown to exist and is real. The out log, read where the path ends, keeps 2 and 4 and
/// opens at `show(6)`, which is no value: its element is undecided, not its state.
#[test]
fn a_total_residue_leaves_its_state_real_and_its_element_undecided() {
    on_a_big_stack(|| {
        let validator = validator();
        let tests = [test("console")];
        let campaign = campaign(&validator, &tests, DEPTH);
        let generation = replaced(validator.baseline(), TICK, "1", "2");
        let run = run(
            &campaign,
            &generation,
            observe(Vec::new(), vec![out_at(&[])]),
        );
        let Some(Observation::Recorded(record)) = &run.baseline[0].notes.observation else {
            panic!("the baseline records its channels");
        };
        assert_eq!(record.channels[0].horizon(), Some(2));
        let ChannelEnd::Open(opened) = &record.channels[0].end else {
            panic!("the log opens at the residue");
        };
        assert_eq!(
            opened.opening,
            kink_campaign::Opening::UndecidedElement,
            "{opened:?}"
        );
        assert!(!opened.reason.contains("not settled"), "{opened:?}");
    });
}

/// A front end's functions of an observer for the `clock` class: an event only where the count
/// is even (the filter), whose content is the count halved, as the function gives it, with its
/// value. Its identity names them.
struct Halved;

impl ObservationFunctions for Halved {
    fn cells(&self) -> &[Vec<String>] {
        &[]
    }

    fn filtered(&self, _: usize) -> bool {
        true
    }

    fn with_evaluator(
        &self,
        body: &mut dyn FnMut(&mut dyn ObservationEvaluator),
    ) -> Result<(), String> {
        body(&mut Halved);
        Ok(())
    }
}

/// The count `<n>` of `state`, where it is a literal.
fn count_of(state: &ProbeState<'_>) -> Result<i64, String> {
    fn find(pattern: &Pattern) -> Option<i64> {
        match pattern {
            Pattern::Application { symbol, arguments } if symbol.name == "Lbl'-LT-'n'-GT-'" => {
                match arguments.as_slice() {
                    [Pattern::DomainValue { value, .. }] => value.as_utf8().ok()?.parse().ok(),
                    _ => None,
                }
            }
            Pattern::Application { arguments, .. } => arguments.iter().find_map(find),
            _ => None,
        }
    }
    find(&state.configuration()).ok_or_else(|| "the count is no literal".to_owned())
}

impl ObservationEvaluator for Halved {
    fn holds(&mut self, _: usize, state: &ProbeState<'_>) -> Option<Result<bool, String>> {
        Some(count_of(state).map(|n| n % 2 == 0))
    }

    fn content(
        &mut self,
        _: usize,
        state: &ProbeState<'_>,
        value: bool,
    ) -> Result<Evaluated, String> {
        let half = count_of(state)? / 2;
        let mut digest = [0; 32];
        digest[..8].copy_from_slice(&half.to_le_bytes());
        Ok(Evaluated {
            digest,
            value: value.then(|| serde_json::json!(half)),
        })
    }

    fn elements(&mut self, _: usize, _: &Pattern, _: bool) -> Result<Vec<Evaluated>, String> {
        Err("no log".to_owned())
    }

    fn item_digest(&mut self, _: &Pattern) -> [u8; 32] {
        [0; 32]
    }
}

/// The clock observed through a front end's functions ([`Halved`]): the baseline's events are
/// the even counts 0, 2, ..., 14 of its sixteen ticks, its elements 0 to 7. tick's count step 1
/// becomes 3: the mutant's even counts are 0, 6, 12, ..., its element 1 is 3 against the
/// baseline's 1, so it is killed there, with the function's value as its element. It becomes 2:
/// every count is even and its halves are the baseline's, so the mutant agrees up to the
/// baseline's horizon of 8 elements and survives with it, though its counts differ: the
/// functions observe what they compute, never more. The declaration's value names the functions'
/// identity, and the declaration without them keeps its value.
#[test]
fn a_front_ends_functions_give_the_contents_and_filter_the_events() {
    on_a_big_stack(|| {
        let validator = validator();
        let tests = [test("console")];
        let campaign = campaign(&validator, &tests, DEPTH);
        let plain = Observe::new(vec![clock(Stutter::Collapse)], Vec::new()).unwrap();
        let identity = serde_json::json!({"halved": 1});
        let declared = plain.with_functions(ObserveFunctions::new(
            identity.clone(),
            std::sync::Arc::new(Halved),
        ));
        assert_eq!(declared.value().unwrap()["functions"], identity);
        assert!(plain.value().unwrap().get("functions").is_none());
        let options = RunOptions {
            observe: declared,
            ..RunOptions::default()
        };
        let faster = replaced(validator.baseline(), TICK, "1", "3");
        let killed = run(&campaign, &faster, options);
        let Some(Observation::Recorded(record)) = &killed.baseline[0].notes.observation else {
            panic!("the baseline records its channels");
        };
        assert_eq!(record.channels[0].elements.len(), 8);
        assert_eq!(killed.mutants[0].report.status, MutantStatus::Killed);
        let distinguished = verdict(&killed);
        assert_eq!(distinguished.position, position("clock", 1, false));
        assert_eq!(
            distinguished.element,
            Some(Element::Evaluated(serde_json::json!(3)))
        );
        let even = replaced(validator.baseline(), TICK, "1", "2");
        let survived = run(&campaign, &even, options);
        assert_eq!(survived.mutants[0].report.status, MutantStatus::Survived);
        assert_eq!(
            verdict(&survived).horizon,
            std::collections::BTreeMap::from([(
                "clock".to_owned(),
                kink_campaign::Horizon {
                    elements: 8,
                    opening: kink_campaign::Opening::Bound,
                }
            )])
        );
    });
}

/// A front end whose observer gave no request an evaluator: it reads `cells` besides the
/// declaration's, and says whether its class has a filter (`filtered`).
struct Unloaded {
    cells: Vec<Vec<String>>,
    filtered: bool,
}

impl ObservationFunctions for Unloaded {
    fn cells(&self) -> &[Vec<String>] {
        &self.cells
    }

    fn filtered(&self, _: usize) -> bool {
        self.filtered
    }

    fn with_evaluator(
        &self,
        _: &mut dyn FnMut(&mut dyn ObservationEvaluator),
    ) -> Result<(), String> {
        Err("the observer does not load".to_owned())
    }
}

/// `observe` with `functions` set on its declaration, whose identity is `identity`: equal
/// declarations are one interned value with one oracle, so each distinct oracle names its own.
fn with_functions(
    options: RunOptions,
    identity: serde_json::Value,
    functions: impl ObservationFunctions + 'static,
) -> RunOptions {
    RunOptions {
        observe: options.observe.with_functions(ObserveFunctions::new(
            identity,
            std::sync::Arc::new(functions),
        )),
        ..options
    }
}

/// An observer that gives no request an evaluator leaves every filter undecided: whether a point
/// is an event is not known, so a class with a filter opens its channel at its first point, and
/// halt's bound -1, which ends the mutant before its first tick, kills nothing there, though the
/// baseline ticks: its filter may hold at none of its ticks. A class with no filter keeps every
/// tick as an event, each an undecided element: counted, the baseline's first tick is an element
/// at 0, a fact of its path, so the mutant's END there is a decided difference.
#[test]
fn a_request_without_an_evaluator_opens_each_filtered_class_at_its_first_point() {
    on_a_big_stack(|| {
        let validator = validator();
        let tests = [test("console")];
        let campaign = campaign(&validator, &tests, DEPTH);
        let generation = replaced(validator.baseline(), HALT, "1000000", "-1");
        let counted = || observe(vec![clock(Stutter::Count)], Vec::new());
        let filtered = run(
            &campaign,
            &generation,
            with_functions(
                counted(),
                serde_json::json!({"unloaded": {"filtered": true}}),
                Unloaded {
                    cells: Vec::new(),
                    filtered: true,
                },
            ),
        );
        let Some(Observation::Recorded(record)) = &filtered.baseline[0].notes.observation else {
            panic!("the baseline records its channels");
        };
        assert_eq!(record.channels[0].horizon(), Some(0));
        let ChannelEnd::Open(opened) = &record.channels[0].end else {
            panic!("the filtered class opens at its first point");
        };
        assert_eq!(
            opened.opening,
            kink_campaign::Opening::UndecidedElement,
            "{opened:?}"
        );
        assert!(
            opened.reason.contains("its filter is not known here"),
            "{opened:?}"
        );
        assert_ne!(filtered.mutants[0].report.status, MutantStatus::Killed);
        assert_eq!(verdict(&filtered).outcome, OracleOutcome::Unknown);

        let unfiltered = run(
            &campaign,
            &generation,
            with_functions(
                counted(),
                serde_json::json!({"unloaded": {"filtered": false}}),
                Unloaded {
                    cells: Vec::new(),
                    filtered: false,
                },
            ),
        );
        assert_eq!(unfiltered.mutants[0].report.status, MutantStatus::Killed);
        let distinguished = verdict(&unfiltered);
        assert_eq!(distinguished.position, position("clock", 0, true));
        assert_eq!(distinguished.element, Some(Element::End));
    });
}

/// [`Halved`], whose filter is not known where the count is 4: counted, the clock's events are
/// the counts 0 and 2, and its channel opens at its element 2, the point at 4, since whether that
/// point is an event is not known. tick's count step 1 becomes 3: the mutant's even counts are 0
/// and 6, its element 1 is 3 against the baseline's 1, before the open point: killed there.
struct Unsure;

impl ObservationFunctions for Unsure {
    fn cells(&self) -> &[Vec<String>] {
        &[]
    }

    fn filtered(&self, _: usize) -> bool {
        true
    }

    fn with_evaluator(
        &self,
        body: &mut dyn FnMut(&mut dyn ObservationEvaluator),
    ) -> Result<(), String> {
        body(&mut Unsure);
        Ok(())
    }
}

impl ObservationEvaluator for Unsure {
    fn holds(&mut self, class: usize, state: &ProbeState<'_>) -> Option<Result<bool, String>> {
        match count_of(state) {
            Ok(4) => Some(Err("the filter is not known at 4".to_owned())),
            _ => Halved.holds(class, state),
        }
    }

    fn content(
        &mut self,
        class: usize,
        state: &ProbeState<'_>,
        value: bool,
    ) -> Result<Evaluated, String> {
        Halved.content(class, state, value)
    }

    fn elements(
        &mut self,
        log: usize,
        item: &Pattern,
        value: bool,
    ) -> Result<Vec<Evaluated>, String> {
        Halved.elements(log, item, value)
    }

    fn item_digest(&mut self, item: &Pattern) -> [u8; 32] {
        Halved.item_digest(item)
    }
}

/// [`Unsure`]'s filter, not known at the count 4, opens the counted clock's channel there.
#[test]
fn an_undecided_filter_opens_a_counted_class_at_its_point() {
    on_a_big_stack(|| {
        let validator = validator();
        let tests = [test("console")];
        let campaign = campaign(&validator, &tests, DEPTH);
        let options = with_functions(
            observe(vec![clock(Stutter::Count)], Vec::new()),
            serde_json::json!({"unsure": 4}),
            Unsure,
        );
        let faster = replaced(validator.baseline(), TICK, "1", "3");
        let killed = run(&campaign, &faster, options);
        let Some(Observation::Recorded(record)) = &killed.baseline[0].notes.observation else {
            panic!("the baseline records its channels");
        };
        assert_eq!(record.channels[0].horizon(), Some(2));
        let ChannelEnd::Open(opened) = &record.channels[0].end else {
            panic!("the class opens at the undecided filter");
        };
        assert_eq!(
            opened.opening,
            kink_campaign::Opening::UndecidedElement,
            "{opened:?}"
        );
        assert!(
            opened.reason.contains("the filter is not known at 4"),
            "{opened:?}"
        );
        assert_eq!(killed.mutants[0].report.status, MutantStatus::Killed);
        assert_eq!(verdict(&killed).position, position("clock", 1, false));
    });
}

/// The cells a front end's functions read besides the declaration's are read cells of it, which
/// a mutant's admission reads with the declaration's: functions that read a cell no symbol of the
/// configuration heads give no read signature to compare, so the mutant whose tick steps by 3 is
/// not admitted (`observation-incompatible`), while the same functions reading `<n>`, or no other
/// cell, admit it.
#[test]
fn a_cell_a_front_ends_functions_read_is_a_read_cell_for_admission() {
    on_a_big_stack(|| {
        let validator = validator();
        let tests = [test("console")];
        let campaign = campaign(&validator, &tests, DEPTH);
        let generation = replaced(validator.baseline(), TICK, "1", "3");
        let cell = |name: &str| {
            vec![
                "Lbl'-LT-'generatedTop'-GT-'".to_owned(),
                format!("Lbl'-LT-'{name}'-GT-'"),
            ]
        };
        for (cells, refused) in [
            (Vec::new(), false),
            (vec![cell("n")], false),
            (vec![cell("nosuch")], true),
        ] {
            let options = with_functions(
                observe(vec![clock(Stutter::Count)], Vec::new()),
                serde_json::json!({"unloaded": {"cells": cells}}),
                Unloaded {
                    cells: cells.clone(),
                    filtered: false,
                },
            );
            let run = run(&campaign, &generation, options);
            let mutant = &run.mutants[0];
            assert_eq!(
                mutant.plan.mutant_failure,
                refused.then_some(MutantScopeFailure::ObservationIncompatible),
                "{cells:?}"
            );
            assert_eq!(
                mutant.report.status == MutantStatus::NotAdmitted,
                refused,
                "{cells:?}"
            );
        }
    });
}

/// Several paths (kink-campaign `observation`, "Several paths"): `testdata/k/choice.k`, a console
/// whose run from 0 takes one of three steps, so its `<out>` log's prefix set is {1, 2}, each
/// path closed by its end at `done`. The one slot reads only the end's terminal class, which
/// every end shares, so the observation slot alone decides.
mod several_paths {
    use super::*;
    use kink_campaign::Outside;

    const LEFT: &str = "CHOICE.left";
    const RIGHT: &str = "CHOICE.right";
    const EXTRA: &str = "CHOICE.extra";
    const FINISH: &str = "CHOICE.finish";

    fn choice() -> NativeValidator {
        NativeValidator::bind(
            support::load_path(&support::dir().join("choice.k"), "CHOICE"),
            CompileOptions::default(),
        )
    }

    /// `<k> run </k> <n> count </n> <out> .List </out>`.
    fn choice_from(count: i64) -> Pattern {
        let initial = support::initial_state(support::app("Lblrun", Vec::new()), "SortCmd");
        let Pattern::Application { symbol, arguments } = &initial else {
            unreachable!("a configuration is an application");
        };
        let cell = |name: &str, content: Pattern| {
            support::app(&format!("Lbl'-LT-'{name}'-GT-'"), vec![content])
        };
        Pattern::Application {
            symbol: symbol.clone(),
            arguments: vec![
                arguments[0].clone(),
                cell("n", support::int(count)),
                cell("out", support::app("Lbl'Stop'List", Vec::new())),
                arguments[1].clone(),
            ],
        }
    }

    fn test(count: i64) -> TestCase {
        TestCase {
            start_readings: Vec::new(),
            id: format!("choice-{count}"),
            initial_state: choice_from(count),
            oracles: vec![
                OracleDeclaration::new(
                    CrashPolicy::Reject,
                    Projection::State(StateProjection::ExitStop {
                        exit_code_cell: None,
                    }),
                )
                .unwrap(),
            ],
        }
    }

    fn choosing<'a>(
        validator: &'a NativeValidator,
        tests: &'a [TestCase],
        depth: u64,
    ) -> Campaign<'a> {
        Campaign {
            module: "CHOICE",
            ..campaign(validator, tests, depth)
        }
    }

    /// The class `finished`, after each finish, with no content, and the `out` log read there
    /// and where each path ends: each item is compared as the path that appended it finishes.
    fn finished() -> RunOptions {
        observe(
            vec![PointClass {
                name: "finished".into(),
                before: BTreeSet::new(),
                after: BTreeSet::from([FINISH.to_owned()]),
                cells: Vec::new(),
                stutter: Stutter::Collapse,
            }],
            vec![out("finished")],
        )
    }

    fn deleted<'b>(baseline: &'b Baseline, rule: &str) -> CandidateGeneration<'b> {
        let at = support::rule(baseline, rule);
        let patch = Patch::new(vec![Edit::DeleteSentence { at: at.clone() }]).unwrap();
        generation(baseline, rule, (TermRef::new(at, [0]), patch))
    }

    /// The baseline's record: the prefix sets of its paths.
    fn record(run: &CampaignRun) -> &kink_campaign::PathRecord {
        let Some(Observation::Recorded(record)) = &run.baseline[0].notes.observation else {
            panic!("the baseline records its channels");
        };
        record
            .paths
            .as_ref()
            .expect("the baseline's run has several paths")
    }

    fn outside(channel: &str, index: usize, side: Outside) -> Option<Position> {
        Some(Position {
            channel: channel.into(),
            index,
            at_end: false,
            outside: Some(side),
        })
    }

    /// The baseline's paths emit 1, 2 and 1 again; its record holds the log's prefixes [1] and
    /// [2] and their END, every path explored to its end, and is real. extra's -1 becomes 0: a
    /// third path appends 3, which no baseline path has at index 0, so the mutant is killed there,
    /// on the fly, at the finish of the path that appended it.
    #[test]
    fn a_mutant_with_a_third_behaviour_is_killed() {
        on_a_big_stack(|| {
            let validator = choice();
            let tests = [test(0)];
            let campaign = choosing(&validator, &tests, 8);
            let generation = replaced(validator.baseline(), EXTRA, "-1", "0");
            let run = run(&campaign, &generation, finished());
            let record = record(&run);
            assert!(record.real);
            let out = &record.channels[1];
            assert_eq!(out.complete_to, None);
            assert_eq!(out.prefixes[0].len(), 2);
            // Each path's END after its one item.
            assert_eq!(out.prefixes[1].len(), 2);
            assert_eq!(out.prefixes.len(), 2);
            assert_eq!(run.mutants[0].report.status, MutantStatus::Killed);
            let verdict = verdict(&run);
            assert_eq!(verdict.position, outside("out", 0, Outside::Mutant));
            assert!(matches!(verdict.element, Some(Element::Content(_))));
        });
    }

    /// right's guard 0 becomes 5: the mutant's paths emit 1 only. Every mutant path is explored to
    /// its end, so the baseline's prefix [2], which a real path of the baseline has and no path of
    /// the mutant has, kills it.
    #[test]
    fn a_mutant_that_drops_a_behaviour_is_killed() {
        on_a_big_stack(|| {
            let validator = choice();
            let tests = [test(0)];
            let generation = replaced(validator.baseline(), RIGHT, "0", "5");
            let run = run(&choosing(&validator, &tests, 8), &generation, finished());
            assert_eq!(run.mutants[0].report.status, MutantStatus::Killed);
            let verdict = verdict(&run);
            assert_eq!(verdict.position, outside("out", 0, Outside::Baseline));
            assert_eq!(verdict.element, None);
        });
    }

    /// left is deleted: the mutant's paths are right's, which appends 2, and again's, which
    /// appends 1, explored in another order than the baseline's. Their prefix sets are the
    /// baseline's, each explored to its end: the mutant survives with no horizon.
    #[test]
    fn a_mutant_that_reorders_the_paths_survives() {
        on_a_big_stack(|| {
            let validator = choice();
            let tests = [test(0)];
            let campaign = choosing(&validator, &tests, 8);
            let generation = deleted(validator.baseline(), LEFT);
            let run = run(&campaign, &generation, finished());
            let verdict = verdict(&run);
            assert_eq!(verdict.outcome, OracleOutcome::Agree, "{verdict:?}");
            assert!(verdict.horizon.is_empty());
            assert_eq!(run.mutants[0].report.status, MutantStatus::Survived);
        });
    }

    /// A side that must be explored to an index and is not leaves the slot unknown:
    /// - from 7 the baseline has, at every depth, a path that has appended nothing when the depth
    ///   bound cuts it, so no index of its log is explored on every path; extra's -1 becomes 7,
    ///   and the mutant appends 3 where the baseline only appends 1, but no baseline index is
    ///   complete, so the mutant's prefix is not known to be outside;
    /// - loop's 7 becomes 0: from 0 the mutant also has a path that appends nothing until the
    ///   bound cuts it, so it is explored to no index, and the baseline's prefixes, which every
    ///   mutant path that finishes also has, are not known to be the mutant's.
    #[test]
    fn incomplete_exploration_stays_unknown() {
        on_a_big_stack(|| {
            let validator = choice();
            let from_seven = [test(7)];
            let generation = replaced(validator.baseline(), EXTRA, "-1", "7");
            let seven = run(
                &choosing(&validator, &from_seven, 6),
                &generation,
                finished(),
            );
            let record = record(&seven);
            assert_eq!(
                record.channels[1].complete_to.map(|at| at.elements),
                Some(0)
            );
            let unexplored = verdict(&seven);
            assert_eq!(unexplored.outcome, OracleOutcome::Unknown, "{unexplored:?}");

            let from_zero = [test(0)];
            let generation = replaced(validator.baseline(), "CHOICE.loop", "7", "0");
            let zero = run(
                &choosing(&validator, &from_zero, 6),
                &generation,
                finished(),
            );
            let verdict = verdict(&zero);
            assert_eq!(verdict.outcome, OracleOutcome::Unknown, "{verdict:?}");
            assert!(
                verdict
                    .cause
                    .as_deref()
                    .unwrap_or("")
                    .contains("explored to 0"),
                "{verdict:?}"
            );
        });
    }

    /// `testdata/k/discard.k`, whose `build` puts a partial residue in a cell and whose `clear`
    /// discards it.
    fn discard() -> NativeValidator {
        NativeValidator::bind(
            support::load_path(&support::dir().join("discard.k"), "DISCARD"),
            CompileOptions::default(),
        )
    }

    /// The test `<k> run </k> <n> count </n> <junk> 0 </junk>` of
    /// `discard.k`, whose one slot reads only the end's terminal class and compares crashes, so
    /// that a baseline whose path takes an undefined step is admitted.
    fn discard_test(count: i64) -> TestCase {
        let initial = support::initial_state(support::app("Lblrun", Vec::new()), "SortCmd");
        let Pattern::Application { symbol, arguments } = &initial else {
            unreachable!("a configuration is an application");
        };
        let cell = |name: &str, content: Pattern| {
            support::app(&format!("Lbl'-LT-'{name}'-GT-'"), vec![content])
        };
        TestCase {
            start_readings: Vec::new(),
            id: format!("discard-{count}"),
            initial_state: Pattern::Application {
                symbol: symbol.clone(),
                arguments: vec![
                    arguments[0].clone(),
                    cell("n", support::int(count)),
                    cell("junk", support::int(0)),
                    arguments[1].clone(),
                ],
            },
            oracles: vec![
                OracleDeclaration::new(
                    CrashPolicy::CompareIdentity,
                    Projection::State(StateProjection::ExitStop {
                        exit_code_cell: None,
                    }),
                )
                .unwrap(),
            ],
        }
    }

    /// The application of `head` in rule `rule`, the only one there, becomes the Int `value`.
    fn application_replaced<'b>(
        baseline: &'b Baseline,
        rule: &str,
        head: &str,
        value: &str,
    ) -> CandidateGeneration<'b> {
        fn walk(b: &Baseline, at: &TermRef, head: &str, out: &mut Vec<TermRef>) {
            let Some(term) = b.term(at) else {
                return;
            };
            if matches!(term.unannotated(), Term::Apply { label, .. } if label.name == head) {
                out.push(at.clone());
            }
            for index in 0.. {
                let mut path = at.path.0.clone();
                path.push(index);
                let child = TermRef::new(at.sentence.clone(), path);
                if b.term(&child).is_none() {
                    break;
                }
                walk(b, &child, head, out);
            }
        }
        let sentence = support::rule(baseline, rule);
        let mut found = Vec::new();
        walk(baseline, &TermRef::new(sentence, [0]), head, &mut found);
        let [at] = found
            .try_into()
            .unwrap_or_else(|found: Vec<_>| panic!("{rule}: {} applications {head}", found.len()));
        let patch = Patch::new(vec![Edit::ReplaceTerm {
            expected: baseline.term(&at).unwrap().clone(),
            at: at.clone(),
            replacement: Term::Token {
                token: value.into(),
                sort: Sort::new("Int"),
            },
        }])
        .unwrap();
        generation(baseline, rule, (at, patch))
    }

    /// Every state of a path whose leaf is real exists, the states before the leaf included: the
    /// definedness of a partial term a step builds stays in the path condition of every later
    /// state of the path, also after a later step discards the term (kink-campaign
    /// `observation`, "Elements, and how a channel ends"). The class `finished` reads `<n>` after
    /// each finish.
    ///
    /// From 20 the baseline's `f(20)` is `20 /Int 0` by `fundef`, which has no value, so its one
    /// path is an undefined step at `build`, whose configuration before the step is final (kink
    /// R1-UNDEF-REVERT), so its channel is closed by END with no element (kink27 R1-UNDEF closed it
    /// by UNDEF).
    /// - `fundef` is deleted (A2: the request goes on past that undecided difference, to no
    ///   decision): no equation speaks of `f(20)`, so its definedness is open, and the mutant's
    ///   `build` splits into a successor under `⌈f(20)⌉` and an undefined step for the instances
    ///   where it fails.
    ///   `clear` replaces `f(20)` by 0, so the successor's path holds a ground term of free
    ///   constructors and domain values from there on, and its finish reads 20 where the
    ///   baseline's channel is closed. But that path rests on `f(20)` having a value, and in a
    ///   model of the mutant where it has none the mutant takes the undefined step as the baseline
    ///   does: no kill holds in every pair of models. The state after finish, where the request
    ///   ends at the difference, still holds `⌈f(20)⌉`, which nothing decides, so it is not shown
    ///   to exist and the mutant is `unknown`. Were the obligation dropped with the term, that
    ///   state would be real and the mutant killed.
    /// - build's `f(N)` becomes 0: the same path, through states that exist, reads 20 after
    ///   finish, and the mutant is killed at the channel's element 0.
    #[test]
    fn a_discarded_residue_keeps_its_definedness_on_the_path() {
        on_a_big_stack(|| {
            let validator = discard();
            let options = || {
                observe(
                    vec![PointClass {
                        name: "finished".into(),
                        before: BTreeSet::new(),
                        after: BTreeSet::from(["DISCARD.finish".to_owned()]),
                        cells: vec!["n".into()],
                        stutter: Stutter::Collapse,
                    }],
                    Vec::new(),
                )
            };
            let tests = [discard_test(20)];
            let discarding = Campaign {
                module: "DISCARD",
                ..campaign(&validator, &tests, 8)
            };
            let open = run(
                &discarding,
                &deleted(validator.baseline(), "DISCARD.fundef"),
                options(),
            );
            let Some(Observation::Recorded(record)) = &open.baseline[0].notes.observation else {
                panic!("the baseline records its channels");
            };
            assert!(record.paths.is_none(), "{record:?}");
            assert!(record.channels[0].elements.is_empty(), "{record:?}");
            assert_eq!(
                record.channels[0].end,
                ChannelEnd::Closed(kink_campaign::Closure::End)
            );
            let unshown = verdict(&open);
            assert_eq!(unshown.outcome, OracleOutcome::Unknown, "{unshown:?}");
            assert_eq!(
                unshown.cause.as_deref(),
                Some("the channel `finished` differs at 0 in a state that is not decided"),
            );
            assert_eq!(open.mutants[0].report.status, MutantStatus::Unknown);
            // A2: that undecided difference ends no request. The request is made again latching
            // it and goes on, its marks killing none, to the run's end: its own evidence is that
            // request's, which no difference at a point ended.
            let notes = &open.mutants[0].evidence[0].notes;
            let outcome = notes.outcome.as_deref().expect("an outcome record");
            assert_eq!(
                outcome.extent,
                kink_campaign::Extent::Complete,
                "{outcome:?}"
            );
            assert!(outcome.evidence.is_none(), "{outcome:?}");
            assert_eq!(
                outcome.channels[0].difference.and_then(|d| d.mark),
                Some(0),
                "{outcome:?}"
            );

            let valued = run(
                &discarding,
                &application_replaced(validator.baseline(), "DISCARD.build", "f", "0"),
                options(),
            );
            assert_eq!(valued.mutants[0].report.status, MutantStatus::Killed);
            let killed = verdict(&valued);
            assert_eq!(
                killed.position,
                position("finished", 0, false),
                "{killed:?}"
            );
            assert_eq!(
                killed.element,
                Some(Element::Content(vec![support::int(20)])),
                "{killed:?}"
            );
        });
    }

    /// `testdata/k/paths.k`, whose runs from `pick` and from `fan` split into paths.
    fn paths() -> NativeValidator {
        NativeValidator::bind(
            support::load_path(&support::dir().join("paths.k"), "PATHS"),
            CompileOptions::default(),
        )
    }

    /// The test `<k> program </k> <n> 0 </n>` of `paths.k`, whose one slot reads only the end's
    /// terminal class.
    fn paths_test(program: &str) -> TestCase {
        let initial = support::initial_state(support::app(program, Vec::new()), "SortCmd");
        let Pattern::Application { symbol, arguments } = &initial else {
            unreachable!("a configuration is an application");
        };
        TestCase {
            start_readings: Vec::new(),
            id: format!("paths-{program}"),
            initial_state: Pattern::Application {
                symbol: symbol.clone(),
                arguments: vec![
                    arguments[0].clone(),
                    support::app("Lbl'-LT-'n'-GT-'", vec![support::int(0)]),
                    arguments[1].clone(),
                ],
            },
            ..test(0)
        }
    }

    /// The class `picked` (or `seen`), after each of `rules`, with the content `<n>`.
    fn reading_n(name: &str, rules: &[&str]) -> RunOptions {
        observe(
            vec![PointClass {
                name: name.into(),
                before: BTreeSet::new(),
                after: rules.iter().map(|rule| (*rule).to_owned()).collect(),
                cells: vec!["n".into()],
                stutter: Stutter::Collapse,
            }],
            Vec::new(),
        )
    }

    /// From `pick` the paths of `one` and `two` observe 1 and 2 and then reach one configuration
    /// at one depth, `done` with `<n>` 0. The state-set run merges a state only into one whose
    /// path has an equal history, so both are explored, and the baseline's set holds both
    /// prefixes; two's 2 becomes 1, the mutant observes only 1, and the baseline's prefix [2]
    /// kills it. Merged by configuration alone, the second path's prefix would be lost, and the mutant
    /// would agree.
    #[test]
    fn paths_with_different_histories_are_both_kept() {
        on_a_big_stack(|| {
            let validator = paths();
            let tests = [paths_test("Lblpick")];
            let campaign = Campaign {
                module: "PATHS",
                ..campaign(&validator, &tests, 8)
            };
            let generation = replaced(validator.baseline(), "PATHS.two", "2", "1");
            let run = run(
                &campaign,
                &generation,
                reading_n("seen", &["PATHS.one", "PATHS.two"]),
            );
            let record = record(&run);
            assert!(record.real, "{record:?}");
            assert_eq!(record.paths, 2);
            let seen = &record.channels[0];
            assert_eq!(seen.complete_to, None);
            assert_eq!(seen.prefixes[0].len(), 2, "{seen:?}");
            assert_eq!(run.mutants[0].report.status, MutantStatus::Killed);
            assert_eq!(
                verdict(&run).position,
                outside("seen", 0, Outside::Baseline)
            );
        });
    }

    /// A run the work bound cuts while a path is pending: from `fan`, with room for four states,
    /// `low`'s path ends at `done` and `high`'s is cut at its `done`, both explored past their one
    /// element, while `odd`'s path, whose `<n>` would hold `part(3)`, a value no equation gives,
    /// is dropped unexplored. That path bounds the baseline's set at 0, so low's 1 becoming 7,
    /// a prefix outside the explored paths' set, is no kill: the dropped path, whatever `part(3)`
    /// is, may hold it.
    #[test]
    fn a_path_the_work_bound_drops_bounds_the_baseline_set() {
        on_a_big_stack(|| {
            let validator = paths();
            let tests = [paths_test("Lblfan")];
            let campaign = Campaign {
                module: "PATHS",
                ..campaign(&validator, &tests, 8)
            };
            let generation = replaced(validator.baseline(), "PATHS.low", "1", "7");
            let options = RunOptions {
                baseline_max_work: Some(4),
                work: WorkBudget::Calibrated {
                    factor: 0,
                    floor: 100,
                },
                ..reading_n("picked", &["PATHS.low", "PATHS.high", "PATHS.odd"])
            };
            let run = run(&campaign, &generation, options);
            let record = record(&run);
            assert_eq!(record.paths, 3, "{record:?}");
            let picked = &record.channels[0];
            assert_eq!(picked.prefixes[0].len(), 2, "{picked:?}");
            assert_eq!(
                picked.complete_to.map(|at| (at.elements, at.opening)),
                Some((0, kink_campaign::Opening::Bound))
            );
            assert_ne!(run.mutants[0].report.status, MutantStatus::Killed);
            let verdict = verdict(&run);
            assert_eq!(verdict.outcome, OracleOutcome::Unknown, "{verdict:?}");
        });
    }
}

/// A value run of the baseline (`observed_values`): the value of every element of a recorded
/// run's channels, with the depth, rule and side each was read at, tied to the record by its
/// digests.
mod values {
    use super::*;
    use kink_campaign::{
        BaselineSession, ChannelValues, Closure, Opening, Stop, StopSide, ValueElement, ValuesEnd,
        ValuesRefusal, observed_values, run_campaign_multi_with,
    };
    use kink_native::execution::StopRules;
    use kink_patch::Discovery;

    /// The generation of a call with no mutant.
    fn no_mutant(baseline: &Baseline) -> CandidateGeneration<'_> {
        select(
            &Discovery::empty(baseline, false, false),
            SelectionPolicy::Each,
            1,
        )
        .unwrap()
        .fold("none", |_| -> Patch { unreachable!("no site") })
        .unwrap()
    }

    fn options(run: RunOptions) -> CampaignOptions {
        CampaignOptions {
            schedule: ScheduleMode::Full,
            selection: Sel::None,
            share_evidence: true,
            run,
            compile_workers: 1,
        }
    }

    /// The record of the campaign's one test as a result record holds it, from a judging call
    /// through `session`.
    fn recorded(
        campaign: &Campaign<'_>,
        options: &CampaignOptions,
        session: &mut BaselineSession<'_>,
    ) -> serde_json::Value {
        let generation = no_mutant(campaign.validator.baseline());
        let run = run_campaign_multi_with(
            campaign,
            std::slice::from_ref(&generation),
            options,
            session,
        )
        .unwrap();
        let Some(Observation::Recorded(record)) = &run.baseline[0].notes.observation else {
            panic!("the baseline records its channels");
        };
        record.value()
    }

    /// The values of `channels` of the campaign's one test: the judging call that records it,
    /// then the value run tied to that record, both through one session, which the value run
    /// leaves as the judging call left it.
    fn values_of(
        campaign: &Campaign<'_>,
        run: RunOptions,
        channels: &[&str],
    ) -> Result<Vec<ChannelValues>, ValuesRefusal> {
        let options = options(run);
        let mut session = BaselineSession::new(campaign.validator);
        let recorded = recorded(campaign, &options, &mut session);
        let before = (
            session.live_runs(),
            session.reused_runs(),
            session.stored_runs(),
            session.last_call().baseline.len(),
        );
        let generation = no_mutant(campaign.validator.baseline());
        let channels = channels
            .iter()
            .map(|name| (*name).to_owned())
            .collect::<Vec<_>>();
        let values = observed_values(
            campaign,
            std::slice::from_ref(&generation),
            &options,
            &mut session,
            &recorded,
            &channels,
        );
        assert_eq!(
            before,
            (
                session.live_runs(),
                session.reused_runs(),
                session.stored_runs(),
                session.last_call().baseline.len(),
            )
        );
        // The digests of the value run are the record's: one element per recorded element.
        if let Ok(values) = &values {
            for channel in values {
                let kept = recorded["channels"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|kept| kept["name"] == channel.name.as_str())
                    .unwrap();
                assert_eq!(
                    kept["elements"].as_array().unwrap().len(),
                    channel.elements.len()
                );
            }
        }
        values
    }

    fn int_at(value: i64, depth: u64, rule: &str, side: StopSide) -> ValueElement {
        ValueElement {
            element: Element::Content(vec![support::int(value)]),
            depth,
            point: Some((rule.into(), side)),
        }
    }

    /// The point class `ticked`: `<n>` after each tick.
    fn ticked() -> PointClass {
        PointClass {
            name: "ticked".into(),
            before: BTreeSet::new(),
            after: BTreeSet::from([TICK.to_owned()]),
            cells: vec!["n".into()],
            stutter: Stutter::Count,
        }
    }

    /// The point class `phase`: `<phase>` before each tick and after each emit, under `stutter`.
    fn phase(stutter: Stutter) -> PointClass {
        PointClass {
            name: "phase".into(),
            before: BTreeSet::from([TICK.to_owned()]),
            after: BTreeSet::from([EMIT.to_owned()]),
            cells: vec!["phase".into()],
            stutter,
        }
    }

    fn open(channel: &ChannelValues) -> (usize, Opening) {
        match channel.ending() {
            ValuesEnd::Open { index, opening, .. } => (index, opening),
            closed => panic!("{}: {closed:?}", channel.name),
        }
    }

    /// A run of `run` cut by its depth bound after 16 ticks and 8 emits (two ticks, then an emit).
    /// The clock, counted, has the count before each tick: 0 to 15, the tick `i` at depth
    /// `i + i / 2`, and is open at 16 by the bound. `emitted`, which has no cell and collapses,
    /// has one element, the first emit's, read in its successor at depth 3. The log has the items
    /// 2 and 4, each read after the emit that appended it, and is open at 2, where its third item
    /// `show(6)` is no value. The channels come in the order asked for.
    #[test]
    fn a_value_run_gives_each_elements_value_depth_rule_and_side() {
        on_a_big_stack(|| {
            let validator = validator();
            let tests = [test("console")];
            let campaign = campaign(&validator, &tests, DEPTH);
            let declared = observe(vec![clock(Stutter::Count), emitted()], vec![out("emitted")]);
            let values = values_of(&campaign, declared, &["out", "clock", "emitted"]).unwrap();
            let [out, clock, emitted] = values.as_slice() else {
                panic!("{values:?}");
            };
            assert_eq!(
                [&out.name, &clock.name, &emitted.name],
                ["out", "clock", "emitted"]
            );
            let ticks = (0..16)
                .map(|tick| {
                    int_at(
                        tick,
                        (tick + tick / 2).unsigned_abs(),
                        TICK,
                        StopSide::Before,
                    )
                })
                .collect::<Vec<_>>();
            assert_eq!(clock.elements, ticks);
            assert_eq!(open(clock), (16, Opening::Bound));
            assert_eq!(
                emitted.elements,
                [ValueElement {
                    element: Element::Content(Vec::new()),
                    depth: 3,
                    point: Some((EMIT.into(), StopSide::After)),
                }]
            );
            assert_eq!(open(emitted), (1, Opening::Bound));
            // A log's element is its item, a `KItem`.
            let item = |value: i64, depth: u64| ValueElement {
                element: Element::Content(vec![
                    k_rust::kore::parser::parse_pattern(&format!(
                        r#"inj{{SortInt{{}}, SortKItem{{}}}}(\dv{{SortInt{{}}}}("{value}"))"#
                    ))
                    .unwrap(),
                ]),
                depth,
                point: Some((EMIT.into(), StopSide::After)),
            };
            assert_eq!(out.elements, [item(2, 3), item(4, 6)]);
            assert_eq!(open(out), (2, Opening::UndecidedElement));
            // Only the channels asked for are kept.
            let one = values_of(&campaign, declared, &["clock"]).unwrap();
            assert_eq!(one.len(), 1);
            assert_eq!(one[0].elements, ticks);
        });
    }

    /// A depth bound of 5 cuts the run after its fourth tick: the clock is open at 4, the index
    /// of the first element the run did not reach.
    #[test]
    fn a_run_cut_by_the_depth_bound_is_open_at_its_horizon() {
        on_a_big_stack(|| {
            let validator = validator();
            let tests = [test("console")];
            let campaign = campaign(&validator, &tests, 5);
            let declared = observe(vec![clock(Stutter::Count)], Vec::new());
            let values = values_of(&campaign, declared, &["clock"]).unwrap();
            assert_eq!(
                values[0].elements,
                [
                    int_at(0, 0, TICK, StopSide::Before),
                    int_at(1, 1, TICK, StopSide::Before),
                    int_at(2, 3, TICK, StopSide::Before),
                    int_at(3, 4, TICK, StopSide::Before),
                ]
            );
            assert_eq!(open(&values[0]), (4, Opening::Bound));
        });
    }

    /// The record's digests are the tie. A record with one digest changed, a record of another
    /// budget, and a name the record has no channel of are each an error, never values.
    #[test]
    fn a_value_run_that_is_not_the_recorded_run_is_an_error() {
        on_a_big_stack(|| {
            let validator = validator();
            let tests = [test("console")];
            let campaign = campaign(&validator, &tests, DEPTH);
            let options = options(observe(vec![clock(Stutter::Count)], Vec::new()));
            let mut session = BaselineSession::new(&validator);
            let recorded = recorded(&campaign, &options, &mut session);
            let generation = no_mutant(validator.baseline());
            let clock = ["clock".to_owned()];
            let mut ask = |campaign: &Campaign<'_>, recorded: &serde_json::Value, of: &[String]| {
                observed_values(
                    campaign,
                    std::slice::from_ref(&generation),
                    &options,
                    &mut session,
                    recorded,
                    of,
                )
            };
            assert!(ask(&campaign, &recorded, &clock).is_ok());
            let mut forged = recorded.clone();
            forged["channels"][0]["elements"][3] = serde_json::json!("0000000000000000");
            let Err(ValuesRefusal::Capture(why)) = ask(&campaign, &forged, &clock) else {
                panic!("a forged digest is refused");
            };
            assert!(why.contains("the element 3 of \"clock\""), "{why}");
            assert!(why.contains("not the recorded run"), "{why}");
            // The same record against a run of another depth bound.
            let shorter = super::campaign(&validator, &tests, 12);
            let Err(ValuesRefusal::Capture(why)) = ask(&shorter, &recorded, &clock) else {
                panic!("a run of another budget is refused");
            };
            assert!(why.contains("\"clock\" has 8 elements against 16"), "{why}");
            let Err(ValuesRefusal::Capture(why)) = ask(&campaign, &recorded, &["out".to_owned()])
            else {
                panic!("an unrecorded channel is refused");
            };
            assert_eq!(why, "the record has no channel `out`");
            let twice = ["clock".to_owned(), "clock".to_owned()];
            let Err(ValuesRefusal::Capture(why)) = ask(&campaign, &recorded, &twice) else {
                panic!("a channel asked for twice is refused");
            };
            assert_eq!(why, "the channel `clock` is asked for twice");
        });
    }

    /// From -50 `fall` beside `tick` gives the run two paths: its record holds prefix sets and
    /// no element, so the value run is refused before anything runs.
    #[test]
    fn a_record_of_several_paths_is_refused() {
        on_a_big_stack(|| {
            let validator = validator();
            let tests = [test_from("fall", -50, CrashPolicy::Reject)];
            let campaign = campaign(&validator, &tests, DEPTH);
            let declared = observe(vec![clock(Stutter::Count)], Vec::new());
            assert_eq!(
                values_of(&campaign, declared, &["clock"]),
                Err(ValuesRefusal::SeveralPaths)
            );
        });
    }

    /// A stop at tick's third event. Before the rule, the path ends before the step: the third
    /// arrival is no point, so the clock has the counts 0 and 1 and closes with END. After the
    /// rule the step is taken: its before point and its after point are both elements, and the
    /// after point's depth is one more than its before point's.
    #[test]
    fn a_stop_before_a_rule_emits_no_element_and_a_stop_after_it_does() {
        on_a_big_stack(|| {
            let validator = validator();
            let tests = [test("console")];
            let campaign = campaign(&validator, &tests, DEPTH);
            let stop = |before: &[&str], after: &[&str]| {
                let names = |rules: &[&str]| rules.iter().map(|rule| (*rule).to_owned()).collect();
                Stop::new(
                    StopRules {
                        before: names(before),
                        after: names(after),
                    },
                    std::num::NonZeroU64::new(3).unwrap(),
                )
                .unwrap()
            };
            let declared = |stop| RunOptions {
                stop,
                ..observe(vec![clock(Stutter::Count), ticked()], Vec::new())
            };
            let before = values_of(
                &campaign,
                declared(stop(&[TICK], &[])),
                &["clock", "ticked"],
            )
            .unwrap();
            assert_eq!(
                before[0].elements,
                [
                    int_at(0, 0, TICK, StopSide::Before),
                    int_at(1, 1, TICK, StopSide::Before)
                ]
            );
            assert_eq!(before[0].ending(), ValuesEnd::End);
            assert_eq!(
                before[1].elements,
                [
                    int_at(1, 1, TICK, StopSide::After),
                    int_at(2, 2, TICK, StopSide::After)
                ]
            );
            let after = values_of(
                &campaign,
                declared(stop(&[], &[TICK])),
                &["clock", "ticked"],
            )
            .unwrap();
            assert_eq!(
                after[0].elements,
                [
                    int_at(0, 0, TICK, StopSide::Before),
                    int_at(1, 1, TICK, StopSide::Before),
                    int_at(2, 3, TICK, StopSide::Before)
                ]
            );
            assert_eq!(
                after[1].elements,
                [
                    int_at(1, 1, TICK, StopSide::After),
                    int_at(2, 2, TICK, StopSide::After),
                    int_at(3, 4, TICK, StopSide::After)
                ]
            );
            assert_eq!(after[1].ending(), ValuesEnd::End);
        });
    }

    /// The phase before each tick and after each emit is 0, 1, 0 (after the emit), 0 (before the
    /// next tick), 1, ... Counted, every event is an element: 24 of them. Collapsed, the phase
    /// before a tick that follows an emit equals the element kept and is none: the channel has 17
    /// elements (three of the first two ticks and emit, two of each later seven), and each is the
    /// first event of its run of equal contents, here the emit's successor, with that point's
    /// depth, rule and side.
    #[test]
    fn a_collapsing_class_has_a_value_per_element_kept_and_a_counting_one_per_event() {
        on_a_big_stack(|| {
            let validator = validator();
            let tests = [test("console")];
            let campaign = campaign(&validator, &tests, DEPTH);
            let counted = observe(vec![phase(Stutter::Count)], Vec::new());
            let counted = values_of(&campaign, counted, &["phase"]).unwrap();
            assert_eq!(counted[0].elements.len(), 24);
            assert_eq!(
                counted[0].elements[..4],
                [
                    int_at(0, 0, TICK, StopSide::Before),
                    int_at(1, 1, TICK, StopSide::Before),
                    int_at(0, 3, EMIT, StopSide::After),
                    int_at(0, 3, TICK, StopSide::Before),
                ]
            );
            let collapsed = observe(vec![phase(Stutter::Collapse)], Vec::new());
            let collapsed = values_of(&campaign, collapsed, &["phase"]).unwrap();
            assert_eq!(collapsed[0].elements.len(), 17);
            assert_eq!(
                collapsed[0].elements[..4],
                [
                    int_at(0, 0, TICK, StopSide::Before),
                    int_at(1, 1, TICK, StopSide::Before),
                    int_at(0, 3, EMIT, StopSide::After),
                    int_at(1, 4, TICK, StopSide::Before),
                ]
            );
            assert_eq!(open(&collapsed[0]), (17, Opening::Bound));
        });
    }

    /// From -1003 the run ticks three times and then idles forever: its record closes the clock
    /// by a cycle after 3 elements. The values keep that closure, and a reader that knows END and
    /// UNDEF only is told the channel is open at 3, by the cycle.
    #[test]
    fn a_channel_closed_by_a_cycle_is_stated_open_with_its_reason() {
        on_a_big_stack(|| {
            let validator = validator();
            let tests = [test_from("idle", -1003, CrashPolicy::Reject)];
            let campaign = campaign(&validator, &tests, DEPTH);
            let declared = observe(vec![clock(Stutter::Collapse)], Vec::new());
            let values = values_of(&campaign, declared, &["clock"]).unwrap();
            assert_eq!(
                values[0].elements,
                [
                    int_at(-1003, 0, TICK, StopSide::Before),
                    int_at(-1002, 1, TICK, StopSide::Before),
                    int_at(-1001, 3, TICK, StopSide::Before),
                ]
            );
            assert_eq!(values[0].end, ChannelEnd::Closed(Closure::Cycle));
            let ValuesEnd::Open {
                index,
                opening,
                reason,
            } = values[0].ending()
            else {
                panic!("a cycle is stated open");
            };
            assert_eq!((index, opening), (3, Opening::Cycle));
            assert!(reason.contains("returned to an earlier state"), "{reason}");
        });
    }

    /// Under a front end's functions an element's value is the document they give
    /// ([`Halved`]: the even counts, halved); under an observer that gives no evaluator each tick
    /// is an element whose content is undecided, as the record holds it.
    #[test]
    fn a_front_ends_values_and_undecided_elements_are_kept_as_the_record_holds_them() {
        on_a_big_stack(|| {
            let validator = validator();
            let tests = [test("console")];
            let campaign = campaign(&validator, &tests, DEPTH);
            let halved = with_functions(
                observe(vec![clock(Stutter::Collapse)], Vec::new()),
                serde_json::json!({"halved": 1}),
                Halved,
            );
            let values = values_of(&campaign, halved, &["clock"]).unwrap();
            assert_eq!(values[0].elements.len(), 8);
            for (half, element) in values[0].elements.iter().enumerate() {
                assert_eq!(element.element, Element::Evaluated(serde_json::json!(half)));
                assert_eq!(element.depth, 3 * u64::try_from(half).unwrap());
            }
            let unloaded = with_functions(
                observe(vec![clock(Stutter::Count)], Vec::new()),
                serde_json::json!({"unloaded": {"filtered": false}}),
                Unloaded {
                    cells: Vec::new(),
                    filtered: false,
                },
            );
            let values = values_of(&campaign, unloaded, &["clock"]).unwrap();
            assert_eq!(values[0].elements.len(), 16);
            assert!(
                values[0]
                    .elements
                    .iter()
                    .all(|element| element.element == Element::Undecided)
            );
        });
    }
}

/// R2-1: a test's stop set (`Observe::with_test_stops`). A difference on a channel outside it
/// latches at a mark and the request goes on; the run's own slots are judged at its first
/// decided difference, as without a set, and what the request found past it is the outcome
/// record (`RunNotes::outcome`). A trace holds cell handles, which compare by term node identity,
/// so two runs' verdicts are compared by their printed form.
mod latch {
    use super::*;
    use kink_campaign::{
        ChannelOutcome, Closure, ExecutionFailureKind, Extent, Outcome, SideRun, Stop, StopOracle,
        StopWhen,
    };
    use kink_native::execution::{StopArrival, StopCondition, StopDecision, StopRules};

    /// `options` with each test of `ids` given the stop set `stops`.
    fn stopping(options: RunOptions, ids: &[&str], stops: &[&str]) -> RunOptions {
        let mut observe = options.observe;
        for id in ids {
            observe = observe.with_test_stops(id, stops.iter().map(|name| (*name).to_owned()));
        }
        RunOptions { observe, ..options }
    }

    fn printed<T: std::fmt::Debug>(value: &T) -> String {
        format!("{value:?}")
    }

    /// The one mutant's outcome record of the one test.
    fn outcome(run: &CampaignRun) -> &Outcome {
        run.mutants[0].evidence[0]
            .notes
            .outcome
            .as_deref()
            .unwrap_or_else(|| panic!("no outcome record: {:?}", run.mutants[0].evidence[0]))
    }

    fn channel<'o>(outcome: &'o Outcome, name: &str) -> &'o ChannelOutcome {
        outcome
            .channels
            .iter()
            .find(|channel| channel.name == name)
            .unwrap_or_else(|| panic!("no channel {name}: {outcome:?}"))
    }

    fn outcomes(run: &CampaignRun) -> &[OracleOutcome] {
        match &run.mutants[0].plan.tests[0].run {
            TestRun::Compared(outcomes) => outcomes,
            other => panic!("not compared: {other:?}"),
        }
    }

    /// The run under a stop set, `narrow`, is the run without one, `plain`, for everything the
    /// campaign judges: the baseline, the plan, the report, the score and the observation
    /// verdict (its position, element and cycle).
    fn same_kill(plain: &CampaignRun, narrow: &CampaignRun) {
        assert_eq!(printed(&narrow.baseline), printed(&plain.baseline));
        assert_eq!(narrow.mutants[0].plan, plain.mutants[0].plan);
        assert_eq!(narrow.mutants[0].report, plain.mutants[0].report);
        assert_eq!(narrow.score, plain.score);
        assert_eq!(printed(&verdict(narrow)), printed(&verdict(plain)));
    }

    /// The run of `generation` under `options`, and under them with the empty stop set for each
    /// test of `ids`, which judge alike ([`same_kill`]).
    fn both(
        campaign: &Campaign<'_>,
        generation: &CandidateGeneration<'_>,
        options: RunOptions,
        ids: &[&str],
    ) -> (CampaignRun, CampaignRun) {
        let plain = run(campaign, generation, options);
        let narrow = run(campaign, generation, stopping(options, ids, &[]));
        same_kill(&plain, &narrow);
        (plain, narrow)
    }

    /// The polls of the request without a stop set of `generation`'s mutant under `clock`: the
    /// least work budget with room for it.
    fn plain_polls(campaign: &Campaign<'_>, generation: &CandidateGeneration<'_>) -> u64 {
        let plain = run(
            campaign,
            generation,
            observe(vec![clock(Stutter::Collapse)], Vec::new()),
        );
        plain.mutants[0].evidence[0].notes.polls.unwrap()
    }

    /// extra's -1 becomes 0 on `choice.k`: the third path's item 3 is found where it finishes,
    /// after another path finished, so a leaf of the run stands before the difference. The mark
    /// carries the leaves the request a `Differs` answer there ends would list, so the kill at it
    /// is that request's kill, and the request goes on past it to its end: its record is complete.
    #[test]
    fn a_run_with_a_leaf_before_the_difference_latches() {
        on_a_big_stack(|| {
            let validator = NativeValidator::bind(
                support::load_path(&support::dir().join("choice.k"), "CHOICE"),
                CompileOptions::default(),
            );
            let tests = [several_paths_test(0)];
            let campaign = Campaign {
                module: "CHOICE",
                ..campaign(&validator, &tests, 8)
            };
            let generation = replaced(validator.baseline(), "CHOICE.extra", "-1", "0");
            let finished = observe(
                vec![PointClass {
                    name: "finished".into(),
                    before: BTreeSet::new(),
                    after: BTreeSet::from(["CHOICE.finish".to_owned()]),
                    cells: Vec::new(),
                    stutter: Stutter::Collapse,
                }],
                vec![out("finished")],
            );
            let (plain, narrow) = both(&campaign, &generation, finished, &["choice-0"]);
            assert_eq!(plain.mutants[0].report.status, MutantStatus::Killed);
            let complete = outcome(&narrow);
            assert_eq!(complete.extent, Extent::Complete, "{complete:?}");
            let request = complete.evidence.as_ref().expect("the request latched");
            assert!(matches!(request.run, SideRun::Sides { .. }), "{request:?}");
            assert!(!complete.contradicted_later);
            assert_eq!(request.ends.len(), 3, "{request:?}");

            // left's item 1 becomes 3: its path's item is found at its finish, the second arrival
            // at `finish`, after another path finished. A stop condition at each arrival at
            // `finish` is refused at the third, past the latch: the latched request fails there,
            // and the kill at the mark, on the leaves listed at it, stands.
            let stop = Stop::new(
                StopRules {
                    before: vec!["CHOICE.finish".to_owned()],
                    after: Vec::new(),
                },
                std::num::NonZeroU64::MIN,
            )
            .unwrap()
            .with_when(StopWhen::new(
                serde_json::json!({"condition": "refused at the third finish"}),
                std::sync::Arc::new(RefusedAt(3)),
            ));
            let conditioned = RunOptions { stop, ..finished };
            let generation = replaced(validator.baseline(), "CHOICE.left", "1", "3");
            let (plain, narrow) = both(&campaign, &generation, conditioned, &["choice-0"]);
            assert_eq!(plain.mutants[0].report.status, MutantStatus::Killed);
            let request = outcome(&narrow)
                .evidence
                .as_ref()
                .expect("the request latched");
            assert_eq!(
                request.run,
                SideRun::Failed(ExecutionFailureKind::StopCondition),
                "{request:?}"
            );
        });
    }

    /// A stop condition that is no stop event at the first `n - 1` arrivals of a request and is
    /// refused at the `n`th.
    struct RefusedAt(usize);

    impl StopOracle for RefusedAt {
        fn cells(&self) -> &[Vec<String>] {
            &[]
        }

        fn with_condition(
            &self,
            body: &mut dyn FnMut(&mut dyn StopCondition),
        ) -> Result<(), String> {
            let mut seen = 0;
            let refused = self.0;
            let mut condition = move |_: &StopArrival<'_>| {
                seen += 1;
                if seen < refused {
                    StopDecision::Fails
                } else {
                    StopDecision::Refused(format!("arrival {seen}"))
                }
            };
            body(&mut condition);
            Ok(())
        }
    }

    /// The test of `choice.k` from `count` (`several_paths::test`).
    fn several_paths_test(count: i64) -> TestCase {
        let initial = support::initial_state(support::app("Lblrun", Vec::new()), "SortCmd");
        let Pattern::Application { symbol, arguments } = &initial else {
            unreachable!("a configuration is an application");
        };
        let cell = |name: &str, content: Pattern| {
            support::app(&format!("Lbl'-LT-'{name}'-GT-'"), vec![content])
        };
        TestCase {
            start_readings: Vec::new(),
            id: format!("choice-{count}"),
            initial_state: Pattern::Application {
                symbol: symbol.clone(),
                arguments: vec![
                    arguments[0].clone(),
                    cell("n", support::int(count)),
                    cell("out", support::app("Lbl'Stop'List", Vec::new())),
                    arguments[1].clone(),
                ],
            },
            oracles: vec![
                OracleDeclaration::new(
                    CrashPolicy::Reject,
                    Projection::State(StateProjection::ExitStop {
                        exit_code_cell: None,
                    }),
                )
                .unwrap(),
            ],
        }
    }

    /// The point class `phases`: `<phase>` after each tick, counted.
    fn phases() -> PointClass {
        PointClass {
            name: "phases".into(),
            before: BTreeSet::new(),
            after: BTreeSet::from([TICK.to_owned()]),
            cells: vec!["phase".into()],
            stutter: Stutter::Count,
        }
    }

    /// tick's phase step 1 (the one beside `P`) becomes 0.
    fn phase_held(baseline: &Baseline) -> CandidateGeneration<'_> {
        let at = token(baseline, TICK, "1", Some("P"));
        let patch = Patch::new(vec![Edit::ReplaceTerm {
            expected: baseline.term(&at).unwrap().clone(),
            at: at.clone(),
            replacement: Term::Token {
                token: "0".into(),
                sort: Sort::new("Int"),
            },
        }])
        .unwrap();
        generation(baseline, TICK, (at, patch))
    }

    /// From 999999 the baseline ticks twice (phases 1 and 2) and halts. With tick's phase step 0
    /// the mutant's phases are 0 and 0: it differs at `phases` 0. Without a stop set its request
    /// ends there: the record is cut, its end slot unknown, `phases` killed at the request's leaf
    /// and `clock` open. With the stop set `clock` the request goes on past the latch: the mutant
    /// ticks twice at the same counts and halts with phase 0, so its end differs from the
    /// baseline's, its clock agrees to its end (2 elements, closed by END), and `phases` keeps its
    /// first difference at mark 0 and closes by END after 2 elements. The run's own slots are the
    /// cut request's either way.
    #[test]
    fn a_latched_request_goes_on_to_its_end() {
        on_a_big_stack(|| {
            let validator = validator();
            let tests = [test_from("t", 999_999, CrashPolicy::Reject)];
            let campaign = campaign(&validator, &tests, DEPTH);
            let generation = phase_held(validator.baseline());
            let options = observe(vec![clock(Stutter::Collapse), phases()], Vec::new());
            let plain = run(&campaign, &generation, options);
            assert_eq!(plain.mutants[0].report.status, MutantStatus::Killed);
            assert_eq!(verdict(&plain).position, position("phases", 0, false));
            assert_eq!(
                outcomes(&plain),
                [OracleOutcome::Unknown, OracleOutcome::Distinguish]
            );
            let cut = outcome(&plain);
            assert_eq!(cut.extent, Extent::Cut);
            assert_eq!(cut.outcomes, [OracleOutcome::Unknown]);
            assert_eq!(
                channel(cut, "clock").verdict.outcome,
                OracleOutcome::Unknown
            );
            assert_eq!(channel(cut, "clock").count, Some((1, None)));
            let held = channel(cut, "phases");
            assert_eq!(held.verdict.outcome, OracleOutcome::Distinguish);
            assert_eq!(
                held.difference.map(|at| (at.index, at.mark)),
                Some((0, None))
            );

            let narrow = run(
                &campaign,
                &generation,
                stopping(options, &["t"], &["clock"]),
            );
            same_kill(&plain, &narrow);
            let complete = outcome(&narrow);
            assert_eq!(complete.extent, Extent::Complete);
            assert!(!complete.diverged);
            assert_eq!(complete.outcomes, [OracleOutcome::Distinguish]);
            let request = complete.evidence.as_ref().unwrap();
            assert_eq!(request.ends.len(), 1);
            assert!(matches!(request.run, SideRun::Sides { .. }));
            let clock = channel(complete, "clock");
            assert_eq!(clock.verdict.outcome, OracleOutcome::Agree, "{clock:?}");
            assert!(clock.verdict.horizon.is_empty());
            assert_eq!(clock.count, Some((2, Some(Closure::End))));
            assert_eq!(clock.difference, None);
            let held = channel(complete, "phases");
            assert_eq!(held.verdict.position, position("phases", 0, false));
            assert_eq!(
                held.difference.map(|at| (at.index, at.mark)),
                Some((0, Some(0)))
            );
            assert_eq!(held.count, Some((2, Some(Closure::End))));
        });
    }

    const TOP: &str = "Lbl'-LT-'generatedTop'-GT-'";
    const PHASE: &str = "Lbl'-LT-'phase'-GT-'";

    /// A stop condition at each arrival at `stall`: not a stop event where the phase is 0, refused
    /// everywhere else.
    struct FirstStallOnly;

    impl StopOracle for FirstStallOnly {
        fn cells(&self) -> &[Vec<String>] {
            &[]
        }

        fn with_condition(
            &self,
            body: &mut dyn FnMut(&mut dyn StopCondition),
        ) -> Result<(), String> {
            // The arrival's `<phase>` cell, `<phase> 0 </phase>` at the first stall.
            let mut condition = |arrival: &StopArrival<'_>| match &arrival.cell(&[TOP, PHASE]) {
                Some(Pattern::Application { arguments, .. })
                    if matches!(
                        arguments.as_slice(),
                        [Pattern::DomainValue { value, .. }]
                            if value.as_utf8().is_ok_and(|phase| phase == "0")
                    ) =>
                {
                    StopDecision::Fails
                }
                _ => StopDecision::Refused("past the first stall".to_owned()),
            };
            body(&mut condition);
            Ok(())
        }
    }

    /// From 1000001 the baseline halts at once; with halt's bound 1000001 the mutant stalls
    /// forever, its first stall's content distinguished from the baseline's END. With the stop
    /// set `clock` the difference latches and the request goes on, so whatever ends it after the
    /// mark leaves the kill at the mark the request without a set makes (status, killer, verdict),
    /// and only the record says how the request ended:
    /// - a work budget: the request is poll-bound, its end slot unknown;
    /// - the clock: the request timed out;
    /// - a stop condition refused at the second stall: the request failed (`stop-condition`).
    #[test]
    fn a_latched_kill_holds_whatever_ends_the_request() {
        on_a_big_stack(|| {
            let validator = validator();
            let tests = [test_from("t", 1_000_001, CrashPolicy::Reject)];
            let generation = replaced(validator.baseline(), HALT, "1000000", "1000001");
            let points = || observe(vec![clock(Stutter::Collapse), stalled()], Vec::new());
            let check = |campaign: &Campaign<'_>, options: RunOptions| {
                let plain = run(campaign, &generation, options);
                assert_eq!(
                    plain.mutants[0].report.status,
                    MutantStatus::Killed,
                    "{:?}",
                    plain.mutants[0]
                );
                assert_eq!(verdict(&plain).position, position("stalled", 0, false));
                let narrow = run(campaign, &generation, stopping(options, &["t"], &["clock"]));
                same_kill(&plain, &narrow);
                let complete = outcome(&narrow).clone();
                let stalled = channel(&complete, "stalled");
                assert_eq!(stalled.verdict.outcome, OracleOutcome::Distinguish);
                assert_eq!(stalled.difference.map(|at| at.mark), Some(Some(0)));
                complete
            };

            let bounded = campaign(&validator, &tests, 10_000);
            let budget = RunOptions {
                work: WorkBudget::Calibrated {
                    factor: 1,
                    floor: 200,
                },
                ..points()
            };
            let complete = check(&bounded, budget);
            let request = complete.evidence.as_ref().unwrap();
            assert!(request.notes.poll_bound, "{request:?}");
            assert_eq!(complete.outcomes, [OracleOutcome::Unknown]);
            assert!(!complete.diverged);

            let mut clocked = campaign(&validator, &tests, u64::MAX);
            clocked.budget.time = Duration::from_secs(2);
            let complete = check(&clocked, points());
            let request = complete.evidence.as_ref().unwrap();
            assert_eq!(
                request.run,
                SideRun::Failed(ExecutionFailureKind::TimeLimit),
                "{request:?}"
            );
            assert_eq!(complete.outcomes, Vec::<OracleOutcome>::new());

            let stop = Stop::new(
                StopRules {
                    before: vec![STALL.to_owned()],
                    after: Vec::new(),
                },
                std::num::NonZeroU64::MIN,
            )
            .unwrap()
            .with_when(StopWhen::new(
                serde_json::json!({"condition": "first stall only"}),
                std::sync::Arc::new(FirstStallOnly),
            ));
            let conditioned = RunOptions { stop, ..points() };
            let complete = check(&bounded, conditioned);
            let request = complete.evidence.as_ref().unwrap();
            assert_eq!(
                request.run,
                SideRun::Failed(ExecutionFailureKind::StopCondition),
                "{request:?}"
            );
        });
    }

    mod kink_tier {
        use super::*;

        /// A kill at a mark is the kill the request without a stop set makes at the same point: on
        /// every fixture of this file whose mutant differs at a point, the empty stop set (every
        /// difference latches) gives the same verdict, killer and reason. Where the difference is at
        /// a point the request goes on past it (a latch, its own evidence in the record, extent
        /// complete); where it is read where the path ended or at a return, there is nothing to latch
        /// and the request is the one without a set. A run that split with a leaf before the
        /// difference does not latch (the third behaviour of `choice.k`, found after a path finished):
        /// its request ends there, extent cut, as without a set.
        #[test]
        #[ignore = "kink"]
        fn a_kill_at_a_mark_is_the_cut_kill() {
            on_a_big_stack(|| {
                let validator = validator();
                let baseline = validator.baseline();
                let console = [test("console")];
                let long = campaign(&validator, &console, DEPTH);
                let latched = |run: &CampaignRun| {
                    let outcome = outcome(run);
                    assert_eq!(outcome.extent, Extent::Complete, "{outcome:?}");
                    assert!(outcome.evidence.is_some(), "{outcome:?}");
                };
                let cut = |run: &CampaignRun| {
                    let outcome = outcome(run);
                    assert_eq!(outcome.extent, Extent::Cut, "{outcome:?}");
                    assert!(outcome.evidence.is_none(), "{outcome:?}");
                };

                // tick's count step 2: clock 1 of a prefix program.
                let faster = replaced(baseline, TICK, "1", "2");
                let collapsed = observe(vec![clock(Stutter::Collapse)], Vec::new());
                let (plain, narrow) = both(&long, &faster, collapsed, &["console"]);
                assert_eq!(plain.mutants[0].report.status, MutantStatus::Killed);
                assert_eq!(verdict(&plain).position, position("clock", 1, false));
                cut(&plain);
                latched(&narrow);
                // A stop set of every channel is no stop set: the requests are alike, evidence and all.
                let every = run(
                    &long,
                    &faster,
                    stopping(collapsed, &["console"], &["clock"]),
                );
                assert_eq!(printed(&every.mutants), printed(&plain.mutants));

                // tick's count step 0: clock 1 counted, out 0 by the log.
                let idle = replaced(baseline, TICK, "1", "0");
                let counted = observe(vec![clock(Stutter::Count)], Vec::new());
                let (plain, narrow) = both(&long, &idle, counted, &["console"]);
                assert_eq!(verdict(&plain).position, position("clock", 1, false));
                latched(&narrow);
                let logged = observe(vec![clock(Stutter::Collapse)], vec![out("clock")]);
                let (plain, narrow) = both(&long, &idle, logged, &["console"]);
                assert_eq!(verdict(&plain).position, position("out", 0, false));
                latched(&narrow);

                // tick's count step 2 then an undecided element: out 0 before the residue.
                let emits = observe(vec![emitted()], vec![out("emitted")]);
                let (plain, narrow) = both(&long, &faster, emits, &["console"]);
                assert_eq!(verdict(&plain).position, position("out", 0, false));
                latched(&narrow);

                // Under a work budget with room for the request up to its difference only: the
                // latched request goes on to the bound, and the kill at the mark stands.
                let budget = RunOptions {
                    work: WorkBudget::Calibrated {
                        factor: 0,
                        floor: plain_polls(&long, &faster),
                    },
                    ..collapsed
                };
                let (plain, narrow) = both(&long, &faster, budget, &["console"]);
                assert_eq!(plain.mutants[0].report.status, MutantStatus::Killed);
                assert!(!plain.mutants[0].evidence[0].notes.poll_bound);
                let request = outcome(&narrow).evidence.as_ref().unwrap();
                assert!(request.notes.poll_bound, "{request:?}");

                // halt's bound 2: END read where the path ended, nothing to latch.
                let early = replaced(baseline, HALT, "1000000", "2");
                let (plain, narrow) = both(&long, &early, collapsed, &["console"]);
                assert_eq!(verdict(&plain).position, position("clock", 3, true));
                assert_eq!(outcome(&narrow).extent, Extent::Complete);
                assert!(outcome(&narrow).evidence.is_none());

                // idle's -1000 becomes 3: the difference at a return, nothing to latch.
                let returns = replaced(baseline, IDLE, "-1000", "3");
                let (plain, narrow) = both(&long, &returns, collapsed, &["console"]);
                assert_eq!(verdict(&plain).cycle, Some((5, 6)));
                assert_eq!(outcome(&plain).extent, Extent::Complete);
                assert!(outcome(&narrow).evidence.is_none());

                // jump's -1 becomes 1: a difference of prefix sets on a path of a run that split.
                let branching = replaced(baseline, "CONSOLE.jump", "-1", "1");
                let (plain, _) = both(&long, &branching, counted, &["console"]);
                assert_eq!(plain.mutants[0].report.status, MutantStatus::Killed);
            });
        }
    }
}

/// R2-1, cycle reading B: a mutant's request whose one path returns to an earlier state of itself
/// at a settled leaf proves that the run never ends, so its set of ends is empty, and every state
/// slot compares that empty set, in the run's own slots and in its outcome record. From 999999 the
/// baseline ticks twice and halts (`done`, a clean ground end, no prefix program); idle's -1000
/// becomes 1000000, so after its first tick the mutant idles forever (phase 7, then 7 again).
mod no_end {
    use super::*;
    use kink_campaign::{Closure, Extent};

    fn outcomes(run: &CampaignRun) -> &[OracleOutcome] {
        match &run.mutants[0].plan.tests[0].run {
            TestRun::Compared(outcomes) => outcomes,
            other => panic!("not compared: {other:?}"),
        }
    }

    fn idles(validator: &NativeValidator) -> CandidateGeneration<'_> {
        replaced(validator.baseline(), IDLE, "-1000", "1000000")
    }

    /// The clock is silent after one element where the baseline's holds two and END: the
    /// observation slot kills at the return, as before, and the whole-term slot, which v4 left
    /// unknown, now distinguishes the empty set of ends from the baseline's `done`.
    #[test]
    fn a_return_is_the_empty_set_of_ends_in_the_runs_own_slots() {
        on_a_big_stack(|| {
            let validator = validator();
            let tests = [test_from("t", 999_999, CrashPolicy::Reject)];
            let campaign = campaign(&validator, &tests, DEPTH);
            let killed = run(
                &campaign,
                &idles(&validator),
                observe(vec![clock(Stutter::Collapse)], Vec::new()),
            );
            assert_eq!(killed.mutants[0].report.status, MutantStatus::Killed);
            let verdict = verdict(&killed);
            assert_eq!(verdict.position, position("clock", 1, false));
            assert!(verdict.cycle.is_some());
            assert_eq!(
                outcomes(&killed),
                [OracleOutcome::Distinguish, OracleOutcome::Distinguish]
            );
            let outcome = killed.mutants[0].evidence[0]
                .notes
                .outcome
                .as_deref()
                .unwrap();
            assert_eq!(outcome.extent, Extent::Complete);
            assert!(outcome.diverged);
            assert_eq!(outcome.outcomes, [OracleOutcome::Distinguish]);
            assert_eq!(outcome.channels[0].count, Some((1, Some(Closure::Cycle))));
        });
    }

    /// Under an observer that gives no request an evaluator, the clock's filter is unknown at
    /// every tick: both sides' clocks open at their first point, so the return finds no
    /// difference on any channel, and the observation slot agrees up to the horizon 0. v4 left
    /// the mutant `unknown` (its end slot undecided); the empty set of ends now distinguishes from
    /// the baseline's end, and the mutant is killed by its end slot alone.
    #[test]
    fn a_cycling_mutant_with_no_channel_difference_is_killed_by_its_ends() {
        on_a_big_stack(|| {
            let validator = validator();
            let tests = [test_from("t", 999_999, CrashPolicy::Reject)];
            let campaign = campaign(&validator, &tests, DEPTH);
            let options = with_functions(
                observe(vec![clock(Stutter::Count)], Vec::new()),
                serde_json::json!({"unloaded": {"filtered": true}}),
                Unloaded {
                    cells: Vec::new(),
                    filtered: true,
                },
            );
            let killed = run(&campaign, &idles(&validator), options);
            let verdict = verdict(&killed);
            assert_eq!(verdict.outcome, OracleOutcome::Agree, "{verdict:?}");
            assert!(verdict.cycle.is_some(), "{verdict:?}");
            assert_eq!(
                outcomes(&killed),
                [OracleOutcome::Distinguish, OracleOutcome::Agree]
            );
            assert_eq!(killed.mutants[0].report.status, MutantStatus::Killed);
        });
    }

    /// The point class `idled`: `<phase>` before each idle, collapsed (1, then 7 for good).
    fn idled() -> PointClass {
        PointClass {
            name: "idled".into(),
            before: BTreeSet::from([IDLE.to_owned()]),
            after: BTreeSet::new(),
            cells: vec!["phase".into()],
            stutter: Stutter::Collapse,
        }
    }

    /// The baseline never idles, so `idled` differs at its first element, before the return.
    /// Without a stop set the request ends there: the run is killed at `idled` 0 with its end
    /// slot unknown. With the stop set `clock` the difference latches and the request goes on to
    /// the return: the run's own slots are the cut request's (the return comes after the run's
    /// first decided difference, so they read no end), and the record holds the divergence, its
    /// end slot distinguishing, `clock` closed by the return after 1 element (a difference at the
    /// request's own leaf), and `idled` (latched at mark 0, where it also passed the baseline's
    /// count of none) settled with 2 elements, not closed by the return since it took an element
    /// in the loop (R3-4).
    #[test]
    fn a_return_after_a_latch_is_in_the_record_only() {
        on_a_big_stack(|| {
            let validator = validator();
            let tests = [test_from("t", 999_999, CrashPolicy::Reject)];
            let campaign = campaign(&validator, &tests, DEPTH);
            let generation = idles(&validator);
            let options = observe(vec![clock(Stutter::Collapse), idled()], Vec::new());
            let plain = run(&campaign, &generation, options);
            assert_eq!(plain.mutants[0].report.status, MutantStatus::Killed);
            assert_eq!(verdict(&plain).position, position("idled", 0, false));
            assert_eq!(
                outcomes(&plain),
                [OracleOutcome::Unknown, OracleOutcome::Distinguish]
            );
            let narrow = run(
                &campaign,
                &generation,
                RunOptions {
                    observe: options.observe.with_test_stops("t", ["clock".to_owned()]),
                    ..options
                },
            );
            assert_eq!(narrow.mutants[0].plan, plain.mutants[0].plan);
            assert_eq!(narrow.mutants[0].report, plain.mutants[0].report);
            assert_eq!(
                format!("{:?}", verdict(&narrow)),
                format!("{:?}", verdict(&plain))
            );
            let outcome = narrow.mutants[0].evidence[0]
                .notes
                .outcome
                .as_deref()
                .unwrap();
            assert_eq!(outcome.extent, Extent::Complete);
            assert!(outcome.diverged, "{outcome:?}");
            assert_eq!(outcome.outcomes, [OracleOutcome::Distinguish]);
            let [clock, idled] = &outcome.channels[..] else {
                panic!("two channels: {outcome:?}");
            };
            assert_eq!(clock.verdict.position, position("clock", 1, false));
            assert_eq!(clock.difference.map(|at| at.mark), Some(None));
            assert_eq!(clock.count, Some((1, Some(Closure::Cycle))));
            assert_eq!(idled.verdict.position, position("idled", 0, false));
            assert_eq!(idled.difference.map(|at| at.mark), Some(Some(0)));
            // `idled` settled at its first element (the baseline's channel is closed with none, so
            // that element both differs and passes its count, R3-1): its later elements add to no
            // progress, and the element it took in the loop (7, at the step out of the earlier
            // state; collapsed on every later pass, which the probe does not tell) keeps the
            // return from closing it (R3-4). Its count is the one decided at the pass.
            assert_eq!(idled.count, Some((2, None)));
            assert_eq!(
                idled.passed,
                Some(kink_campaign::CountPassed {
                    baseline: 0,
                    mark: Some(0),
                    decided: true,
                })
            );
        });
    }
}
