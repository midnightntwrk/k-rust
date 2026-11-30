//! Re-pin R0c-fix-2 (to k-rust 501f18b9; Sebastien's decision of 2026-10-17, "false claims in
//! mutants: remove unbacked claims"): kink builds every mutant without the trusted
//! claims its edit leaves unbacked (kink-patch `ClaimSupport::withdraw`), so the mutant is a
//! consistent theory k-rust executes without trusting them, and every test runs on it. The
//! baseline keeps its claims, a trusted premise, and the per-test contradicted-claim guard stays
//! the guard for them.
//!
//! Re-pin R0c-fix-3 (decisions log 2026-10-17, "inconsistent mutants"): the claim-free mutant must
//! also be a theory with models where its edit can change one, by k-rust's critical-pair check
//! over the equations of every symbol the edit redefines or reaches (kink-native `consistency`),
//! and the reach follows kompile's overload axioms.

#[path = "../../../testdata/k/support.rs"]
mod support;

use std::collections::BTreeSet;
use std::path::Path;
use std::time::Duration;

use k_rust::kast::{Sort, Term};
use k_rust::kompile::CompileOptions;
use k_rust::kompile::initial_configuration::{kore_application, kore_sort};
use k_rust::kore::ast::Pattern;
use kink_campaign::{
    Campaign, CampaignFailureKind, CampaignRun, CrashPolicy, ExecutionFailureKind, MutantRun,
    MutantScopeFailure, MutantStatus, OracleDeclaration, OracleOutcome, Projection, ScheduleMode,
    SideRun, StateProjection, TestCase, TestEvidence, TestRun, run_campaign,
};
use kink_native::{NativeValidator, execution::ExecutionBudget};
use kink_patch::{
    Baseline, CandidateGeneration, Claim, ClaimSupport, Edit, Patch, SelectionPolicy,
    SentenceOrigin, SiteSelector, TermRef, derive_sites, select,
};
use kink_pattern::ExecutionTerminalKind;

fn oracles() -> Vec<OracleDeclaration> {
    [
        StateProjection::ExitStop {
            exit_code_cell: None,
        },
        StateProjection::WholeTerm,
    ]
    .into_iter()
    .map(|p| OracleDeclaration::new(CrashPolicy::Reject, Projection::State(p)).unwrap())
    .collect()
}

fn normal(_: &Pattern) -> ExecutionTerminalKind {
    ExecutionTerminalKind::Normal
}

/// The validator of `testdata/k/r0c/<name>.k`, its main module the upper-cased name.
fn validator(name: &str) -> NativeValidator {
    NativeValidator::bind(
        support::load_path(
            &Path::new(support::DIR).join(format!("r0c/{name}.k")),
            &name.to_ascii_uppercase(),
        ),
        CompileOptions::default(),
    )
}

fn test(id: &str, program: Pattern) -> TestCase {
    TestCase {
        start_readings: Vec::new(),
        id: id.into(),
        initial_state: support::initial_state(program, "SortProg"),
        oracles: oracles(),
    }
}

fn campaign<'a>(
    validator: &'a NativeValidator,
    module: &'a str,
    tests: &'a [TestCase],
) -> Campaign<'a> {
    Campaign {
        validator,
        module,
        observation: &[],
        classify: &normal,
        tests,
        budget: ExecutionBudget {
            time: Duration::from_secs(60),
            max_simplification_iterations: 10_000,
            max_depth: Some(100),
            max_breadth: None,
        },
    }
}

/// The paths of every `Int` token `token` in the body or condition of the rule labelled `rule`.
fn tokens(baseline: &Baseline, rule: &str, token: &str) -> Vec<TermRef> {
    fn walk(
        b: &Baseline,
        at: &kink_patch::SentenceRef,
        path: &mut Vec<u32>,
        token: &str,
        out: &mut Vec<TermRef>,
    ) {
        let here = TermRef::new(at.clone(), path.as_slice());
        let Some(term) = b.term(&here) else { return };
        if matches!(term.unannotated(), Term::Token { token: t, .. } if t == token) {
            out.push(here);
        }
        for index in 0.. {
            path.push(index);
            if b.term(&TermRef::new(at.clone(), path.as_slice())).is_none() {
                path.pop();
                break;
            }
            walk(b, at, path, token, out);
            path.pop();
        }
    }
    let mut out = Vec::new();
    // The body, then the condition.
    for root in [0, 1] {
        walk(
            baseline,
            &support::rule(baseline, rule),
            &mut vec![root],
            token,
            &mut out,
        );
    }
    out
}

/// The one-candidate generation whose patch replaces the only `Int` token `from` of the rule
/// labelled `rule` by `to`.
fn literal<'b>(
    baseline: &'b Baseline,
    rule: &str,
    from: &str,
    to: &str,
) -> CandidateGeneration<'b> {
    let [at] = tokens(baseline, rule, from)
        .try_into()
        .unwrap_or_else(|found: Vec<_>| panic!("one literal {from} in {rule}: {found:?}"));
    let patch = Patch::new(vec![Edit::ReplaceTerm {
        expected: baseline.term(&at).expect("a baseline term").clone(),
        at,
        replacement: Term::Token {
            token: to.into(),
            sort: Sort::new("Int"),
        },
    }])
    .unwrap();
    let discovery = derive_sites(
        baseline,
        rule,
        &[
            SiteSelector::RuleLabel(rule.into()),
            SiteSelector::Path(vec![0]),
        ],
    )
    .unwrap();
    let generation = select(&discovery, SelectionPolicy::Each, 1)
        .unwrap()
        .fold(rule, |_| patch.clone())
        .unwrap();
    assert_eq!(generation.candidates().len(), 1);
    generation
}

fn on_a_big_stack(work: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(work)
        .unwrap()
        .join()
        .unwrap();
}

/// Each claim by (production symbol or rule label without its module, key), for the main
/// module's sentences.
fn named(baseline: &Baseline, module: &str, claims: &[Claim]) -> Vec<(String, String)> {
    let mut names = claims
        .iter()
        .filter_map(|claim| match &claim.origin {
            SentenceOrigin::Baseline(at) if at.module.starts_with(module) => {
                let sentence = baseline.sentence(at).expect("a baseline sentence");
                let name = match sentence {
                    k_rust::definition::Sentence::Production {
                        label: Some(label), ..
                    } => label.name.clone(),
                    sentence => sentence
                        .attributes()
                        .string(k_rust::definition::AttributeKey::Label)
                        .map(|label| label.trim_start_matches(&format!("{module}.")).to_owned())
                        .expect("a labelled rule"),
                };
                Some((name, claim.key.clone()))
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    names.sort();
    names
}

/// The test `id`'s baseline and mutant runs both gave sides: neither is excluded, so neither has
/// a leaf that contradicts a claim.
fn assert_clean(run: &CampaignRun, mutant: &MutantRun, id: &str) {
    let sides = |evidence: &[TestEvidence]| {
        evidence
            .iter()
            .find(|evidence| evidence.test_id == id)
            .map(|evidence| matches!(evidence.run, SideRun::Sides { .. }))
    };
    assert_eq!(sides(&run.baseline), Some(true), "{id}: baseline");
    assert_eq!(sides(&mutant.evidence), Some(true), "{id}: mutant");
}

fn pair(name: &str, key: &str) -> (String, String) {
    (name.to_owned(), key.to_owned())
}

/// Deliverable 6 (R0c-fix-1 review major, `r0c/scsib.k`): `siba`'s right-hand side applies
/// `andBool` over `10 /Int (I -Int 1) >Int 0`, which may be undefined, beside the same-priority
/// sibling `sibb`. On `sib(1)` k-rust drops `siba`'s undefined candidate and keeps `other()`,
/// where a short-circuiting backend also gives `res(false)`, so the static exclusion excludes the
/// definition and the baseline is refused (`short-circuit-reading`). Before R0c-fix-2 the mutant
/// `siba` with `I -Int 0` was killed by `sib(1)` in both schedules (baseline `{other()}`, mutant
/// `{res(false), other()}`).
#[test]
fn a_short_circuit_beside_a_same_priority_sibling_is_excluded() {
    on_a_big_stack(|| {
        let validator = validator("scsib");
        let baseline = validator.baseline();
        let generation = literal(baseline, "SCSIB.siba", "1", "0");
        let tests = [test("sib1", support::app("Lblsib", vec![support::int(1)]))];
        let campaign = campaign(&validator, "SCSIB", &tests);
        for schedule in [ScheduleMode::Full, ScheduleMode::FirstKill] {
            let failure = run_campaign(&campaign, &generation, schedule).expect_err("refused");
            assert_eq!(failure.kind(), CampaignFailureKind::BaselineOracleFailed);
            assert!(
                failure.to_string().contains("short-circuit-reading"),
                "{failure}"
            );
        }
    });
}

/// Deliverable 3: a mutant with no claim-free definition is unknown, never killed.
#[test]
fn a_refused_claim_free_mutant_is_unknown() {
    for failure in [
        MutantScopeFailure::UnsupportedClaims,
        MutantScopeFailure::StrippedClaimCompileFailure,
    ] {
        assert_eq!(failure.status(), MutantStatus::Unknown);
    }
}

/// Re-pin R0c-fix-3: the one-candidate generation of `patch`, an edit of the rule labelled `rule`.
fn generation<'b>(baseline: &'b Baseline, rule: &str, patch: &Patch) -> CandidateGeneration<'b> {
    let discovery = derive_sites(
        baseline,
        rule,
        &[
            SiteSelector::RuleLabel(rule.into()),
            SiteSelector::Path(vec![0]),
        ],
    )
    .unwrap();
    let generation = select(&discovery, SelectionPolicy::Each, 1)
        .unwrap()
        .fold(rule, |_| patch.clone())
        .unwrap();
    assert_eq!(generation.candidates().len(), 1);
    generation
}

/// The patch that removes `owise` from the rule labelled `rule` (catalogue v1 `drop-owise`).
fn drop_owise(baseline: &Baseline, rule: &str) -> Patch {
    let at = support::rule(baseline, rule);
    let expected = baseline
        .sentence(&at)
        .and_then(|sentence| {
            sentence
                .attributes()
                .value(k_rust::definition::AttributeKey::Owise)
        })
        .expect("an owise rule")
        .clone();
    Patch::new(vec![Edit::RemoveAttribute {
        at,
        key: "owise".into(),
        expected,
    }])
    .unwrap()
}

/// The mutant is refused for consistency before any test runs, in both schedules alike, as
/// `failure` (`InconsistentMutant` when the pair is shown to differ, `ConsistencyOpen` when the
/// check left it open), and its report names exactly the pair `first`/`second` (either order),
/// with `differs` as the failure says.
fn assert_inconsistent(mutant: &MutantRun, failure: MutantScopeFailure, first: &str, second: &str) {
    assert_eq!(mutant.report.status, MutantStatus::NotAdmitted);
    assert_eq!(mutant.plan.mutant_failure, Some(failure));
    let differs = failure == MutantScopeFailure::InconsistentMutant;
    assert!(
        mutant
            .report
            .inconsistent_pairs
            .iter()
            .all(|pair| pair.differs == differs),
        "{:?}",
        mutant.report.inconsistent_pairs
    );
    assert!(mutant.plan.tests.is_empty() && mutant.evidence.is_empty());
    assert!(mutant.report.killing_test_ids.is_empty());
    let pairs = mutant
        .report
        .inconsistent_pairs
        .iter()
        .map(|pair| {
            let mut names = [pair.first.clone(), pair.second.clone()];
            names.sort();
            names
        })
        .collect::<Vec<_>>();
    let mut expected = [first.to_owned(), second.to_owned()];
    expected.sort();
    assert_eq!(pairs, [expected], "{:?}", mutant.report.inconsistent_pairs);
}

/// Re-pin R0c-fix-3: an inconsistent mutant is invalid, like one that does not compile; so is
/// one whose pairs the check could not decide (`consistency-open`): neither has a verdict.
#[test]
fn an_inconsistent_mutant_is_invalid() {
    assert_eq!(
        MutantScopeFailure::InconsistentMutant.status(),
        MutantStatus::NotAdmitted
    );
    assert_eq!(
        MutantScopeFailure::ConsistencyOpen.status(),
        MutantStatus::NotAdmitted
    );
}

mod kink_tier {
    use super::*;

    /// Deliverable 5, the R0c-fix-1 review's critical probe (`r0c/tdcondb.k`, mutant `TDCONDB.tdeq`
    /// with `I +Int 0`): the edit of `td`'s equation leaves `td`'s `total` unbacked, so the mutant
    /// runs without it. On 0 the mutant's `td(0)` is `10 /Int 0`, undefined in every model of the
    /// claim-free mutant, so `chk`'s condition is undefined and the rule does not apply (`chk(0)`
    /// stuck), `cho` takes its `owise` rule (`no()`) and `k` its `owise` equation (`val(2)`), where
    /// the baseline gives `yes()`, `yes()` and `val(1)`: each is killed by its own test, in both
    /// schedules, on a consistent theory. Before R0c-fix-2 the same kills stood on the mutant that
    /// still claimed `td` total, an inconsistent theory at 0 (the review's critical defect). `sb(0)`
    /// (`td` beside a same-priority sibling) is killed too: the claim-free mutant's candidate to
    /// `val(td(0))` is undefined and k-rust drops it beside its sibling's successor `no()`, where
    /// the baseline gives `val(10)`; before, it was killed on the inconsistent mutant.
    ///
    /// `pr(0)` (`td` in the right-hand side of the higher-priority rule `prhi`) is killed too, on
    /// the reading it takes: the mutant's step from `pr(0)` is undefined at priority 10, and
    /// `prlo` (priority 20) applies there, so its successors depend on
    /// `rule-blocks-with-undefined-result` (none under `applied-blocks`, `no()` under
    /// `undefined-rhs-does-not-block`). That parameter is decided (`applied-blocks`, KCore's
    /// registry), and kink runs in default mode (kink-native `execution::READING_MODE`), so the
    /// step takes `applied-blocks`, which blocks `prlo`, and its leaf records the reading; the
    /// run's end differs from the baseline's `val(10)`. From k-rust's G1 fix (a0bcb81f5) to
    /// KDEFRUN it was `unknown`: a strict run stopped there, taking no reading. Before G1 it was
    /// killed as an undefined step without a reading; before R0c-fix-2 it was
    /// `Failed(ContradictedClaim)`.
    #[test]
    #[ignore = "kink"]
    fn a_condition_through_a_claim_the_edit_falsified_kills_on_the_claim_free_mutant() {
        on_a_big_stack(|| {
            let validator = validator("tdcondb");
            let baseline = validator.baseline();
            let generation = literal(baseline, "TDCONDB.tdeq", "1", "0");
            for (id, symbol) in [
                ("chk0", "Lblchk"),
                ("cho0", "Lblcho"),
                ("kv0", "Lblkv"),
                ("sb0", "Lblsb"),
            ] {
                let tests = [test(id, support::app(symbol, vec![support::int(0)]))];
                let campaign = campaign(&validator, "TDCONDB", &tests);
                for schedule in [ScheduleMode::Full, ScheduleMode::FirstKill] {
                    let run = run_campaign(&campaign, &generation, schedule).unwrap();
                    let [mutant] = run.mutants.as_slice() else {
                        panic!("one mutant")
                    };
                    assert_eq!(
                        named(baseline, "TDCONDB", &mutant.report.claims.withdrawn),
                        [pair("td", "total")],
                        "{id} {schedule:?}"
                    );
                    assert!(mutant.report.claims.unsupported.is_empty());
                    assert_eq!(mutant.plan.mutant_failure, None);
                    assert!(
                        matches!(&mutant.plan.tests[0].run, TestRun::Compared(outcomes)
                            if outcomes.contains(&OracleOutcome::Distinguish)),
                        "{id} {schedule:?}: {:?}",
                        mutant.plan.tests
                    );
                    assert_eq!(
                        mutant.report.status,
                        MutantStatus::Killed,
                        "{id} {schedule:?}"
                    );
                    assert_eq!(mutant.report.killing_test_ids, vec![id.to_owned()]);
                    assert_clean(&run, mutant, id);
                }
            }
            let tests = [test("pr0", support::app("Lblpr", vec![support::int(0)]))];
            let campaign = campaign(&validator, "TDCONDB", &tests);
            for schedule in [ScheduleMode::Full, ScheduleMode::FirstKill] {
                let run = run_campaign(&campaign, &generation, schedule).unwrap();
                let [mutant] = run.mutants.as_slice() else {
                    panic!("one mutant")
                };
                assert_eq!(
                    named(baseline, "TDCONDB", &mutant.report.claims.withdrawn),
                    [pair("td", "total")],
                    "pr0 {schedule:?}"
                );
                assert!(
                    matches!(&mutant.plan.tests[0].run, TestRun::Compared(outcomes)
                        if outcomes.contains(&OracleOutcome::Distinguish)),
                    "pr0 {schedule:?}: {:?}",
                    mutant.plan.tests
                );
                assert_eq!(
                    mutant.report.status,
                    MutantStatus::Killed,
                    "pr0 {schedule:?}"
                );
                assert_eq!(mutant.report.killing_test_ids, vec!["pr0".to_owned()]);
                assert_clean(&run, mutant, "pr0");
                // The kill rests on the decided reading the mutant's step took, recorded on its
                // leaf and so on the end the leaf reached.
                let evidence = mutant
                    .evidence
                    .iter()
                    .find(|evidence| evidence.test_id == "pr0")
                    .unwrap_or_else(|| panic!("pr0 {schedule:?}: no evidence"));
                assert_eq!(
                    evidence.end_readings.values().cloned().collect::<Vec<_>>(),
                    [BTreeSet::from([
                        "kk:t03-applied-rule-blocks#applied-blocks".to_owned()
                    ])],
                    "pr0 {schedule:?}: {:?}",
                    evidence.end_readings
                );
            }
        });
    }

    /// Deliverable 5 (transitive reach, `r0c/claimreach.k`): the mutant makes `f` partial at 0
    /// (`10 /Int (I +Int 0)`); `g`'s equation applies `f` and `h`'s condition applies `g`, so the
    /// claims of all three are removed, with `f`'s `smtlib`, the lemma about `f` (deleted) and the
    /// `preserves-definedness` of `use`, whose condition applies `g`. `use(0)`'s condition is then
    /// undefined and the rule does not apply, where the baseline halts: killed on the claim-free
    /// mutant. `other(0)`, which rests on `k`, agrees.
    #[test]
    #[ignore = "kink"]
    fn a_claim_that_reaches_the_edit_is_removed_transitively() {
        on_a_big_stack(|| {
            let validator = validator("claimreach");
            let baseline = validator.baseline();
            let generation = literal(baseline, "CLAIMREACH.f", "1", "0");
            let tests = [
                test("use0", support::app("Lbluse", vec![support::int(0)])),
                test("other0", support::app("Lblother", vec![support::int(1)])),
            ];
            let campaign = campaign(&validator, "CLAIMREACH", &tests);
            let run = run_campaign(&campaign, &generation, ScheduleMode::Full).unwrap();
            let [mutant] = run.mutants.as_slice() else {
                panic!("one mutant")
            };
            assert_eq!(
                named(baseline, "CLAIMREACH", &mutant.report.claims.withdrawn),
                [
                    pair("f", "smtlib"),
                    pair("f", "total"),
                    pair("flemma", "simplification"),
                    pair("g", "total"),
                    pair("h", "total"),
                    pair("use", "preserves-definedness"),
                ]
            );
            assert_eq!(mutant.report.status, MutantStatus::Killed);
            assert_eq!(mutant.report.killing_test_ids, vec!["use0".to_owned()]);
            assert_eq!(
                mutant.plan.tests[1].run,
                TestRun::Compared(vec![OracleOutcome::Agree, OracleOutcome::Agree])
            );
            assert_clean(&run, mutant, "use0");
        });
    }

    /// Deliverable 5: the per-test contradicted-claim guard stays the guard for the baseline's own
    /// claims. The baseline `r0c/tdcond.k` claims `td` total although `td(0)` is `10 /Int 0`; the
    /// mutant edits the rewrite rule `chk` (`>Int 0` to `>Int 1`), which redefines no symbol, so
    /// `td`'s claim is not the edit's to remove and the mutant keeps it (nothing is withdrawn). On
    /// `pr(0)` (`td` in a right-hand side) both runs contradict it: the baseline run is
    /// `Failed(ContradictedClaim)` and the test is unknown for the mutant, in both schedules; `iv(1)`
    /// agrees.
    #[test]
    #[ignore = "kink"]
    fn the_contradicted_claim_guard_still_fires_for_a_baseline_claim() {
        on_a_big_stack(|| {
            let validator = validator("tdcond");
            let baseline = validator.baseline();
            let generation = literal(baseline, "TDCOND.chk", "0", "1");
            let tests = [
                test("pr0", support::app("Lblpr", vec![support::int(0)])),
                test("iv1", support::app("Lbliv", vec![support::int(1)])),
            ];
            let campaign = campaign(&validator, "TDCOND", &tests);
            for schedule in [ScheduleMode::Full, ScheduleMode::FirstKill] {
                let run = run_campaign(&campaign, &generation, schedule).unwrap();
                assert_eq!(
                    run.baseline[0].run,
                    SideRun::Failed(ExecutionFailureKind::ContradictedClaim)
                );
                let [mutant] = run.mutants.as_slice() else {
                    panic!("one mutant")
                };
                assert_eq!(mutant.report.claims, kink_patch::Withdrawal::default());
                assert_eq!(
                    mutant.plan.tests[0].run,
                    TestRun::Failed(ExecutionFailureKind::ContradictedClaim),
                    "{schedule:?}"
                );
                assert_eq!(mutant.report.status, MutantStatus::Unknown, "{schedule:?}");
            }
        });
    }

    /// Re-pin R0c-fix-3 deliverable 1 (R0c-fix-2 review critical, `r0c/nomatch.k`): an edit of one
    /// guard of a two-equation function makes both equations apply to one input with different
    /// values, so the mutant has no model and k-rust's verdict on it is its listing order (it takes
    /// `fpos`, listed first). At 0233618 the mutant `fpos` 0 -> -5 was killed by `go(-1)` (baseline
    /// `val(2)`, mutant `val(1)`) and the mirror mutant `fneg` 0 -> 5 survived `go(1)`. Both are now
    /// refused, naming the pair: k-rust's critical-pair check, on the claim-free mutant, does not
    /// refute the overlap of `I >=Int -5` and `I <Int 0` (or of `I >=Int 0` and `I <Int 5`). The
    /// reason is `consistency-open`, not `inconsistent-mutant`: the results 1 and 2 differ and both
    /// guards hold at -1 (or 1), but the check reads the conjunction of the `requires` only to
    /// refute it or to show it holds on every instance, does neither, and so reports the pair as
    /// `ConditionOpen`, not shown to differ (kink-native `consistency`,
    /// `the_probe_head_makes_k_rust_check_every_pair`). The baseline's guards are complementary,
    /// so its pair is refuted, and the baseline runs.
    #[test]
    #[ignore = "kink"]
    fn an_edit_that_makes_two_equations_overlap_refuses_the_mutant() {
        on_a_big_stack(|| {
            let validator = validator("nomatch");
            let baseline = validator.baseline();
            let go = |i| support::app("Lblgo", vec![support::int(i)]);
            let chk = |i| support::app("Lblchk", vec![support::int(i)]);
            for (rule, from, to, tests) in [
                (
                    "NOMATCH.fpos",
                    "0",
                    "-5",
                    vec![test("gom1", go(-1)), test("chkm1", chk(-1))],
                ),
                (
                    "NOMATCH.fneg",
                    "0",
                    "5",
                    vec![test("go1", go(1)), test("chk1", chk(1)), test("go7", go(7))],
                ),
            ] {
                let generation = literal(baseline, rule, from, to);
                let campaign = campaign(&validator, "NOMATCH", &tests);
                for schedule in [ScheduleMode::Full, ScheduleMode::FirstKill] {
                    let run = run_campaign(&campaign, &generation, schedule).unwrap();
                    assert!(
                        run.baseline
                            .iter()
                            .all(|baseline| matches!(baseline.run, SideRun::Sides { .. })),
                        "{rule} {schedule:?}"
                    );
                    let [mutant] = run.mutants.as_slice() else {
                        panic!("one mutant")
                    };
                    assert_inconsistent(
                        mutant,
                        MutantScopeFailure::ConsistencyOpen,
                        "NOMATCH.fpos",
                        "NOMATCH.fneg",
                    );
                    assert_eq!(
                        named(baseline, "NOMATCH", &mutant.report.claims.withdrawn),
                        [("f".to_owned(), "total".to_owned())]
                    );
                }
            }
        });
    }

    /// Re-pin R0c-fix-3 deliverable 1, `drop-owise` (`r0c/owise.k`): without `owise`, `f(_) => 2`
    /// joins `f(0) => 1`'s priority group and both apply to 0 with different values, so the mutant is
    /// refused as `inconsistent-mutant`: neither equation has a `requires`, so the join at `f(0)`
    /// ends in 1 and 2 under no condition, which the check reports as shown to differ
    /// (`DifferentResults`; kink-native `consistency`,
    /// `a_dropped_owise_beside_another_value_is_shown_to_differ`); `g(_) => 1` beside `g(0) => 1`
    /// agrees with it on 0, so the pair joins and the mutant runs (and survives: `g` has the same
    /// values).
    #[test]
    #[ignore = "kink"]
    fn drop_owise_is_refused_only_where_the_owise_value_differs() {
        on_a_big_stack(|| {
            let validator = validator("owise");
            let baseline = validator.baseline();
            let go = |i| support::app("Lblgo", vec![support::int(i)]);
            let tests = [test("go0", go(0)), test("go3", go(3))];
            let campaign = campaign(&validator, "OWISE", &tests);
            for schedule in [ScheduleMode::Full, ScheduleMode::FirstKill] {
                let differs = generation(
                    baseline,
                    "OWISE.fother",
                    &drop_owise(baseline, "OWISE.fother"),
                );
                let run = run_campaign(&campaign, &differs, schedule).unwrap();
                assert_inconsistent(
                    &run.mutants[0],
                    MutantScopeFailure::InconsistentMutant,
                    "OWISE.fzero",
                    "OWISE.fother",
                );

                let agrees = generation(
                    baseline,
                    "OWISE.gother",
                    &drop_owise(baseline, "OWISE.gother"),
                );
                let run = run_campaign(&campaign, &agrees, schedule).unwrap();
                let mutant = &run.mutants[0];
                assert_eq!(mutant.plan.mutant_failure, None, "{schedule:?}");
                assert!(mutant.report.inconsistent_pairs.is_empty());
                assert_eq!(mutant.report.status, MutantStatus::Survived, "{schedule:?}");
            }
        });
    }

    /// Re-pin R0c-fix-3 deliverable 3 (R0c-fix-2 review major 2, `r0c/ovl.k`): kompile's overload
    /// axiom `fnum(inj(X)) = inj(fint(X))` is an equation of the greater `fnum` that mentions the
    /// lesser `fint`, so an edit of `fint` reaches `fnum` and its `total` is removed too (at 0233618
    /// only `fint`'s was). `chk(0)` was already killed, through `fnum`'s falsified claim, and is now
    /// killed on the claim-free mutant; `go(0)` was unknown (`fnum`'s kept `total` contradicted) and
    /// is now killed: the claim-free mutant's `go` step is undefined at 0 (`10 /Int 0`), against
    /// `val(10)`. The mutant is consistent (one equation per symbol), so it runs.
    #[test]
    #[ignore = "kink"]
    fn an_edit_of_a_lesser_overload_removes_the_greaters_claims() {
        on_a_big_stack(|| {
            let validator = validator("ovl");
            let baseline = validator.baseline();
            let generation = literal(baseline, "OVL.fint", "1", "0");
            let num = |i| {
                kore_application(
                    "inj",
                    vec![kore_sort("SortInt"), kore_sort("SortNum")],
                    vec![support::int(i)],
                )
            };
            let tests = [
                test("chk0", support::app("Lblchk", vec![num(0)])),
                test("go0", support::app("Lblgo", vec![num(0)])),
            ];
            for test in &tests {
                let one = [test.clone()];
                let campaign = campaign(&validator, "OVL", &one);
                for schedule in [ScheduleMode::Full, ScheduleMode::FirstKill] {
                    let run = run_campaign(&campaign, &generation, schedule).unwrap();
                    let mutant = &run.mutants[0];
                    assert_eq!(
                        named(baseline, "OVL", &mutant.report.claims.withdrawn),
                        [
                            ("fint".to_owned(), "total".to_owned()),
                            ("fnum".to_owned(), "total".to_owned())
                        ]
                    );
                    assert_eq!(mutant.plan.mutant_failure, None);
                    assert_eq!(
                        mutant.report.status,
                        MutantStatus::Killed,
                        "{} {schedule:?}",
                        test.id
                    );
                    assert_eq!(
                        mutant.report.killing_test_ids,
                        std::slice::from_ref(&test.id)
                    );
                    assert_clean(&run, mutant, &test.id);
                }
            }
        });
    }

    /// Re-pin R0c-fix-3 deliverable 5 (R0c-fix-2 review minor 3): equivalence is decided on the
    /// mutant as written, before claim removal. An edit of a `total` function's equation whose
    /// compiled output equals the baseline's (`fpos`'s condition variable `I` written `I:Int`, the
    /// sort kompile infers anyway) would remove `f`'s claim, yet the mutant is
    /// `EquivalentCompilation` with no claim record and no consistency check: removing claims never
    /// makes a mutant equivalent, nor keeps one from being.
    #[test]
    #[ignore = "kink"]
    fn a_semantically_null_edit_stays_equivalent() {
        on_a_big_stack(|| {
            let validator = validator("nomatch");
            let baseline = validator.baseline();
            let rule = support::rule(baseline, "NOMATCH.fpos");
            // The condition `I >=Int 0`: its first argument is the variable `I`, unsorted as written
            // under the cast the parser puts on it.
            let at = TermRef::new(rule, [1, 0, 0]);
            let expected = baseline
                .term(&at)
                .expect("the condition's variable")
                .clone();
            assert!(
                matches!(expected.unannotated(), Term::Variable { name, sort: None } if name == "I"),
                "{expected}"
            );
            let patch = Patch::new(vec![Edit::ReplaceTerm {
                at,
                expected,
                replacement: Term::Variable {
                    name: "I".into(),
                    sort: Some(Sort::new("Int")),
                },
            }])
            .unwrap();
            let generation = generation(baseline, "NOMATCH.fpos", &patch);
            let withdrawal = ClaimSupport::new(baseline)
                .withdraw(baseline, &generation.candidates()[0].patch)
                .unwrap();
            assert_eq!(
                named(baseline, "NOMATCH", &withdrawal.withdrawn),
                [("f".to_owned(), "total".to_owned())]
            );
            let tests = [test("go1", support::app("Lblgo", vec![support::int(1)]))];
            let campaign = campaign(&validator, "NOMATCH", &tests);
            for schedule in [ScheduleMode::Full, ScheduleMode::FirstKill] {
                let run = run_campaign(&campaign, &generation, schedule).unwrap();
                let mutant = &run.mutants[0];
                assert_eq!(mutant.report.status, MutantStatus::Equivalent);
                assert_eq!(
                    mutant.plan.mutant_failure,
                    Some(MutantScopeFailure::EquivalentCompilation)
                );
                assert_eq!(mutant.report.claims, kink_patch::Withdrawal::default());
                assert!(mutant.report.inconsistent_pairs.is_empty());
            }
        });
    }
}
