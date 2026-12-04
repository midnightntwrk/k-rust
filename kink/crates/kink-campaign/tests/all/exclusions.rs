//! Re-pin R0b (to k-rust 501f18b9): campaigns over runs that are no evidence
//! (kink-native `exclusion`). A mutant whose run is excluded is `Unknown`, never killed, in both
//! schedules; a baseline whose run is excluded is refused before any mutant runs, except one
//! that contradicts a claim, which makes only its own test unknown (re-pin R0c-fix-1). Re-pin
//! adoption A-1, which adopts the run-level facts k-rust 58720d2e5 added: k-rust's run-level
//! lists exclude a run whose leaves are clean, and a baseline excluded by a record on its list
//! alone is refused.

use crate::support;

use std::time::Duration;

use k_rust::kast::{Sort, Term};
use k_rust::kompile::CompileOptions;
use k_rust::kore::{ast::Pattern, parser::parse_pattern};
use kink_campaign::{
    Campaign, CampaignFailureKind, CrashPolicy, ExecutionFailureKind, MutantStatus,
    OracleDeclaration, Projection, ScheduleMode, StateProjection, TestCase, TestRun, run_campaign,
};
use kink_native::{NativeValidator, execution::ExecutionBudget};
use kink_patch::{
    Baseline, CandidateGeneration, Discovery, Edit, Patch, SelectionPolicy, SiteSelector, TermRef,
    derive_sites, select,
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

fn validator(name: &str) -> NativeValidator {
    NativeValidator::bind(
        support::load_path(
            &support::dir().join(format!("r0b/{name}.k")),
            &name.to_ascii_uppercase(),
        ),
        CompileOptions::default(),
    )
}

/// The validator of the R0c fixture `testdata/k/r0c/<name>.k` (its main module the upper-cased
/// name).
fn r0c_validator(name: &str) -> NativeValidator {
    NativeValidator::bind(
        support::load_path(
            &support::dir().join(format!("r0c/{name}.k")),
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
        tickets: None,
        tests,
        budget: ExecutionBudget {
            time: Duration::from_secs(60),
            max_simplification_iterations: 10_000,
            max_depth: Some(100),
            max_breadth: None,
        },
    }
}

/// The paths of every token `token` in the rule labelled `rule`.
fn tokens(baseline: &Baseline, rule: &str, token: &str) -> Vec<TermRef> {
    fn walk(
        b: &Baseline,
        at: kink_patch::SentenceRef,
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
            walk(b, at.clone(), path, token, out);
            path.pop();
        }
    }
    let mut out = Vec::new();
    walk(
        baseline,
        support::rule(baseline, rule),
        &mut vec![0],
        token,
        &mut out,
    );
    out
}

/// The one-candidate generation whose patch replaces the only `1` of `rule` by `0`.
fn one_to_zero<'b>(baseline: &'b Baseline, rule: &str) -> CandidateGeneration<'b> {
    respell(baseline, rule, "1", "0", "Int")
}

/// The one-candidate generation whose patch replaces the only token `from` of `rule` by the token
/// `to` of sort `sort`.
fn respell<'b>(
    baseline: &'b Baseline,
    rule: &str,
    from: &str,
    to: &str,
    sort: &str,
) -> CandidateGeneration<'b> {
    let [at] = tokens(baseline, rule, from)
        .try_into()
        .unwrap_or_else(|_| panic!("one literal {from}"));
    let patch = Patch::new(vec![Edit::ReplaceTerm {
        expected: baseline.term(&at).unwrap().clone(),
        at,
        replacement: Term::Token {
            token: to.into(),
            sort: Sort::new(sort),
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

fn no_mutant(baseline: &Baseline) -> CandidateGeneration<'_> {
    let generation = select(
        &Discovery::empty(baseline, false, false),
        SelectionPolicy::Each,
        1,
    )
    .unwrap()
    .fold("none", |_| -> Patch { unreachable!("no fold call") })
    .unwrap();
    assert!(generation.candidates().is_empty());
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

/// The killing test `id`'s baseline and mutant runs both gave sides: neither is excluded, so
/// neither has a leaf that contradicts a claim.
fn assert_clean(run: &kink_campaign::CampaignRun, mutant: &kink_campaign::MutantRun, id: &str) {
    let sides = |evidence: &[kink_campaign::TestEvidence]| {
        evidence
            .iter()
            .find(|evidence| evidence.test_id == id)
            .map(|evidence| matches!(evidence.run, kink_campaign::SideRun::Sides { .. }))
    };
    assert_eq!(sides(&run.baseline), Some(true), "{id}: baseline");
    assert_eq!(sides(&mutant.evidence), Some(true), "{id}: mutant");
}

/// Re-pin R0c-fix-1 deliverable 1 (R0c review 1 major 1, the reviewer's `tdivloop` probe): a
/// contradiction inside a run that is also timed out is never a kill. On `both(0)` the mutant
/// `tdeq` with `I +Int 0` takes an undefined step that contradicts `td`'s `total` claim and spins
/// until the time bound: its run is timed out and one of its leaves names the contradicted claim
/// (read from the mutant's text, `r0c/tdivloopm.k`). The test is `Failed(TimeLimit)`, never
/// compared; with `tdiv(1)` beside it the mutant is killed by `tdiv(1)` alone, whose runs are
/// clean, in both schedules; alone it is `Timeout`.
///
/// Each run waits for the 3 s bound, and the schedule does not change what the bound checks: the
/// kink tier runs the mutant's own run, the campaign in Full and the campaign alone
/// (`own_run_and_alone`), the heavy tier the campaign in FirstKill.
fn timed_out_contradiction(schedules: &'static [ScheduleMode], own_run_and_alone: bool) {
    use kink_native::execution::{ExecutionAdapter, SolverProfile};
    on_a_big_stack(move || {
        let both = || support::app("Lblboth", vec![support::int(0)]);
        let budget = ExecutionBudget {
            time: Duration::from_secs(3),
            max_simplification_iterations: 10_000,
            max_depth: None,
            max_breadth: None,
        };
        if own_run_and_alone {
            // The mutant's own run: timed out, with a contradicted leaf.
            let mutant = r0c_validator("tdivloopm").compile_baseline().unwrap();
            let mut backend = k_rust::backend::Backend::new(
                &mutant.artifacts().definition_kore,
                k_rust::kast::identifier::encode("TDIVLOOPM"),
                k_rust::backend::BackendOptions::default(),
            )
            .unwrap();
            let execution = ExecutionAdapter::with_profile(SolverProfile::BUILD)
                .execute(
                    &mut backend,
                    &support::initial_state(both(), "SortProg"),
                    budget,
                )
                .unwrap();
            assert!(execution.timed_out());
            // Re-pin L1-1 (finding A-03): every request answers a cancellation with an error, so
            // the timed-out run publishes no leaf at all, the contradicted one included. Before,
            // under `cancelled_result: partial`, it returned the leaves finished before the
            // cancel, one of them naming the contradicted `total` claim; either way the run is
            // never compared.
            assert!(execution.leaves().is_empty(), "{execution:?}");
        }

        let validator = r0c_validator("tdivloop");
        let generation = one_to_zero(validator.baseline(), "TDIVLOOP.tdeq");
        let tests = [
            test("masked", both()),
            test("kill", support::app("Lbltdiv", vec![support::int(1)])),
        ];
        let mut both_tests = campaign(&validator, "TDIVLOOP", &tests);
        both_tests.budget = budget;
        for &schedule in schedules {
            let run = run_campaign(&both_tests, &generation, schedule).unwrap();
            let [mutant] = run.mutants.as_slice() else {
                panic!("one mutant")
            };
            assert_eq!(
                mutant.plan.tests[0].run,
                TestRun::Failed(ExecutionFailureKind::TimeLimit),
                "{schedule:?}"
            );
            assert!(
                matches!(&mutant.plan.tests[1].run, TestRun::Compared(outcomes)
                    if outcomes.contains(&kink_campaign::OracleOutcome::Distinguish)),
                "{schedule:?}"
            );
            assert_eq!(mutant.report.status, MutantStatus::Killed, "{schedule:?}");
            assert_eq!(mutant.report.killing_test_ids, vec!["kill".to_owned()]);
            assert_clean(&run, mutant, "kill");
        }
        if !own_run_and_alone {
            return;
        }
        let alone = [test("masked", both())];
        let mut masked = campaign(&validator, "TDIVLOOP", &alone);
        masked.budget = budget;
        let run = run_campaign(&masked, &generation, ScheduleMode::Full).unwrap();
        assert_eq!(run.mutants[0].report.status, MutantStatus::Timeout);
        assert!(run.mutants[0].report.killing_test_ids.is_empty());
    });
}

/// The validator of the A-1 fixture `testdata/k/a1/<name>.k` (its main module the upper-cased
/// name; re-pin adoption A-1).
fn a1_validator(name: &str) -> NativeValidator {
    NativeValidator::bind(
        support::load_path(
            &support::dir().join(format!("a1/{name}.k")),
            &name.to_ascii_uppercase(),
        ),
        CompileOptions::default(),
    )
}

mod kink_tier {
    use super::*;

    #[test]
    #[ignore = "kink"]
    fn a_timed_out_run_with_a_contradiction_never_distinguishes() {
        timed_out_contradiction(&[ScheduleMode::Full], true);
    }

    /// Decision 2 (finding A-13): a mutant that contradicts a trusted claim at the test's input (k-rust
    /// names the contradicted `total`, or the undefined step's rule carries `preserves-definedness`)
    /// ends in an undefined step where the baseline computes a value. Before R0b that undefined step
    /// was a complete terminal and killed the mutant; now the mutant's run is excluded and the mutant
    /// is `Unknown`, in both schedules.
    ///
    /// Re-pin R0c-fix-2: a mutant now keeps only the claims its edit does not reach (kink-patch
    /// `ClaimSupport::withdraw`), so the guard fires for a baseline claim the mutant still carries.
    /// `r0c/tdivshift.k`'s mutants of the rewrite rules `tdiv` and `go` drop a shift and reach -1,
    /// where `td`'s `total` and `pd`'s `preserves-definedness` are false. The TDIV mutants this test
    /// used before (edits of `td`'s equation and of `pd`'s own rule) now run without the claim their
    /// edit falsified and are killed (`a_mutant_whose_edit_falsified_a_claim_runs_claim_free`).
    #[test]
    #[ignore = "kink"]
    fn a_mutant_that_contradicts_a_claim_is_unknown() {
        on_a_big_stack(|| {
            let validator = r0c_validator("tdivshift");
            let baseline = validator.baseline();
            for (rule, symbol) in [("TDIVSHIFT.tdiv", "Lbltdiv"), ("TDIVSHIFT.go", "Lblgo")] {
                let generation = one_to_zero(baseline, rule);
                let tests = [test("t", support::app(symbol, vec![support::int(-1)]))];
                let campaign = campaign(&validator, "TDIVSHIFT", &tests);
                for schedule in [ScheduleMode::Full, ScheduleMode::FirstKill] {
                    let run = run_campaign(&campaign, &generation, schedule).unwrap();
                    let [mutant] = run.mutants.as_slice() else {
                        panic!("one mutant")
                    };
                    assert!(mutant.report.claims.withdrawn.is_empty(), "{rule}");
                    assert_eq!(
                        mutant.plan.tests[0].run,
                        TestRun::Failed(ExecutionFailureKind::ContradictedClaim),
                        "{rule} {schedule:?}"
                    );
                    assert_eq!(
                        mutant.report.status,
                        MutantStatus::Unknown,
                        "{rule} {schedule:?}"
                    );
                    assert!(mutant.report.killing_test_ids.is_empty());
                }
            }
        });
    }

    /// Re-pin R0c-fix-2 (a mutant drops the claims its edit leaves unbacked): the TDIV mutant of
    /// `td`'s equation (`I +Int 0`) runs without `td`'s `total`, and the mutant of `pd`'s own rule
    /// without its `preserves-definedness`. On 0 each takes an undefined step of the claim-free
    /// mutant (`10 /Int 0` is undefined in every model of it), where the baseline computes `val(10)`:
    /// a kill on a consistent theory, in both schedules. The mutant's configuration before the
    /// undefined step is final (kink R1-UNDEF-REVERT), a normal end as the baseline's is, so the exit
    /// stop agrees and the whole term (`tdiv(0)` or `pd(0)` against `val(10)`) kills; under kink27
    /// R1-UNDEF the mutant had no end and the exit stop distinguished too. Before R0c-fix-2 each mutant carried the
    /// claim its edit falsified, contradicted it, and was `Unknown` (`contradicted-claim`).
    #[test]
    #[ignore = "kink"]
    fn a_mutant_whose_edit_falsified_a_claim_runs_claim_free() {
        on_a_big_stack(|| {
            let validator = validator("tdiv");
            let baseline = validator.baseline();
            for (rule, symbol, removed) in [
                ("TDIV.tdeq", "Lbltdiv", "total"),
                ("TDIV.pd", "Lblpd", "preserves-definedness"),
            ] {
                let generation = one_to_zero(baseline, rule);
                let tests = [test("t", support::app(symbol, vec![support::int(0)]))];
                let campaign = campaign(&validator, "TDIV", &tests);
                for schedule in [ScheduleMode::Full, ScheduleMode::FirstKill] {
                    let run = run_campaign(&campaign, &generation, schedule).unwrap();
                    let [mutant] = run.mutants.as_slice() else {
                        panic!("one mutant")
                    };
                    assert_eq!(
                        mutant
                            .report
                            .claims
                            .withdrawn
                            .iter()
                            .map(|claim| claim.key.as_str())
                            .collect::<Vec<_>>(),
                        [removed],
                        "{rule}"
                    );
                    assert_eq!(
                        mutant.plan.tests[0].run,
                        TestRun::Compared(vec![
                            kink_campaign::OracleOutcome::Agree,
                            kink_campaign::OracleOutcome::Distinguish,
                        ]),
                        "{rule} {schedule:?}"
                    );
                    assert_eq!(
                        mutant.report.status,
                        MutantStatus::Killed,
                        "{rule} {schedule:?}"
                    );
                    assert_clean(&run, mutant, "t");
                }
            }
        });
    }

    /// The baseline side of each exclusion that a definition, a test's initial state or a run
    /// carries: a run that reads a map's keys in an order the definition leaves open, and finding
    /// C-10 (an equation or a simplification rooted at a collection role symbol makes the List or
    /// Set terminal no value). Each baseline is refused as `BaselineOracleFailed` before any mutant
    /// runs; before R0b each was admitted.
    ///
    /// Re-pin kink27 R3-CENSUS-RUNLEVEL: `MAP.keys_list` is a k-rust class, judged per run, so
    /// `implchosen`'s `start(1)` (two keys) is refused for its run's `implementationChosenValues`
    /// list (`implementation-chosen-value`; before: decision 1's census, `implementation-chosen-hook`),
    /// and `keysfree` with an initial state applying `keys_list` to one binding, a determined
    /// listing, is admitted (before: refused for the initial state's hook). Fix round 1 (review
    /// should-fix 3): an initial state that applies a hook the initial-state check keeps is still
    /// refused for it, `implementation-chosen-hook`: `refusals`' `val(lengthBytes(String2Bytes("a")))`
    /// reads the encoding `String2Bytes` chooses, which k-rust evaluates with no run-level record,
    /// so the run's lists are empty and only the initial state's check excludes it. GAP K1: k-rust
    /// now marks every `String2Bytes` value (class `byte-encoding`: no text names the encoding) in
    /// an execution, the initial state's normalization included, so that run's
    /// `implementationChosenValues` list names it and the run-level exclusion, which the runner
    /// reads before the initial state's, refuses it as `implementation-chosen-value`. The baseline
    /// is refused as before (`BaselineOracleFailed`) for the same open value; only the reason
    /// names the record k-rust now keeps. The initial-state check still reads the hook (it is on
    /// the census until GK-1), but this state no longer reaches it. GAP A1: `String2Bytes` is one
    /// byte per code point (k-rust `docs/amendments.md` AM-1), so k-rust marks no value of it and
    /// the run's lists are empty again; the initial-state check, whose census still holds the hook,
    /// refuses the baseline as before K1 (`implementation-chosen-hook`). definition-exclusion v11:
    /// KCore's registry decides that map (row `bytes-string-char-map`, default `latin1`; since
    /// T461ROWS KCore's text settles it, kk:t461-bytes-string-char-map, and the row is dropped)
    /// and k-rust evaluates exactly it, so the pair left the census and the initial-state check: the state's
    /// normalization reads `String2Bytes("a")` as the one byte 97, a determined value, and the
    /// baseline is admitted. The check's positive controls (`#read`, `Float2String` with a format,
    /// which take no value in an execute request) are kink-native `run_facts.rs`'s
    /// `every_k_rust_class_is_judged_per_run`.
    ///
    /// Re-pin for k-rust's collection-member-order (`58cf0652cf`): a listing of two keys is no
    /// longer a class an execution marks (a strict run, as kink's are, stops at the open point
    /// `collection-member-order` instead, which is no exclusion), so `implchosen`'s `start(1)` no
    /// longer carries a run-level exclusion and leaves this test. The run-carried row is now
    /// `r0c/base16`'s `start(255)`, which writes `Base2String(255, 16)` (`"ff"`, class
    /// `letter-case`, which an execution still marks wherever it takes a value with a letter
    /// digit): its baseline is refused for its run's `implementationChosenValues` list
    /// (`implementation-chosen-value`), as `implchosen`'s was.
    ///
    /// Re-pin for k-rust's base2string-letter-case (`cb493117ab`): Base2String's letter case is
    /// that decided open point, which a default-mode run records and no mark, so `base16`'s
    /// `start(255)` no longer carries a run-level exclusion and leaves this test. The run-carried
    /// row is now `a1/marks`' `c(255)`, whose rule condition reads the tie `Float2Int(25.5)`
    /// (class `float-rounding`, which an execution marks): its baseline is refused for its run's
    /// `implementationChosenValues` list (`implementation-chosen-value`), as `base16`'s was.
    #[test]
    #[ignore = "kink"]
    fn an_excluded_baseline_is_refused() {
        on_a_big_stack(|| {
            let keys = parse_pattern(
                r#"Lblkeys{}(Lblkeys'Unds'list'LParUndsRParUnds'MAP'Unds'List'Unds'Map{}(Lbl'UndsPipe'-'-GT-Unds'{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1")), inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1")))))"#,
            )
            .unwrap();
            // The run-carried exclusion: a Float2Int tie.
            let marks = a1_validator("marks");
            let tests = [test("t", support::app("Lblc", vec![support::int(255)]))];
            let failure = run_campaign(
                &campaign(&marks, "MARKS", &tests),
                &no_mutant(marks.baseline()),
                ScheduleMode::Full,
            )
            .expect_err("marks");
            assert_eq!(
                failure.kind(),
                CampaignFailureKind::BaselineOracleFailed,
                "marks"
            );
            assert!(
                failure.to_string().contains("implementation-chosen-value"),
                "base16: {failure}"
            );
            // Finding C-10's definition-level exclusions.
            for (name, program) in [
                (
                    "rolerooted",
                    support::app("Lblstart", vec![support::int(5)]),
                ),
                ("rolesimp", support::app("Lblstart", vec![support::int(5)])),
            ] {
                let validator = validator(name);
                let module = name.to_ascii_uppercase();
                let tests = [test("t", program)];
                let campaign = campaign(&validator, &module, &tests);
                let generation = no_mutant(validator.baseline());
                let failure =
                    run_campaign(&campaign, &generation, ScheduleMode::Full).expect_err(name);
                assert_eq!(
                    failure.kind(),
                    CampaignFailureKind::BaselineOracleFailed,
                    "{name}"
                );
            }
            // A definition that only imports MAP is admitted, and so is an initial state that
            // lists the keys of one binding (no value is left open) or applies no `keys_list`.
            let validator = validator("keysfree");
            for (id, program) in [
                ("one binding", keys),
                ("plain", support::app("Lblstart", vec![support::int(1)])),
            ] {
                let tests = [test("t", program)];
                let campaign = campaign(&validator, "KEYSFREE", &tests);
                run_campaign(
                    &campaign,
                    &no_mutant(validator.baseline()),
                    ScheduleMode::Full,
                )
                .unwrap_or_else(|failure| panic!("{id}: {failure}"));
            }
            // An initial state that applies `String2Bytes` is admitted: the hook reads the latin1
            // map KCore's text settles, so the state's value is determined and its run lists
            // nothing.
            let encoded = parse_pattern(
                r#"Lblval{}(LbllengthBytes'LParUndsRParUnds'BYTES-HOOKED'Unds'Int'Unds'Bytes{}(LblString2Bytes'LParUndsRParUnds'BYTES-HOOKED'Unds'Bytes'Unds'String{}(\dv{SortString{}}("a"))))"#,
            )
            .unwrap();
            let validator = a1_validator("refusals");
            let tests = [test("t", encoded)];
            run_campaign(
                &campaign(&validator, "REFUSALS", &tests),
                &no_mutant(validator.baseline()),
                ScheduleMode::Full,
            )
            .unwrap_or_else(|failure| panic!("an initial state applying String2Bytes: {failure}"));
        });
    }

    /// kink27 R3-CENSUS-RUNLEVEL fix round 1 (review should-fix 1): a kill that rests on one NaN
    /// per format (kink's `trust.md`, premise P-F3, which `domains.md` fixes as k-rust's "Backend
    /// scope" states), through arithmetic on symbolic
    /// operands. `a1/onenan.k`'s `go(1)` compares, by `==K`, the NaN of `0.0 *Float Infinity` with
    /// the NaN of `Infinity -Float Infinity`; under P-F3 they are one term and the baseline ends in
    /// `done(7)`. The mutant respells `2.0` to `-2.0`, which turns the second argument into an
    /// infinity, and ends in `done(0)` in every model; in a model where two NaNs computed by
    /// different operations differ, the baseline ends in `done(0)` too and nothing distinguishes.
    /// Neither run reads a k-rust class value (one format, no sign, min or max, no point of
    /// `kk:t143-float-special-operands`), so both lists are empty, the census admits the
    /// definition, and the kill stands in both schedules. Before this
    /// ticket the census refused the baseline (`implementation-chosen-hook`, for `FLOAT.div` and
    /// `FLOAT.sub`), so P-F3 carried no run-time kill. The reading is a stated determination now
    /// (kink27 GAP), so the kill is one of the definition. GAP K1: the zero each quotient divides
    /// by is `1.0 -Float 1.0` from `go(1)` (+0.0 by `fp.sub`), where it was
    /// `Int2Float(0, 53, 11)` from `go(0)`, whose sign k-rust marked `float-rounding` until
    /// `docs/amendments.md` AM-5 fixed it as +0.0, so the baseline was refused; +0.0 is the
    /// element that conversion picked, so both runs compute the elements they did, in every model.
    /// k-rust floatrows (`7d80343976`): that route read two marked points of
    /// `kk:t143-float-special-operands`, `1.0 -Float 1.0` (zero-result-sign, class `signed-zero`:
    /// a zero difference has the value 0, which both zeros have, and only binary64's
    /// `0.0 -Float 0.0` is given a sign) and every quotient by it (zero-divisor, class
    /// `outside-domain`), so the baseline was refused again (`BaselineOracleFailed`,
    /// `implementation-chosen-value`). The point needs some NaN of each operation, not those
    /// marked values, so `go` now computes everything by one-format `*Float` and `-Float`, which
    /// `fp.mul` and `fp.sub` fix: the zero is `1.0 *Float 0.0` (+0.0), the infinity
    /// `(1.0 *Float 1.0e200) *Float 1.0e200` (an overflow to `+Infinity`), the first NaN the zero
    /// times the infinity, the second `(1.0 *Float Inf) -Float (2.0 *Float Inf)`, and the mutant's
    /// infinity `Inf -Float -Inf`; each is the element the old route computed, so the kill stood.
    ///
    /// Re-pin FLOATROWS-4 / FLOATINF (k-rust `d15e88a970`, `395ad750f9`): no kill rests on two
    /// computed NaNs being one term any more, because k-rust names neither NaN. `0.0 *Float Inf`
    /// is the point zero-times-infinity and `Inf -Float Inf` the point indeterminate of
    /// `kk:t849-float-arith-infinite-operand` (rows `float-zero-times-infinity` and
    /// `float-arith-indeterminate`, default `indeterminate-nan`, under `kk:t144-float-comparisons`'s
    /// `ends`). Each row gives a NaN of the operands' format and leaves which NaN datum it is open
    /// ("Which NaN datum the result is stays open"). k-rust keeps each application unevaluated, a
    /// defined NaN it does not name, so `==K` of the two is undecided, `alike` is not evaluated,
    /// and the baseline's end is no value the whole-term oracle compares. The baseline is refused
    /// (`BaselineOracleFailed`, by the declaration-scoped oracle gate, with no run-level
    /// exclusion) before the mutant runs, in both schedules, so nothing is killed. `t12hook.k`'s
    /// `nan` row computes the same two NaNs; `audit_vi_t12_hook_only_computations_agree` pins the
    /// readings its baseline leaf records. FLOATROWS-4 withheld both points at a silence (by its
    /// commit message, not measured here); FLOATINF gives them t849's rows. Before both, k-rust
    /// wrote IEEE 754's NaN as the
    /// token `NaN`, a datum no row names. Whether `domains.md` makes every NaN of a format the
    /// element its `NaN` literal names (kink's premise P-F3 and k-rust's "Backend scope") is a
    /// question for k-rust's text: t849 leaves the datum open, and k-rust follows t849.
    #[test]
    #[ignore = "kink"]
    fn two_computed_nans_whose_data_k_rust_does_not_name_kill_nothing() {
        on_a_big_stack(|| {
            let validator = a1_validator("onenan");
            let generation = respell(validator.baseline(), "ONENAN.go", "2.0", "-2.0", "Float");
            let tests = [test("go", support::app("Lblgo", vec![support::int(1)]))];
            for schedule in [ScheduleMode::Full, ScheduleMode::FirstKill] {
                let failure = run_campaign(
                    &campaign(&validator, "ONENAN", &tests),
                    &generation,
                    schedule,
                )
                .expect_err("the baseline's end holds two unnamed NaNs");
                eprintln!("ONENAN {schedule:?}: {failure}");
                assert_eq!(
                    (failure.kind(), failure.exclusion()),
                    (CampaignFailureKind::BaselineOracleFailed, None),
                    "{schedule:?}: {failure}"
                );
            }
        });
    }

    /// definition-exclusion v11: the `String2Bytes`/`Bytes2String` pair is off decision 1's
    /// census. KCore's text settles the map between a byte and a character
    /// (kk:t461-bytes-string-char-map, latin1; a registry row `bytes-string-char-map`, default
    /// `latin1`, until T461ROWS: each byte is the character whose code point is its value, each
    /// character of code point at most 255 the byte of its value), and k-rust evaluates exactly
    /// that map, so a kill through a value of the pair rests on the settled map and on nothing
    /// k-rust picks. Since T461ROWS no leaf records a reading of it: a settled point has none. `a1/latin1.k`'s `enc` and `dec`, with the rule's `1` respelled
    /// to `0`, are killed by `enc(232)` ("é", the byte 0xe9, against "è", 0xe8) and `dec(232)`
    /// (the byte 0xe9, "é", against 0xe8, "è"), in both schedules, by clean runs. Before, the
    /// census refused every baseline of the definition (`implementation-chosen-hook`).
    ///
    /// Above 255 the map names no byte sequence, and k-rust gives `String2Bytes` no value there:
    /// it leaves the application unevaluated. `enc` with its `1` respelled to `2` reads "Ā" on
    /// `enc(254)`, where the baseline reads "ÿ" (`done(255)`); the mutant's end holds the
    /// unevaluated application, which denotes some Bytes the definition does not name, and its run
    /// lists it on `unsupportedHooks`, so the test is `Failed(UnsupportedHook)` and the mutant
    /// `Unknown`, never a kill, in both schedules. A baseline that reads it (`enc(255)`) is refused
    /// (`BaselineOracleFailed`, `unsupported-hook`) before any mutant runs.
    #[test]
    #[ignore = "kink"]
    fn a_kill_through_the_latin1_map_stands() {
        on_a_big_stack(|| {
            let validator = a1_validator("latin1");
            for (rule, program) in [("LATIN1.enc", "Lblenc"), ("LATIN1.dec", "Lbldec")] {
                let generation = one_to_zero(validator.baseline(), rule);
                let tests = [test("t", support::app(program, vec![support::int(232)]))];
                for schedule in [ScheduleMode::Full, ScheduleMode::FirstKill] {
                    let run = run_campaign(
                        &campaign(&validator, "LATIN1", &tests),
                        &generation,
                        schedule,
                    )
                    .unwrap_or_else(|failure| panic!("{rule} {schedule:?}: {failure}"));
                    let [mutant] = run.mutants.as_slice() else {
                        panic!("one mutant")
                    };
                    assert_eq!(
                        mutant.report.status,
                        MutantStatus::Killed,
                        "{rule} {schedule:?}"
                    );
                    assert_eq!(
                        mutant.report.killing_test_ids,
                        vec!["t".to_owned()],
                        "{rule} {schedule:?}"
                    );
                    assert_clean(&run, mutant, "t");
                }
            }
            let generation = respell(validator.baseline(), "LATIN1.enc", "1", "2", "Int");
            let tests = [test(
                "wide",
                support::app("Lblenc", vec![support::int(254)]),
            )];
            for schedule in [ScheduleMode::Full, ScheduleMode::FirstKill] {
                let run = run_campaign(
                    &campaign(&validator, "LATIN1", &tests),
                    &generation,
                    schedule,
                )
                .unwrap_or_else(|failure| panic!("wide {schedule:?}: {failure}"));
                let [mutant] = run.mutants.as_slice() else {
                    panic!("one mutant")
                };
                assert_eq!(
                    mutant.report.status,
                    MutantStatus::Unknown,
                    "wide {schedule:?}"
                );
                assert_eq!(
                    mutant
                        .plan
                        .tests
                        .iter()
                        .map(|t| t.run.clone())
                        .collect::<Vec<_>>(),
                    [TestRun::Failed(ExecutionFailureKind::UnsupportedHook)],
                    "wide {schedule:?}"
                );
                assert!(
                    mutant.report.killing_test_ids.is_empty(),
                    "wide {schedule:?}"
                );
            }
            let tests = [test(
                "wide",
                support::app("Lblenc", vec![support::int(255)]),
            )];
            let failure = run_campaign(
                &campaign(&validator, "LATIN1", &tests),
                &no_mutant(validator.baseline()),
                ScheduleMode::Full,
            )
            .expect_err("a baseline reading String2Bytes above 255");
            assert_eq!(
                failure.kind(),
                CampaignFailureKind::BaselineOracleFailed,
                "{failure}"
            );
            assert!(
                failure.to_string().contains("unsupported-hook"),
                "{failure}"
            );
        });
    }

    /// Re-pin R0c-fix-1 deliverable 1 (decision 2 per test, Sebastien 2026-10-17: "killing test
    /// only"): the mutant distinguishes on `tdiv(1)` and contradicts `td`'s `total` claim on
    /// another input (since re-pin R0c-fix-2 `r0c/tdivshift.k`'s `tdiv` with `I +Int 0`, which keeps
    /// the claim: `val(5)` against the baseline's `val(3)` on 1, `td(-1)` on -1). The contradicting test
    /// is unknown and the kill by `tdiv(1)` stands, in both orders and both schedules, so `Full` and
    /// `FirstKill` agree (under R0c's mutant-wide rule `Full`, and `FirstKill` with the contradicting
    /// test first, gave `Unknown`). The killing test is free of contradictions: both of its runs gave
    /// sides, which an excluded run never does.
    #[test]
    #[ignore = "kink"]
    fn a_contradicted_claim_leaves_the_kill_of_another_test_standing() {
        on_a_big_stack(|| {
            // Re-pin R0c-fix-2: `r0c/tdivshift.k`'s mutant of the rewrite rule `tdiv` keeps `td`'s
            // `total` (its edit does not reach `td`) and contradicts it on tdiv(-1). Before, the TDIV
            // mutant of `td`'s equation contradicted it on tdiv(0); it now runs without the claim.
            let validator = r0c_validator("tdivshift");
            let baseline = validator.baseline();
            let generation = one_to_zero(baseline, "TDIVSHIFT.tdiv");
            let kill = || test("kill", support::app("Lbltdiv", vec![support::int(1)]));
            let contra = || test("contra", support::app("Lbltdiv", vec![support::int(-1)]));
            let distinguish = TestRun::Compared(vec![
                kink_campaign::OracleOutcome::Agree,
                kink_campaign::OracleOutcome::Distinguish,
            ]);
            let contradicted = TestRun::Failed(ExecutionFailureKind::ContradictedClaim);
            for (tests, schedule, runs) in [
                (
                    [kill(), contra()],
                    ScheduleMode::Full,
                    vec![distinguish.clone(), contradicted.clone()],
                ),
                (
                    [contra(), kill()],
                    ScheduleMode::Full,
                    vec![contradicted.clone(), distinguish.clone()],
                ),
                (
                    [contra(), kill()],
                    ScheduleMode::FirstKill,
                    vec![contradicted.clone(), distinguish.clone()],
                ),
                (
                    [kill(), contra()],
                    ScheduleMode::FirstKill,
                    vec![distinguish.clone(), TestRun::SkippedAfterKill],
                ),
            ] {
                let campaign = campaign(&validator, "TDIVSHIFT", &tests);
                let run = run_campaign(&campaign, &generation, schedule).unwrap();
                let [mutant] = run.mutants.as_slice() else {
                    panic!("one mutant")
                };
                let ids = tests.iter().map(|t| t.id.as_str()).collect::<Vec<_>>();
                assert_eq!(
                    mutant
                        .plan
                        .tests
                        .iter()
                        .map(|t| t.run.clone())
                        .collect::<Vec<_>>(),
                    runs,
                    "{ids:?} {schedule:?}"
                );
                assert_eq!(
                    mutant.report.status,
                    MutantStatus::Killed,
                    "{ids:?} {schedule:?}"
                );
                assert_eq!(
                    mutant.report.killing_test_ids,
                    vec!["kill".to_owned()],
                    "{ids:?} {schedule:?}"
                );
                assert_clean(&run, mutant, "kill");
            }
        });
    }

    /// Re-pin R0c-fix-1 deliverable 1: a baseline run that contradicts a claim no longer refuses the
    /// campaign; it makes its own test unknown for every mutant. The baseline `TDIV` contradicts
    /// `td`'s `total` claim on `tdiv(-1)`. Under R0b and R0c the campaign was refused
    /// (`BaselineOracleFailed`, `contradicted-claim`); now the mutant `tdeq` with `I +Int 0`, which is
    /// defined on -1, is killed by `tdiv(1)`, whose runs are clean, and the contradicting test is
    /// `Failed(ContradictedClaim)`, in both schedules.
    #[test]
    #[ignore = "kink"]
    fn a_contradicted_baseline_run_makes_only_its_test_unknown() {
        on_a_big_stack(|| {
            let validator = validator("tdiv");
            let baseline = validator.baseline();
            let generation = one_to_zero(baseline, "TDIV.tdeq");
            let tests = [
                test("base", support::app("Lbltdiv", vec![support::int(-1)])),
                test("kill", support::app("Lbltdiv", vec![support::int(1)])),
            ];
            let campaign_of_both = campaign(&validator, "TDIV", &tests);
            for schedule in [ScheduleMode::Full, ScheduleMode::FirstKill] {
                let run = run_campaign(&campaign_of_both, &generation, schedule).unwrap();
                assert_eq!(
                    run.baseline[0].run,
                    kink_campaign::SideRun::Failed(ExecutionFailureKind::ContradictedClaim)
                );
                let [mutant] = run.mutants.as_slice() else {
                    panic!("one mutant")
                };
                assert_eq!(
                    mutant.plan.tests[0].run,
                    TestRun::Failed(ExecutionFailureKind::ContradictedClaim),
                    "{schedule:?}"
                );
                assert_eq!(mutant.report.status, MutantStatus::Killed, "{schedule:?}");
                assert_eq!(mutant.report.killing_test_ids, vec!["kill".to_owned()]);
                assert_clean(&run, mutant, "kill");
            }
            // A campaign of the contradicting test alone is admitted, and its mutant is unknown.
            let alone = [test(
                "base",
                support::app("Lbltdiv", vec![support::int(-1)]),
            )];
            let run = run_campaign(
                &campaign(&validator, "TDIV", &alone),
                &generation,
                ScheduleMode::Full,
            )
            .unwrap();
            assert_eq!(run.mutants[0].report.status, MutantStatus::Unknown);
        });
    }

    /// Re-pin adoption A-1 (ADOPTION.md section 2.2, the README's former residual): the mutant
    /// `sobtd` with `X +Int 0` keeps `td`'s `total` (its edit does not reach `td`) and on `sob(0)`
    /// its candidate `val(td(0))` is undefined beside the defined sibling `sobok`, so its one leaf
    /// `done` is clean while the baseline gives `val(10)` and `done`. Only k-rust's list holds the
    /// record. Before A-1 kink read only the leaves, so the two sets differed and `sob(0)` killed the
    /// mutant on a claim that is false in the baseline too; now the test is
    /// `Failed(ContradictedClaim)` and the mutant `Unknown`, in both schedules. A kill by a test whose
    /// runs list no record (`sob(1)`: `val(10)` against the baseline's `val(5)`) stands.
    #[test]
    #[ignore = "kink"]
    fn a_record_on_the_mutant_run_list_alone_makes_its_test_unknown() {
        on_a_big_stack(|| {
            let validator = a1_validator("a1claims");
            let generation = one_to_zero(validator.baseline(), "A1CLAIMS.sobtd");
            let contradicted = TestRun::Failed(ExecutionFailureKind::ContradictedClaim);
            let alone = [test(
                "contra",
                support::app("Lblsob", vec![support::int(0)]),
            )];
            for schedule in [ScheduleMode::Full, ScheduleMode::FirstKill] {
                let run = run_campaign(
                    &campaign(&validator, "A1CLAIMS", &alone),
                    &generation,
                    schedule,
                )
                .unwrap();
                let [mutant] = run.mutants.as_slice() else {
                    panic!("one mutant")
                };
                assert!(mutant.report.claims.withdrawn.is_empty());
                assert_eq!(mutant.plan.tests[0].run, contradicted, "{schedule:?}");
                assert_eq!(mutant.report.status, MutantStatus::Unknown, "{schedule:?}");
                assert!(mutant.report.killing_test_ids.is_empty());
                // The record is carried as a note of the mutant's evidence; its baseline run is clean.
                assert_eq!(mutant.evidence[0].notes.contradicted_claims.len(), 1);
                assert!(!mutant.evidence[0].notes.leaf_contradiction);
                assert!(run.baseline[0].notes.contradicted_claims.is_empty());
            }
            let kill = || test("kill", support::app("Lblsob", vec![support::int(1)]));
            let contra = || test("contra", support::app("Lblsob", vec![support::int(0)]));
            for (tests, schedule) in [
                ([contra(), kill()], ScheduleMode::Full),
                ([contra(), kill()], ScheduleMode::FirstKill),
            ] {
                let run = run_campaign(
                    &campaign(&validator, "A1CLAIMS", &tests),
                    &generation,
                    schedule,
                )
                .unwrap();
                let [mutant] = run.mutants.as_slice() else {
                    panic!("one mutant")
                };
                assert_eq!(mutant.plan.tests[0].run, contradicted, "{schedule:?}");
                assert_eq!(mutant.report.status, MutantStatus::Killed, "{schedule:?}");
                assert_eq!(mutant.report.killing_test_ids, vec!["kill".to_owned()]);
                assert_clean(&run, mutant, "kill");
            }
        });
    }

    /// Re-pin adoption A-1: the mutant `rr` with `rq(I +Int 0)` keeps `td`'s `total`; on `rr(0)` it
    /// reaches `rq(0)`, whose condition `td(0) >Int 0` is undefined, read as false, and its stuck leaf
    /// carries the record (ADOPTION.md's `r(0)`, the README's former residual); the baseline reaches
    /// `rq(1)` and `done`. Before A-1 the leaf's diagnostic made the
    /// mutant's side unknown; now the test is `Failed(ContradictedClaim)`. The mutant is `Unknown`
    /// either way, in both schedules.
    #[test]
    #[ignore = "kink"]
    fn a_mutant_whose_condition_rests_on_a_record_is_unknown() {
        on_a_big_stack(|| {
            let validator = a1_validator("a1claims");
            let generation = one_to_zero(validator.baseline(), "A1CLAIMS.rr");
            let tests = [test("t", support::app("Lblrr", vec![support::int(0)]))];
            for schedule in [ScheduleMode::Full, ScheduleMode::FirstKill] {
                let run = run_campaign(
                    &campaign(&validator, "A1CLAIMS", &tests),
                    &generation,
                    schedule,
                )
                .unwrap();
                let [mutant] = run.mutants.as_slice() else {
                    panic!("one mutant")
                };
                assert_eq!(
                    mutant.plan.tests[0].run,
                    TestRun::Failed(ExecutionFailureKind::ContradictedClaim),
                    "{schedule:?}"
                );
                assert_eq!(mutant.report.status, MutantStatus::Unknown, "{schedule:?}");
            }
        });
    }

    /// Re-pin adoption A-1: a baseline run that one of k-rust's run-level lists excludes is refused
    /// before any mutant runs (`BaselineOracleFailed`, naming the exclusion), as every other excluded
    /// baseline is. A record on the list alone is not decision 2's leaf rule, so admission does not
    /// keep the baseline per test: before A-1 such a run was either compared (`sib(0)`, `m(0)`,
    /// `go(1)`, `run(2^40)`, `runh(1)`: their leaves are clean, so each was admitted) or, when its
    /// leaf carried the record, unknown and refused (`r(0)`, refused then for its unknown side, now
    /// for `contradicted-claim`); keeping it per test would relax the second refusal. The load record
    /// of `loadrec.k` is on every run's list (decision D-6), so no campaign over that definition is
    /// admitted. The controls `sib(1)` and `run(1)` are admitted, and so is `tv(0)`, whose undefined
    /// step names the contradicted claim on its leaf: that test alone is unknown (decision 2 per test).
    #[test]
    #[ignore = "kink"]
    fn a_baseline_whose_run_list_holds_an_entry_is_refused() {
        on_a_big_stack(|| {
            for (name, program, reason) in [
                (
                    "a1claims",
                    support::app("Lblsib", vec![support::int(0)]),
                    "contradicted-claim",
                ),
                (
                    "a1claims",
                    support::app("Lblm", vec![support::int(0)]),
                    "contradicted-claim",
                ),
                (
                    "a1claims",
                    support::app("Lblr", vec![support::int(0)]),
                    "contradicted-claim",
                ),
                (
                    "loadrec",
                    support::app("Lblgo", vec![support::int(1)]),
                    "contradicted-claim",
                ),
                (
                    "refusals",
                    support::app("Lblrun", vec![support::int(1 << 40)]),
                    "allowance-refusal",
                ),
                (
                    "refusals",
                    support::app("Lblrunh", vec![support::int(1)]),
                    "unsupported-hook",
                ),
            ] {
                let validator = a1_validator(name);
                let module = name.to_ascii_uppercase();
                let tests = [test("t", program)];
                let failure = run_campaign(
                    &campaign(&validator, &module, &tests),
                    &no_mutant(validator.baseline()),
                    ScheduleMode::Full,
                )
                .expect_err(name);
                assert_eq!(
                    failure.kind(),
                    CampaignFailureKind::BaselineOracleFailed,
                    "{name}"
                );
                assert!(
                    failure.to_string().contains(reason),
                    "{name} {reason}: {failure}"
                );
            }
            // The load record refuses a campaign whose mutant would otherwise be killed: `go` with
            // `I +Int 0` gives `val(1)` where the baseline gives `val(2)`.
            let validator = a1_validator("loadrec");
            let generation = one_to_zero(validator.baseline(), "LOADREC.go");
            let tests = [test("t", support::app("Lblgo", vec![support::int(1)]))];
            let failure = run_campaign(
                &campaign(&validator, "LOADREC", &tests),
                &generation,
                ScheduleMode::Full,
            )
            .expect_err("a load record refuses the baseline");
            assert_eq!(failure.kind(), CampaignFailureKind::BaselineOracleFailed);
            // Controls.
            for (name, program) in [
                ("a1claims", support::app("Lblsib", vec![support::int(1)])),
                ("refusals", support::app("Lblrun", vec![support::int(1)])),
            ] {
                let validator = a1_validator(name);
                let module = name.to_ascii_uppercase();
                let tests = [test("t", program)];
                run_campaign(
                    &campaign(&validator, &module, &tests),
                    &no_mutant(validator.baseline()),
                    ScheduleMode::Full,
                )
                .unwrap_or_else(|failure| panic!("{name}: {failure}"));
            }
            let validator = a1_validator("a1claims");
            let tests = [
                test("leaf", support::app("Lbltv", vec![support::int(0)])),
                test("clean", support::app("Lblsib", vec![support::int(1)])),
            ];
            let run = run_campaign(
                &campaign(&validator, "A1CLAIMS", &tests),
                &no_mutant(validator.baseline()),
                ScheduleMode::Full,
            )
            .expect("a leaf's contradiction makes only its test unknown");
            assert_eq!(
                run.baseline[0].run,
                kink_campaign::SideRun::Failed(ExecutionFailureKind::ContradictedClaim)
            );
            assert!(run.baseline[0].notes.leaf_contradiction);
            assert!(matches!(
                run.baseline[1].run,
                kink_campaign::SideRun::Sides { .. }
            ));
        });
    }

    /// A campaign over k-rust's fixtures `crates/k-rust-fuzz/tests/data/fresh/`: the baseline
    /// `<baseline>.k` (module `FRESH`), the one mutant that replaces its rule `FRESH.mk` by
    /// `<mutant>.k`'s, and the test `mk(3)`, whose configuration holds the `Int` cells `cells`
    /// after `<k>` and the counter 0. `check` gets the run of each schedule.
    fn fresh_campaign(
        baseline: &'static str,
        mutant: &'static str,
        cells: &'static [(&'static str, i64)],
        check: impl Fn(ScheduleMode, Result<kink_campaign::CampaignRun, kink_campaign::CampaignFailure>)
        + Send
        + 'static,
    ) {
        use k_rust::kompile::initial_configuration::{kore_application, kore_sort};
        on_a_big_stack(move || {
            let fixture = kink_patch::repo::repo_root().join("crates/k-rust-fuzz/tests/data/fresh");
            let validator = NativeValidator::bind(
                support::load_path(&fixture.join(format!("{baseline}.k")), "FRESH"),
                CompileOptions::default(),
            );
            let baseline = validator.baseline();
            let replacing = support::load_path(&fixture.join(format!("{mutant}.k")), "FRESH");
            let at = support::rule(baseline, "FRESH.mk");
            let mut replacement = replacing
                .sentence(&support::rule(&replacing, "FRESH.mk"))
                .expect("the replacing rule")
                .clone();
            *replacement.attributes_mut() = baseline.sentence(&at).unwrap().attributes().clone();
            let discovery = derive_sites(
                baseline,
                "FRESH.mk",
                &[
                    SiteSelector::RuleLabel("FRESH.mk".into()),
                    SiteSelector::Path(vec![0]),
                ],
            )
            .unwrap();
            let generation = select(&discovery, SelectionPolicy::Each, 1)
                .unwrap()
                .fold("replace", |_| {
                    Patch::new(vec![Edit::ReplaceSentence {
                        at: at.clone(),
                        replacement: replacement.clone(),
                    }])
                    .unwrap()
                })
                .unwrap();
            assert_eq!(generation.candidates().len(), 1);
            let cell = |name: &str, child: Pattern| {
                support::app(&format!("Lbl'-LT-'{name}'-GT-'"), vec![child])
            };
            let program = support::app(
                "Lblmk'LParUndsRParUnds'FRESH-SYNTAX'Unds'Pgm'Unds'Int",
                vec![support::int(3)],
            );
            let k = support::app(
                "kseq",
                vec![
                    kore_application(
                        "inj",
                        vec![kore_sort("SortPgm"), kore_sort("SortKItem")],
                        vec![program],
                    ),
                    support::app("dotk", Vec::new()),
                ],
            );
            let top = std::iter::once(cell("k", k))
                .chain(
                    cells
                        .iter()
                        .map(|&(name, value)| cell(name, support::int(value))),
                )
                .collect();
            let tests = [TestCase {
                start_readings: Vec::new(),
                id: "mk(3)".into(),
                initial_state: support::app(
                    "Lbl'-LT-'generatedTop'-GT-'",
                    vec![
                        support::app("Lbl'-LT-'T'-GT-'", top),
                        cell("generatedCounter", support::int(0)),
                    ],
                ),
                oracles: oracles(),
            }];
            for schedule in [ScheduleMode::Full, ScheduleMode::FirstKill] {
                check(
                    schedule,
                    run_campaign(
                        &campaign(&validator, "FRESH", &tests),
                        &generation,
                        schedule,
                    ),
                );
            }
        });
    }

    /// The baseline run is no evidence: the campaign is refused before the mutant runs
    /// (`BaselineOracleFailed`, `implementation-chosen-value`).
    fn assert_baseline_refused(
        schedule: ScheduleMode,
        run: Result<kink_campaign::CampaignRun, kink_campaign::CampaignFailure>,
    ) {
        let failure = run.expect_err("the baseline run is no evidence");
        assert_eq!(
            failure.kind(),
            CampaignFailureKind::BaselineOracleFailed,
            "{schedule:?}"
        );
        assert!(
            failure.to_string().contains("implementation-chosen-value"),
            "{schedule:?}: {failure}"
        );
    }

    /// fz26 FZ-FRESH, K-REORDER: k-rust's fixture pair `crates/k-rust-fuzz/tests/data/fresh/`
    /// `base.k` and `mut.k` is one K rule, `<a> _ => !_A </a> <b> _ => !_B </b>`, written with its
    /// cells in the two orders. k-rust numbers the `!` names by first occurrence, so its baseline
    /// ends in `<a> 0 <b> 1` and the mutant in `<a> 1 <b> 0`; the definition leaves the association
    /// open, so no kill can rest on it. k-rust notes the step on the run's list (class
    /// `fresh-association`), which excludes the baseline run, so the campaign is refused before
    /// the mutant runs (`BaselineOracleFailed`, `implementation-chosen-value`), with no kink code.
    /// Before the mark the whole-term slot distinguished and the mutant was killed.
    #[test]
    #[ignore = "kink"]
    fn a_rule_reordered_with_two_fresh_names_is_never_killed() {
        fresh_campaign(
            "base",
            "mut",
            &[("a", 7), ("b", 7)],
            assert_baseline_refused,
        );
    }

    /// fz26 FZ-FRESH fix round (review B1): as K-REORDER, with a cell `<c> 2 </c>` that the rule
    /// matches as the literal 2 (`lit.k`, `litm.k`). Compilation then advances the counter by a
    /// variable bound to that 2 on the left-hand side, which k-rust reads through the binding: the
    /// step is marked all the same and the campaign is refused. Before the fix round the baseline
    /// was unmarked and the mutant killed.
    #[test]
    #[ignore = "kink"]
    fn a_reordered_rule_whose_left_hand_side_holds_its_advance_is_never_killed() {
        fresh_campaign(
            "lit",
            "litm",
            &[("c", 2), ("a", 7), ("b", 7)],
            assert_baseline_refused,
        );
    }

    /// fz26 FZ-FRESH fix round (review S1): the baseline `swap.k` writes the constants `<a> 1 <b> 0`
    /// and is unmarked; the mutant is `base.k`'s two-name rule, which k-rust's numbering ends in
    /// `<a> 0 <b> 1` and the other numbering in the baseline's end. The mutant's run is marked, so
    /// it is excluded: the test fails with `implementation-chosen-value` and the mutant is
    /// `Unknown`, never killed, in both schedules.
    #[test]
    #[ignore = "kink"]
    fn a_mutant_through_a_rule_with_two_fresh_names_is_never_killed() {
        fresh_campaign("swap", "base", &[("a", 7), ("b", 7)], |schedule, run| {
            let run = run.expect("the baseline is evidence");
            let [mutant] = run.mutants.as_slice() else {
                panic!("one mutant")
            };
            assert_eq!(
                mutant.plan.tests[0].run,
                TestRun::Failed(ExecutionFailureKind::ImplementationChosenValue),
                "{schedule:?}"
            );
            assert_eq!(mutant.report.status, MutantStatus::Unknown, "{schedule:?}");
            assert!(mutant.report.killing_test_ids.is_empty(), "{schedule:?}");
        });
    }

    /// fz26 FZ-FRESH, K-COUNTER: `fresh/counter.k`'s `go(N)` mints one value and discards it, and
    /// its mutant `mint(0)` mints none, so the ends differ only in the content of
    /// `<generatedCounter>` (1 against 0). Neither run uses a rule with two `!` names, so both are
    /// evidence. A whole-term slot compares terminals without the counter's content
    /// (`StateProjection::WholeTerm`): the mutant survives. A term-path slot that names the counter
    /// cell (`<generatedTop>`'s child 1) still reads it and kills, as documented. Before the
    /// erasure the whole-term slot killed.
    #[test]
    #[ignore = "kink"]
    fn a_difference_only_in_the_generated_counter_is_no_kill() {
        on_a_big_stack(|| {
            let validator = NativeValidator::bind(
                support::load_path(&support::dir().join("fresh/counter.k"), "COUNTER"),
                CompileOptions::default(),
            );
            let generation = one_to_zero(validator.baseline(), "COUNTER.go");
            let tests = [test("go(5)", support::app("Lblgo", vec![support::int(5)]))];
            for schedule in [ScheduleMode::Full, ScheduleMode::FirstKill] {
                let run = run_campaign(
                    &campaign(&validator, "COUNTER", &tests),
                    &generation,
                    schedule,
                )
                .unwrap();
                let [mutant] = run.mutants.as_slice() else {
                    panic!("one mutant")
                };
                assert_clean(&run, mutant, "go(5)");
                assert_eq!(
                    mutant.plan.tests[0].run,
                    TestRun::Compared(vec![
                        kink_campaign::OracleOutcome::Agree,
                        kink_campaign::OracleOutcome::Agree
                    ]),
                    "{schedule:?}"
                );
                assert_eq!(mutant.report.status, MutantStatus::Survived, "{schedule:?}");
            }
            let counter = [TestCase {
                start_readings: Vec::new(),
                oracles: vec![
                    OracleDeclaration::new(
                        CrashPolicy::Reject,
                        Projection::State(StateProjection::TermPaths(vec![vec![1]])),
                    )
                    .unwrap(),
                ],
                ..test("go(5)", support::app("Lblgo", vec![support::int(5)]))
            }];
            let run = run_campaign(
                &campaign(&validator, "COUNTER", &counter),
                &generation,
                ScheduleMode::Full,
            )
            .unwrap();
            assert_eq!(run.mutants[0].report.status, MutantStatus::Killed);
        });
    }
}

mod heavy {
    use super::*;

    /// `kink_tier::a_timed_out_run_with_a_contradiction_never_distinguishes` in FirstKill.
    #[test]
    #[ignore = "heavy"]
    fn a_timed_out_run_with_a_contradiction_never_distinguishes() {
        timed_out_contradiction(&[ScheduleMode::FirstKill], false);
    }
}
