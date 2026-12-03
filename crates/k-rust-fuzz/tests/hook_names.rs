//! Reasons that name their hook (UNNAMED-HOOK, TRIAL3): an `unsupported` case whose reason rests
//! on a hook (a value the definition leaves open, an application k-rust does not evaluate) names
//! that hook where a reader sees the reason: `totals.unsupported-hooks`, the no-witness
//! statement, and a witness's `comparable.hooks`. And the pattern-body warning ("a misspelled
//! key?") counts only cases whose ends were judged against the pattern. Every campaign fixes its
//! seed.

mod support;

use std::sync::Arc;

use k_rust_fuzz::{
    Budget, CallerIdentity, Campaign, CampaignSpec, CaseOptions, Definitions, HoleDecl,
    HoleLocation, ProgramInput, ProposerConfig, SpanAddress, Target, TargetKind,
    report::FuzzReport,
    spec::{DEFAULT_REJECTION_CAP, PathMode},
    target::{DifferentialTarget, PatternAt, PatternTarget, RuleMode, RuleRef, RuleTarget},
    values::{Constraints, GenerationBounds, IntRange},
};
use num_bigint::BigInt;
use serde_json::{Value as Json, json};
use support::{CHOSEN, Fixture, HOOKNAME, HOOKNAME_M, VANISH, VANISH_KILL};

/// An `Int` hole `N` at `literal` in `find` of `program`, over `min..=max`.
fn hole(program: &str, find: &str, literal: &str, (min, max): (i64, i64)) -> HoleDecl {
    HoleDecl {
        name: "N".into(),
        sort: "Int".into(),
        location: HoleLocation::Span(SpanAddress {
            program: program.into(),
            line: None,
            column: None,
            find: find.into(),
            literal: literal.into(),
        }),
        constraints: Constraints {
            range: Some(IntRange {
                min: Some(BigInt::from(min)),
                max: Some(BigInt::from(max)),
            }),
            ..Constraints::default()
        },
        allow_refused_sort: false,
    }
}

fn target(kind: TargetKind, comparable: bool) -> Target {
    Target {
        kind,
        run_to_completion: false,
        negated_property: false,
        data_end: true,
        comparable,
        query_confirmable: false,
    }
}

/// [`target`] under run-to-completion: a `fired` target then selects no stop rule, so a one-path
/// step takes the first rule of the priority that gives a defined result and asks nothing about
/// the rules after it.
fn completed(kind: TargetKind, comparable: bool) -> Target {
    Target {
        run_to_completion: true,
        ..target(kind, comparable)
    }
}

fn fired(label: &str) -> TargetKind {
    TargetKind::Rule(RuleTarget {
        rule: RuleRef::Label(label.into()),
        mode: RuleMode::Fired,
    })
}

fn final_pattern(pattern: &str) -> TargetKind {
    TargetKind::Pattern(PatternTarget {
        pattern: pattern.into(),
        at: PatternAt::Final,
    })
}

fn spec(
    fixture: &'static Fixture,
    program: &str,
    hole: HoleDecl,
    target: Target,
    paths: PathMode,
) -> CampaignSpec {
    let compiled = fixture.compiled();
    CampaignSpec {
        definitions: Definitions {
            baseline: Arc::new(compiled.definition()),
            mutant: None,
        },
        program: ProgramInput::Source(compiled.program_source(program)),
        holes: vec![hole],
        target,
        options: CaseOptions {
            paths,
            ..CaseOptions::default()
        },
        proposers: ProposerConfig::default(),
        bounds: GenerationBounds::default(),
        rejection_cap: DEFAULT_REJECTION_CAP,
        seed: 7,
        identity: CallerIdentity {
            k_rust_revision: "fz26-test".into(),
            thread_stack_size: None,
        },
    }
}

fn run(spec: CampaignSpec, cases: u64) -> FuzzReport {
    let report = Campaign::new(spec)
        .expect("the campaign is valid")
        .run(Budget::Cases(cases), None);
    assert!(
        report.engine_defects.is_empty(),
        "{:?}",
        report.engine_defects
    );
    report
}

/// The report as JSON, as it is written.
fn json(report: &FuzzReport) -> Json {
    serde_json::from_str(&report.to_canonical_json()).expect("a report is JSON")
}

fn statement(report: &FuzzReport) -> String {
    report
        .no_witness()
        .unwrap_or_else(|| panic!("no witness: {}", json(report)))
        .statement
        .clone()
}

/// The report's `unsupported` cases per reason, as JSON.
fn reasons(report: &FuzzReport) -> Json {
    json(report)["totals"]["unsupported-reasons"].clone()
}

/// CHOSEN's `tie(N)` rounds `Float2Int` of N + 0.5 for N from 10 to 19, a tie:
/// `FLOAT.float2int` chooses the rounding (class `float-rounding`), so every end carries the mark
/// and the case is `unsupported` with `implementation-chosen-value` (KEVM's `store4` in TRIAL3).
/// The reason names the hook that read the value, in the totals and in the statement. (Moved: it
/// was `hex(N)`, `Base2String`'s letter case, now the open point base2string-letter-case, a
/// recorded reading; before that `listKeys(1, N)`, now the open point collection-member-order.)
#[test]
fn an_implementation_chosen_value_names_the_hook_that_read_it() {
    let report = run(
        spec(
            &CHOSEN,
            "chosen/tie.pgm",
            hole("chosen/tie.pgm", "tie(10)", "10", (10, 13)),
            target(final_pattern("<out> .List </out>"), false),
            PathMode::OnePath,
        ),
        4,
    );
    assert_eq!(
        reasons(&report),
        json!({"implementation-chosen-value": 4}),
        "{}",
        json(&report)
    );
    assert_eq!(
        json(&report)["totals"]["unsupported-hooks"],
        json!({"implementation-chosen-value": {"hooks": [{"hook": "FLOAT.float2int", "class": "float-rounding"}], "cases": 4}})
    );
    let statement = statement(&report);
    assert!(
        statement.contains(
            "4 implementation-chosen-value (hook FLOAT.float2int [float-rounding] named in 4 of them)"
        ),
        "{statement}"
    );
}

/// HOOKNAME's `pick(N)` for N of 33554432 or more: the `steer` path leaves `1 <<Int N`
/// unevaluated (`INT.shl`). Run on every path, the `plain` leaf that fires the target rests on a
/// run whose unsupported hook may have steered an equation (D21), so the case is `unsupported`
/// with `unsupported-hook` (WASM's trap cases in TRIAL3), and the reason names the hook.
#[test]
fn an_unsupported_hook_in_the_run_names_the_hook() {
    let report = run(
        spec(
            &HOOKNAME,
            "hookname/pick.pgm",
            hole(
                "hookname/pick.pgm",
                "pick(33554432)",
                "33554432",
                (33_554_432, 33_554_440),
            ),
            target(fired("plain"), false),
            PathMode::AllPaths,
        ),
        4,
    );
    assert_eq!(
        reasons(&report),
        json!({"unsupported-hook": 4}),
        "{}",
        json(&report)
    );
    assert_eq!(
        json(&report)["totals"]["unsupported-hooks"],
        json!({"unsupported-hook": {"hooks": [{"hook": "INT.shl"}], "cases": 4}})
    );
    let statement = statement(&report);
    assert!(
        statement.contains("4 unsupported-hook (hook INT.shl named in 4 of them)"),
        "{statement}"
    );
}

/// Run to completion on one path, HOOKNAME's `pick(N)` follows `plain` and fires it cleanly; the
/// program's run of every path holds the unsupported `INT.shl`. Without `comparable-end` the
/// witness's comparable judgement names the hook beside the condition; with it, the refused
/// hit's reason `end-not-comparable:unsupported-hook` names it in the totals and the statement.
///
/// Without run-to-completion `plain` is the request's stop rule. A stop is an arrival only where
/// its step is the state's one successor, so the one-path run asks whether `pick(N)` has another
/// successor, which builds `steer`'s and leaves `1 <<Int N` unevaluated in `f(N)`'s conditions.
/// The path's end rests on that answer, so the run records the hook, and every case is
/// `unsupported` with `unsupported-hook`, which names it.
#[test]
fn a_hit_not_comparable_for_an_unsupported_hook_names_the_hook() {
    let stopped = run(
        spec(
            &HOOKNAME,
            "hookname/pick.pgm",
            hole(
                "hookname/pick.pgm",
                "pick(33554432)",
                "33554432",
                (33_554_432, 33_554_440),
            ),
            target(fired("plain"), false),
            PathMode::OnePath,
        ),
        4,
    );
    assert_eq!(
        reasons(&stopped),
        json!({"unsupported-hook": 4}),
        "{}",
        json(&stopped)
    );
    assert_eq!(
        json(&stopped)["totals"]["unsupported-hooks"],
        json!({"unsupported-hook": {"hooks": [{"hook": "INT.shl"}], "cases": 4}})
    );
    let campaign = |comparable| {
        spec(
            &HOOKNAME,
            "hookname/pick.pgm",
            hole(
                "hookname/pick.pgm",
                "pick(33554432)",
                "33554432",
                (33_554_432, 33_554_440),
            ),
            completed(fired("plain"), comparable),
            PathMode::OnePath,
        )
    };
    let off = run(campaign(false), 4);
    assert_eq!(
        json(&off)["outcome"]["witness"]["first"]["comparable"],
        json!({
            "holds": false,
            "reasons": ["unsupported-hook"],
            "hooks": {"unsupported-hook": {"hooks": [{"hook": "INT.shl"}]}}
        }),
        "{}",
        json(&off)
    );
    let on = run(campaign(true), 4);
    assert_eq!(
        reasons(&on),
        json!({"end-not-comparable:unsupported-hook": 4}),
        "{}",
        json(&on)
    );
    assert_eq!(
        json(&on)["totals"]["unsupported-hooks"],
        json!({"end-not-comparable:unsupported-hook": {"hooks": [{"hook": "INT.shl"}], "cases": 4}})
    );
    let statement = statement(&on);
    assert!(
        statement
            .contains("4 end-not-comparable:unsupported-hook (hook INT.shl named in 4 of them)"),
        "{statement}"
    );
}

/// The report's warnings about the pattern's body.
fn body_warnings(report: &FuzzReport) -> Vec<&String> {
    report
        .warnings
        .iter()
        .filter(|warning| warning.starts_with("pattern body:"))
        .collect()
}

/// When every case is `unsupported` (each end carries a chosen value, TRIAL3's `store4`), no
/// end was judged against the pattern, so nothing says the pattern names a configuration no end
/// holds: no "misspelled key?" warning. With one judged case beside two unjudged ones, the
/// warning counts the judged case only, and says why the others are not counted.
#[test]
fn the_pattern_body_warning_counts_only_cases_whose_ends_were_judged() {
    // The chosen value is CHOSEN `tie(N)`'s rounding of a tie (moved: `hex(N)`'s letter case,
    // now the open point base2string-letter-case, a recorded reading; before that
    // `listKeys(1, N)`, now the open point collection-member-order).
    let campaign = |range| {
        spec(
            &CHOSEN,
            "chosen/tie.pgm",
            hole("chosen/tie.pgm", "tie(10)", "10", range),
            target(final_pattern("<out> .List </out>"), false),
            PathMode::OnePath,
        )
    };
    let unjudged = run(campaign((10, 13)), 4);
    assert_eq!(
        reasons(&unjudged),
        json!({"implementation-chosen-value": 4})
    );
    assert_eq!(json(&unjudged)["totals"]["pattern-body-matches"], json!(0));
    assert_eq!(json(&unjudged)["totals"]["pattern-body-judged"], json!(0));
    assert!(
        body_warnings(&unjudged).is_empty(),
        "{:?}",
        unjudged.warnings
    );
    // N = 9 rounds no tie (9 exactly), with no mark: a clean end, judged (and not matched). The
    // domain of three values is exhausted after three cases.
    let mixed = run(campaign((9, 11)), 10);
    assert_eq!(reasons(&mixed), json!({"implementation-chosen-value": 2}));
    assert_eq!(json(&mixed)["totals"]["pattern-body-judged"], json!(1));
    let warnings = body_warnings(&mixed);
    assert_eq!(warnings.len(), 1, "{:?}", mixed.warnings);
    assert!(
        warnings[0].contains("no end of the 1 executed case whose ends were judged matched")
            && warnings[0].contains("2 other executed cases had no end clean enough to judge"),
        "{}",
        warnings[0]
    );
}

/// HOOKNAME's `which(N)` reads the rounding of `Float2Int`'s tie for N > 0 and an even root of a
/// negative value (`rootFloat`, `outside-domain`) otherwise: the five cases of N in -2..2 are all
/// `implementation-chosen-value`, and the reason names the union of the hooks its cases named,
/// with how many named one. (Moved: the N <= 0 half read which zero `minFloat` gives of the two
/// zeros (`FLOAT.min`, `signed-zero`), now no class, kk:t814-float-max-min-zero (4): a zero whose
/// sign the text does not state, left unevaluated. Before that it read a NaN's sign (`FLOAT.sign`, `nan-sign`),
/// now the decided row float-nan-literal-identity (point nan-literal-sign), a recorded reading
/// that marks nothing; before that they read `Base2String`'s letter case and `substrString` over
/// an empty inner range, now the open points base2string-letter-case and
/// substr-empty-range-inside, recorded readings too; before that `MAP.keys_list`'s and
/// `SET.set2list`'s orders, now collection-member-order.)
#[test]
fn a_reason_names_every_hook_its_cases_named() {
    let report = run(
        spec(
            &HOOKNAME,
            "hookname/which.pgm",
            hole("hookname/which.pgm", "which(1)", "1", (-2, 2)),
            target(final_pattern("<out> 5 </out>"), false),
            PathMode::OnePath,
        ),
        10,
    );
    assert_eq!(
        reasons(&report),
        json!({"implementation-chosen-value": 5}),
        "{}",
        json(&report)
    );
    assert_eq!(
        json(&report)["totals"]["unsupported-hooks"],
        json!({"implementation-chosen-value": {
            "hooks": [
                {"hook": "FLOAT.float2int", "class": "float-rounding"},
                {"hook": "FLOAT.root", "class": "outside-domain"}
            ],
            "cases": 5
        }})
    );
    let statement = statement(&report);
    assert!(
        statement.contains(
            "5 implementation-chosen-value (hooks FLOAT.float2int [float-rounding], \
             FLOAT.root [outside-domain] named in 5 of them)"
        ),
        "{statement}"
    );
}

/// Run to completion, HOOKNAME's `exp(N)` follows `calm` on one path and fires it cleanly; the
/// program's run of every path also halts `unsupported-hook` on `FLOAT.exp`, whose hook the
/// leaf's cause names. The witness's comparable judgement names it under `halt` (the halt's
/// cause), beside the leaf's diagnostic and the run's record.
///
/// Without run-to-completion `calm` is the request's stop rule, and the one-path run asks whether
/// `exp(N)` has another successor, which builds `exp`'s and leaves `FLOAT.exp` unevaluated: the
/// run records the hook its end rests on, and every case is `unsupported` with
/// `unsupported-hook`, which names it.
#[test]
fn a_halt_on_an_unsupported_hook_names_the_hook_of_its_cause() {
    let campaign = |goal| {
        spec(
            &HOOKNAME,
            "hookname/exp.pgm",
            hole("hookname/exp.pgm", "exp(7)", "7", (1, 9)),
            goal,
            PathMode::OnePath,
        )
    };
    let exp = json!({"hooks": [{"hook": "FLOAT.exp"}]});
    let stopped = run(campaign(target(fired("calm"), false)), 4);
    assert_eq!(
        reasons(&stopped),
        json!({"unsupported-hook": 4}),
        "{}",
        json(&stopped)
    );
    assert_eq!(
        json(&stopped)["totals"]["unsupported-hooks"],
        json!({"unsupported-hook": {"hooks": [{"hook": "FLOAT.exp"}], "cases": 4}})
    );
    let report = run(campaign(completed(fired("calm"), false)), 4);
    assert_eq!(
        json(&report)["outcome"]["witness"]["first"]["comparable"],
        json!({
            "holds": false,
            "reasons": ["halt", "unsupported-hook-unevaluated", "unsupported-hook"],
            "hooks": {
                "halt": exp,
                "unsupported-hook-unevaluated": exp,
                "unsupported-hook": exp
            }
        }),
        "{}",
        json(&report)
    );
}

/// A differential campaign over the hole `N` at `literal` in `find` of `program`, over `range`.
fn differential(
    baseline: &'static Fixture,
    mutant: &'static Fixture,
    program: &str,
    (find, literal): (&str, &str),
    range: (i64, i64),
) -> CampaignSpec {
    let mut spec = spec(
        baseline,
        program,
        hole(program, find, literal, range),
        target(
            TargetKind::Differential(DifferentialTarget::default()),
            false,
        ),
        PathMode::OnePath,
    );
    spec.definitions.mutant = Some(Arc::new(mutant.compiled().definition()));
    spec
}

/// A differential case reads its hooks from the side its reason names. HOOKNAME's baseline run
/// of every path halts on `FLOAT.exp`, so it is incomplete (`halt-unsupported-hook`, which
/// precedes the run's `unsupported-hook` among a baseline's reasons): the baseline names the hook
/// in `baseline-incomplete-hooks`, where the mutant (HOOKNAME-M, no such path) names none. With
/// VANISH-KILL as the baseline and VANISH as the mutant, the mutant's leaf carries a mark of
/// `Float2Int`'s tie (`implementation-chosen-value`, an `unsupported` case read from the mutant),
/// which the complete baseline never reads. (Moved: VANISH read `Base2String`'s letter case, now
/// the open point base2string-letter-case, a recorded reading; before that `MAP.keys_list`'s
/// order, now the open point collection-member-order.)
#[test]
fn a_differential_case_names_the_hooks_of_the_side_its_reason_reads() {
    let incomplete = run(
        differential(
            &HOOKNAME,
            &HOOKNAME_M,
            "hookname/exp.pgm",
            ("exp(7)", "7"),
            (1, 9),
        ),
        4,
    );
    assert_eq!(
        json(&incomplete)["totals"]["baseline-incomplete-reasons"],
        json!({"halt-unsupported-hook": 4}),
        "{}",
        json(&incomplete)
    );
    assert_eq!(
        json(&incomplete)["totals"]["baseline-incomplete-hooks"],
        json!({"halt-unsupported-hook": {"hooks": [{"hook": "FLOAT.exp"}], "cases": 4}})
    );
    let statement = statement(&incomplete);
    assert!(
        statement.contains("4 halt-unsupported-hook (hook FLOAT.exp named in 4 of them)"),
        "{statement}"
    );
    let no_evidence = run(
        differential(
            &VANISH_KILL,
            &VANISH,
            "vanish/pick.pgm",
            ("pick(1, 2)", "2"),
            (2, 5),
        ),
        4,
    );
    assert_eq!(
        reasons(&no_evidence),
        json!({"implementation-chosen-value": 4}),
        "{}",
        json(&no_evidence)
    );
    assert_eq!(
        json(&no_evidence)["totals"]["unsupported-hooks"],
        json!({"implementation-chosen-value": {
            "hooks": [{"hook": "FLOAT.float2int", "class": "float-rounding"}],
            "cases": 4
        }})
    );
}

/// HOOKNAME's `pick(N)` for a small N computes the shift, so both paths end cleanly: each case
/// judges two ends against a pattern no end holds. The warning and `pattern-body-judged` count
/// the two cases, not their four ends.
#[test]
fn the_pattern_body_warning_counts_cases_not_ends() {
    let report = run(
        spec(
            &HOOKNAME,
            "hookname/pick.pgm",
            hole("hookname/pick.pgm", "pick(33554432)", "33554432", (1, 2)),
            target(final_pattern("<out> 5 </out>"), false),
            PathMode::AllPaths,
        ),
        10,
    );
    // The anchor 33554432 lies outside the range: rejected, not run.
    assert_eq!(
        json(&report)["totals"]["classes"],
        json!({"miss": 2, "rejected": 1}),
        "{}",
        json(&report)
    );
    assert_eq!(json(&report)["totals"]["pattern-body-matches"], json!(0));
    assert_eq!(json(&report)["totals"]["pattern-body-judged"], json!(2));
    let warnings = body_warnings(&report);
    assert_eq!(warnings.len(), 1, "{:?}", report.warnings);
    assert!(
        warnings[0].contains("no end of the 2 executed cases whose ends were judged matched")
            && !warnings[0].contains("other executed"),
        "{}",
        warnings[0]
    );
}
