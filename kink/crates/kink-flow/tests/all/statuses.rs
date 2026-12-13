//! The runner's mutant statuses have one name in kink-campaign's reports, kink-corpus's harness
//! summary and kink-flow's documents; kink-flow's only other statuses are its own. Each status
//! gives one exit status, and parts' exit statuses join in one order.

use kink_campaign::{MutantStatus, Tally, report_status_name, report_tally};
use kink_corpus::summary::TALLY_KEYS;
use kink_flow::cli::{
    CONSISTENCY_OPEN, EXIT_NO, EXIT_UNANSWERED, EXIT_UNASKED, EXIT_YES, coverage_status, exit_join,
    fuzz_status, mutation_exit_status, query_status, run_status,
};
use kink_flow::results::RESULT_CACHE_NO_BUILD;
use kink_flow::search::{INVALID_MUTATION, STATUSES, UNKILLABLE, status_name};
use serde_json::json;
use std::collections::BTreeSet;

/// Every runner status; [`listed`]'s match makes a new variant a compile error here.
const RUNNER: [MutantStatus; 7] = [
    MutantStatus::Killed,
    MutantStatus::Survived,
    MutantStatus::Equivalent,
    MutantStatus::NotAdmitted,
    MutantStatus::Timeout,
    MutantStatus::Unknown,
    MutantStatus::Error,
];

const fn listed(status: MutantStatus) -> usize {
    match status {
        MutantStatus::Killed => 0,
        MutantStatus::Survived => 1,
        MutantStatus::Equivalent => 2,
        MutantStatus::NotAdmitted => 3,
        MutantStatus::Timeout => 4,
        MutantStatus::Unknown => 5,
        MutantStatus::Error => 6,
    }
}

/// The field of `tally` that counts `status`.
fn count(tally: &mut Tally, status: MutantStatus) -> &mut u64 {
    match status {
        MutantStatus::Killed => &mut tally.killed,
        MutantStatus::Survived => &mut tally.survived,
        MutantStatus::Equivalent => &mut tally.equivalent,
        MutantStatus::NotAdmitted => &mut tally.not_admitted,
        MutantStatus::Timeout => &mut tally.timeout,
        MutantStatus::Unknown => &mut tally.unknown,
        MutantStatus::Error => &mut tally.error,
    }
}

#[test]
fn every_document_names_a_runner_status_alike() {
    for (index, status) in RUNNER.into_iter().enumerate() {
        assert_eq!(listed(status), index);
    }
    let runner: BTreeSet<&str> = RUNNER.into_iter().map(status_name).collect();
    assert_eq!(
        runner.len(),
        RUNNER.len(),
        "two runner statuses share a name"
    );

    // kink-campaign's report names each status as kink-flow's documents do, in a mutant's
    // `status` and as the tally key that counts it.
    let mut tally = Tally::default();
    for (count_of, status) in (1..).zip(RUNNER) {
        assert_eq!(
            report_status_name(status),
            status_name(status),
            "a campaign report names {status:?} otherwise"
        );
        *count(&mut tally, status) = count_of;
    }
    let rejected_origins = 1 + RUNNER.len() as u64;
    tally.rejected_origins = rejected_origins;
    let rendered = report_tally(tally);
    let rendered = rendered.as_object().expect("a tally is an object");
    for (count_of, status) in (1..).zip(RUNNER) {
        assert_eq!(
            rendered[status_name(status)],
            count_of,
            "a campaign report's tally counts {status:?} under another key"
        );
    }
    assert_eq!(rendered["rejected_origins"], rejected_origins);

    // kink-corpus's summary reads a report's tally under exactly the report's keys.
    let report_keys: BTreeSet<&str> = rendered.keys().map(String::as_str).collect();
    let harness: BTreeSet<&str> = TALLY_KEYS.into_iter().collect();
    assert_eq!(harness.len(), TALLY_KEYS.len(), "two tally keys coincide");
    assert_eq!(
        harness, report_keys,
        "the harness summary reads a tally key a campaign report does not write"
    );

    let user: BTreeSet<&str> = STATUSES.into_iter().collect();
    assert_eq!(user.len(), STATUSES.len(), "two user statuses share a name");
    assert!(runner.is_subset(&user));
    assert_eq!(
        user.difference(&runner).copied().collect::<BTreeSet<_>>(),
        BTreeSet::from([UNKILLABLE, INVALID_MUTATION]),
    );
}

/// Every status of a run document gives the exit status of what the caller does next: a verdict
/// is an answer, `timeout` and `unknown` are none, a mutation its author must fix could not be
/// asked, and an `error` is a finding only when it reports a `--verify` mismatch.
#[test]
fn every_mutation_status_gives_one_exit_status() {
    let expected = |status: &str| match status {
        "killed" | "survived" | "equivalent" | UNKILLABLE => EXIT_YES,
        "timeout" | "unknown" => EXIT_UNANSWERED,
        "not-admitted" | "error" | INVALID_MUTATION => EXIT_UNASKED,
        other => panic!("a status with no exit status: {other}"),
    };
    for status in STATUSES {
        assert_eq!(
            mutation_exit_status(status, None),
            expected(status),
            "{status}"
        );
    }
    assert_eq!(
        mutation_exit_status("error", Some("outcome-mismatch:p")),
        EXIT_NO
    );
    assert_eq!(
        mutation_exit_status("error", Some("resolution-mismatch")),
        EXIT_NO
    );
    assert_eq!(
        mutation_exit_status("error", Some("baseline-mismatch:p")),
        EXIT_UNASKED
    );
    assert_eq!(
        mutation_exit_status("error", Some("no-comparable-program")),
        EXIT_UNASKED
    );
}

/// A mutant refused for consistency is `not-admitted` under either reason, but only a pair shown
/// to differ (`inconsistent-mutant`) is the author's error, 2; a pair k-rust's check could not
/// decide (`consistency-open`) is not shown to be the author's error, so
/// the mutation has no answer, 3, as a `timeout` has none. A mutation waiver of either row is the author's error, 2: a mutant kink
/// did not admit has no verdict to waive.
#[test]
fn the_two_consistency_reasons_give_their_exit_statuses() {
    assert_eq!(
        mutation_exit_status("not-admitted", Some("inconsistent-mutant")),
        EXIT_UNASKED
    );
    assert_eq!(
        mutation_exit_status("not-admitted", Some(CONSISTENCY_OPEN)),
        EXIT_UNANSWERED
    );
    assert_eq!(CONSISTENCY_OPEN, "consistency-open");
    // The reason moves only a `not-admitted` row.
    assert_eq!(
        mutation_exit_status("error", Some(CONSISTENCY_OPEN)),
        EXIT_UNASKED
    );
    let admitted = json!({"outcome": "admitted"});
    let run = |mutations: serde_json::Value| json!({"spec": admitted, "programs": [], "mutations": mutations, "mismatches": []});
    let row = |reason: &str| json!({"status": "not-admitted", "reason": reason});
    assert_eq!(
        run_status(&run(json!([row("inconsistent-mutant")]))),
        EXIT_UNASKED
    );
    assert_eq!(
        run_status(&run(json!([row(CONSISTENCY_OPEN), {"status": "killed"}]))),
        EXIT_UNANSWERED
    );
    assert_eq!(
        run_status(&run(json!([
            row(CONSISTENCY_OPEN),
            row("inconsistent-mutant")
        ]))),
        EXIT_UNASKED
    );
    // A waiver names the row: its expectation is inconclusive, `not-waived`, and the run is 2.
    for reason in [CONSISTENCY_OPEN, "inconsistent-mutant"] {
        let mut waived = row(reason);
        waived["expectation"] = json!({
            "verdict": "inconclusive",
            "detail": "it has no verdict",
            "implied": true,
            "waiver": {"cites": [], "reason": "r", "ticket": null, "outcome": "not-waived"},
        });
        assert_eq!(run_status(&run(json!([waived]))), EXIT_UNASKED, "{reason}");
    }
}

/// A `pending` marker moves the run's status for two rows only: a `not-admitted` row with reason
/// `consistency-open`, which it accounts for (0 in place of 3), and a row with a verdict, on which
/// it has lapsed (a finding, 1, joined with what the row gives without it). Every other status
/// and reason gives exactly what it gives without the marker: `inconsistent-mutant` and every
/// other author's error stay 2, `timeout` and `unknown` stay 3, a `--verify` mismatch stays 1.
#[test]
fn a_pending_marker_moves_only_a_consistency_open_row_and_a_verdict() {
    use kink_flow::report::{check_expectations, check_pending};
    let marker = kink_flow::PendingMarker {
        mutation: "m".to_owned(),
        ticket: "T-1".to_owned(),
        reason: "the check does not refute C against notBool C".to_owned(),
    };
    let run = |rows: Vec<serde_json::Value>| json!({"spec": {"outcome": "admitted"}, "programs": [], "mutations": rows, "mismatches": []});
    let reasons = [
        None,
        Some(CONSISTENCY_OPEN),
        Some("inconsistent-mutant"),
        Some("plain-one-value"),
        Some("outcome-mismatch:p"),
        Some("no-comparable-program"),
    ];
    for status in STATUSES {
        for reason in reasons {
            let mut rows =
                vec![json!({"id": "m", "status": status, "reason": reason, "expect": null})];
            check_expectations(&mut rows, &[], &[], &[]);
            let without = run_status(&run(rows.clone()));
            let summary = check_pending(&mut rows, std::slice::from_ref(&marker))
                .expect("the marker names the row");
            let outcome = rows[0]["expectation"]["pending"]["outcome"].clone();
            let with = run_status(&run(rows));
            let open = status == "not-admitted" && reason == Some(CONSISTENCY_OPEN);
            let verdict = matches!(status, "killed" | "survived" | "equivalent" | UNKILLABLE);
            let (expected, word) = if open {
                (EXIT_YES, "pending")
            } else if verdict {
                (exit_join(without, EXIT_NO), "lapsed")
            } else {
                (without, "not-pending")
            };
            assert_eq!(with, expected, "{status} {reason:?}");
            assert_eq!(outcome, word, "{status} {reason:?}");
            assert_eq!(summary["count"], u64::from(open), "{status} {reason:?}");
            if open {
                assert_eq!(without, EXIT_UNANSWERED);
            }
        }
    }
    // A row that only says it is pending, without the status and reason the marker accounts
    // for, is excused nothing: the run reads the row again.
    let forged = json!({
        "id": "m", "status": "not-admitted", "reason": "inconsistent-mutant",
        "expectation": {"verdict": "pending", "implied": true,
                        "pending": {"ticket": "T", "reason": "r", "outcome": "pending"}},
    });
    assert_eq!(run_status(&run(vec![forged])), EXIT_UNASKED);
}

/// Parts join as 2 > 1 > 3 > 0, and a status that is none of the four counts as 2.
#[test]
fn exit_statuses_join_unasked_then_no_then_unanswered_then_yes() {
    let order = [EXIT_UNASKED, EXIT_NO, EXIT_UNANSWERED, EXIT_YES];
    for (i, left) in order.into_iter().enumerate() {
        for (j, right) in order.into_iter().enumerate() {
            assert_eq!(exit_join(left, right), order[i.min(j)], "{left} {right}");
        }
        assert_eq!(exit_join(left, 7), EXIT_UNASKED);
    }
}

/// Each command's document decides its exit status from what the command asks.
#[test]
fn documents_give_their_exit_statuses() {
    let admitted = json!({"outcome": "admitted"});
    // results: a program's class and its expectation.
    let results = |programs: serde_json::Value, mismatches: serde_json::Value| json!({"spec": admitted, "programs": programs, "mismatches": mismatches});
    assert_eq!(
        coverage_status(&results(json!([{"class": "comparable"}]), json!([]))),
        EXIT_YES
    );
    assert_eq!(
        coverage_status(&results(
            json!([{"class": "comparable", "expectation": {"verdict": "does-not-hold"}}, {"class": "timeout"}]),
            json!([])
        )),
        EXIT_NO
    );
    assert_eq!(
        coverage_status(&results(json!([{"class": "unknown"}]), json!([]))),
        EXIT_UNANSWERED
    );
    assert_eq!(
        coverage_status(&results(json!([{"class": "refused"}]), json!([{}]))),
        EXIT_UNASKED
    );
    assert_eq!(
        coverage_status(&results(json!([{"class": "comparable"}]), json!([{}]))),
        EXIT_NO
    );
    assert_eq!(
        coverage_status(&json!({"spec": {"outcome": "refused"}, "programs": []})),
        EXIT_UNASKED
    );
    // A result record the command could not write fails it, a finding included; a record it does
    // not write because kink's build identity is unknown does not.
    assert_eq!(
        coverage_status(&results(
            json!([{"class": "comparable", "expectation": {"verdict": "does-not-hold"}}, {"class": "comparable", "cache_error": "cannot write the result record: x"}]),
            json!([])
        )),
        EXIT_UNASKED
    );
    assert_eq!(
        coverage_status(&results(
            json!([{"class": "comparable", "cache_error": RESULT_CACHE_NO_BUILD}]),
            json!([])
        )),
        EXIT_YES
    );
    // `--deny-assumed` marks `assumptions.denied = true` on reachable assumed totals: exit 1
    // (finding). Without `denied = true` (including when only `underspecified` is present), exit 0.
    let mut with_underspec = results(json!([{"class": "comparable"}]), json!([]));
    with_underspec["assumptions"] = json!({
        "counts": {"assumed_totals": 0, "underspecified": 1},
        "assumed_totals": [],
        "underspecified": [{"label": "decode", "reason": "valid opcodes only"}],
    });
    assert_eq!(coverage_status(&with_underspec), EXIT_YES);
    let mut with_assumed = results(json!([{"class": "comparable"}]), json!([]));
    with_assumed["assumptions"] = json!({
        "counts": {"assumed_totals": 1, "underspecified": 0},
        "assumed_totals": [{"label": "at9", "reason": "trusted"}],
        "underspecified": [],
    });
    assert_eq!(coverage_status(&with_assumed), EXIT_YES);
    with_assumed["assumptions"]["denied"] = json!(true);
    assert_eq!(coverage_status(&with_assumed), EXIT_NO);
    // run: the mutations' verdicts; a baseline timeout only cannot kill.
    let run = |programs: serde_json::Value, mutations: serde_json::Value| json!({"spec": admitted, "programs": programs, "mutations": mutations, "mismatches": []});
    assert_eq!(
        run_status(&run(
            json!([{"class": "timeout"}]),
            json!([{"status": "killed"}, {"status": "survived"}])
        )),
        EXIT_YES
    );
    assert_eq!(
        run_status(&run(
            json!([]),
            json!([{"status": "unknown"}, {"status": "killed"}])
        )),
        EXIT_UNANSWERED
    );
    assert_eq!(
        run_status(&run(
            json!([]),
            json!([{"status": "unknown"}, {"status": INVALID_MUTATION}])
        )),
        EXIT_UNASKED
    );
    assert_eq!(
        run_status(&run(
            json!([{"class": "error"}]),
            json!([{"status": "killed"}])
        )),
        EXIT_UNASKED
    );
    assert_eq!(
        run_status(&run(
            json!([]),
            json!([{"status": "killed", "cache_error": "x"}])
        )),
        EXIT_UNASKED
    );
    // query: a refuted claim is a finding, an unanswered pair no answer.
    let query = |rows: serde_json::Value| json!({"spec": admitted, "programs": [], "rows": rows, "mismatches": []});
    assert_eq!(
        query_status(&query(
            json!([{"answer": "hit"}, {"answer": "no", "claim": null}])
        )),
        EXIT_YES
    );
    assert_eq!(
        query_status(&query(
            json!([{"answer": "no", "claim": "does-not-hold"}, {"answer": "unknown"}])
        )),
        EXIT_NO
    );
    assert_eq!(
        query_status(&query(json!([{"answer": "unknown"}]))),
        EXIT_UNANSWERED
    );
    assert_eq!(
        query_status(&query(json!([{"answer": "invalid-pattern"}]))),
        EXIT_UNASKED
    );
    // A pattern record or a result record the command could not write fails it, beside a refuted
    // claim too.
    assert_eq!(
        query_status(&query(json!([
            {"answer": "no", "claim": "does-not-hold"},
            {"answer": "hit", "cache_error": "cannot write the answer's record: x"}
        ]))),
        EXIT_UNASKED
    );
    assert_eq!(
        query_status(&json!({
            "spec": admitted,
            "programs": [{"class": "comparable", "cache_error": "cannot write the result record: x"}],
            "rows": [{"answer": "no", "claim": "does-not-hold"}],
            "mismatches": []
        })),
        EXIT_UNASKED
    );
    // fuzz: by why it stopped.
    for (stopped, status) in [
        (json!(null), EXIT_YES),
        (json!("equivalent"), EXIT_YES),
        (json!("budget"), EXIT_UNANSWERED),
        (json!("domain-exhausted"), EXIT_UNANSWERED),
        (json!("client-refused"), EXIT_UNANSWERED),
        (json!("unconfirmed"), EXIT_UNANSWERED),
        (json!("assembly-mismatch"), EXIT_UNANSWERED),
        (json!("time-limit"), EXIT_UNANSWERED),
        (json!("cancelled"), EXIT_UNANSWERED),
        (json!("rejected-out"), EXIT_UNASKED),
        (json!("refused"), EXIT_UNASKED),
        (json!("not-comparable"), EXIT_UNASKED),
        (json!("aborted"), EXIT_UNASKED),
    ] {
        assert_eq!(
            fuzz_status(&json!({"stopped": stopped})),
            status,
            "{stopped}"
        );
    }
}

/// `run --baselines-only` (`scope: "baselines-only"`) asserts each program's baseline class,
/// stated expectation (including lapsed waivers and rejection statements), and declared-end
/// finding, joined with lock status; normal `run` and `query` keep `declared-end` measured while
/// still exiting 2 on `not_run` errors (`end-classes-overlap`, `unticketed-end`).
#[test]
fn baselines_only_and_declared_end_exit_statuses_follow_checks_table() {
    let admitted = json!({"outcome": "admitted"});
    let baselines_only = |programs: serde_json::Value, lock: serde_json::Value| {
        json!({
            "scope": "baselines-only",
            "spec": admitted,
            "programs": programs,
            "mutations": null,
            "mismatches": [],
            "lock": lock,
        })
    };
    let not_written = json!({"status": "not-written", "reason": "baselines-only"});

    // Holding / waived / rejection-statement holding baselines exit 0.
    assert_eq!(
        run_status(&baselines_only(
            json!([
                {"class": "comparable", "expectation": {"verdict": "holds"}},
                {"class": "comparable-prefix", "expectation": {"verdict": "waived", "waiver": {"outcome": "waived"}}},
                {"class": "rejected", "expectation": {"verdict": "holds"}},
                {"class": "accepted", "expectation": {"verdict": "holds"}},
            ]),
            not_written.clone(),
        )),
        EXIT_YES
    );
    // Expectation findings and lapsed waivers exit 1.
    for row in [
        json!({"class": "comparable", "expectation": {"verdict": "does-not-hold"}}),
        json!({"class": "comparable", "expectation": {"verdict": "holds", "waiver": {"outcome": "lapsed"}}}),
        json!({"class": "accepted", "expectation": {"verdict": "does-not-hold"}}),
        json!({"class": "comparable", "declared_end": {"finding": "undeclared-end"}}),
    ] {
        assert_eq!(
            run_status(&baselines_only(json!([row]), not_written.clone())),
            EXIT_NO,
            "{row:#}"
        );
    }
    // Inconclusive expectations, undecided declared ends, timeouts, and unknowns exit 3.
    for row in [
        json!({"class": "comparable", "expectation": {"verdict": "inconclusive"}}),
        json!({"class": "rejected", "expectation": {"verdict": "inconclusive"}}),
        json!({"class": "comparable", "declared_end": {"finding": "end-undecided"}}),
        json!({"class": "timeout"}),
        json!({"class": "unknown"}),
    ] {
        assert_eq!(
            run_status(&baselines_only(json!([row]), not_written.clone())),
            EXIT_UNANSWERED,
            "{row:#}"
        );
    }
    // Refused/error baselines and `not_run` declared-end author errors exit 2.
    for row in [
        json!({"class": "refused"}),
        json!({"class": "error"}),
        json!({"class": "comparable", "declared_end": {"finding": "end-classes-overlap"}}),
        json!({"class": "comparable", "declared_end": {"finding": "unticketed-end"}}),
        json!({"class": "comparable", "cache_error": "cannot write the result record: x"}),
    ] {
        assert_eq!(
            run_status(&baselines_only(json!([row]), not_written.clone())),
            EXIT_UNASKED,
            "{row:#}"
        );
    }
    // Lock status joins cleanly with baselines-only rows (2 > 1 > 3 > 0).
    assert_eq!(
        run_status(&baselines_only(
            json!([{"class": "comparable", "expectation": {"verdict": "inconclusive"}}]),
            json!({"status": "unchanged", "reason": "baselines-only"}),
        )),
        EXIT_UNANSWERED
    );
    assert_eq!(
        run_status(&baselines_only(
            json!([{"class": "comparable", "expectation": {"verdict": "inconclusive"}}]),
            json!({"status": "stale", "reason": "baselines-only"}),
        )),
        EXIT_NO
    );
    assert_eq!(
        run_status(&baselines_only(
            json!([{"class": "comparable", "expectation": {"verdict": "holds"}}]),
            json!({"status": "undecided", "reason": "baselines-only"}),
        )),
        EXIT_UNANSWERED
    );
    assert_eq!(
        run_status(&baselines_only(
            json!([{"class": "comparable", "expectation": {"verdict": "does-not-hold"}}]),
            json!({"status": "not-written", "reason": "write-failed"}),
        )),
        EXIT_UNASKED
    );
    // Precedence across rows: finding (1) beats inconclusive (3), error (2) beats finding (1).
    assert_eq!(
        run_status(&baselines_only(
            json!([
                {"class": "comparable", "expectation": {"verdict": "inconclusive"}},
                {"class": "comparable", "expectation": {"verdict": "does-not-hold"}},
            ]),
            not_written.clone(),
        )),
        EXIT_NO
    );
    assert_eq!(
        run_status(&baselines_only(
            json!([
                {"class": "comparable", "expectation": {"verdict": "does-not-hold"}},
                {"class": "comparable", "declared_end": {"finding": "unticketed-end"}},
            ]),
            not_written,
        )),
        EXIT_UNASKED
    );

    // Normal `run` and `query` keep `declared-end` measured (0 on undeclared-end/end-undecided)
    // while still failing (2) on `not_run` errors (`end-classes-overlap`, `unticketed-end`).
    let normal_run = |finding: &str| {
        json!({
            "spec": admitted,
            "programs": [{"class": "comparable", "declared_end": {"finding": finding}}],
            "mutations": [{"status": "killed"}],
            "mismatches": [],
        })
    };
    let normal_query = |finding: &str| {
        json!({
            "spec": admitted,
            "programs": [{"class": "comparable", "declared_end": {"finding": finding}}],
            "rows": [{"answer": "hit"}],
            "mismatches": [],
        })
    };
    for (finding, expected) in [
        ("undeclared-end", EXIT_YES),
        ("end-undecided", EXIT_YES),
        ("end-classes-overlap", EXIT_UNASKED),
        ("unticketed-end", EXIT_UNASKED),
    ] {
        assert_eq!(run_status(&normal_run(finding)), expected, "run {finding}");
        assert_eq!(
            query_status(&normal_query(finding)),
            expected,
            "query {finding}"
        );
    }
}
