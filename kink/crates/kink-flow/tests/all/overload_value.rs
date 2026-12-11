//! fz26 KINK-OVERLOAD-VALUE (P7-SIMPLE-KINK design, (c) overloaded list ends): a compared end may
//! hold an instance-normal application of a data head (an overload head; since
//! KRUST-ANYWHERE-HEAD also a plain `anywhere` head such as SIMPLE's `_[_]`), where k-rust's data judgement
//! (`BackendDefinition::is_data`) holds under the definition's own facts (kink-native
//! `data::data_ends`), and every compared end of a pair is judged under the other side's
//! definition too (kink-campaign `runner::judge_across`): an end that is not data there makes that
//! side's slot unknown for the pair.
//!
//! The fixtures are in `testdata/k/overload`, outside the flow corpus that `tests/all/modality.rs`
//! walks:
//! - `simple.md`: TRIAL2's SIMPLE (untyped) copy without stream cells (fz26 phase 6; the stock
//!   definition with `stream="stdin"`/`"stdout"` removed from its two I/O cells), with TRIAL2's
//!   eleven programs (`FLOW-corpus.toml`, `programs/`) and 27 mutations
//!   (`MUTATIONS-corpus.toml`), copied from the trial's scratch, and small programs
//!   (`FLOW-small.toml`: FZ-OVERLIST's `simple` repro, whose `p1-var-init` is P7-SIMPLE-IN's
//!   `listform`, and probe-a's `p3`, `p5`, `p6`);
//! - `ov.k`: FZ-OVERLIST's `ov` repro, an overloaded `Ids`/`Exps` list family;
//! - `anyw.k`: the P7-KINKFLOW review's r2-anyw written as a kink mutation (fz26/kinkflow-review
//!   790a695de, `probe-kinkflow-review/flows/r2-anyw-attr`): `[anywhere]` added to the baseline
//!   rule `c(1) => d`; and its reverse (`FLOW-anyw-rev.toml`, from KINK-OVERLOAD-VALUE's review):
//!   `[anywhere]` removed from `anyw-anywhere.k`;
//! - `addmember.k`: the DATAEND review's r2-addmember baseline, with its edit written as a kink
//!   mutation.
//!
//! The 27 mutations' verdicts are measured, not pinned here (the design's review S5).

use crate::flow_support;

use flow_support::copy_dir;
use kink_flow::{
    FlowManifest, MutationList,
    cli::{EXIT_UNANSWERED, EXIT_YES, coverage},
    coverage::CoverageOptions,
    search::{RunOptions, run},
};
use serde_json::Value;
use std::{
    fs,
    path::{Path, PathBuf},
};

/// A `time_ms` that no run reaches (kink/README.md): nextest stops a test after ten minutes.
const NO_CLOCK_MS: i64 = 600_000;

/// A private copy of `testdata/k/overload` for one test.
fn fixture(test: &str) -> PathBuf {
    let from = kink_patch::repo::kink_root().join("testdata/k/overload");
    let to = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("kink-flow-overload-value-{}", std::process::id()))
        .join(test);
    let _ = fs::remove_dir_all(&to);
    copy_dir(&from, &to);
    to
}

/// `kink-flow coverage` of `manifest`, its status checked.
#[track_caller]
fn classes(manifest: &Path) -> Value {
    classes_exiting(manifest, EXIT_YES)
}

/// `kink-flow coverage` of `manifest`, exiting `expected` (`EXIT_UNANSWERED` where a program
/// cannot be compared).
#[track_caller]
fn classes_exiting(manifest: &Path, expected: u8) -> Value {
    let (document, status) = coverage(
        manifest,
        &CoverageOptions {
            verify: false,
            cache: None,
            ..CoverageOptions::default()
        },
    );
    assert_eq!(status, expected, "{document:#}");
    document
}

/// `(id, class)` of every program row.
fn rows(document: &Value) -> Vec<(String, String)> {
    document["programs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|p| {
            (
                p["id"].as_str().unwrap().to_owned(),
                p["class"].as_str().unwrap().to_owned(),
            )
        })
        .collect()
}

/// `kink-flow run` of `mutations` under `manifest`, in corpus order.
fn search(manifest: &Path, mutations: &Path) -> Value {
    let manifest = FlowManifest::read(manifest).unwrap();
    let list = MutationList::read(mutations).unwrap();
    let (document, ok) = run(
        &manifest,
        &list,
        &RunOptions {
            programs: Vec::new(),
            programs_from: None,
            try_killers: Vec::new(),
            poll_floor: None,
            candidates: None,
            jobs: None,
            memory_reserve_kib: None,
            only: Vec::new(),
            cache: None,
            compile_workers: None,
            memo: kink_flow::memo::MemoUse::On,
            prune: None,
            schedule: kink_campaign::ScheduleMode::FirstKill,
            lock: None,
            locked: false,
            from: Vec::new(),
        },
    );
    assert!(ok, "{document:#}");
    document
}

/// Every `unknown` program row of `document` is so for the stop at
/// `overload-uncovered-arguments` (`flow_support::OVERLOAD_UNCOVERED_STOP`), not another.
#[track_caller]
fn assert_unknowns_stop_at_overload(document: &Value) {
    for program in document["programs"].as_array().unwrap() {
        if program["class"] == "unknown" {
            let cause = program["cause"].as_str().unwrap();
            assert!(
                cause.contains(flow_support::OVERLOAD_UNCOVERED_STOP),
                "{}: {cause}",
                program["id"]
            );
        }
    }
}

/// The only mutation row of `document`.
fn only_row(document: &Value) -> &Value {
    let rows = document["mutations"].as_array().unwrap();
    assert_eq!(rows.len(), 1, "{document:#}");
    &rows[0]
}

mod kink_tier {
    use super::*;

    /// r2-anyw as a kink mutation: the baseline's end holds `c(1)` in its `<s>` cell, a free
    /// constructor of the baseline; the mutant adds `[anywhere]` to the rule `c(1) => d`, so `c`
    /// roots an equation of the mutant, its end holds `d`, and in the mutant's theory the two are
    /// one value. The baseline has no finding, and neither does the mutant, so no full check
    /// refuses it; before this ticket kink-flow killed it through the whole-term slot. Judged
    /// under the mutant's definition, the baseline's end is not data (`c` is no free constructor
    /// there), so the slots are unknown for this pair and the mutation is `unknown`. The program
    /// stays comparable on the baseline.
    #[test]
    #[ignore = "kink"]
    fn an_anywhere_attribute_on_a_baseline_constructor_is_not_a_kill() {
        let dir = fixture("anyw");
        assert_eq!(
            rows(&classes(&dir.join("FLOW-anyw.toml"))),
            [("one".to_owned(), "comparable".to_owned())]
        );
        let document = search(
            &dir.join("FLOW-anyw.toml"),
            &dir.join("MUTATIONS-anyw.toml"),
        );
        let row = only_row(&document);
        assert_eq!(row["id"], "becomes-anywhere", "{document:#}");
        assert_eq!(row["status"], "unknown", "{document:#}");
    }

    /// The reverse of r2-anyw (KINK-OVERLOAD-VALUE review N3): the baseline `anyw-anywhere.k`
    /// applies `c(1) => d` anywhere, so its end holds `d`; the mutation removes `[anywhere]`, so the
    /// mutant's end holds `c(1)`, a free constructor of the mutant but the root of an equation of
    /// the baseline, under which the two ends are one value. Judged under the baseline's
    /// definition, the mutant's end is not data, so the mutation is `unknown`; before
    /// KINK-OVERLOAD-VALUE it was killed through the whole-term slot.
    ///
    /// KRUST-ANYWHERE-HEAD (review M7): `c` is now a data head of the baseline (a plain `anywhere`
    /// head the compiler declares `value-production`, whose one equation is plain), so `c(1)` is
    /// no longer refused by its head: it is refused because the equation `c(1) => d` matches it
    /// (not instance-normal), which is what makes the two ends one value. The mutation stays
    /// `unknown`.
    #[test]
    #[ignore = "kink"]
    fn removing_an_anywhere_attribute_is_not_a_kill() {
        let dir = fixture("anyw-rev");
        assert_eq!(
            rows(&classes(&dir.join("FLOW-anyw-rev.toml"))),
            [("one".to_owned(), "comparable".to_owned())]
        );
        let document = search(
            &dir.join("FLOW-anyw-rev.toml"),
            &dir.join("MUTATIONS-anyw-rev.toml"),
        );
        let row = only_row(&document);
        assert_eq!(row["id"], "no-longer-anywhere", "{document:#}");
        assert_eq!(row["status"], "unknown", "{document:#}");
    }

    /// r2-addmember (the DATAEND review's, data_term's module example: adding
    /// `Bot ::= f(Bot) [overload(f)]` lowers the baseline's normal form `f_Nm(inj(b))` to
    /// `inj(f_Bot(b))`) cannot be written as a kink mutation: kink-flow edits rules only, and an
    /// edit that adds a production adds a sentence, so it is `invalid-mutation` with reason
    /// `structure-changed`. The judgement under both definitions would make it unknown, as it
    /// does r2-anyw; it is not reachable through kink-flow.
    #[test]
    #[ignore = "kink"]
    fn adding_an_overload_member_is_not_a_kink_mutation() {
        let dir = fixture("addmember");
        let document = search(
            &dir.join("FLOW-addmember.toml"),
            &dir.join("MUTATIONS-addmember.toml"),
        );
        let row = only_row(&document);
        assert_eq!(row["status"], "invalid-mutation", "{document:#}");
        assert_eq!(row["reason"], "structure-changed", "{document:#}");
    }

    /// An end holding an irreducible overloaded list application is compared when the
    /// application is data. Before this ticket every such end was unknown ("a baseline
    /// declaration-scoped oracle gate rejected"): FZ-OVERLIST's `ov` `int` and `mixed` (an `Exps`
    /// list holding an `Int`, which no overload equation lowers to `Ids`), and on SIMPLE every
    /// program whose store keeps an argument list or a declaration with an initializer
    /// (`p1-var-init`, P7-SIMPLE-IN's `listform`; `p2`, `p3`, `q5`, `q6`).
    ///
    /// Moved (KMAINRED, `flow_support::OVERLOAD_UNCOVERED_STOP` names the cause): `mixed`,
    /// `h(a, 1)`, now stops at depth 0, where the overload equations are tried on `a, 1, .Exps`
    /// and its tail `1, .Exps`, an `Exps` list application, would be separated from an `Ids`
    /// list, taking no reading of `overload-uncovered-arguments`. `empty`, `ids` and `int` meet
    /// no such separation and stay comparable. Every SIMPLE program of `FLOW-small` stops so
    /// too, at a step that separates SIMPLE's lists. Each moved row is `unknown` for that stop
    /// alone, and returns to `comparable` when k-rust wins the precision back.
    #[test]
    #[ignore = "kink"]
    fn overloaded_list_ends_are_comparable() {
        let dir = fixture("small");
        let document = classes_exiting(&dir.join("FLOW-ov.toml"), EXIT_UNANSWERED);
        assert_eq!(
            rows(&document),
            [
                ("empty", "comparable"),
                ("ids", "comparable"),
                ("int", "comparable"),
                ("mixed", "unknown"),
            ]
            .map(|(id, class)| (id.to_owned(), class.to_owned()))
            .to_vec(),
            "{document:#}"
        );
        assert_unknowns_stop_at_overload(&document);
        let document = classes_exiting(&dir.join("FLOW-small.toml"), EXIT_UNANSWERED);
        assert_unknowns_stop_at_overload(&document);
        assert_eq!(
            rows(&document),
            [
                "p1-var-init",
                "p2-print-int",
                "p3-print-string",
                "p4-var",
                "p5-exp",
                "p6-two-functions",
                "q1-call-empty",
                "q2-var-two",
                "q3-param",
                "q5-call-int",
                "q6-call-exp",
                "q7-call-id",
            ]
            .map(|id| (id.to_owned(), "unknown".to_owned()))
            .to_vec(),
            "{document:#}"
        );
    }

    /// TRIAL2's eleven SIMPLE programs: before KINK-OVERLOAD-VALUE none was comparable (each
    /// store holds a list); after it nine were, `array` and `matrix` unknown, since `a[i]` leaves
    /// an application of `_[_]`, which roots two `[anywhere]` rules that are not overload
    /// equations (the design's Q3). Since KRUST-ANYWHERE-HEAD `_[_]` is a data head (`anywhere`,
    /// `value-production`, executable plain equations), and neither of its rules matches an
    /// application whose receiver is an `Id` (`Id` is not below `Val`), so `a[i]`, `m[1][2]` and
    /// `m[2, 3]` are normal forms in every context and values: all eleven were comparable.
    ///
    /// Since INTEG8 (kk:t818 made sound where an equation side applies a function) `array` and
    /// `matrix` are `unknown` again, each with paths that end at indeterminate leaves, and
    /// `coverage` exits 3 for them. This is right as a sound stop, and kept as the expected
    /// class: kk:t818 (7)'s form closure keeps no list length, so SIMPLE's
    /// `V[N1,N2,Vs] => V[N1][N2,Vs] [anywhere]` makes a heating's `lvalue(_[_])` look compatible
    /// with `lookup(_)`, and t818 (7) says that a pair separated only by length is not apart.
    /// - `array`: a8's ruling of 2026-12-03 from e1's LOOKUPREAD; its first loop iteration has
    ///   four indeterminate leaves (see `query.rs`, `a_pattern_holding_a_reducible_array_access_is_never_no`).
    /// - `matrix`: e1's MATRIXLEAF, 2026-12-04, leaves at depths 50, 53, 55 and 58, halting on the
    ///   heating `lvalue(_::Exp[HOLE::Exps])` (simple.md:1143) or the receiver heating.
    ///
    /// By meaning each should step: every instance has a `Val` receiver and a one-item `Int`
    /// index, so the heating's requires is false. Whether t818 (7) becomes length-aware (or Q1's
    /// requires test binds at constructor and list roots) is a8's Q29. A fix that lands moves both
    /// back to `comparable` here, which is the expected move.
    ///
    /// A class here is a property of each program's end, so the clock decides no passing run
    /// (kink/README.md, "a kink-tier test whose expected outcome comes from a deterministic
    /// bound"): the private copy's `time_ms` is `NO_CLOCK_MS`, not the trial's 10 s. Every program
    /// ends on its own; alone on a loaded host the slowest baseline, `locks` (1.02 M polls), takes
    /// 2.2 s (`fact` 1.3 s, `arith` 1.6 s; a 1.5 s clock reports `fact` and `locks` `timeout`),
    /// and the kink tier's contention, about tenfold at load 100 on 32 CPUs, carried a run past
    /// 10 s (the tier sweep of 2026-11-30 failed here; its report was not kept).
    ///
    /// Moved (KMAINRED, `flow_support::OVERLOAD_UNCOVERED_STOP` names the cause): all eleven are
    /// `unknown` now, each baseline stopping, early, at a step that separates SIMPLE's overloaded
    /// lists, taking no reading of `overload-uncovered-arguments`; `array` and `matrix` stop there
    /// before they reach the t818 leaves above. When k-rust wins that precision back, nine return
    /// to `comparable`, and `array` and `matrix` to their t818 leaves (a cause without the
    /// overload stop), the classes above; the check below then reads those two again.
    #[test]
    #[ignore = "kink"]
    fn the_trial2_corpus_programs_have_their_classes() {
        let dir = fixture("corpus");
        let manifest = dir.join("FLOW-corpus.toml");
        let mut flow: toml::Table = fs::read_to_string(&manifest).unwrap().parse().unwrap();
        let budget = flow["budget"].as_table_mut().unwrap();
        assert_eq!(budget["time_ms"].as_integer(), Some(10_000));
        budget.insert("time_ms".to_owned(), toml::Value::Integer(NO_CLOCK_MS));
        fs::write(&manifest, toml::to_string(&flow).unwrap()).unwrap();
        let document = classes_exiting(&manifest, EXIT_UNANSWERED);
        let expected = [
            "arith", "cmp", "loop", "array", "fact", "strings", "exc", "threads", "locks",
            "matrix", "higher",
        ];
        assert_eq!(
            rows(&document),
            expected
                .map(|id| (id.to_owned(), "unknown".to_owned()))
                .to_vec(),
            "{document:#}"
        );
        // Every unknown is the overload stop, not another (a clock, a bound, a refusal of the
        // program, or `array`'s and `matrix`'s t818 leaves, which no run reaches now).
        assert_unknowns_stop_at_overload(&document);
    }
}
