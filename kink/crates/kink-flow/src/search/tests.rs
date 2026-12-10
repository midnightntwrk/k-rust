use super::*;
use kink_patch::{Claim, SentenceOrigin, UNREAD_EQUATION_CLAIM};

/// Foldiboy round 2, R2-1: a program's stop set is the channels every projection judged on it
/// reads; an `accepts` projection, a definition metric or an `end` projection reading no
/// channel empties it; a `trace` projection reading none and a projection with the search's
/// own observation constrain nothing; a projection whose domain does not hold the program is
/// not judged there; a set of every channel is no set. An `accepts` projection empties it
/// whatever the definition declares (RTB-1): a definition with no `finished` end still
/// decides the acceptance of ends at the stop and of declared refusals, which needs the
/// mutant's run to its end; but over a program whose baseline acceptance is undecided it
/// constrains nothing, since no mutant run decides it there.
#[test]
fn a_programs_stop_set_is_what_every_projection_judged_on_it_reads() {
    let stops_of = |projections: &str, decided: bool| {
        let manifest = FlowManifest::decode(
                &format!(
                    "[spec]\nentry = \"calc.k\"\nmain_module = \"CALC\"\n\n\
                     [[observe.point]]\nname = \"a\"\nafter = [\"CALC.a\"]\nstutter = \"count\"\n\n\
                     [[observe.point]]\nname = \"b\"\nafter = [\"CALC.b\"]\nstutter = \"count\"\n\n\
                     [[observe.point]]\nname = \"c\"\nafter = [\"CALC.c\"]\nstutter = \"count\"\n\n\
                     {projections}\
                     [[program]]\nid = \"p\"\ntext = \"1\"\n\n[[program]]\nid = \"q\"\ntext = \"2\"\n"
                ),
                Path::new("corpus"),
            )
            .unwrap();
        let listed = listed_judges(&manifest);
        let every = ["a", "b", "c"].map(str::to_owned).into_iter().collect();
        manifest
            .programs
            .iter()
            .map(|program| {
                program_stops(&every, &listed, program, || decided)
                    .map(|set| set.into_iter().collect::<Vec<_>>())
            })
            .collect::<Vec<_>>()
    };
    let stops = |projections: &str| stops_of(projections, true);
    let set = |channels: &[&str]| Some(channels.iter().map(|c| (*c).to_owned()).collect());
    // The search's own observation alone: every channel, no set.
    assert_eq!(
        stops("[[projection]]\nname = \"d\"\nchannels = [\"a\", \"b\", \"c\"]\n\n"),
        [None, None]
    );
    // Channel subsets meet; a trace reading none constrains nothing.
    assert_eq!(
        stops(
            "[[projection]]\nname = \"d\"\nchannels = [\"a\", \"b\", \"c\"]\n\n\
                 [[projection]]\nname = \"x\"\nchannels = [\"a\", \"b\"]\n\n\
                 [[projection]]\nname = \"t\"\nkind = \"trace\"\nchannels = [\"b\", \"c\"]\n\n"
        ),
        [set(&["b"]), set(&["b"])]
    );
    // An `end` projection reading no channel, a metric, an `accepts`: the empty set.
    for projection in [
        "[[projection]]\nname = \"o\"\ncompare = [\"k\"]\n\n",
        "[[projection]]\nname = \"m\"\nkind = \"metric\"\nsource = \"definition\"\n\
             count = { channel = \"a\" }\ndirection = \"lower\"\n\n",
        "[[projection]]\nname = \"y\"\nkind = \"accepts\"\n\n",
    ] {
        assert_eq!(stops(projection), [set(&[]), set(&[])], "{projection}");
    }
    // An `accepts` projection over a program whose baseline acceptance is undecided reads
    // nothing of its request (no mutant run decides it); the other projections still do.
    assert_eq!(
        stops_of(
            "[[projection]]\nname = \"y\"\nkind = \"accepts\"\n\n",
            false
        ),
        [None, None]
    );
    assert_eq!(
        stops_of(
            "[[projection]]\nname = \"y\"\nkind = \"accepts\"\n\n\
                 [[projection]]\nname = \"x\"\nchannels = [\"a\"]\n\n",
            false
        ),
        [set(&["a"]), set(&["a"])]
    );
    // A domain: the projection is judged only on the programs it holds.
    assert_eq!(
        stops("[[projection]]\nname = \"o\"\ncompare = [\"k\"]\ndomain = [\"p\"]\n\n"),
        [set(&[]), None]
    );
    // `run = false`: excluded from `run_projections`, so it places no stop-set constraint on `run`.
    assert_eq!(
        stops("[[projection]]\nname = \"o\"\ncompare = [\"k\"]\nrun = false\n\n"),
        [None, None]
    );
}

/// An executed entry carries each count of undecided solver answers, k-rust's and kink's,
/// exactly when it is not zero, whatever the other count is.
#[test]
fn an_entry_carries_each_nonzero_count_of_undecided_answers() {
    for (smt, decider) in [(0, 0), (2, 0), (0, 3), (2, 3)] {
        let notes = kink_campaign::RunNotes {
            smt_unknowns: smt,
            decider_smt_unknowns: decider,
            ..kink_campaign::RunNotes::default()
        };
        let mut entry = json!({"program": "p"});
        undecided_answers(&mut entry, &notes);
        for (count, value) in [("smt_unknowns", smt), ("decider_smt_unknowns", decider)] {
            assert_eq!(
                entry.get(count),
                (value > 0).then(|| json!(value)).as_ref(),
                "{count} of ({smt}, {decider})"
            );
        }
    }
}

/// A stored witness is read back when it has the ground reading, whatever claims were
/// withdrawn. One without `reading`, written from the claim-free side alone, is read only
/// where that side's edit is the ground reading: no claim withdrawn, or one that is not a
/// definedness claim, `global` or not. Where only definedness claims were withdrawn it is
/// not read, `global` (a withdrawn `total`) or not (a withdrawn `preserves-definedness`,
/// whose rule attribute the claim-free side reads as a site-local edit), nor where the row's
/// `removed_claims` does not decode.
#[test]
fn a_stored_witness_without_reading_is_read_only_where_it_is_the_ground_reading() {
    let witness = EditWitness {
        global: false,
        matched: BTreeSet::from([("M".to_owned(), 3)]),
        applied: BTreeSet::from([("M".to_owned(), 4)]),
        condition_edited: BTreeSet::from([("M".to_owned(), 3)]),
    };
    let global = EditWitness {
        global: true,
        ..EditWitness::default()
    };
    let claims = |keys: &[&str]| {
        json!({
            "removed": keys.iter().map(|key| json!({"module": "M", "index": 1, "label": null, "key": key, "value": ""})).collect::<Vec<_>>(),
            "unsupported": [],
        })
    };
    let legacy = |witness: &EditWitness| {
        let mut value = witness.value();
        value.as_object_mut().unwrap().remove("reading");
        value
    };
    for removed in [
        claims(&[]),
        claims(&["total"]),
        claims(&["preserves-definedness"]),
        claims(&["simplification"]),
        Value::Null,
    ] {
        for stored in [&witness, &global] {
            assert_eq!(
                EditWitness::from_value(&stored.value(), &removed).as_ref(),
                Some(stored),
                "current reading, removed {removed}"
            );
            let mut other = stored.value();
            other["reading"] = json!("claim-free");
            assert_eq!(EditWitness::from_value(&other, &removed), None, "{removed}");
        }
    }
    for keys in [
        &[][..],
        &["injective"],
        &["simplification"],
        &["total", "smt-lemma"],
    ] {
        for stored in [&witness, &global] {
            assert_eq!(
                EditWitness::from_value(&legacy(stored), &claims(keys)).as_ref(),
                Some(stored),
                "legacy, removed {keys:?}"
            );
        }
    }
    for keys in [
        &["total"][..],
        &["functional"],
        &["preserves-definedness"],
        &["total", "preserves-definedness"],
    ] {
        for stored in [&witness, &global] {
            assert_eq!(
                EditWitness::from_value(&legacy(stored), &claims(keys)),
                None,
                "legacy, removed {keys:?}"
            );
        }
    }
    assert_eq!(
        EditWitness::from_value(&legacy(&witness), &Value::Null),
        None
    );
    assert_eq!(EditWitness::from_value(&Value::Null, &claims(&[])), None);
}

/// Re-pin R0-tail (R0c-fix-4 review minor 2): a refusal the compiled reading's cross-check
/// gives is named in the row's `removed_claims`, from the plan's claims. No input is known to
/// reach that refusal through the binary (R0c-fix-4 and its review), so this pins the fill
/// rule itself: a plan with claims replaces the row's reading, and a plan without leaves it.
#[test]
fn the_deciding_plans_claims_fill_the_row() {
    let reading = json!({"removed": [], "unsupported": []});
    let mut row = Map::new();
    row.insert("removed_claims".into(), reading.clone());
    verdict_claims(&mut row, &Withdrawal::default(), |_| {
        panic!("a plan without claims is not read")
    });
    assert_eq!(row["removed_claims"], reading);
    let mut claims = Withdrawal::default();
    claims.unsupported.push(Claim {
        origin: SentenceOrigin::Inserted { edit: 0 },
        key: UNREAD_EQUATION_CLAIM.to_owned(),
        value: json!({"head": "Lblf", "equation": "f"}),
    });
    verdict_claims(&mut row, &claims, |claims| {
        json!(
            claims
                .unsupported
                .iter()
                .map(|claim| claim.key.clone())
                .collect::<Vec<_>>()
        )
    });
    assert_eq!(row["removed_claims"], json!(["unread-equation"]));
}

/// The tier-1 rule that the search ([`Search::search_facts`]), the memo stop and the
/// compile-ahead guess ([`Search::live_compiles`]) decide by, under each schedule, with and
/// without a recorded killer and a stored C. No run document can show the guess: a wrong one
/// costs a compile, never a row, a record or a lock, so the rule they share is pinned here.
/// Under a projection the decision is tier 1's over the programs judged under it: the first
/// kill in C once every program of its domain before it in C is judged, else the programs
/// it needs; its recorded killer (decision U2) is kept while it kills, and runs alone while
/// it is not judged.
#[test]
fn a_projection_is_decided_as_tier_one_decides_over_its_judged_programs() {
    let judged = |pairs: &[(usize, Verdict)]| pairs.iter().cloned().collect::<BTreeMap<_, _>>();
    let unknown = || Verdict::Unknown("u".to_owned());
    // Its domain: 0, 1, 2; C with 2 first.
    let o = [0, 1, 2];
    let c = [2, 0, 1];
    let first = |verdicts: &BTreeMap<usize, Verdict>, search, recorded: Option<usize>| {
        let pref: Vec<usize> = recorded.into_iter().collect();
        projection_need(&o, verdicts, search, &pref, ScheduleMode::FirstKill)
    };
    let killer = |(decision, need): (Tier1, ProjectionNeed)| match decision {
        Tier1::Decided { killer, .. } => (Some(killer), need),
        _ => (None, need),
    };
    // The run's kill at 2 agrees under the projection: the rest of its domain is needed, in
    // C.
    assert_eq!(
        killer(first(&judged(&[(2, Verdict::Agree)]), Some(&c), None)),
        (None, ProjectionNeed::Run(vec![0, 1]))
    );
    // A later kill in C, with every program before it judged, decides; one with an unjudged
    // program before it in C does not, and the programs before it are needed.
    assert_eq!(
        killer(first(
            &judged(&[(2, Verdict::Agree), (0, unknown()), (1, Verdict::Killed)]),
            Some(&c),
            None
        )),
        (Some(Some(1)), ProjectionNeed::Nothing)
    );
    assert_eq!(
        killer(first(
            &judged(&[(2, Verdict::Agree), (1, Verdict::Killed)]),
            Some(&c),
            None
        )),
        (None, ProjectionNeed::Run(vec![0]))
    );
    // Every program judged with no kill: the fold.
    let none = judged(&[(2, Verdict::Agree), (0, unknown()), (1, Verdict::Agree)]);
    assert_eq!(
        first(&none, Some(&c), None).0,
        Tier1::Decided {
            killer: None,
            read: vec![0, 1, 2]
        }
    );
    assert_eq!(
        decision_status(
            "p",
            &first(&none, Some(&c), None).0,
            [Verdict::Agree, unknown()].iter(),
            None,
            |_| "x"
        ),
        ProjectionStatus {
            name: "p".to_owned(),
            status: "unknown".to_owned(),
            killer: None,
            reason: Some("u".to_owned()),
        }
    );
    // FX1: a program of the domain judged under it whose run the clock stopped makes it
    // `timeout` where nothing kills (the row's own rule), whatever else is unknown; a kill
    // under it is a kill whatever the clock stopped.
    assert_eq!(
        decision_status(
            "p",
            &first(&none, Some(&c), None).0,
            [Verdict::Agree, unknown()].iter(),
            Some("stopped"),
            |_| "x"
        ),
        ProjectionStatus {
            name: "p".to_owned(),
            status: "timeout".to_owned(),
            killer: None,
            reason: Some("stopped".to_owned()),
        }
    );
    let killed = judged(&[(2, Verdict::Killed)]);
    assert_eq!(
        decision_status(
            "p",
            &first(&killed, Some(&c), None).0,
            std::iter::empty(),
            Some("stopped"),
            |_| "x"
        )
        .status,
        "killed"
    );
    // U2: the recorded killer is kept while it kills under the projection, wherever it is
    // in C; while it is not judged it runs alone; once it agrees the first kill in C is the
    // killer.
    let kills = judged(&[
        (2, Verdict::Killed),
        (0, Verdict::Agree),
        (1, Verdict::Killed),
    ]);
    assert_eq!(killer(first(&kills, Some(&c), Some(1))).0, Some(Some(1)));
    assert_eq!(killer(first(&kills, Some(&c), None)).0, Some(Some(2)));
    assert_eq!(
        killer(first(&judged(&[(2, Verdict::Killed)]), Some(&c), Some(1))),
        (None, ProjectionNeed::Alone(1))
    );
    assert_eq!(
        killer(first(
            &judged(&[
                (2, Verdict::Agree),
                (1, Verdict::Agree),
                (0, Verdict::Killed)
            ]),
            Some(&c),
            Some(1)
        )),
        (Some(Some(0)), ProjectionNeed::Nothing)
    );
    // Full: every program of the domain is needed until each is judged.
    assert_eq!(
        projection_need(
            &o,
            &judged(&[(0, Verdict::Killed)]),
            Some(&c),
            &[],
            ScheduleMode::Full
        )
        .1,
        ProjectionNeed::Run(vec![1, 2])
    );
    // An empty domain decides `error`; a projection with programs it cannot get stays
    // undecided.
    let (empty, need) = projection_need(&[], &judged(&[]), None, &[], ScheduleMode::FirstKill);
    assert_eq!(need, ProjectionNeed::Nothing);
    assert_eq!(
        decision_status("p", &empty, std::iter::empty(), None, |_| "x").status,
        "error"
    );
    assert_eq!(
        decision_status(
            "p",
            &Tier1::Call { records: true },
            std::iter::empty(),
            Some("stopped"),
            |_| "x"
        )
        .reason
        .as_deref(),
        Some(crate::projected::PROJECTION_SEARCH)
    );
    // C unknown with several judged kills (no record keeps the compiled edit): under either
    // schedule a call of the first judged kill in corpus order gives C, rather than an
    // `undecided` resting on what the cache holds; once C is known it decides.
    let several = judged(&[
        (0, Verdict::Agree),
        (1, Verdict::Killed),
        (2, Verdict::Killed),
    ]);
    for schedule in [ScheduleMode::FirstKill, ScheduleMode::Full] {
        assert_eq!(
            projection_need(&o, &several, None, &[], schedule),
            (Tier1::Call { records: false }, ProjectionNeed::Order(1))
        );
        assert_eq!(
            killer(projection_need(&o, &several, Some(&c), &[], schedule)),
            (Some(Some(2)), ProjectionNeed::Nothing)
        );
    }
    // Two-level preference (`[try, recorded]`): when `try` (0) agrees, falls back to `recorded`
    // (1) alone instead of scanning C; when `recorded` (1) kills, decides `1` without scanning.
    assert_eq!(
        projection_need(
            &o,
            &judged(&[(0, Verdict::Agree)]),
            Some(&c),
            &[0, 1],
            ScheduleMode::FirstKill
        ),
        (Tier1::Call { records: true }, ProjectionNeed::Alone(1))
    );
    assert_eq!(
        killer(projection_need(
            &o,
            &judged(&[(0, Verdict::Agree), (1, Verdict::Killed)]),
            Some(&c),
            &[0, 1],
            ScheduleMode::FirstKill
        )),
        (Some(Some(1)), ProjectionNeed::Nothing)
    );
}

/// `[run] executed_cells_only`: a projection judged on the cells run is killed by tier 1's
/// first-kill rule over the programs of its domain in C up to the cut and its preferred killers
/// judged under it, and otherwise not judged (`None`), never a survival: neither an agreement on
/// every cell up to the cut, nor a kill past it, nor an unjudged program before a kill decides.
#[test]
fn a_projection_judged_on_the_cells_run_is_killed_or_not_judged() {
    let judged = |pairs: &[(usize, Verdict)]| pairs.iter().cloned().collect::<BTreeMap<_, _>>();
    // O: 0..4; C: 3, 0, 1, 2; the projection's domain: 0, 1, 2.
    let c = [3, 0, 1, 2];
    let o = [0, 1, 2];
    assert_eq!(ExecutedCut::of(&[], Some(&c)), None);
    assert_eq!(
        ExecutedCut::of(&[1, 0], Some(&c)),
        Some(ExecutedCut { at: Some(1) })
    );
    assert_eq!(ExecutedCut::of(&[1], None), Some(ExecutedCut { at: None }));
    let at = |at| ExecutedCut { at: Some(at) };
    // Cut at 1 (C position 2): the cells 0 and 1; a kill at 1 after 0 agrees.
    assert_eq!(
        executed_killer(
            &o,
            &judged(&[(0, Verdict::Agree), (1, Verdict::Killed)]),
            Some(&c),
            &[],
            at(2)
        ),
        Some(1)
    );
    // Every cell up to the cut agrees: not judged, not survived.
    assert_eq!(
        executed_killer(
            &o,
            &judged(&[(0, Verdict::Agree), (1, Verdict::Agree)]),
            Some(&c),
            &[],
            at(2)
        ),
        None
    );
    // A kill past the cut (2) is not read, whatever the stores held.
    assert_eq!(
        executed_killer(
            &o,
            &judged(&[
                (0, Verdict::Agree),
                (1, Verdict::Agree),
                (2, Verdict::Killed)
            ]),
            Some(&c),
            &[],
            at(2)
        ),
        None
    );
    // A kill at 1 with 0 not judged decides nothing.
    assert_eq!(
        executed_killer(&o, &judged(&[(1, Verdict::Killed)]), Some(&c), &[], at(2)),
        None
    );
    // A recorded killer run alone, past the cut or with C unknown, kills while it kills.
    assert_eq!(
        executed_killer(&o, &judged(&[(2, Verdict::Killed)]), Some(&c), &[2], at(0)),
        Some(2)
    );
    assert_eq!(
        executed_killer(
            &o,
            &judged(&[(2, Verdict::Killed)]),
            None,
            &[2],
            ExecutedCut { at: None }
        ),
        Some(2)
    );
    // C unknown and no recorded killer: nothing is judged.
    assert_eq!(
        executed_killer(
            &o,
            &judged(&[(0, Verdict::Killed)]),
            None,
            &[],
            ExecutedCut { at: None }
        ),
        None
    );
}

#[test]
fn tier_one_follows_the_record() {
    let record = |outcome| OutcomeRecord {
        program_id: String::new(),
        baseline_run_sha256: String::new(),
        outcome,
        slots: Vec::new(),
        mutant_run_sha256: String::new(),
        difference: Value::Null,
        cause: None,
        open_application: false,
        ticket: false,
        owed: serde_json::Value::Null,
        smt_unknowns: 0,
        decider_smt_unknowns: 0,
        allowance_bytes: None,
        observation: serde_json::Value::Null,
        polls: crate::outcomes::RunPolls {
            count: 0,
            bound: 0,
            cut: false,
        },
        extent: kink_campaign::Extent::Complete,
        request: None,
        stops: None,
        pruned: false,
    };
    let killed = |c| (c, record(CachedOutcome::Killed));
    let agree = |c| (c, record(CachedOutcome::Agree));
    let unknown = |c| (c, record(CachedOutcome::Unknown));
    let o = [0, 1, 2];
    // C with the witness 2 first.
    let c = [2, 0, 1];
    let first = |records: &[(usize, OutcomeRecord)], search, recorded: Option<usize>| {
        let pref: Vec<usize> = recorded.into_iter().collect();
        tier1_decision(&o, records, search, &pref, ScheduleMode::FirstKill)
    };
    let full = |records: &[(usize, OutcomeRecord)], search, recorded: Option<usize>| {
        let pref: Vec<usize> = recorded.into_iter().collect();
        tier1_decision(&o, records, search, &pref, ScheduleMode::Full)
    };
    let decided = |killer, read: &[usize]| Tier1::Decided {
        killer,
        read: read.to_vec(),
    };
    let call = Tier1::Call { records: true };
    let fallback = Tier1::Call { records: false };
    // No program in O: nothing can run, under either schedule.
    for schedule in [ScheduleMode::FirstKill, ScheduleMode::Full] {
        assert_eq!(tier1_decision(&[], &[], None, &[], schedule), Tier1::Empty);
    }
    // No record, or records for part of O with no kill: the rest of O runs.
    assert_eq!(first(&[], Some(&c), None), call);
    assert_eq!(first(&[agree(0), unknown(2)], Some(&c), None), call);
    assert_eq!(full(&[agree(0), killed(2)], Some(&c), None), call);
    // Every program cached with no kill: the fold, under both schedules.
    let all = [agree(0), unknown(1), agree(2)];
    assert_eq!(first(&all, None, None), decided(None, &[0, 1, 2]));
    assert_eq!(full(&all, None, Some(1)), decided(None, &[0, 1, 2]));
    // The recorded killer's cached kill decides a first-kill row, alone, wherever it is in C.
    assert_eq!(
        first(&[killed(1)], Some(&c), Some(1)),
        decided(Some(1), &[1])
    );
    assert_eq!(first(&[killed(1)], None, Some(1)), decided(Some(1), &[1]));
    // A recorded killer with no valid record runs, whatever else is cached.
    assert_eq!(first(&[killed(2), agree(0)], Some(&c), Some(1)), call);
    // A recorded killer that agreed: the canonical killer, the first cached kill in C once
    // every program before it in C is cached.
    assert_eq!(
        first(&[killed(0), agree(1)], Some(&c), Some(1)),
        call,
        "2 comes before 0 in C and has no record"
    );
    // The recorded killer's agreement is read beside the prefix: it decides that the
    // killer is not the recorded one.
    assert_eq!(
        first(&[agree(2), killed(0), agree(1)], Some(&c), Some(1)),
        decided(Some(0), &[2, 0, 1])
    );
    assert_eq!(first(&[killed(2)], Some(&c), None), decided(Some(2), &[2]));
    // A recorded killer outside O reads as none.
    assert_eq!(
        first(&[killed(2)], Some(&c), Some(7)),
        decided(Some(2), &[2])
    );
    // Kills cached and no stored C: the prefix is unknown, so the row runs; with every
    // program cached, one kill decides (C does not matter), several are the fallback.
    assert_eq!(first(&[killed(2), agree(0)], None, None), call);
    assert_eq!(
        first(&[agree(0), agree(1), killed(2)], None, None),
        decided(Some(2), &[0, 1, 2])
    );
    assert_eq!(
        first(&[killed(0), agree(1), killed(2)], None, None),
        fallback
    );
    assert_eq!(
        first(&[killed(0), agree(1), killed(2)], Some(&c), None),
        decided(Some(2), &[2])
    );
    // Full: a cached kill never decides alone; with every cell cached the killer is the
    // recorded one among the kills, else the only one, else the first in C.
    let kills = [killed(0), agree(1), killed(2)];
    assert_eq!(full(&kills, None, Some(0)), decided(Some(0), &[0, 1, 2]));
    assert_eq!(
        full(&kills, Some(&c), Some(1)),
        decided(Some(2), &[0, 1, 2])
    );
    assert_eq!(full(&kills, None, Some(1)), fallback);
    assert_eq!(
        full(&[killed(0), agree(1), agree(2)], None, None),
        decided(Some(0), &[0, 1, 2])
    );
}

/// `run --jobs` ([`crate::jobs`], `results::update_results_with`): the outputs of the serial run,
/// whatever runs on a worker thread.
mod jobs {
    use super::*;
    use crate::compare::jobs::{Memory, TEST_MEMORY};
    use crate::results::{
        ADOPTED_LEADS, ADOPTED_LOADS, ADOPTED_MUTANT_RUNS, ADOPTED_REST_RUNS, AHEAD_HOOKS,
        AHEAD_KILLS, After, AheadHook, CANCELLED_PAST_KILL, DROPPED_REST_JOBS, FALSE_AHEAD_KILLS,
        FULL_SLICE, FULL_SLICE_WRITES, HELD_LEAD_RUNS, HELD_MUTANT_RUNS, LEAD_READS, LEAD_RUNS,
        NOT_STARTED_AFTER_KILL, REST_FINISHES, RUN_AGAIN, SETTLE_BEFORE_TAKE,
        STACK_STOPPED_ANSWERS, STACK_STOPPED_LOADS, STOP_AFTER_SLICES, STOPPED, Settle,
        UNFOLLOWED_LEADS, Wait,
    };
    use std::fs;

    /// A host whose memory holds every job, so that the jobs overlap.
    #[allow(clippy::unnecessary_wraps)]
    const fn ample_memory() -> Option<Memory> {
        Some(Memory {
            available_kib: u64::MAX / 4,
            total_kib: 1 << 30,
        })
    }

    fn copy_dir(from: &Path, to: &Path) {
        fs::create_dir_all(to).unwrap();
        for entry in fs::read_dir(from).unwrap() {
            let entry = entry.unwrap();
            let name = entry.file_name();
            if name == crate::results::CACHE_DIRECTORY {
                continue;
            }
            if entry.file_type().unwrap().is_dir() {
                copy_dir(&entry.path(), &to.join(&name));
            } else {
                fs::copy(entry.path(), to.join(&name)).unwrap();
            }
        }
    }

    /// A private copy of the calc fixture (four programs; its list has killed and surviving
    /// mutations): its `FLOW.toml`.
    fn calc(test: &str) -> PathBuf {
        let dir =
            std::env::temp_dir().join(format!("kink-flow-run-jobs-{test}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        copy_dir(
            &kink_patch::repo::kink_root().join("testdata/flow/calc"),
            &dir,
        );
        dir.join("FLOW.toml")
    }

    /// `value` with every wall-clock member null: the only members `--jobs` may change.
    fn untimed(value: &mut Value) {
        match value {
            Value::Object(object) => {
                for (key, member) in object.iter_mut() {
                    if matches!(key.as_str(), "wall_ms" | "baseline_ms" | "call_wall_ms") {
                        *member = Value::Null;
                    } else {
                        untimed(member);
                    }
                }
            }
            Value::Array(items) => items.iter_mut().for_each(untimed),
            _ => {}
        }
    }

    /// Every file of the cache but the report (the document, compared apart), by path, each
    /// JSON file untimed.
    fn cache_files(directory: &Path) -> BTreeMap<PathBuf, Value> {
        fn walk(root: &Path, directory: &Path, files: &mut BTreeMap<PathBuf, Value>) {
            for entry in fs::read_dir(directory).unwrap() {
                let path = entry.unwrap().path();
                if path.is_dir() {
                    walk(root, &path, files);
                    continue;
                }
                let relative = path.strip_prefix(root).unwrap().to_path_buf();
                if relative == Path::new(REPORT_FILE) {
                    continue;
                }
                // The baseline memo (`memo/baseline/<spec>.bin`) is binary: compared byte for byte.
                let bytes = fs::read(&path).unwrap();
                let mut value = match String::from_utf8(bytes) {
                    Ok(text) => serde_json::from_str(&text).unwrap_or(Value::String(text)),
                    Err(binary) => Value::from(binary.into_bytes()),
                };
                untimed(&mut value);
                files.insert(relative, value);
            }
        }
        let mut files = BTreeMap::new();
        walk(directory, directory, &mut files);
        files
    }

    /// A cold `run` of calc's list with `--jobs jobs` and a lock: the document (untimed, its
    /// `admitted_on_reserve` taken out), the cache's files and the lock's text. The cache and the
    /// lock are removed first, so that every run is cold.
    fn cold(manifest: &Path, jobs: usize) -> (Value, BTreeMap<PathBuf, Value>, String) {
        let lock = manifest.parent().unwrap().join("kink.lock");
        let _ = fs::remove_file(&lock);
        cold_with(manifest, jobs, ScheduleMode::FirstKill)
    }

    /// [`cold`] under `schedule`, the lock left as it is (a lock a run before wrote names each
    /// killed mutation's recorded killer).
    fn cold_with(
        manifest: &Path,
        jobs: usize,
        schedule: ScheduleMode,
    ) -> (Value, BTreeMap<PathBuf, Value>, String) {
        cold_listed(manifest, jobs, schedule, "MUTATIONS.toml")
    }

    /// [`cold_with`] over the mutation list `list` of the flow's directory.
    fn cold_listed(
        manifest: &Path,
        jobs: usize,
        schedule: ScheduleMode,
        list: &str,
    ) -> (Value, BTreeMap<PathBuf, Value>, String) {
        let cache = manifest
            .parent()
            .unwrap()
            .join(crate::results::CACHE_DIRECTORY);
        let _ = fs::remove_dir_all(&cache);
        warm_listed(manifest, jobs, schedule, list)
    }

    /// [`cold_listed`] on the cache and the lock as they are.
    fn warm_listed(
        manifest: &Path,
        jobs: usize,
        schedule: ScheduleMode,
        list: &str,
    ) -> (Value, BTreeMap<PathBuf, Value>, String) {
        let directory = manifest.parent().unwrap();
        let cache = directory.join(crate::results::CACHE_DIRECTORY);
        let lock = directory.join("kink.lock");
        let flow = FlowManifest::read(manifest).unwrap();
        let list = MutationList::read(&directory.join(list)).unwrap();
        let options = RunOptions {
            jobs: std::num::NonZeroUsize::new(jobs),
            lock: Some(lock.clone()),
            schedule,
            ..RunOptions::default()
        };
        let (mut document, ok) = run(&flow, &list, &options);
        assert!(ok, "{document:#}");
        assert_eq!(
            document.get(crate::compare::ADMITTED_ON_RESERVE),
            (jobs > 1).then_some(&json!(true)),
            "no [budget] memory_mb: admitted on the reserve alone, said only with --jobs above 1"
        );
        document
            .as_object_mut()
            .unwrap()
            .remove(crate::compare::ADMITTED_ON_RESERVE);
        untimed(&mut document);
        (
            document,
            cache_files(&cache),
            fs::read_to_string(&lock).unwrap(),
        )
    }

    /// The serial run and `--jobs 4` give the same document but its wall-clock members, the same
    /// records (result, outcome and memo) and the same lock, over a corpus with killed and
    /// surviving mutations; the workers' live baseline runs are the command's, reused by the
    /// kill search as the serial run's are (the document's `baseline_runs`).
    #[test]
    fn run_jobs_gives_the_serial_runs_outputs() {
        TEST_MEMORY.with(|memory| memory.set(Some(ample_memory)));
        let manifest = calc("same");
        let (serial, serial_files, serial_lock) = cold(&manifest, 1);
        let statuses = serial["mutations"]
            .as_array()
            .unwrap()
            .iter()
            .map(|row| row["status"].as_str().unwrap().to_owned())
            .collect::<BTreeSet<_>>();
        assert!(
            statuses.contains("killed") && statuses.contains("survived"),
            "{statuses:?}"
        );
        assert!(serial_files.keys().any(|path| path.starts_with("results")));
        RUN_AGAIN.with(|ids| ids.borrow_mut().clear());
        let (parallel, parallel_files, parallel_lock) = cold(&manifest, 4);
        assert_eq!(
            RUN_AGAIN.with(|ids| ids.borrow().clone()),
            Vec::<String>::new()
        );
        assert_eq!(parallel, serial);
        assert_eq!(parallel_files, serial_files);
        assert_eq!(parallel_lock, serial_lock);
        let _ = fs::remove_dir_all(manifest.parent().unwrap());
    }

    /// Parallel input preparation (`--jobs 4`) over a corpus containing normal programs, a
    /// duplicate-digest program sharing inputs with an earlier program, and a parse-refused
    /// program produces byte-identical documents, cache records, and lock files compared to
    /// `--jobs 1` (both cold and warm) and emits preparation progress updates before
    /// `BaselinesQueued`.
    #[test]
    fn parallel_preparation_matches_serial_results_records_locks_and_emits_progress() {
        TEST_MEMORY.with(|memory| memory.set(Some(ample_memory)));
        let manifest = calc("parallel-prep");
        let directory = manifest.parent().unwrap();
        let mut flow_text = fs::read_to_string(&manifest).unwrap();
        // Append a duplicate-digest program (identical text to `inline`) and a parse-refused program.
        flow_text.push_str(
            "\n[[program]]\nid = \"inline-dup\"\ntext = \"2 * 3 + 1\"\n\n\
             [[program]]\nid = \"bad-parse\"\ntext = \"??? not valid ???\"\n",
        );
        fs::write(&manifest, flow_text).unwrap();
        let flow = FlowManifest::read(&manifest).unwrap();
        let list = MutationList::read(&directory.join("MUTATIONS.toml")).unwrap();
        let cache = directory.join(crate::results::CACHE_DIRECTORY);
        let lock = directory.join("kink.lock");

        let execute = |flow: &FlowManifest,
                       list: &MutationList,
                       cache: &std::path::Path,
                       lock: &std::path::Path,
                       mode: RunMode,
                       jobs: usize,
                       clear_cache: bool| {
            if clear_cache {
                let _ = fs::remove_dir_all(cache);
                let _ = fs::remove_file(lock);
            }
            let lines = std::sync::Mutex::new(Vec::<String>::new());
            let record_line = |line: &str| {
                lines.lock().unwrap().push(line.to_owned());
            };
            let front = crate::cli::FrontEnd {
                progress: Some(&record_line),
                ..crate::cli::FrontEnd::default()
            };
            let options = RunOptions {
                jobs: std::num::NonZeroUsize::new(jobs),
                lock: Some(lock.to_path_buf()),
                ..RunOptions::default()
            };
            let (mut document, _ok) = session::run_front(flow, list, &options, mode, &front);
            document
                .as_object_mut()
                .unwrap()
                .remove(crate::compare::ADMITTED_ON_RESERVE);
            untimed(&mut document);
            let lines = lines.into_inner().unwrap();
            (
                document,
                cache_files(cache),
                fs::read_to_string(lock).unwrap_or_default(),
                lines,
            )
        };

        let (serial_doc, serial_files, _, serial_lines) =
            execute(&flow, &list, &cache, &lock, RunMode::BaselinesOnly, 1, true);
        let (par_doc, par_files, _, par_lines) =
            execute(&flow, &list, &cache, &lock, RunMode::BaselinesOnly, 4, true);

        assert_eq!(par_doc, serial_doc);
        assert_eq!(par_files, serial_files);
        // `--jobs 1` takes the serial path and must not emit parallel preparation progress lines.
        assert!(
            !serial_lines.iter().any(|line| {
                line.starts_with("run: preparing inputs for ")
                    || line.starts_with("run: prepared inputs for ")
            }),
            "serial run unexpectedly emitted parallel preparation lines: {serial_lines:#?}"
        );
        // Verify the duplicate program was served from the cache written ahead by the first copy
        // (matching serial), and the parse-refused program was refused cleanly.
        let programs = par_doc["programs"].as_array().unwrap();
        let dup_row = programs.iter().find(|p| p["id"] == "inline-dup").unwrap();
        assert_eq!(dup_row["cached"], true, "{dup_row:#}");
        let bad_row = programs.iter().find(|p| p["id"] == "bad-parse").unwrap();
        assert_eq!(bad_row["class"], "refused", "{bad_row:#}");

        // Verify `--jobs 4 --progress` emitted preparation progress BEFORE `BaselinesQueued`.
        let prep_start = par_lines
            .iter()
            .position(|line| line.starts_with("run: preparing inputs for "))
            .unwrap_or_else(|| panic!("expected preparing inputs line: {par_lines:#?}"));
        let prep_done = par_lines
            .iter()
            .position(|line| line.starts_with("run: prepared inputs for "))
            .unwrap_or_else(|| panic!("expected prepared inputs line: {par_lines:#?}"));
        let queued_pos = par_lines
            .iter()
            .position(|line| line.contains("to run live, up to 4 at once"))
            .unwrap_or_else(|| panic!("expected BaselinesQueued line: {par_lines:#?}"));
        assert!(prep_start < prep_done && prep_done < queued_pos, "{par_lines:#?}");

        // Warm `--jobs 4` run: all valid programs hit cache (only the refused program misses),
        // preparation progress is emitted, and output stays identical to warm `--jobs 1`.
        let (warm_par_doc, _, _, warm_lines) =
            execute(&flow, &list, &cache, &lock, RunMode::BaselinesOnly, 4, false);
        let (warm_ser_doc, _, _, _) =
            execute(&flow, &list, &cache, &lock, RunMode::BaselinesOnly, 1, false);
        assert_eq!(warm_par_doc, warm_ser_doc);
        assert!(
            warm_lines
                .iter()
                .any(|line| line.starts_with("run: prepared inputs for ")),
            "{warm_lines:#?}"
        );

        // Full `RunMode::Search` on an all-valid corpus (with duplicate-digest program) writes a
        // non-empty lock file that must be byte-identical between `--jobs 1` and `--jobs 4`.
        let lock_manifest = calc("parallel-prep-lock");
        let lock_dir = lock_manifest.parent().unwrap();
        let mut lock_flow_text = fs::read_to_string(&lock_manifest).unwrap();
        lock_flow_text.push_str("\n[[program]]\nid = \"inline-dup\"\ntext = \"2 * 3 + 1\"\n");
        fs::write(&lock_manifest, lock_flow_text).unwrap();
        let lock_flow = FlowManifest::read(&lock_manifest).unwrap();
        let lock_list = MutationList::read(&lock_dir.join("MUTATIONS.toml")).unwrap();
        let lock_cache = lock_dir.join(crate::results::CACHE_DIRECTORY);
        let lock_file = lock_dir.join("kink.lock");
        let (search_ser_doc, search_ser_files, search_ser_lock, _) = execute(
            &lock_flow,
            &lock_list,
            &lock_cache,
            &lock_file,
            RunMode::Search,
            1,
            true,
        );
        let (search_par_doc, search_par_files, search_par_lock, _) = execute(
            &lock_flow,
            &lock_list,
            &lock_cache,
            &lock_file,
            RunMode::Search,
            4,
            true,
        );
        assert!(!search_ser_lock.is_empty(), "expected non-empty lock file");
        assert_eq!(search_par_doc, search_ser_doc);
        assert_eq!(search_par_files, search_ser_files);
        assert_eq!(search_par_lock, search_ser_lock);

        let _ = fs::remove_dir_all(directory);
        let _ = fs::remove_dir_all(lock_dir);
    }

    /// `run --baselines-only` keeps no live baseline run past its row (`results::StoredRuns`):
    /// serial and with `--jobs 4`, the command's runner stores none once the last row is judged,
    /// no row holds a record, inputs or a test then, and no worker answer a row takes holds its
    /// coverage; and the two give the same document but its wall-clock members (its
    /// `baseline_runs` counts included) and the same records. A run of the list keeps the runs,
    /// the rows' records and the answers' coverage for its kill search.
    #[test]
    fn baselines_only_keeps_no_live_run_past_its_row() {
        use crate::results::{HELD_BY_ROWS, STORED_AFTER_ROWS, TAKEN_ANSWERS};
        TEST_MEMORY.with(|memory| memory.set(Some(ample_memory)));
        let manifest = calc("baselines-only");
        let directory = manifest.parent().unwrap();
        let cache = directory.join(crate::results::CACHE_DIRECTORY);
        let flow = FlowManifest::read(&manifest).unwrap();
        let list = MutationList::read(&directory.join("MUTATIONS.toml")).unwrap();
        let options = |jobs: usize| RunOptions {
            jobs: std::num::NonZeroUsize::new(jobs),
            ..RunOptions::default()
        };
        let baselines = |jobs: usize| {
            let _ = fs::remove_dir_all(&cache);
            STORED_AFTER_ROWS.with(|stored| stored.set(None));
            HELD_BY_ROWS.with(|held| held.set(None));
            TAKEN_ANSWERS.with(|taken| taken.set((0, 0)));
            let (mut document, ok) = run_with(&flow, &list, &options(jobs), RunMode::BaselinesOnly);
            assert!(ok, "{document:#}");
            assert_eq!(
                STORED_AFTER_ROWS.with(std::cell::Cell::get),
                Some(0),
                "--jobs {jobs}"
            );
            assert_eq!(
                HELD_BY_ROWS.with(std::cell::Cell::get),
                Some(0),
                "--jobs {jobs}"
            );
            // Every answer a row took (none serially) had dropped its coverage.
            let (taken, with_coverage) = TAKEN_ANSWERS.with(std::cell::Cell::get);
            assert_eq!(taken > 0, jobs > 1, "--jobs {jobs}");
            assert_eq!(with_coverage, 0, "--jobs {jobs}");
            document
                .as_object_mut()
                .unwrap()
                .remove(crate::compare::ADMITTED_ON_RESERVE);
            untimed(&mut document);
            (document, cache_files(&cache))
        };
        let serial = baselines(1);
        assert!(
            serial.0["baseline_runs"]["live"].as_u64() > Some(0),
            "{:#}",
            serial.0
        );
        RUN_AGAIN.with(|ids| ids.borrow_mut().clear());
        let parallel = baselines(4);
        assert_eq!(
            RUN_AGAIN.with(|ids| ids.borrow().clone()),
            Vec::<String>::new()
        );
        assert_eq!(parallel, serial);
        let _ = fs::remove_dir_all(&cache);
        STORED_AFTER_ROWS.with(|stored| stored.set(None));
        HELD_BY_ROWS.with(|held| held.set(None));
        TAKEN_ANSWERS.with(|taken| taken.set((0, 0)));
        let (document, ok) = run(&flow, &list, &options(4));
        assert!(ok, "{document:#}");
        assert!(STORED_AFTER_ROWS.with(std::cell::Cell::get) > Some(0));
        assert!(HELD_BY_ROWS.with(std::cell::Cell::get) > Some(0));
        assert!(TAKEN_ANSWERS.with(std::cell::Cell::get).1 > 0);
        let _ = fs::remove_dir_all(directory);
    }

    /// The mutants' runs: under first-kill and `--full`, cold and then with the lock the cold run
    /// wrote (each killed mutation's recorded killer runs alone first), over calc's list (killed
    /// and surviving mutants) and its statuses list (invalid, equivalent and refused mutants
    /// beside killed ones), the serial run and `--jobs 4` give the same document, records and
    /// lock, and the parallel runs took mutant runs made on worker threads: within a call, and
    /// leads made ahead across mutations, while the mutations before them ran. A run a worker
    /// made past the call's first kill, and a lead of a guess the search did not follow, are
    /// never taken: they leave no record, row or count, which the equal documents (their
    /// `outcome_cache` counts included) and records show.
    #[test]
    fn run_jobs_gives_the_serial_runs_outputs_for_the_mutants() {
        TEST_MEMORY.with(|memory| memory.set(Some(ample_memory)));
        let manifest = calc("mutants");
        let lock = manifest.parent().unwrap().join("kink.lock");
        for list in ["MUTATIONS.toml", "MUTATIONS-statuses.toml"] {
            for schedule in [ScheduleMode::FirstKill, ScheduleMode::Full] {
                for locked in [false, true] {
                    if !locked {
                        let _ = fs::remove_file(&lock);
                    }
                    let serial = cold_listed(&manifest, 1, schedule, list);
                    let statuses = serial.0["mutations"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .map(|row| row["status"].as_str().unwrap().to_owned())
                        .collect::<BTreeSet<_>>();
                    assert!(statuses.contains("killed"), "{list}: {statuses:?}");
                    if list == "MUTATIONS.toml" {
                        assert!(statuses.contains("survived"), "{statuses:?}");
                    } else {
                        assert!(statuses.len() > 1, "{statuses:?}");
                    }
                    if !locked {
                        let _ = fs::remove_file(&lock);
                    }
                    ADOPTED_MUTANT_RUNS.with(|ids| ids.borrow_mut().clear());
                    ADOPTED_LEADS.with(|leads| leads.set(0));
                    ADOPTED_LOADS.with(|loads| loads.set(0));
                    let parallel = cold_listed(&manifest, 4, schedule, list);
                    let leads = ADOPTED_LEADS.with(std::cell::Cell::get);
                    let loads = ADOPTED_LOADS.with(std::cell::Cell::get);
                    if list == "MUTATIONS.toml" {
                        if !locked {
                            assert!(
                                !ADOPTED_MUTANT_RUNS.with(|ids| ids.borrow().is_empty()),
                                "a cold {schedule:?} run calls over several programs"
                            );
                        }
                        // Under first-kill with the lock too, where a killed mutation's killer
                        // runs alone, its test built on the calling thread when its lead is
                        // queued.
                        assert!(
                            leads > 0,
                            "{schedule:?}, locked {locked}: the mutations after the second take \
                             leads made ahead"
                        );
                        // Under `--full` too: a lead's plan skips the tests past its limit with
                        // no kill, which kink-campaign reads as a lead, not a verdict.
                        assert!(
                            loads > 0,
                            "{schedule:?}, locked {locked}: a call takes the load and check of \
                             its lead made ahead in place of making them again"
                        );
                    }
                    let case = format!("{list}, {schedule:?}, locked {locked}");
                    assert_eq!(parallel.0, serial.0, "{case}");
                    assert_eq!(parallel.1, serial.1, "{case}");
                    assert_eq!(parallel.2, serial.2, "{case}");
                }
            }
        }
        let _ = fs::remove_dir_all(manifest.parent().unwrap());
    }

    /// Leads of several tests ([`crate::search::ahead::Leads`]): each lead made ahead runs at
    /// most two tests of its call, every lead together holding at most three runs, so that some
    /// leads draw fewer than their cap. Under first-kill and `--full`, cold and with the lock,
    /// over calc's list, its statuses list and its list of leads (`LEAD-MUTATIONS.toml`: a
    /// mutation whose first witness agrees and whose second kills, and the same mutation again,
    /// which its records decide by its turn), the serial run and `--jobs 4` give the same
    /// document, records and lock, while a survivor's lead stops at its draw and its call runs
    /// the rest at its turn, a mutant refused before any test is read so, and a lead no call
    /// takes is dropped unread. The leads never drew more runs at once than the budget, and some
    /// lead kept more than one. Last, with a budget that does not bind, a first-kill lead's kill
    /// past its first test ends its call there, with the serial run's outputs.
    #[test]
    fn run_jobs_with_leads_of_several_tests_gives_the_serial_runs_outputs() {
        TEST_MEMORY.with(|memory| memory.set(Some(ample_memory)));
        let manifest = calc("lead-runs");
        let lock = manifest.parent().unwrap().join("kink.lock");
        let (cap, budget) = (2, 3);
        let mut reads = Vec::new();
        let mut unfollowed = 0;
        let mut kept = 0;
        for list in [
            "MUTATIONS.toml",
            "MUTATIONS-statuses.toml",
            "LEAD-MUTATIONS.toml",
        ] {
            for schedule in [ScheduleMode::FirstKill, ScheduleMode::Full] {
                for locked in [false, true] {
                    if !locked {
                        let _ = fs::remove_file(&lock);
                    }
                    let serial = cold_listed(&manifest, 1, schedule, list);
                    if !locked {
                        let _ = fs::remove_file(&lock);
                    }
                    LEAD_RUNS.with(|runs| runs.set(Some((cap, budget))));
                    LEAD_READS.with(|reads| reads.borrow_mut().clear());
                    UNFOLLOWED_LEADS.with(|leads| leads.set(0));
                    HELD_LEAD_RUNS.with(|held| held.set((0, 0)));
                    let parallel = cold_listed(&manifest, 4, schedule, list);
                    LEAD_RUNS.with(|runs| runs.set(None));
                    let case = format!("{list}, {schedule:?}, locked {locked}");
                    let (most, one) = HELD_LEAD_RUNS.with(std::cell::Cell::get);
                    assert!(most <= budget, "{case}: {most} runs drawn at once");
                    kept = kept.max(one);
                    let these = LEAD_READS.with(|reads| reads.borrow().clone());
                    assert!(
                        these.iter().all(|&(_, _, ran, _)| ran <= cap),
                        "{case}: {these:?}"
                    );
                    reads.extend(these.into_iter().map(|read| (schedule, read)));
                    unfollowed += UNFOLLOWED_LEADS.with(std::cell::Cell::get);
                    assert_eq!(parallel.0, serial.0, "{case}");
                    assert_eq!(parallel.1, serial.1, "{case}");
                    assert_eq!(parallel.2, serial.2, "{case}");
                }
            }
        }
        LEAD_READS.with(|reads| reads.borrow_mut().clear());
        assert!(kept > 1, "some lead kept more than one run: {kept}");
        // A survivor's lead, or a `--full` one, ran its draw and left the rest to its turn.
        assert!(
            reads
                .iter()
                .any(|&(_, (refused, killed, ran, of))| !refused && !killed && 0 < ran && ran < of),
            "{reads:?}"
        );
        // A mutant refused before any test.
        assert!(
            reads
                .iter()
                .any(|&(_, (refused, _, ran, _))| refused && ran == 0),
            "{reads:?}"
        );
        assert!(unfollowed > 0, "a lead no call took");
        // A first-kill lead that kills past its first test (`mul-squares-right`'s, cold): with a
        // budget that does not bind, its lead draws two runs whichever worker makes it, and its
        // call takes both and ends at the kill.
        let _ = fs::remove_file(&lock);
        let serial = cold_listed(&manifest, 1, ScheduleMode::FirstKill, "LEAD-MUTATIONS.toml");
        let _ = fs::remove_file(&lock);
        LEAD_RUNS.with(|runs| runs.set(Some((cap, 64))));
        LEAD_READS.with(|reads| reads.borrow_mut().clear());
        let parallel = cold_listed(&manifest, 4, ScheduleMode::FirstKill, "LEAD-MUTATIONS.toml");
        LEAD_RUNS.with(|runs| runs.set(None));
        let reads = LEAD_READS.with(|reads| reads.take());
        assert!(
            reads
                .iter()
                .any(|&(_, killed, ran, _)| killed && ran == cap),
            "{reads:?}"
        );
        assert_eq!(parallel, serial);
        let _ = fs::remove_dir_all(manifest.parent().unwrap());
    }

    /// The ahead counters of one `--jobs` run ([`crate::search::ahead::Leads`]): the rest runs
    /// adopted and those of them in flight at their turn, the rest jobs dropped at their turn,
    /// those not started for a kill ahead, each turn's earliest kill ahead, every rest job made
    /// ahead in the order made, and the most runs drawn at once; each counter cleared.
    #[allow(clippy::type_complexity)]
    fn ahead_counters() -> (
        (usize, usize),
        usize,
        usize,
        Vec<(usize, usize)>,
        Vec<(usize, String, bool)>,
        usize,
    ) {
        (
            ADOPTED_REST_RUNS.with(|runs| runs.replace((0, 0))),
            DROPPED_REST_JOBS.with(|jobs| jobs.replace(0)),
            NOT_STARTED_AFTER_KILL.with(|jobs| jobs.replace(0)),
            AHEAD_KILLS.with(std::cell::RefCell::take),
            REST_FINISHES.with(std::cell::RefCell::take),
            HELD_LEAD_RUNS.with(|held| held.replace((0, 0))).0,
        )
    }

    /// The rest of a call made ahead (`DEEPEN-MUTATIONS.toml`; each lead runs one test, the
    /// budget does not bind), its finishing order set by the test's holds
    /// ([`crate::results::AheadHook`]) and every turn taken once what is ahead of it is made
    /// ([`Settle::Done`]). `mul-squares-right-sub-off-by-one` (turn 1) leads with `nested`, which
    /// agrees; its rest `sub`, `inline` and `add` runs ahead, where `inline` (a later place)
    /// kills and is made before `sub` (an earlier one, which kills too), and `sub` is made only
    /// after a rest job of the next turn: `add`, placed after the kills, is never started, and the
    /// row's killer and the lock's stay `sub`, the first kill in the call's order, as with `--jobs
    /// 1`. The survivor `add-swaps-operands` (turn 2) has every program past its lead made ahead
    /// and adopted. Under `--full` too, the rest of each row's first slice is made ahead and
    /// adopted. Every output is the serial run's, and the runs drawn ahead never pass the budget.
    #[test]
    fn the_rest_of_a_call_made_ahead_gives_the_serial_runs_outputs() {
        TEST_MEMORY.with(|memory| memory.set(Some(ample_memory)));
        let manifest = calc("deepen");
        let lock = manifest.parent().unwrap().join("kink.lock");
        let list = "DEEPEN-MUTATIONS.toml";
        let budget = 64;
        let _ = fs::remove_file(&lock);
        let serial = cold_listed(&manifest, 1, ScheduleMode::FirstKill, list);
        let row = &serial.0["mutations"][1];
        assert_eq!(row["id"], "mul-squares-right-sub-off-by-one", "{row:#}");
        assert_eq!(row["status"], "killed", "{row:#}");
        assert_eq!(row["killer"], "sub", "{row:#}");
        assert_eq!(serial.0["mutations"][2]["status"], "survived");
        let _ = fs::remove_file(&lock);
        let hook = |program: &str, wait, after| AheadHook {
            turn: 1,
            program: program.to_owned(),
            wait,
            after,
        };
        AHEAD_HOOKS.with(|hooks| {
            *hooks.borrow_mut() = vec![
                hook("sub", Wait::Land, After::Made(1, "inline".to_owned())),
                hook("sub", Wait::Land, After::Made(2, "nested".to_owned())),
                hook("add", Wait::Start, After::Made(1, "inline".to_owned())),
            ];
        });
        SETTLE_BEFORE_TAKE
            .with(|settles| *settles.borrow_mut() = (0..3).map(|t| (t, Settle::Done)).collect());
        LEAD_RUNS.with(|runs| runs.set(Some((1, budget))));
        ahead_counters();
        let parallel = cold_listed(&manifest, 8, ScheduleMode::FirstKill, list);
        AHEAD_HOOKS.with(|hooks| hooks.borrow_mut().clear());
        let (adopted, dropped, not_started, kills, finishes, most) = ahead_counters();
        let at = |turn: usize, program: &str| {
            finishes
                .iter()
                .position(|(t, id, _)| *t == turn && id == program)
                .unwrap_or_else(|| panic!("{program} at {turn} made ahead: {finishes:?}"))
        };
        assert!(
            finishes[at(1, "inline")].2 && finishes[at(1, "sub")].2,
            "{finishes:?}"
        );
        assert!(at(1, "inline") < at(1, "sub"), "{finishes:?}");
        assert!(at(2, "nested") < at(1, "sub"), "{finishes:?}");
        assert!(
            !finishes.iter().any(|(t, id, _)| *t == 1 && id == "add"),
            "{finishes:?}"
        );
        // `mul-squares-right-sub-off-by-one` drops LHS variable `X` (growing `unread_variables`),
        // so agreement pruning conservatively leaves `add` unpruned and rest-cancelling skips it
        // once `sub`/`inline` kill ahead.
        assert_eq!(not_started, 1, "add was cancelled before starting after kill");
        assert!(
            kills.contains(&(1, 1)),
            "the earliest kill ahead is sub's: {kills:?}"
        );
        assert!(
            adopted.0 >= 3 && adopted.1 == 0,
            "sub, and the survivor's two unpruned rest programs: {adopted:?}"
        );
        assert_eq!(dropped, 0);
        assert!(most <= budget, "{most} runs drawn at once");
        assert_eq!(parallel.0, serial.0);
        assert_eq!(parallel.1, serial.1);
        assert_eq!(parallel.2, serial.2);
        // `--full`: the rest of the first slice (here every unpruned program) is made ahead.
        let _ = fs::remove_file(&lock);
        let serial = cold_listed(&manifest, 1, ScheduleMode::Full, list);
        let _ = fs::remove_file(&lock);
        let parallel = cold_listed(&manifest, 8, ScheduleMode::Full, list);
        let (adopted, _, _, kills, _, most) = ahead_counters();
        assert!(adopted.0 >= 4, "two rows past their first: {adopted:?}");
        assert!(kills.is_empty(), "no kill stops a full row: {kills:?}");
        assert!(most <= budget, "{most} runs drawn at once");
        assert_eq!(parallel.0, serial.0);
        assert_eq!(parallel.1, serial.1);
        assert_eq!(parallel.2, serial.2);
        SETTLE_BEFORE_TAKE.with(|settles| settles.borrow_mut().clear());
        LEAD_RUNS.with(|runs| runs.set(None));
        let _ = fs::remove_dir_all(manifest.parent().unwrap());
    }

    /// A turn taken while its rest jobs ahead still wait (one worker ahead, `--jobs 2`):
    /// `add-swaps-operands`'s rest job of `nested` starts and is held until the turn is taken
    /// ([`After::Taken`]), so `inline` and `sub` still wait. The turn drops those, and its call
    /// runs them in its own pool, then waits for `nested`, in flight, and adopts its run. Every
    /// output is the serial run's.
    #[test]
    fn a_turn_taken_while_its_rest_waits_runs_it_and_adopts_what_was_in_flight() {
        TEST_MEMORY.with(|memory| memory.set(Some(ample_memory)));
        let manifest = calc("deepen-waiting");
        let lock = manifest.parent().unwrap().join("kink.lock");
        let list = "DEEPEN-MUTATIONS.toml";
        let _ = fs::remove_file(&lock);
        let serial = cold_listed(&manifest, 1, ScheduleMode::FirstKill, list);
        let _ = fs::remove_file(&lock);
        AHEAD_HOOKS.with(|hooks| {
            *hooks.borrow_mut() = vec![AheadHook {
                turn: 2,
                program: "nested".to_owned(),
                wait: Wait::Start,
                after: After::Taken,
            }];
        });
        SETTLE_BEFORE_TAKE.with(|settles| *settles.borrow_mut() = [(2, Settle::Started)].into());
        LEAD_RUNS.with(|runs| runs.set(Some((1, 64))));
        ahead_counters();
        let parallel = cold_listed(&manifest, 2, ScheduleMode::FirstKill, list);
        AHEAD_HOOKS.with(|hooks| hooks.borrow_mut().clear());
        SETTLE_BEFORE_TAKE.with(|settles| settles.borrow_mut().clear());
        LEAD_RUNS.with(|runs| runs.set(None));
        let (adopted, dropped, _, _, _, _) = ahead_counters();
        // `sub` is pruned on `add-swaps-operands`, so only `inline` waits at turn 2.
        assert!(
            dropped >= 1,
            "inline waited at its turn: {dropped}"
        );
        assert!(adopted.1 >= 1, "nested, in flight at its turn: {adopted:?}");
        assert_eq!(parallel.0, serial.0);
        assert_eq!(parallel.1, serial.1);
        assert_eq!(parallel.2, serial.2);
        let _ = fs::remove_dir_all(manifest.parent().unwrap());
    }

    /// Cancelling past a kill (`DEEPEN-MUTATIONS.toml`, each lead one test, the budget not
    /// binding, every turn taken once what is ahead of it is made, [`Settle::Done`]): a rest job
    /// made ahead that is in flight, past its check for a kill before it, is stopped once a rest
    /// job at an earlier place of its call kills, and gives nothing.
    /// - `mul-squares-right-sub-off-by-one` (turn 1; order nested, sub, inline, add): `sub`
    ///   (place 1) kills and lands only once `inline` (place 2) has started, which is held just
    ///   before its run until `sub` is made ([`Wait::Run`], [`After::Started`]). `inline` is
    ///   cancelled; the row's killer stays `sub`, and no outcome record of `inline` is written for
    ///   the mutation, as with `--jobs 1`.
    /// - `add-swaps-operands` (turn 2; order add, nested, inline, sub), a survivor: `nested`
    ///   (place 1) is read as killing although its run agrees ([`FALSE_AHEAD_KILLS`]), as a
    ///   worker's kill that does not hold at the turn, and `inline` (place 2), in flight, is
    ///   cancelled the same way. At the turn no kill holds, so the call makes `inline` and `sub`
    ///   itself and the mutation survives, as with `--jobs 1`: the cancellation cost work, never
    ///   a row.
    ///
    /// Every output is the serial run's, the cancelled jobs were counted, and neither cancelled
    /// job was made. A second `--jobs` run on the cache and the lock the first wrote gives the
    /// serial run's outputs on them too, so nothing cancelled was stored there. Under `--full`
    /// no kill is read and nothing is cancelled.
    #[test]
    fn a_job_in_flight_past_a_kill_is_cancelled_with_the_serial_runs_outputs() {
        TEST_MEMORY.with(|memory| memory.set(Some(ample_memory)));
        let manifest = calc("cancel");
        let lock = manifest.parent().unwrap().join("kink.lock");
        let list = "DEEPEN-MUTATIONS.toml";
        let _ = fs::remove_file(&lock);
        let serial = cold_listed(&manifest, 1, ScheduleMode::FirstKill, list);
        let rows = &serial.0["mutations"];
        assert_eq!(rows[1]["killer"], "sub", "{:#}", rows[1]);
        assert_eq!(rows[2]["id"], "add-swaps-operands", "{:#}", rows[2]);
        assert_eq!(rows[2]["status"], "survived", "{:#}", rows[2]);
        let serial_warm = warm_listed(&manifest, 1, ScheduleMode::FirstKill, list);
        let _ = fs::remove_file(&lock);
        let hook = |turn, program: &str, wait, after| AheadHook {
            turn,
            program: program.to_owned(),
            wait,
            after,
        };
        let made = |turn, program: &str| After::Made(turn, program.to_owned());
        let started = |turn, program: &str| After::Started(turn, program.to_owned());
        AHEAD_HOOKS.with(|hooks| {
            *hooks.borrow_mut() = vec![
                hook(1, "sub", Wait::Land, started(1, "inline")),
                hook(1, "inline", Wait::Run, made(1, "sub")),
                hook(2, "nested", Wait::Land, started(2, "inline")),
                hook(2, "inline", Wait::Run, made(2, "nested")),
            ];
        });
        FALSE_AHEAD_KILLS.with(|kills| *kills.borrow_mut() = vec![(2, "nested".to_owned())]);
        SETTLE_BEFORE_TAKE
            .with(|settles| *settles.borrow_mut() = (0..3).map(|t| (t, Settle::Done)).collect());
        LEAD_RUNS.with(|runs| runs.set(Some((1, 64))));
        ahead_counters();
        CANCELLED_PAST_KILL.with(|cancelled| cancelled.set(0));
        let parallel = cold_listed(&manifest, 8, ScheduleMode::FirstKill, list);
        AHEAD_HOOKS.with(|hooks| hooks.borrow_mut().clear());
        FALSE_AHEAD_KILLS.with(|kills| kills.borrow_mut().clear());
        SETTLE_BEFORE_TAKE.with(|settles| settles.borrow_mut().clear());
        let cancelled = CANCELLED_PAST_KILL.with(std::cell::Cell::get);
        let (_, _, _, kills, finishes, _) = ahead_counters();
        assert!(
            kills.contains(&(1, 1)) && kills.contains(&(2, 1)),
            "sub's kill at turn 1, nested's read at turn 2: {kills:?}"
        );
        assert!(cancelled >= 2, "inline at turns 1 and 2: {cancelled}");
        assert!(
            !finishes
                .iter()
                .any(|(turn, id, _)| (*turn == 1 || *turn == 2) && id == "inline"),
            "a cancelled job is never made: {finishes:?}"
        );
        assert_eq!(parallel.0, serial.0);
        assert_eq!(parallel.1, serial.1);
        assert_eq!(parallel.2, serial.2);
        // The records of a mutation's programs, by program: those of a run (`pruned` false), or
        // those agreement pruning wrote for a program it proved agrees (`pruned` true).
        let recorded = |files: &BTreeMap<PathBuf, Value>, mutation: &str, pruned: bool| {
            files
                .values()
                .filter(|file| {
                    file["schema"] == crate::outcomes::OUTCOMES_SCHEMA
                        && file["mutation_id"] == mutation
                })
                .flat_map(|file| file["records"].as_object().into_iter().flatten())
                .filter(|(_, record)| record.get("pruned").is_some() == pruned)
                .filter_map(|(_, record)| record["program_id"].as_str().map(str::to_owned))
                .collect::<BTreeSet<_>>()
        };
        let killed = recorded(&parallel.1, "mul-squares-right-sub-off-by-one", false);
        assert!(
            killed.contains("sub") && !killed.contains("inline"),
            "{killed:?}"
        );
        let survived = recorded(&parallel.1, "add-swaps-operands", false);
        assert!(
            survived.contains("inline") && !survived.contains("sub"),
            "inline made by the call itself; sub pruned: {survived:?}"
        );
        let proved = recorded(&parallel.1, "add-swaps-operands", true);
        assert_eq!(
            proved,
            BTreeSet::from(["sub".to_owned()]),
            "sub's pruned record"
        );
        // A second `--jobs` run on what the first wrote.
        let parallel_warm = warm_listed(&manifest, 8, ScheduleMode::FirstKill, list);
        assert_eq!(parallel_warm.0, serial_warm.0);
        assert_eq!(parallel_warm.1, serial_warm.1);
        assert_eq!(parallel_warm.2, serial_warm.2);
        // `--full`: no kill is read, and nothing is cancelled.
        let _ = fs::remove_file(&lock);
        let serial = cold_listed(&manifest, 1, ScheduleMode::Full, list);
        let _ = fs::remove_file(&lock);
        CANCELLED_PAST_KILL.with(|cancelled| cancelled.set(u64::MAX));
        let parallel = cold_listed(&manifest, 8, ScheduleMode::Full, list);
        assert_eq!(CANCELLED_PAST_KILL.with(std::cell::Cell::get), 0);
        assert_eq!(parallel, serial);
        LEAD_RUNS.with(|runs| runs.set(None));
        ahead_counters();
        let _ = fs::remove_dir_all(manifest.parent().unwrap());
    }

    /// A lead's mutant load outside k-rust's promise (every load read as one that met a stack
    /// stop) is not taken: each call loads and checks its mutant again on the calling thread, as
    /// the serial call does, while the leads' runs are still taken, and every output is the
    /// serial run's.
    #[test]
    fn a_stack_stopped_mutant_load_is_made_again_on_the_calling_thread() {
        TEST_MEMORY.with(|memory| memory.set(Some(ample_memory)));
        let manifest = calc("mutant-load");
        let lock = manifest.parent().unwrap().join("kink.lock");
        for schedule in [ScheduleMode::FirstKill, ScheduleMode::Full] {
            let _ = fs::remove_file(&lock);
            let serial = cold_with(&manifest, 1, schedule);
            let _ = fs::remove_file(&lock);
            STACK_STOPPED_LOADS.with(|loads| loads.set(true));
            ADOPTED_LEADS.with(|leads| leads.set(0));
            ADOPTED_LOADS.with(|loads| loads.set(0));
            let parallel = cold_with(&manifest, 4, schedule);
            STACK_STOPPED_LOADS.with(|loads| loads.set(false));
            assert!(ADOPTED_LEADS.with(std::cell::Cell::get) > 0, "{schedule:?}");
            assert_eq!(ADOPTED_LOADS.with(std::cell::Cell::get), 0, "{schedule:?}");
            assert_eq!(parallel, serial, "{schedule:?}");
        }
        let _ = fs::remove_dir_all(manifest.parent().unwrap());
    }

    /// A worker's mutant run outside k-rust's promise (read so for `nested`) is not taken: each
    /// call makes it on the calling thread at its turn, and every output is the serial run's.
    #[test]
    fn a_stack_stopped_mutant_run_is_made_on_the_calling_thread() {
        TEST_MEMORY.with(|memory| memory.set(Some(ample_memory)));
        let manifest = calc("mutant-again");
        for schedule in [ScheduleMode::FirstKill, ScheduleMode::Full] {
            let lock = manifest.parent().unwrap().join("kink.lock");
            let _ = fs::remove_file(&lock);
            let serial = cold_with(&manifest, 1, schedule);
            let _ = fs::remove_file(&lock);
            STACK_STOPPED_ANSWERS.with(|ids| ids.borrow_mut().insert("nested".to_owned()));
            ADOPTED_MUTANT_RUNS.with(|ids| ids.borrow_mut().clear());
            let parallel = cold_with(&manifest, 4, schedule);
            STACK_STOPPED_ANSWERS.with(|ids| ids.borrow_mut().clear());
            let adopted = ADOPTED_MUTANT_RUNS.with(|ids| ids.borrow().clone());
            assert!(!adopted.is_empty(), "{schedule:?}");
            assert!(!adopted.iter().any(|id| id == "nested"), "{adopted:?}");
            assert_eq!(parallel, serial, "{schedule:?}");
        }
        let _ = fs::remove_dir_all(manifest.parent().unwrap());
    }

    /// A worker's answer outside k-rust's promise (here read so for `nested`, as an answer whose
    /// run met a stack stop is read) is not used: the calling thread runs that program again
    /// after the pool, and every output is the serial run's.
    #[test]
    fn a_stack_stopped_job_is_run_again_on_the_calling_thread() {
        TEST_MEMORY.with(|memory| memory.set(Some(ample_memory)));
        let manifest = calc("again");
        let serial = cold(&manifest, 1);
        STACK_STOPPED_ANSWERS.with(|ids| ids.borrow_mut().insert("nested".to_owned()));
        RUN_AGAIN.with(|ids| ids.borrow_mut().clear());
        let parallel = cold(&manifest, 4);
        STACK_STOPPED_ANSWERS.with(|ids| ids.borrow_mut().clear());
        assert_eq!(RUN_AGAIN.with(|ids| ids.borrow().clone()), ["nested"]);
        assert_eq!(parallel, serial);
        let _ = fs::remove_dir_all(manifest.parent().unwrap());
    }

    /// The result records the cache holds, by path, each untimed.
    fn result_records(cache: &Path) -> BTreeMap<PathBuf, Value> {
        if !cache.exists() {
            return BTreeMap::new();
        }
        cache_files(cache)
            .into_iter()
            .filter(|(path, _)| path.starts_with("results"))
            .collect()
    }

    /// `run --jobs` writes each live baseline's record as its job ends, before any row is
    /// judged: a run stopped at the first end of a job that stored its record (its progress line
    /// panics, on the job's thread) has that record on disk as the line prints, the line counts it, every record kept
    /// is the uninterrupted run's, and the next run reads each kept record as stored.
    #[test]
    fn a_baseline_record_is_written_as_its_job_ends() {
        const STOP: &str = "stopped at the first baseline job's end by the test";
        TEST_MEMORY.with(|memory| memory.set(Some(ample_memory)));
        let manifest = calc("persist");
        let directory = manifest.parent().unwrap().to_path_buf();
        let cache = directory.join(crate::results::CACHE_DIRECTORY);
        let _ = cold(&manifest, 1);
        let whole = result_records(&cache);
        assert!(!whole.is_empty());
        let _ = fs::remove_dir_all(&cache);
        let flow = FlowManifest::read(&manifest).unwrap();
        let list = MutationList::read(&directory.join("MUTATIONS.toml")).unwrap();
        let options = RunOptions {
            jobs: std::num::NonZeroUsize::new(2),
            ..RunOptions::default()
        };
        // The names of the result records on disk, read while the other job may be writing
        // one: its temporary file is not a record.
        let names = || {
            let mut names = BTreeSet::new();
            let Ok(executions) = fs::read_dir(cache.join("results")) else {
                return names;
            };
            for execution in executions {
                let execution = execution.unwrap().path();
                for entry in fs::read_dir(&execution).unwrap() {
                    let path = entry.unwrap().path();
                    let name = path.file_name().unwrap().to_string_lossy().into_owned();
                    if !name.starts_with(".tmp-") {
                        names.insert(path.strip_prefix(&cache).unwrap().to_path_buf());
                    }
                }
            }
            names
        };
        let stopping = std::sync::atomic::AtomicBool::new(false);
        let seen = std::sync::Mutex::new(Vec::<(String, BTreeSet<PathBuf>)>::new());
        // The first job's end that stored its record stops the run.
        let progress = |line: &str| {
            if line.starts_with("run: baseline ")
                && line.contains(" done (")
                && !line.contains(" done (0 stored)")
                && !stopping.swap(true, std::sync::atomic::Ordering::SeqCst)
            {
                seen.lock().unwrap().push((line.to_owned(), names()));
                std::panic::panic_any(STOP.to_owned());
            }
        };
        let front = FrontEnd {
            progress: Some(&progress),
            ..FrontEnd::default()
        };
        let stopped = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            run_front(&flow, &list, &options, RunMode::Search, &front)
        }));
        let message = stopped.expect_err("the run stopped");
        assert_eq!(
            message.downcast_ref::<String>().map(String::as_str),
            Some(STOP)
        );
        let seen = seen.into_inner().unwrap();
        assert_eq!(seen.len(), 1, "{seen:?}");
        let (line, at_end) = &seen[0];
        assert!(
            line.contains(" stored), `")
                && line.contains(" elapsed, ")
                && line.contains("/h, ETA "),
            "{line}"
        );
        // The ended job's record was on disk as its line printed, and every record kept is the
        // uninterrupted run's.
        assert!(!at_end.is_empty(), "{line}");
        let kept = result_records(&cache);
        for path in at_end {
            assert!(kept.contains_key(path), "{path:?}");
        }
        for (path, record) in &kept {
            assert_eq!(whole.get(path), Some(record), "{path:?}");
        }
        // The next run reads every kept record as stored, and no other, and ends with the
        // uninterrupted run's records.
        let (restarted, ok) = run(&flow, &list, &RunOptions::default());
        assert!(ok, "{restarted:#}");
        let kept_digests = kept
            .keys()
            .filter_map(|path| path.file_stem()?.to_str().map(str::to_owned))
            .collect::<BTreeSet<_>>();
        for row in restarted["programs"].as_array().unwrap() {
            let digest = row["digest"].as_str().unwrap_or_default();
            assert_eq!(
                row["cached"] == true,
                kept_digests.contains(digest),
                "{row:#}"
            );
        }
        assert_eq!(result_records(&cache), whole);
        let _ = fs::remove_dir_all(&directory);
    }

    /// The outcome records the cache holds, by mutation identity and record key.
    fn outcome_records(files: &BTreeMap<PathBuf, Value>) -> BTreeMap<(PathBuf, String), Value> {
        files
            .iter()
            .filter(|(_, file)| file["schema"] == crate::outcomes::OUTCOMES_SCHEMA)
            .flat_map(|(path, file)| {
                file["records"]
                    .as_object()
                    .into_iter()
                    .flatten()
                    .map(|(key, record)| ((path.clone(), key.clone()), record.clone()))
            })
            .collect()
    }

    /// RUNMEM: a `--full` row runs its live programs in slices and writes each slice's tier-1
    /// records once that slice's call is done, before the row's verdict. Where the programs are
    /// cut changes no output: one slice per program (`--jobs 1`), two programs per slice (`--jobs
    /// 4`) and the whole of L in one call give the same document, records and lock. With two
    /// programs per slice the command's session never holds more than two workers' mutant runs
    /// for a call, whatever the corpus's size.
    #[test]
    fn a_full_row_writes_its_records_slice_by_slice_with_the_same_outputs() {
        TEST_MEMORY.with(|memory| memory.set(Some(ample_memory)));
        let manifest = calc("slices");
        let lock = manifest.parent().unwrap().join("kink.lock");
        let _ = fs::remove_file(&lock);
        FULL_SLICE.with(|slice| slice.set(Some(usize::MAX)));
        FULL_SLICE_WRITES.with(|writes| writes.borrow_mut().clear());
        let whole = cold_with(&manifest, 1, ScheduleMode::Full);
        let unsliced = FULL_SLICE_WRITES.with(|writes| writes.borrow().len());
        let _ = fs::remove_file(&lock);
        FULL_SLICE.with(|slice| slice.set(Some(1)));
        FULL_SLICE_WRITES.with(|writes| writes.borrow_mut().clear());
        let sliced = cold_with(&manifest, 1, ScheduleMode::Full);
        let writes = FULL_SLICE_WRITES.with(|writes| writes.borrow().clone());
        assert!(
            writes.len() > unsliced && writes.iter().all(|&count| count <= 1),
            "one write per program, each of its one record: {writes:?} against {unsliced} calls"
        );
        assert_eq!(sliced.0, whole.0);
        assert_eq!(sliced.1, whole.1);
        assert_eq!(sliced.2, whole.2);
        let _ = fs::remove_file(&lock);
        FULL_SLICE.with(|slice| slice.set(Some(2)));
        HELD_MUTANT_RUNS.with(|held| held.borrow_mut().clear());
        ADOPTED_LEADS.with(|leads| leads.set(0));
        let parallel = cold_with(&manifest, 4, ScheduleMode::Full);
        let held = HELD_MUTANT_RUNS.with(|held| held.borrow().clone());
        FULL_SLICE.with(|slice| slice.set(None));
        assert!(
            ADOPTED_LEADS.with(std::cell::Cell::get) > 0,
            "a lead made ahead is of its row's first slice, which takes it"
        );
        assert!(
            !held.is_empty() && held.iter().all(|&runs| runs <= 2),
            "{held:?}"
        );
        assert_eq!(parallel.0, whole.0);
        assert_eq!(parallel.1, whole.1);
        assert_eq!(parallel.2, whole.2);
        let _ = fs::remove_dir_all(manifest.parent().unwrap());
    }

    /// RUNMEM: a `--full` run stopped mid-mutation (after its second slice wrote its records)
    /// leaves a tier-1 record for every cell its slices completed, and nothing for the rest; a
    /// restart runs only the cells with no record, and its statuses, killers, `killed_by`,
    /// records and lock are the uninterrupted run's.
    #[test]
    fn a_full_run_stopped_mid_mutation_keeps_every_completed_cell() {
        TEST_MEMORY.with(|memory| memory.set(Some(ample_memory)));
        let manifest = calc("stopped");
        let directory = manifest.parent().unwrap().to_path_buf();
        let cache = directory.join(crate::results::CACHE_DIRECTORY);
        let lock = directory.join("kink.lock");
        FULL_SLICE.with(|slice| slice.set(Some(1)));
        let _ = fs::remove_file(&lock);
        FULL_SLICE_WRITES.with(|writes| writes.borrow_mut().clear());
        let whole = cold_with(&manifest, 1, ScheduleMode::Full);
        let first_writes = FULL_SLICE_WRITES.with(|writes| writes.borrow().clone());
        // Stop after the second slice of the first mutation that wrote any: within one row.
        let first_row = whole.0["mutations"]
            .as_array()
            .unwrap()
            .iter()
            .position(|row| {
                row["calls"]
                    .as_array()
                    .is_some_and(|calls| !calls.is_empty())
            })
            .unwrap();
        let live_programs = whole.0["mutations"][first_row]["calls"][0]["programs"]
            .as_array()
            .unwrap()
            .len();
        assert!(live_programs > 2, "{live_programs}");
        let stop_at = 2;
        assert!(first_writes.len() > stop_at, "{first_writes:?}");
        let _ = fs::remove_file(&lock);
        let _ = fs::remove_dir_all(&cache);
        let flow = FlowManifest::read(&manifest).unwrap();
        let list = MutationList::read(&directory.join("MUTATIONS.toml")).unwrap();
        let options = RunOptions {
            jobs: None,
            lock: Some(lock.clone()),
            schedule: ScheduleMode::Full,
            ..RunOptions::default()
        };
        FULL_SLICE_WRITES.with(|writes| writes.borrow_mut().clear());
        STOP_AFTER_SLICES.with(|stop| stop.set(Some(stop_at)));
        let stopped =
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| run(&flow, &list, &options)));
        STOP_AFTER_SLICES.with(|stop| stop.set(None));
        let message = stopped.expect_err("the run stopped");
        assert_eq!(
            message.downcast_ref::<String>().map(String::as_str),
            Some(STOPPED)
        );
        assert!(!lock.exists(), "a stopped run settles no lock");
        // Every record the stopped run wrote is the uninterrupted run's, and they are the
        // records of exactly the slices that completed.
        let kept = outcome_records(&cache_files(&cache));
        let all = outcome_records(&whole.1);
        let completed = FULL_SLICE_WRITES.with(|writes| writes.borrow().iter().sum::<usize>());
        // A pruned record is written when its row's pruned programs are known, outside the
        // slices; every other record is a completed slice's.
        let pruned = kept
            .values()
            .filter(|record| record.get("pruned").is_some())
            .count();
        assert_eq!(kept.len() - pruned, completed);
        assert!(completed > 0);
        for (key, record) in &kept {
            assert_eq!(all.get(key), Some(record), "{key:?}");
        }
        // The restart reads them and runs only the rest.
        FULL_SLICE_WRITES.with(|writes| writes.borrow_mut().clear());
        let (mut restarted, ok) = run(&flow, &list, &options);
        assert!(ok, "{restarted:#}");
        untimed(&mut restarted);
        let rerun = FULL_SLICE_WRITES.with(|writes| writes.borrow().iter().sum::<usize>());
        assert_eq!(rerun + completed, first_writes.iter().sum::<usize>());
        // The restart reads the completed cells and the pruned ones from the cache.
        assert_eq!(
            restarted["outcome_cache"]["programs_from_cache"],
            json!(completed + pruned)
        );
        let verdicts = |document: &Value| {
            document["mutations"]
                .as_array()
                .unwrap()
                .iter()
                .map(|row| {
                    let mut executed = row["executed"]
                        .as_array()
                        .into_iter()
                        .flatten()
                        .map(|entry| (entry["program"].clone(), entry["outcome"].clone()))
                        .collect::<Vec<_>>();
                    executed.sort_by_key(|(program, _)| program.to_string());
                    json!([
                        row["id"],
                        row["status"],
                        row["killer"],
                        row["killed_by"],
                        executed
                    ])
                })
                .collect::<Vec<_>>()
        };
        assert_eq!(verdicts(&restarted), verdicts(&whole.0));
        assert_eq!(restarted["matrix"], whole.0["matrix"]);
        assert_eq!(outcome_records(&cache_files(&cache)), all);
        assert_eq!(fs::read_to_string(&lock).unwrap(), whole.2);
        FULL_SLICE.with(|slice| slice.set(None));
        let _ = fs::remove_dir_all(&directory);
    }

    /// A first-kill row's canonical call runs in slices too, each slice's tier-1 records
    /// written once its call is done, before the row's verdict ([`Search::kill_slices`]). Where
    /// the programs are cut changes no output: one program per slice, two programs per slice
    /// under `--jobs 4`, and the whole call in one give the same document (its `baseline_runs`
    /// included), records and lock.
    #[test]
    fn a_first_kill_row_writes_its_records_slice_by_slice_with_the_same_outputs() {
        TEST_MEMORY.with(|memory| memory.set(Some(ample_memory)));
        let manifest = calc("kill-slices");
        FULL_SLICE.with(|slice| slice.set(Some(usize::MAX)));
        FULL_SLICE_WRITES.with(|writes| writes.borrow_mut().clear());
        let whole = cold(&manifest, 1);
        let unsliced = FULL_SLICE_WRITES.with(|writes| writes.borrow().len());
        FULL_SLICE.with(|slice| slice.set(Some(1)));
        FULL_SLICE_WRITES.with(|writes| writes.borrow_mut().clear());
        let sliced = cold(&manifest, 1);
        let writes = FULL_SLICE_WRITES.with(|writes| writes.borrow().clone());
        assert!(
            writes.len() > unsliced && writes.iter().all(|&count| count <= 1),
            "one write per program, each of its one record: {writes:?} against {unsliced} calls"
        );
        assert_eq!(sliced.0, whole.0);
        assert_eq!(sliced.1, whole.1);
        assert_eq!(sliced.2, whole.2);
        FULL_SLICE.with(|slice| slice.set(Some(2)));
        let parallel = cold(&manifest, 4);
        FULL_SLICE.with(|slice| slice.set(None));
        assert_eq!(parallel.0, whole.0);
        assert_eq!(parallel.1, whole.1);
        assert_eq!(parallel.2, whole.2);
        let _ = fs::remove_dir_all(manifest.parent().unwrap());
    }

    /// A first-kill run stopped mid-mutation (after its first slice wrote its records) keeps
    /// every record its finished slices wrote, each the uninterrupted run's; a restart runs only
    /// the programs with no record, and its statuses, killers, records and lock are the
    /// uninterrupted run's.
    #[test]
    fn a_first_kill_run_stopped_mid_mutation_keeps_every_finished_slice() {
        TEST_MEMORY.with(|memory| memory.set(Some(ample_memory)));
        let manifest = calc("kill-stopped");
        let directory = manifest.parent().unwrap().to_path_buf();
        let cache = directory.join(crate::results::CACHE_DIRECTORY);
        let lock = directory.join("kink.lock");
        FULL_SLICE.with(|slice| slice.set(Some(1)));
        FULL_SLICE_WRITES.with(|writes| writes.borrow_mut().clear());
        let whole = cold(&manifest, 1);
        let first_writes = FULL_SLICE_WRITES.with(|writes| writes.borrow().clone());
        // Cold and with no lock, every row's live programs are its canonical call's, one slice
        // each: stop after the first slice of the first surviving row that runs several.
        let rows = whole.0["mutations"].as_array().unwrap();
        let live = |row: &Value| {
            row["executed"].as_array().map_or(0, |entries| {
                entries.iter().filter(|e| e["pruned"] != true).count()
            })
        };
        let target = rows
            .iter()
            .position(|row| row["status"] == "survived" && live(row) > 1)
            .expect("a survivor over several programs");
        let stop_at = rows[..target].iter().map(live).sum::<usize>() + 1;
        assert_eq!(
            first_writes.len(),
            rows.iter().map(live).sum::<usize>(),
            "{first_writes:?}"
        );
        assert!(first_writes.len() > stop_at, "{first_writes:?}");
        let _ = fs::remove_file(&lock);
        let _ = fs::remove_dir_all(&cache);
        let flow = FlowManifest::read(&manifest).unwrap();
        let list = MutationList::read(&directory.join("MUTATIONS.toml")).unwrap();
        let options = RunOptions {
            jobs: None,
            lock: Some(lock.clone()),
            ..RunOptions::default()
        };
        FULL_SLICE_WRITES.with(|writes| writes.borrow_mut().clear());
        STOP_AFTER_SLICES.with(|stop| stop.set(Some(stop_at)));
        let stopped =
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| run(&flow, &list, &options)));
        STOP_AFTER_SLICES.with(|stop| stop.set(None));
        let message = stopped.expect_err("the run stopped");
        assert_eq!(
            message.downcast_ref::<String>().map(String::as_str),
            Some(STOPPED)
        );
        assert!(!lock.exists(), "a stopped run settles no lock");
        // Every record the stopped run wrote is the uninterrupted run's: those of the rows
        // before the survivor and of the survivor's first slice.
        let kept = outcome_records(&cache_files(&cache));
        let all = outcome_records(&whole.1);
        let completed = FULL_SLICE_WRITES.with(|writes| writes.borrow().iter().sum::<usize>());
        // A pruned record is written when its row's pruned programs are known, outside the
        // slices; every other record is a completed slice's.
        let pruned = kept
            .values()
            .filter(|record| record.get("pruned").is_some())
            .count();
        assert_eq!(kept.len() - pruned, completed);
        assert!(completed > 0);
        for (key, record) in &kept {
            assert_eq!(all.get(key), Some(record), "{key:?}");
        }
        // The restart reads them and runs only the rest: every slice the stopped run finished
        // is not run again.
        FULL_SLICE_WRITES.with(|writes| writes.borrow_mut().clear());
        let (mut restarted, ok) = run(&flow, &list, &options);
        assert!(ok, "{restarted:#}");
        untimed(&mut restarted);
        let rerun = FULL_SLICE_WRITES.with(|writes| writes.borrow().iter().sum::<usize>());
        assert_eq!(rerun + completed, first_writes.iter().sum::<usize>());
        let verdicts = |document: &Value| {
            document["mutations"]
                .as_array()
                .unwrap()
                .iter()
                .map(|row| json!([row["id"], row["status"], row["killer"]]))
                .collect::<Vec<_>>()
        };
        assert_eq!(verdicts(&restarted), verdicts(&whole.0));
        assert_eq!(outcome_records(&cache_files(&cache)), all);
        assert_eq!(fs::read_to_string(&lock).unwrap(), whole.2);
        FULL_SLICE.with(|slice| slice.set(None));
        let _ = fs::remove_dir_all(&directory);
    }
}

/// Under a selection of programs, a `timeout` or `unknown` that rests on the mutant's runs of the
/// selected programs is `undecided-on-selection`, with the status those runs gave as
/// `selected_status` and its reason kept, in its own status and under each projection; one
/// decided before any program ran (empty `executed`) is the mutation's and stays; `killed` stays.
#[test]
fn an_undecided_cell_of_a_selection_is_no_status_of_the_corpus() {
    let restated = |row: Value| {
        let mut row = row;
        session::on_selection(&mut row, "selection");
        row
    };
    let ran = json!([{"program": "p", "outcome": "unknown", "cause": "stack-stop"}]);
    for status in ["unknown", "timeout"] {
        let row = restated(json!({
            "status": status,
            "reason": "work-budget",
            "executed": ran,
            "projections": [
                {"name": "a", "status": status},
                {"name": "b", "status": "survived"},
                {"name": "c", "status": "killed"},
            ],
        }));
        assert_eq!(row["status"], UNDECIDED_ON_SELECTION, "{row:#}");
        assert_eq!(row["selected_status"], status);
        assert_eq!(row["undecided_at"], "undecided at the selection floor");
        assert_eq!(row["reason"], "work-budget");
        assert_eq!(row["projections"][0]["status"], UNDECIDED_ON_SELECTION);
        assert_eq!(row["projections"][0]["selected_status"], status);
        assert_eq!(
            row["projections"][0]["undecided_at"],
            "undecided at the selection floor"
        );
        assert_eq!(row["projections"][1]["status"], NOT_KILLED_ON_SELECTION);
        assert_eq!(row["projections"][2]["status"], "killed");
        assert!(row["projections"][2].get("selected_status").is_none());
    }
    // A mutant-scope failure runs no program: its unknown is of the mutation, under a selection
    // or not.
    let row = restated(json!({
        "status": "unknown",
        "reason": "baseline-findings",
        "executed": [],
        "projections": [{"name": "a", "status": "unknown"}],
    }));
    assert_eq!(row["status"], "unknown");
    assert!(row.get("selected_status").is_none());
    assert_eq!(row["projections"][0]["status"], "unknown");
    let row = restated(json!({"status": "killed", "executed": ran}));
    assert_eq!(row["status"], "killed");
    // An empty O whose selected waived programs were judged and kill nothing keeps its reason;
    // only an empty O with nothing judged is `no-selected-comparable-program`.
    let row = restated(
        json!({"status": "survived", "reason": NO_SELECTED_COUNTING_PROGRAM,
        "executed": ran}),
    );
    assert_eq!(
        (&row["status"], &row["reason"]),
        (
            &json!(NOT_KILLED_ON_SELECTION),
            &json!(NO_SELECTED_COUNTING_PROGRAM)
        )
    );
    let row = restated(json!({"status": "error", "reason": "no-comparable-program",
        "executed": []}));
    assert_eq!(
        (&row["status"], &row["reason"]),
        (&json!(NOT_KILLED_ON_SELECTION), &json!(NO_SELECTED_PROGRAM))
    );
    // An unbounded run alone (no calibrated poll floor) states `undecided with no poll floor`.
    let mut unbounded = json!({"status": "timeout", "reason": "timeout", "executed": ran});
    session::on_selection(&mut unbounded, "unbounded");
    assert_eq!(unbounded["status"], UNDECIDED_ON_SELECTION);
    assert_eq!(unbounded["undecided_at"], "undecided with no poll floor");
}

#[test]
fn universal_candidate_rank_orders_all_six_tiers_even_when_global_and_is_hereditary() {
    let digest = Sha256Digest::parse(&"0".repeat(64)).unwrap();
    let make = |index: usize,
                id: &'static str,
                polls: Option<u64>,
                complete: bool,
                matches: &[(&str, u64)],
                applies: &[(&str, u64)],
                prods: &[&str]| Candidate {
        index,
        id,
        digest,
        run_sha256: Some("abc"),
        polls,
        complete,
        matches: matches.iter().map(|&(m, i)| (m.to_owned(), i)).collect(),
        matches_valid: true,
        applies: applies.iter().map(|&(m, i)| (m.to_owned(), i)).collect(),
        parsed_productions: prods.iter().map(|&s| s.to_owned()).collect(),
        has_ticket: false,
        open_horizon: false,
        tie_matched: Some(BTreeSet::new()),
        tie_matched_unmapped: false,
        definedness_trusted: Some(BTreeSet::new()),
        has_short_circuit_readings: false,
    };
    let candidates = vec![
        // Tier 5: unrelated, fast
        make(0, "p_rest_fast", Some(1), true, &[], &[], &[]),
        // Tier 4: sibling equation, slower
        make(1, "p_sib_slow", Some(50), true, &[("M", 2)], &[("M", 2)], &[]),
        // Tier 4: edited grammar production, faster
        make(2, "p_prod_fast", Some(5), true, &[], &[], &["deadbeef"]),
        // Tier 3: incomplete coverage
        make(3, "p_incomplete", Some(2), false, &[], &[], &[]),
        // Tier 2: matched edited sentence only (guard failed)
        make(4, "p_matched_slow", Some(20), true, &[("M", 1)], &[], &[]),
        make(5, "p_matched_fast", Some(4), true, &[("M", 1)], &[], &[]),
        // Tier 1: applied edited sentence
        make(6, "p_applied_slow", Some(30), true, &[("M", 1)], &[("M", 1)], &[]),
        make(7, "p_applied_fast", Some(3), true, &[("M", 1)], &[("M", 1)], &[]),
        // Tier 0: grammar reparse changed start term
        make(8, "p_start_tie", Some(3), true, &[], &[], &[]),
        // Tier 5: unrelated, missing polls (u64::MAX)
        make(9, "p_rest_none", None, true, &[], &[], &[]),
    ];
    let global_witness = EditWitness {
        global: true,
        matched: BTreeSet::new(),
        applied: BTreeSet::new(),
        condition_edited: BTreeSet::new(),
    };
    let target = EditTarget {
        edited_sentences: BTreeSet::from([("M".to_owned(), 1)]),
        sibling_sentences: BTreeSet::from([("M".to_owned(), 2)]),
        edited_productions: BTreeSet::from(["deadbeef".to_owned()]),
    };
    let mut starts = kink_campaign::MutantStarts::new();
    starts.insert(
        "p_start_tie".to_owned(),
        k_rust::kore::parser::parse_pattern("Lblinit{}()").unwrap(),
    );
    let all: Vec<usize> = (0..candidates.len()).collect();
    let ranked = rank_candidates(&all, &candidates, &global_witness, &target, &starts);
    let ids: Vec<&str> = ranked.iter().map(|&c| candidates[c].id).collect();
    assert_eq!(
        ids,
        vec![
            "p_start_tie",
            "p_applied_fast",
            "p_applied_slow",
            "p_matched_fast",
            "p_matched_slow",
            "p_incomplete",
            "p_prod_fast",
            "p_sib_slow",
            "p_rest_fast",
            "p_rest_none",
        ]
    );
    // Hereditary property: ranking any subset in full-O context preserves the exact relative order
    // of `ranked`, and `rank_candidate_refs_in_context` agrees identically.
    let subset = [0, 2, 4, 6, 8, 9];
    let sub_ranked =
        rank_candidates_in_context(&subset, &all, &candidates, &global_witness, &target, &starts);
    let restricted: Vec<usize> = ranked
        .iter()
        .copied()
        .filter(|c| subset.contains(c))
        .collect();
    assert_eq!(sub_ranked, restricted);
    let refs: Vec<&Candidate<'_>> = subset.iter().map(|&c| &candidates[c]).collect();
    assert_eq!(
        rank_candidate_refs_in_context(&refs, &candidates, &global_witness, &target, &starts),
        sub_ranked
            .iter()
            .map(|&c| candidates[c].id.to_owned())
            .collect::<Vec<_>>()
    );
}

#[test]
fn requires_edits_interleave_applied_and_refuted_rarer_bucket_first_consistently_across_subsets() {
    let digest = Sha256Digest::parse(&"0".repeat(64)).unwrap();
    let make = |index: usize,
                id: &'static str,
                polls: u64,
                matches: &[(&str, u64)],
                applies: &[(&str, u64)]| Candidate {
        index,
        id,
        digest,
        run_sha256: Some("abc"),
        polls: Some(polls),
        complete: true,
        matches: matches.iter().map(|&(m, i)| (m.to_owned(), i)).collect(),
        matches_valid: true,
        applies: applies.iter().map(|&(m, i)| (m.to_owned(), i)).collect(),
        parsed_productions: BTreeSet::new(),
        has_ticket: false,
        open_horizon: false,
        tie_matched: Some(BTreeSet::new()),
        tie_matched_unmapped: false,
        definedness_trusted: Some(BTreeSet::new()),
        has_short_circuit_readings: false,
    };
    // 4 applied programs, 2 refuted (matched \ applied) programs, 1 rest program.
    let candidates = vec![
        make(0, "a1", 10, &[("M", 1)], &[("M", 1)]),
        make(1, "a2", 20, &[("M", 1)], &[("M", 1)]),
        make(2, "a3", 30, &[("M", 1)], &[("M", 1)]),
        make(3, "a4", 40, &[("M", 1)], &[("M", 1)]),
        make(4, "r1", 15, &[("M", 1)], &[]),
        make(5, "r2", 25, &[("M", 1)], &[]),
        make(6, "rest", 1, &[], &[]),
    ];
    let target = EditTarget {
        edited_sentences: BTreeSet::from([("M".to_owned(), 1)]),
        sibling_sentences: BTreeSet::from([("M".to_owned(), 2)]),
        edited_productions: BTreeSet::new(),
    };
    let all: Vec<usize> = (0..candidates.len()).collect();
    let empty_starts = kink_campaign::MutantStarts::new();

    // 1. Condition edit (even with `global = true`, e.g. `owise`-touching guard edit or Tier-2
    //    flip): refuted (2) is rarer than applied (4), so refuted leads round-robin.
    let cond_witness = EditWitness {
        global: true,
        matched: BTreeSet::new(),
        applied: BTreeSet::new(),
        condition_edited: BTreeSet::from([("M".to_owned(), 1), ("M".to_owned(), 2)]),
    };
    let full = rank_candidates(&all, &candidates, &cond_witness, &target, &empty_starts);
    let full_ids: Vec<&str> = full.iter().map(|&c| candidates[c].id).collect();
    assert_eq!(full_ids, vec!["r1", "a1", "r2", "a2", "a3", "a4", "rest"]);

    // 2. Subset where applied has fewer remaining programs (1 applied `a3`, 2 refuted `r1, r2`):
    //    `rank_candidates_in_context` and `rank_candidate_refs_in_context` MUST keep full-O
    //    canonical relative order (`r1, r2, a3, rest`), NEVER flipping to `a3` first!
    let subset = [2, 4, 5, 6];
    let sub = rank_candidates_in_context(
        &subset,
        &all,
        &candidates,
        &cond_witness,
        &target,
        &empty_starts,
    );
    let sub_ids: Vec<&str> = sub.iter().map(|&c| candidates[c].id).collect();
    assert_eq!(sub_ids, vec!["r1", "r2", "a3", "rest"]);
    let sub_refs: Vec<&Candidate<'_>> = subset.iter().map(|&c| &candidates[c]).collect();
    assert_eq!(
        rank_candidate_refs_in_context(&sub_refs, &candidates, &cond_witness, &target, &empty_starts),
        vec!["r1", "r2", "a3", "rest"]
    );

    // 3. When applied (2) is rarer than refuted (3), applied leads round-robin.
    let mut more_refuted = candidates.clone();
    more_refuted.push(make(7, "r3", 35, &[("M", 1)], &[]));
    let order_applied_rarer = [0, 1, 4, 5, 7, 6];
    let ranked_ar = rank_candidates(
        &order_applied_rarer,
        &more_refuted,
        &cond_witness,
        &target,
        &empty_starts,
    );
    let ar_ids: Vec<&str> = ranked_ar.iter().map(|&c| more_refuted[c].id).collect();
    assert_eq!(ar_ids, vec!["a1", "r1", "a2", "r2", "r3", "rest"]);

    // 4. Pure deletion beside an `owise` sibling (`M:2`): only `M:2`'s induced guard changed, NOT
    //    `target.edited_sentences` (`M:1`). Must NOT interleave — `applied` comes strictly first.
    let delete_with_owise = EditWitness {
        global: true,
        matched: BTreeSet::new(),
        applied: BTreeSet::new(),
        condition_edited: BTreeSet::from([("M".to_owned(), 2)]),
    };
    let del_ranked = rank_candidates(&all, &candidates, &delete_with_owise, &target, &empty_starts);
    let del_ids: Vec<&str> = del_ranked.iter().map(|&c| candidates[c].id).collect();
    assert_eq!(del_ids, vec!["a1", "a2", "a3", "a4", "r1", "r2", "rest"]);
}

#[test]
fn try_killer_cli_parsing_and_conflict_rules() {
    let files = || crate::cli::CommandFiles {
        mutations: Some(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("Cargo.toml")),
        ..crate::cli::CommandFiles::default()
    };
    let parse = |args: &[&str]| {
        let owned = args.iter().map(|s| (*s).to_owned()).collect::<Vec<_>>();
        crate::cli::FlowCommand::parse("run", files(), &owned)
    };
    // Bare `--try PROG` works with exactly one `--only ID`.
    assert!(parse(&["--only", "m1", "--try", "p2"]).is_ok());
    // Bare `--try PROG` without `--only` or with multiple `--only` is refused.
    assert!(parse(&["--try", "p2"]).unwrap_err().contains("--only"));
    assert!(
        parse(&["--only", "m1", "--only", "m2", "--try", "p2"])
            .unwrap_err()
            .contains("--only")
    );
    // Explicit `MUT=PROG` is repeatable across distinct mutations.
    assert!(parse(&["--try", "m1=p1", "--try", "m2=p2"]).is_ok());
    // Duplicate mutation in `--try` is refused.
    assert!(
        parse(&["--try", "m1=p1", "--try", "m1=p2"])
            .unwrap_err()
            .contains("more than once")
    );
    // Empty halves are refused.
    assert!(parse(&["--try", "=p1"]).is_err());
    assert!(parse(&["--try", "m1="]).is_err());
    // Refused with `--locked`, `--verify`, `--baselines-only`, `--from`, `--program`.
    assert!(parse(&["--try", "m1=p1", "--lock", "k.lock", "--locked"]).is_err());
    assert!(parse(&["--try", "m1=p1", "--verify"]).is_err());
    assert!(parse(&["--try", "m1=p1", "--baselines-only"]).is_err());
    assert!(parse(&["--try", "m1=p1", "--from", "doc.json", "--lock", "k.lock"]).is_err());
    assert!(parse(&["--try", "m1=p1", "--full", "--program", "p1"]).is_err());
}

#[test]
fn candidates_cli_parsing_and_conflict_rules() {
    let directory =
        std::env::temp_dir().join(format!("kink-flow-candidates-cli-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let write = |name: &str, text: &str| {
        let path = directory.join(name);
        std::fs::write(&path, text).unwrap();
        path.display().to_string()
    };
    let good = write(
        "good.toml",
        "[[mutation]]\nid = \"m1\"\ncandidates = [\"p1\", \"p2\"]\nwhy = \"fires the rule\"\n\n\
         [[mutation]]\nid = \"m2\"\ncandidates = []\nequivalent = \"no program reaches it\"\n\
         missing = { start = \"s\", rule = \"r\", end = \"e\" }\n",
    );
    let files = || crate::cli::CommandFiles {
        mutations: Some(PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("Cargo.toml")),
        ..crate::cli::CommandFiles::default()
    };
    let parse = |args: &[&str]| {
        let owned = args.iter().map(|s| (*s).to_owned()).collect::<Vec<_>>();
        crate::cli::FlowCommand::parse("run", files(), &owned)
    };
    let options = |args: &[&str]| match parse(args) {
        Ok(crate::cli::FlowCommand::Run { options, .. }) => options,
        other => panic!("{args:?}: {other:?}"),
    };
    // The list's ids are the run's mutations, the union of its lists the selection.
    let parsed = options(&["--full", "--candidates", &good, "--no-sweep"]);
    assert_eq!(parsed.only, ["m1", "m2"]);
    assert!(parsed.selects_programs());
    let listed = parsed.candidates.as_ref().unwrap();
    assert_eq!(listed.rows["m1"], ["p1", "p2"]);
    assert!(listed.rows["m2"].is_empty());
    assert_eq!(listed.programs(), ["p1", "p2"]);
    // `--poll-floor` takes a candidate list as it takes a selection.
    assert!(
        parse(&[
            "--full",
            "--candidates",
            &good,
            "--no-sweep",
            "--poll-floor",
            "corpus"
        ])
        .is_ok()
    );
    // Each of --full and --no-sweep is required, and --no-sweep alone is refused.
    assert!(
        parse(&["--candidates", &good, "--no-sweep"])
            .unwrap_err()
            .contains("--full")
    );
    assert!(
        parse(&["--full", "--candidates", &good])
            .unwrap_err()
            .contains("--no-sweep")
    );
    assert!(
        parse(&["--full", "--no-sweep"])
            .unwrap_err()
            .contains("--candidates")
    );
    // Refused beside every other choice of mutations, programs or killers.
    for extra in [
        &["--only", "m1"][..],
        &["--program", "p1"],
        &["--programs-from", "summary.json"],
        &["--try", "m1=p1"],
        &["--lock", "k.lock", "--locked"],
        &["--verify"],
    ] {
        let mut args = vec!["--full", "--candidates", good.as_str(), "--no-sweep"];
        args.extend_from_slice(extra);
        assert!(
            parse(&args).unwrap_err().contains("--candidates"),
            "{extra:?}"
        );
    }
    // A malformed list refuses the run, naming the file.
    for (name, text, says) in [
        ("none.toml", "", "lists no mutation"),
        (
            "key.toml",
            "[[mutation]]\nid = \"m1\"\ncandidates = []\nkiller = \"p\"\n",
            "`killer`",
        ),
        (
            "twice.toml",
            "[[mutation]]\nid = \"m1\"\ncandidates = []\n[[mutation]]\nid = \"m1\"\ncandidates = []\n",
            "twice",
        ),
        (
            "program.toml",
            "[[mutation]]\nid = \"m1\"\ncandidates = [\"p\", \"p\"]\n",
            "twice",
        ),
        ("bare.toml", "[[mutation]]\nid = \"m1\"\n", "`candidates`"),
        (
            "missing.toml",
            "[[mutation]]\nid = \"m1\"\ncandidates = []\nmissing = { killer = \"p\" }\n",
            "`killer`",
        ),
    ] {
        let path = write(name, text);
        let error = parse(&["--full", "--candidates", &path, "--no-sweep"]).unwrap_err();
        assert!(
            error.contains(&path) && error.contains(says),
            "{name}: {error}"
        );
    }
    std::fs::remove_dir_all(&directory).ok();
}

#[test]
fn infrastructure_detail_surfaces_on_executed_entries_and_mutant_scope_failures() {
    use kink_campaign::{
        CallRecording, ExecutionFailureKind, MutantId, MutantPlan, MutantReport, MutantRun,
        MutantScopeFailure, MutantStatus, RunNotes, SideRun, TestEvidence, TestPlan, TestRun,
    };
    use kink_patch::Withdrawal;

    let evidence = |id: &str, detail: Option<&str>| TestEvidence {
        test_id: id.into(),
        run: SideRun::Failed(ExecutionFailureKind::Infrastructure),
        notes: RunNotes {
            infrastructure_detail: detail.map(str::to_owned),
            ..RunNotes::default()
        },
        ends: BTreeSet::new(),
        undefined_steps: false,
        one_sided_ends: BTreeSet::new(),
        stop_ends: BTreeSet::new(),
        end_readings: BTreeMap::new(),
        payloads: BTreeMap::new(),
    };

    let live = LiveCall {
        mutant: MutantRun {
            same_as: None,
            operator: "edit".into(),
            written_sentences: Vec::new(),
            plan: MutantPlan {
                selection: None,
                mutant_id: MutantId(0),
                tests: vec![
                    TestPlan {
                        test_id: "with_detail".into(),
                        run: TestRun::Failed(ExecutionFailureKind::Infrastructure),
                    },
                    TestPlan {
                        test_id: "without_detail".into(),
                        run: TestRun::Failed(ExecutionFailureKind::Infrastructure),
                    },
                    TestPlan {
                        test_id: "blank_detail".into(),
                        run: TestRun::Failed(ExecutionFailureKind::Infrastructure),
                    },
                ],
                mutant_failure: None,
                claims: Withdrawal::default(),
                inconsistent_pairs: Vec::new(),
            },
            report: MutantReport {
                mutant_id: MutantId(0),
                status: MutantStatus::Error,
                executed_test_ids: vec![
                    "with_detail".into(),
                    "without_detail".into(),
                    "blank_detail".into(),
                ],
                killing_test_ids: Vec::new(),
                skipped_test_ids: Vec::new(),
                claims: Withdrawal::default(),
                inconsistent_pairs: Vec::new(),
            },
            evidence: vec![
                evidence(
                    "with_detail",
                    Some("backend error: short-circuit judgement failed"),
                ),
                evidence("without_detail", None),
                evidence("blank_detail", Some("   ")),
            ],
            infrastructure_detail: None,
        },
        order: vec![0, 1, 2],
        witness: None,
        baseline: Vec::new(),
        recording: CallRecording::default(),
        edited: BTreeSet::new(),
        differences: BTreeMap::new(),
    };

    let entries = executed_entries(
        &live,
        &EndReader::with_symbols(&[], &[], ["", "", ""], ["", "", ""]),
        &["exit-stop", "whole-term"],
        Budget::default(),
        None,
    );
    assert_eq!(entries.len(), 3);
    assert_eq!(
        entries[0]["cause"],
        "the backend failed during the mutant's run: backend error: short-circuit judgement failed"
    );
    assert_eq!(
        entries[1]["cause"],
        "the backend failed during the mutant's run"
    );
    assert_eq!(
        entries[2]["cause"],
        "the backend failed during the mutant's run"
    );

    // Per-test Infrastructure failure remains uncacheable regardless of detail.
    assert_eq!(
        crate::outcomes::cacheable(
            &TestRun::Failed(ExecutionFailureKind::Infrastructure),
            Some(&live.mutant.evidence[0].notes),
        ),
        None
    );

    // Mutant-scope infrastructure detail helper extracts trimmed detail only on Infrastructure,
    // and `record_row_infrastructure_detail` records it on a row without clobbering existing detail.
    let mut scope_run = live.mutant.clone();
    scope_run.plan.mutant_failure = Some(MutantScopeFailure::Infrastructure);
    scope_run.infrastructure_detail = Some("  building backend: boom  ".into());
    assert_eq!(
        super::kill::infrastructure_detail(&scope_run),
        Some("building backend: boom")
    );
    let mut row = serde_json::Map::new();
    super::kill::record_row_infrastructure_detail(&mut row, &scope_run);
    assert_eq!(row["detail"], "building backend: boom");
    scope_run.infrastructure_detail = Some("later detail".into());
    super::kill::record_row_infrastructure_detail(&mut row, &scope_run);
    assert_eq!(row["detail"], "building backend: boom");
    scope_run.plan.mutant_failure = Some(MutantScopeFailure::Rejected);
    assert_eq!(super::kill::infrastructure_detail(&scope_run), None);

    // Secondary projection failure reason appends underlying Infrastructure detail.
    assert_eq!(
        super::projections::failed_projection_reason(
            ExecutionFailureKind::Infrastructure,
            Some(&live.mutant.evidence[0]),
        ),
        "the mutant's run failed (`infrastructure`): backend error: short-circuit judgement failed"
    );
    assert_eq!(
        super::projections::failed_projection_reason(
            ExecutionFailureKind::Infrastructure,
            Some(&live.mutant.evidence[1]),
        ),
        "the mutant's run failed (`infrastructure`)"
    );
    assert_eq!(
        super::projections::failed_projection_reason(
            ExecutionFailureKind::TimeLimit,
            Some(&live.mutant.evidence[0]),
        ),
        "the mutant's run failed (`time-limit`)"
    );
}

#[test]
fn pruned_entry_schema_and_fail_closed_candidate_decoding() {
    // 1. `pruned_entry` slot map matches `report::slots_value` (no null difference/cause fields).
    let entry = super::entries::pruned_entry("p1", &["exit-stop", "whole-term"]);
    assert_eq!(entry["pruned"], json!(true));
    assert_eq!(entry["outcome"], json!("agree"));
    assert_eq!(
        entry["slots"],
        json!({
            "exit-stop": { "outcome": "agree" },
            "whole-term": { "outcome": "agree" },
        })
    );

    // 2. Malformed `coverage.sentences` or non-string `definedness_trusted` fail closed in `comparable`.
    // Each coverage is sealed as a live run writes it (`results::prune_seal`, C6), so each case
    // fails closed for its own reason; the seal's own cases follow the first.
    let make_unsealed_row = |coverage: Value| {
        let digest = Sha256Digest::parse(&"1".repeat(64)).unwrap();
        crate::results::ProgramRow {
            row: json!({
                "id": "p1",
                "class": "comparable",
                "expectation": { "verdict": "holds" },
                "ends": [{ "class": "normal" }],
            }),
            record: Some(json!({
                "class": "comparable",
                "run_sha256": "abc",
                "polls": 10,
                "parsed_productions": [],
                "coverage": coverage,
            })),
            digest: Some(digest),
            inputs: None,
            test: None,
            live: None,
            failed: false,
            clock_stopped: false,
        }
    };
    let make_row = |mut coverage: Value| {
        if let Some(seal) = crate::results::prune_seal(&coverage) {
            coverage["prune_seal"] = json!(seal);
        }
        make_unsealed_row(coverage)
    };
    let plan = kink_campaign::PrunePlan::Eligible {
        dirty_sentences: BTreeSet::new(),
        withdrawn_symbols: BTreeSet::new(),
    };
    let valid = make_row(json!({
        "complete": true,
        "sentences": [{"module": "M", "index": 1}],
        "applied_sentences": [],
        "tie_matched": [],
        "tie_matched_unmapped": false,
        "definedness_trusted": ["Lblf"],
        "has_short_circuit_readings": false,
    }));
    assert!(
        super::comparable(0, "p1", &valid)
            .unwrap()
            .pruned_by(&plan),
        "well-formed complete candidate should be prunable"
    );
    let well_formed = json!({
        "complete": true,
        "sentences": [{"module": "M", "index": 1}],
        "applied_sentences": [],
        "tie_matched": [],
        "tie_matched_unmapped": false,
        "definedness_trusted": ["Lblf"],
        "has_short_circuit_readings": false,
    });
    assert!(
        !super::comparable(0, "p1", &make_unsealed_row(well_formed.clone()))
            .unwrap()
            .pruned_by(&plan),
        "an unsealed coverage must fail closed"
    );
    let mut resealed = well_formed;
    resealed["prune_seal"] = json!("0".repeat(64));
    assert!(
        !super::comparable(0, "p1", &make_unsealed_row(resealed))
            .unwrap()
            .pruned_by(&plan),
        "a coverage whose seal is not the seal of its members must fail closed"
    );
    let with_sc = make_row(json!({
        "complete": true,
        "sentences": [{"module": "M", "index": 1}],
        "applied_sentences": [],
        "tie_matched": [],
        "tie_matched_unmapped": false,
        "definedness_trusted": ["Lblf"],
        "has_short_circuit_readings": true,
    }));
    assert!(
        !super::comparable(0, "p1", &with_sc)
            .unwrap()
            .pruned_by(&plan),
        "short_circuit_readings present must fail closed"
    );
    let missing_sc = make_row(json!({
        "complete": true,
        "sentences": [{"module": "M", "index": 1}],
        "applied_sentences": [],
        "tie_matched": [],
        "tie_matched_unmapped": false,
        "definedness_trusted": ["Lblf"],
    }));
    assert!(
        !super::comparable(0, "p1", &missing_sc)
            .unwrap()
            .pruned_by(&plan),
        "missing has_short_circuit_readings must fail closed"
    );
    let bad_sentences = make_row(json!({
        "complete": true,
        "sentences": [{"module": "M", "index": "not-a-number"}],
        "applied_sentences": [],
        "tie_matched": [],
        "tie_matched_unmapped": false,
        "definedness_trusted": [],
        "has_short_circuit_readings": false,
    }));
    assert!(
        !super::comparable(0, "p1", &bad_sentences)
            .unwrap()
            .pruned_by(&plan),
        "malformed coverage.sentences must fail closed"
    );
    let bad_trusted = make_row(json!({
        "complete": true,
        "sentences": [],
        "applied_sentences": [],
        "tie_matched": [],
        "tie_matched_unmapped": false,
        "definedness_trusted": [123],
        "has_short_circuit_readings": false,
    }));
    assert!(
        !super::comparable(0, "p1", &bad_trusted)
            .unwrap()
            .pruned_by(&plan),
        "non-string definedness_trusted must fail closed"
    );
}

#[test]
fn assemble_infrastructure_failure_drops_cached_records() {
    let cached_agree = vec![(
        "seven".to_owned(),
        TestRun::Compared(vec![OracleOutcome::Agree, OracleOutcome::Agree]),
    )];
    let cached_kill = vec![(
        "sum".to_owned(),
        TestRun::Compared(vec![OracleOutcome::Distinguish, OracleOutcome::Agree]),
    )];
    let live_order = vec!["sum".to_owned()];
    let make_plan = |failure| MutantPlan {
        selection: None,
        mutant_id: MutantId(0),
        tests: Vec::new(),
        mutant_failure: Some(failure),
        claims: Withdrawal::default(),
        inconsistent_pairs: Vec::new(),
    };

    // Infrastructure next to cached agreements (FirstKill) or cached kills (Full) drops the
    // cached records and reports `Error` cleanly rather than failing with `outcome-conflict`.
    let infra_plan = make_plan(MutantScopeFailure::Infrastructure);
    for (cached, schedule) in [
        (&cached_agree, ScheduleMode::FirstKill),
        (&cached_kill, ScheduleMode::Full),
    ] {
        let report = super::calls::assemble_plan_report(
            cached,
            &[],
            Some((&live_order, &infra_plan)),
            2,
            schedule,
        )
        .expect("infrastructure failure must drop cached records without conflict");
        assert_eq!(report.status, MutantStatus::Error);
    }

    // Deterministic mutant-scope refusals (`EquivalentCompilation`, `Rejected`) next to cached
    // records must still fail assembly (`outcome-conflict`).
    for failure in [
        MutantScopeFailure::EquivalentCompilation,
        MutantScopeFailure::Rejected,
    ] {
        let plan = make_plan(failure);
        assert!(
            super::calls::assemble_plan_report(
                &cached_agree,
                &[],
                Some((&live_order, &plan)),
                2,
                ScheduleMode::FirstKill,
            )
            .is_err(),
            "{failure:?} next to cached agreements must conflict"
        );
        assert!(
            super::calls::assemble_plan_report(
                &cached_kill,
                &[],
                Some((&live_order, &plan)),
                2,
                ScheduleMode::Full,
            )
            .is_err(),
            "{failure:?} next to cached kill must conflict"
        );
    }
}
