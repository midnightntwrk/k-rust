//! Tier 1, the kill decision, the verdict row and its witnesses.

use super::*;

/// What tier 1 decides for a mutation with no call ([`tier1_decision`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Tier1 {
    /// No program is in O: the row is the corpus error `no-comparable-program`.
    Empty,
    /// The records decide: the killer (a candidate) when the status is killed, and the records
    /// the row reads (candidates, in the order the row lists them).
    Decided {
        killer: Option<usize>,
        read: Vec<usize>,
    },
    /// The mutant runs live. `records` is false for the no-witness fallback: the canonical killer
    /// needs C and no compiled edit is stored, so the row runs as if no record were valid.
    Call { records: bool },
}

impl Tier1 {
    pub(super) const fn decides(&self) -> bool {
        !matches!(self, Self::Call { .. })
    }
}

/// What tier 1 decides, with no call, for a mutation whose comparable programs are `order` (O, in
/// corpus order), whose valid tier-1 records are `records` (of programs of O), whose search order
/// C is `search` when the outcome file keeps the compiled edit, and whose lock names the program
/// `recorded` of O (README, "The corpus record").
///
/// Under [`ScheduleMode::FirstKill`]: an empty O decides; a recorded killer with a valid `killed`
/// record decides, as the killer; a recorded killer with no valid record does not (it must run);
/// otherwise (no recorded killer in O, or one whose record is not a kill) the canonical killer,
/// the first killing program in C, must be decided by the records alone: with no cached kill when
/// every program of O has a record (the fold), and with cached kills when C is known and every
/// program before the first cached kill in C has a record (that kill is the killer; the row reads
/// that prefix and the kill), or when every program has a record and exactly one is a kill (C
/// does not matter). Every program cached with several kills and no stored C is the no-witness
/// fallback.
///
/// Under [`ScheduleMode::Full`] the records decide only when every program of O has one: a
/// `killed` record does not decide a full row, which needs every cell. Its killer is the recorded
/// one when it is among the kills, else the only kill, else the first kill in C; several kills
/// with no stored C and no recorded killer among them is the no-witness fallback.
pub(super) fn tier1_decision(
    order: &[usize],
    records: &[(usize, OutcomeRecord)],
    search: Option<&[usize]>,
    preferred: &[usize],
    schedule: ScheduleMode,
) -> Tier1 {
    kill_decision(
        order,
        |program| records.iter().any(|(c, _)| *c == program),
        |program| {
            records
                .iter()
                .any(|(c, record)| *c == program && record.outcome == CachedOutcome::Killed)
        },
        search,
        preferred,
        schedule,
    )
}

/// [`tier1_decision`] over any judged facts: `has(c)` says whether program `c` of `order` has a
/// verdict, `killed(c)` whether that verdict is a kill. `preferred` is an ordered list of
/// preferred killers (e.g. `[try_hint?, recorded_killer?]`) checked in order before falling back
/// to the canonical search order `search`. Tier 1 asks it of the valid records; the search under
/// a projection ([`Search::project_row`]) of the programs judged under it.
pub(super) fn kill_decision(
    order: &[usize],
    has: impl Fn(usize) -> bool,
    killed: impl Fn(usize) -> bool,
    search: Option<&[usize]>,
    preferred: &[usize],
    schedule: ScheduleMode,
) -> Tier1 {
    if order.is_empty() {
        return Tier1::Empty;
    }
    let every = order.iter().all(|&program| has(program));
    let kills = order
        .iter()
        .copied()
        .filter(|&program| killed(program))
        .collect::<Vec<_>>();
    let cached = || {
        order
            .iter()
            .copied()
            .filter(|&program| has(program))
            .collect::<Vec<_>>()
    };
    let mut active = Vec::with_capacity(preferred.len());
    for &k in preferred {
        if order.contains(&k) && !active.contains(&k) {
            active.push(k);
        }
    }
    if schedule == ScheduleMode::Full {
        if !every {
            return Tier1::Call { records: true };
        }
        let killer = if kills.is_empty() {
            None
        } else if let Some(k) = active.iter().copied().find(|k| kills.contains(k)) {
            Some(k)
        } else if let [only] = kills[..] {
            Some(only)
        } else if let Some(search) = search {
            search.iter().copied().find(|c| kills.contains(c))
        } else {
            return Tier1::Call { records: false };
        };
        return Tier1::Decided {
            killer,
            read: cached(),
        };
    }
    let mut non_killing_preferred = Vec::new();
    for &k in &active {
        if killed(k) {
            let mut read = non_killing_preferred;
            read.push(k);
            return Tier1::Decided {
                killer: Some(k),
                read,
            };
        }
        if !has(k) {
            return Tier1::Call { records: true };
        }
        non_killing_preferred.push(k);
    }
    if kills.is_empty() {
        return if every {
            Tier1::Decided {
                killer: None,
                read: cached(),
            }
        } else {
            Tier1::Call { records: true }
        };
    }
    // Every preferred killer's record, not a kill, is part of what decides: the row reads it too.
    let with_preferred = |mut read: Vec<usize>| {
        for &k in &non_killing_preferred {
            if !read.contains(&k) {
                read.push(k);
            }
        }
        read
    };
    match search {
        Some(search) => {
            let first = search
                .iter()
                .position(|c| kills.contains(c))
                .expect("C orders every program of O");
            if search[..first].iter().all(|&program| has(program)) {
                Tier1::Decided {
                    killer: Some(search[first]),
                    read: with_preferred(search[..=first].to_vec()),
                }
            } else {
                Tier1::Call { records: true }
            }
        }
        None if every && kills.len() == 1 => Tier1::Decided {
            killer: Some(kills[0]),
            read: cached(),
        },
        None if every => Tier1::Call { records: false },
        None => Tier1::Call { records: true },
    }
}

/// What `run` knows of a mutation's resolution (re-pin L1-4).
pub(super) enum Resolution {
    /// Resolved in this command.
    Live(Result<ResolvedMutation, InvalidMutation>),
    /// Not resolved: the resolution memo's facts of a mutation tier 1 decides with no call.
    Memo(Facts),
    /// Not resolved, and no facts read: a mutation `run --only` does not select, which it
    /// resolves only if a cell of it is asked.
    Unresolved,
}

impl Resolution {
    /// The rules the mutation edits; none when it does not resolve, or when a front end refused it
    /// (whose targets the run's `untargeted_rules` takes from a resolution of its own); `None`
    /// when it was not resolved ([`Self::Unresolved`]), whose rules are not known.
    pub(super) fn rules(&self) -> Option<&[EditedRule]> {
        match self {
            Self::Live(Ok(resolved)) => Some(&resolved.rules),
            Self::Live(Err(_)) => Some(&[]),
            Self::Memo(facts) => Some(&facts.rules),
            Self::Unresolved => None,
        }
    }
}

/// The row of a mutation whose resolution memo record differs from its live resolution in `run
/// --verify` (re-pin L1-4): status `error`, reason `resolution-mismatch`, whatever the live row
/// said; the record and the live facts are in the top-level `mismatches`.
pub(super) fn resolution_mismatch(mut row: Value) -> Value {
    row["status"] = json!("error");
    row["reason"] = json!("resolution-mismatch");
    row["detail"] = json!(
        "the resolution memo's record of this mutation differs from its live resolution \
         (top-level mismatches); delete the cache's memo/ directory and report it"
    );
    row["action"] = json!(action("error", Some("resolution-mismatch")));
    row
}

/// The status and reason of a mutation whose row's `weakening` ([`weakening_value`]) is not null:
/// `equivalent` with [`VALID_CONDITION_REASON`] when every edited sentence keeps its axiom (kind
/// `valid-condition`), since the mutant then has exactly the specification's models;
/// [`UNKILLABLE`] with [`WEAKENING_REASON`] otherwise.
pub(crate) fn weakening_status(weakening: &Value) -> (&'static str, &'static str) {
    let kept = weakening.as_array().is_some_and(|sentences| {
        !sentences.is_empty()
            && sentences
                .iter()
                .all(|sentence| sentence["kind"] == WEAKENING_VALID_CONDITION)
    });
    if kept {
        ("equivalent", VALID_CONDITION_REASON)
    } else {
        (UNKILLABLE, WEAKENING_REASON)
    }
}

/// The `kind` of a sentence a weakening patch replaces by itself with conditions that hold
/// everywhere (kink-patch `WeakeningKind::ValidCondition`).
const WEAKENING_VALID_CONDITION: &str = "valid-condition";

/// The row's `weakening`: null, or for each sentence a weakening patch edits `{module, index,
/// label, head, kind}`, `label` the baseline sentence's (null without one), `head` the K label of
/// the function (null for a lemma), `kind` `deleted`, `narrowed` or `valid-condition` (the same
/// axiom: its `requires` adds only conjuncts that hold under every valuation of their variables;
/// kink27 R5-WEAKENING).
pub(crate) fn weakening_value(
    baseline: &kink_patch::Baseline,
    weakening: Option<&Weakening>,
) -> Value {
    weakening.map_or(Value::Null, |weakening| {
        Value::Array(
            weakening
                .equations
                .iter()
                .map(|weakened| {
                    json!({
                        "module": weakened.at.module,
                        "index": weakened.at.index,
                        "label": baseline
                            .sentence(&weakened.at)
                            .and_then(|sentence| sentence.attributes().string(AttributeKey::Label)),
                        "head": weakened.head,
                        "kind": match weakened.kind {
                            WeakeningKind::Deleted => "deleted",
                            WeakeningKind::Narrowed => "narrowed",
                            WeakeningKind::ValidCondition => WEAKENING_VALID_CONDITION,
                        },
                    })
                })
                .collect(),
        )
    })
}

/// The row of a mutation that does not resolve (or whose patch kink-patch refuses), or whose
/// patch the host refused the stack to encode (status `error`;
/// [`crate::mutation::InvalidReason::status`]).
pub(super) fn invalid(
    mut row: Map<String, Value>,
    invalid: InvalidMutation,
    digest: Value,
) -> Value {
    row.insert("digest".into(), digest);
    row.insert("status".into(), json!(invalid.reason.status()));
    row.insert("reason".into(), json!(invalid.reason.as_str()));
    row.insert("edit".into(), json!(invalid.edit));
    row.insert("detail".into(), json!(invalid.detail));
    row.insert("rules".into(), Value::Null);
    finish(row, None, None, RowCalls::default(), Vec::new())
}

/// Fills the row's `removed_claims` from the deciding call's plan (re-pin R0-tail, R0c-fix-4
/// review minor 2), as `inconsistent_pairs` is filled from its report. The runner records there
/// the claims the mutant ran without and those that refuse it, among them each compiled equation
/// the source reading does not explain (`unsupported`, key `unread-equation`), which the row's own
/// reading before the call (`ClaimSupport::withdraw`) cannot know. Otherwise both readings come
/// from the same withdrawal of the same patch. A plan that records no claim (a refusal before
/// claim removal, such as `equivalent-compilation`) leaves the row's own reading.
pub(super) fn verdict_claims(
    row: &mut Map<String, Value>,
    claims: &Withdrawal,
    value: impl FnOnce(&Withdrawal) -> Value,
) {
    if *claims != Withdrawal::default() {
        row.insert("removed_claims".into(), value(claims));
    }
}

/// `row` with the members a search's rows carry (`facts`), for a grammar row decided with no
/// call ([`Search::decided_grammar_row`]).
pub(super) fn with_grammar_facts(row: &mut Map<String, Value>, facts: Facts) {
    row.insert("typing_diagnostics".into(), facts.typing_diagnostics);
    row.insert(
        "identity".into(),
        json!(facts.identity.map(|identity| identity.to_string())),
    );
    row.insert("removed_claims".into(), facts.removed_claims);
    row.insert("inconsistent_pairs".into(), json!([]));
    row.insert("weakening".into(), facts.weakening);
}

/// The row of a verdict: the report's status, the killer (the search's choice: the recorded
/// killer while it kills, else the first killing program in C), the killer's source, the deciding
/// call's mutant-scope failure as the reason, and under `Full` `killed_by`
/// ([`Search::killed_by`]).
#[allow(clippy::too_many_arguments)]
pub(super) fn verdict_row(
    mut row: Map<String, Value>,
    report: &MutantReport,
    killed_by: Option<Vec<String>>,
    killer: Option<String>,
    reason: Option<String>,
    source: Option<&str>,
    calls: RowCalls,
    executed: Vec<Value>,
) -> Value {
    row.insert("status".into(), json!(status_name(report.status)));
    row.insert("reason".into(), json!(reason));
    row.insert(
        "inconsistent_pairs".into(),
        json!(
            report
                .inconsistent_pairs
                .iter()
                .map(kink_native::consistency::UnjoinedEquations::value)
                .collect::<Vec<_>>()
        ),
    );
    let killer = killer.filter(|_| report.status == MutantStatus::Killed);
    if let Some(killers) = killed_by {
        row.insert("killed_by".into(), json!(killers));
    }
    if killer.is_some() {
        row.insert("rules".into(), Value::Null);
    }
    let source = killer.as_ref().and(source);
    finish(row, killer, source, calls, executed)
}

/// The reason of an `unknown` status when a live test of the mutation was excluded
/// (kink-native `exclusion`: the run is no evidence, for example `implementation-chosen-hook`):
/// the first such exclusion in run order.
pub(super) fn exclusion_reason<'r>(
    report: &MutantReport,
    runs: impl IntoIterator<Item = &'r MutantRun>,
) -> Option<String> {
    if report.status != MutantStatus::Unknown {
        return None;
    }
    runs.into_iter()
        .flat_map(|run| &run.plan.tests)
        .find_map(|test| match test.run {
            TestRun::Failed(kind) => kind
                .exclusion()
                .map(|exclusion| exclusion.name().to_owned()),
            TestRun::Compared(_) | TestRun::SkippedAfterKill => None,
        })
}

/// Why a program left a mutant undecided, as a row's reason is folded from it ([`open_reason`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Undecided {
    /// The ends of the mutant's run hold open applications of edited functions
    /// (`report::open_application_cause`; `OutcomeRecord::open_application`).
    Open,
    /// The work budget cut the mutant's run (FB45-KINK: its last leaf is `poll-bound`;
    /// `RunNotes::poll_bound`, `OutcomeRecord::polls.cut`).
    Cut,
    /// The pair differs only at a ticket, an end the flow declares incomplete (a8's ruling,
    /// 2026-12-01: a ticket answer is never a kill): a side ends at a ticket the other does not
    /// end in (kink-campaign `CrossCause::Ticket`), or both end at one ticket
    /// (`CrossCause::SameTicket`) and no other cause left the pair undecided
    /// (`OutcomeRecord::ticket`).
    Ticket,
    /// Any other reason (a failed run among them).
    Other,
}

/// Each program a live call left undecided (some slot neither `agree` nor `distinguish`, or a
/// failed run), by id, with why ([`Undecided`]): open applications of edited functions at the
/// ends of the mutant's run (`report::open_application_cause`), the work budget's cut, or another
/// reason, a failed run's among them. What an `unknown` record of the call keeps
/// (`OutcomeRecord::open_application`; the cut is the record's `polls`), and what the row's
/// reason is folded from ([`open_reason`]).
pub(super) fn entry_opens(live: &LiveCall) -> BTreeMap<String, Undecided> {
    let mutant = &live.mutant;
    mutant
        .plan
        .tests
        .iter()
        .filter_map(|test| {
            let evidence = mutant
                .evidence
                .iter()
                .find(|evidence| evidence.test_id == test.test_id);
            let open = match &test.run {
                TestRun::SkippedAfterKill => return None,
                TestRun::Failed(_) => Undecided::Other,
                TestRun::Compared(outcomes) => {
                    if outcomes.contains(&OracleOutcome::Distinguish)
                        || outcomes
                            .iter()
                            .all(|outcome| *outcome == OracleOutcome::Agree)
                    {
                        return None;
                    }
                    let ticket = evidence.map_or(AtTicket::None, |evidence| {
                        at_ticket(&evidence.notes)
                    });
                    if ticket == AtTicket::Differs {
                        // The ticket alone makes the pair unknown, whatever else cut it.
                        Undecided::Ticket
                    } else if open_application_cause(
                        &test.run,
                        evidence,
                        live.recording
                            .mutant_run(mutant.plan.mutant_id, &test.test_id)
                            .map(|run| &run.census),
                        &live.edited,
                    ) {
                        Undecided::Open
                    } else if evidence.is_some_and(|evidence| evidence.notes.poll_bound) {
                        Undecided::Cut
                    } else if ticket == AtTicket::Same {
                        Undecided::Ticket
                    } else {
                        Undecided::Other
                    }
                }
            };
            Some((test.test_id.clone(), open))
        })
        .collect()
}

/// How the ticket rule (a8's ruling, 2026-12-01) reads a pair's mutant evidence `notes`
/// ([`entry_opens`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum AtTicket {
    /// No side ends at a ticket, or the pair is at one ticket beside another cause.
    None,
    /// A side ends at a ticket the other does not end in (`CrossCause::Ticket`): the pair is
    /// compared on no slot.
    Differs,
    /// Both sides end at one ticket (`CrossCause::SameTicket`), and no other cross-definition
    /// cause is recorded: a pair that came out undecided differs beside the ticket.
    Same,
}

fn at_ticket(notes: &kink_campaign::RunNotes) -> AtTicket {
    use kink_campaign::CrossCause;
    let mut at = AtTicket::None;
    for refusal in &notes.across {
        match refusal.cause {
            CrossCause::Ticket(_) => return AtTicket::Differs,
            CrossCause::SameTicket(_) => at = AtTicket::Same,
            // A mutant's ticket on a program that owes a value is compared as any pair (a8's
            // ruling Q30): no ticket undecides it.
            CrossCause::OwedTicket(_) => {}
            _ => return AtTicket::None,
        }
    }
    at
}

/// The undecided programs of cached records, by id, as [`entry_opens`] gives them for a live
/// call: each `unknown` record's `ticket`, else its `open_application`, else its run's cut by the
/// work budget.
pub(super) fn cached_opens<'c>(
    records: &[(usize, OutcomeRecord)],
    id: impl Fn(usize) -> &'c str,
) -> BTreeMap<String, Undecided> {
    records
        .iter()
        .filter(|(_, record)| record.outcome == CachedOutcome::Unknown)
        .map(|(c, record)| {
            let undecided = if record.ticket {
                Undecided::Ticket
            } else if record.open_application {
                Undecided::Open
            } else if record.polls.cut {
                Undecided::Cut
            } else {
                Undecided::Other
            };
            (id(*c).to_owned(), undecided)
        })
        .collect()
}

/// The reason of an `unknown` row every undecided program of which, live or cached, is undecided
/// for one reason (`opens`, from [`entry_opens`] and [`cached_opens`]): [`OPEN_APPLICATION_REASON`]
/// when the ends of the mutant's run hold open applications of edited functions,
/// [`WORK_BUDGET_REASON`] when the work budget cut the mutant's run (FB45-KINK),
/// [`TICKET_REASON`] when the mutant differs from them only at tickets (a8's ruling, 2026-12-01);
/// none when no program is undecided or they are undecided for different reasons or another.
/// The programs undecided at a ticket are left out where others are undecided too: a ticket stays
/// unknown whatever is done, so the row's reason is what the others need.
pub(super) fn open_reason(
    report: &MutantReport,
    opens: &BTreeMap<String, Undecided>,
) -> Option<String> {
    if report.status != MutantStatus::Unknown || opens.is_empty() {
        return None;
    }
    if opens.values().all(|undecided| *undecided == Undecided::Ticket) {
        return Some(TICKET_REASON.to_owned());
    }
    let all = |reason| {
        opens
            .values()
            .filter(|undecided| **undecided != Undecided::Ticket)
            .all(|undecided| *undecided == reason)
    };
    if all(Undecided::Open) {
        Some(OPEN_APPLICATION_REASON.to_owned())
    } else if all(Undecided::Cut) {
        Some(WORK_BUDGET_REASON.to_owned())
    } else {
        None
    }
}

/// Whether `program` is a stated case of the grammar row `row` (a program whose met statement
/// says the specification rejects it at parse, which the row's grammar mutant may run alone).
pub(super) fn stated_case(row: &Value, program: &str) -> bool {
    row["grammar"]
        .as_array()
        .into_iter()
        .flatten()
        .any(|case| case["program"] == program && !case["stated"].is_null())
}

/// The executed entry of the mutant's run alone (`evidence`) of the stated case `case`, judged
/// ([`reparse::alone`]) with the acceptance `label` (`accepted`, `rejected` or none): its outcome
/// `distinguish` for a kill, `agree` for a rejection, the failed run's status, `timeout` where a
/// side timed out (so `crate::clock` reads a run the clock stopped), else `unknown`, with its
/// cause where it decides nothing.
pub(super) fn alone_entry(
    case: &reparse::Case,
    evidence: &TestEvidence,
    label: Option<&str>,
) -> Value {
    let outcome = match (&case.verdict, &evidence.run) {
        (reparse::Verdict::Killed(_), _) => "distinguish",
        (reparse::Verdict::Agree, _) => "agree",
        (_, kink_campaign::SideRun::Failed(kind)) => status_name(kind.status()),
        (_, kink_campaign::SideRun::Sides { sides })
            if sides
                .iter()
                .any(|side| matches!(side, kink_campaign::OracleSide::Timeout)) =>
        {
            "timeout"
        }
        _ => "unknown",
    };
    let failure = match &evidence.run {
        kink_campaign::SideRun::Failed(kind) => Some(kebab(&format!("{kind:?}"))),
        kink_campaign::SideRun::Sides { .. } => None,
    };
    json!({
        "program": case.program,
        "alone": true,
        "outcome": outcome,
        "acceptance": label,
        "failure": failure,
        "cause": (outcome != "distinguish" && outcome != "agree").then(|| case.detail.clone()),
        "cached": false,
    })
}

/// Whether `run` judges `projection` per program (`judge`): an `end` or `trace` projection judged
/// flow-side, an `accepts` projection, a definition-sourced metric (`Judge::Count`), or one judged
/// as the run's own that has a `domain`.
pub(super) fn per_program(projection: &ProjectionSection, judge: &Judge) -> bool {
    match judge {
        Judge::Flow(_) | Judge::Accepts | Judge::Count(_) => true,
        Judge::Run => projection.domain.is_some(),
        Judge::Unobservable(_) => false,
    }
}

/// The direction of a grammar kill by the program of O `killer` (R3, as [`reparse::read_call`]
/// reads a call's killer): its reparse's kill, `parses-differently` where the mutant ran it from
/// another configuration, `runs-differently` where both grammars parse it alike.
pub(super) fn killer_direction(
    cases: &[reparse::Case],
    killer: Option<&str>,
) -> Option<reparse::Direction> {
    cases
        .iter()
        .filter(|case| !case.stated && Some(case.program.as_str()) == killer)
        .find_map(|case| match (case.reparse, &case.start, &case.verdict) {
            (_, _, reparse::Verdict::Killed(direction)) => Some(*direction),
            (_, Some(_), reparse::Verdict::Run) => Some(reparse::Direction::ParsesDifferently),
            ("same", None, reparse::Verdict::Run) => Some(reparse::Direction::RunsDifferently),
            _ => None,
        })
}

/// Each `projections` entry of a grammar row with its `direction` (R3): an entry that has none
/// (the row's own status restated, or given to a row no program decides) takes the row's
/// direction where it names the row's status and killer, else null. A rule row is unchanged.
pub(super) fn ensure_directions(row: &mut Value) {
    if !row["grammar"].is_array() {
        return;
    }
    let (status, killer, direction) = (
        row["status"].clone(),
        row["killer"].clone(),
        row["direction"].clone(),
    );
    if let Some(entries) = row.get_mut("projections").and_then(Value::as_array_mut) {
        for entry in entries {
            if entry.get("direction").is_none() {
                entry["direction"] = if entry["status"] == status && entry["killer"] == killer {
                    direction.clone()
                } else {
                    Value::Null
                };
            }
        }
    }
}

/// A full grammar row's `killed_by` (`run --full`, R3): every case whose cell kills, in the row's
/// grammar order (O's order, then the stated cases): a reparse kill, a program of O whose run (its
/// executed entry, not a run alone) distinguishes, and a stated case its run alone kills. A row
/// whose status no case decides keeps the one it has.
pub(super) fn full_grammar_cells(row: &mut Value, cases: &[reparse::Case]) {
    if !matches!(
        row["status"].as_str(),
        Some("killed" | "survived" | "unknown" | "timeout")
    ) {
        return;
    }
    let distinguished = |program: &str| {
        row["executed"]
            .as_array()
            .into_iter()
            .flatten()
            .any(|entry| {
                entry["program"] == program
                    && entry["alone"] != true
                    && entry["outcome"] == "distinguish"
            })
    };
    let killed_by = cases
        .iter()
        .filter(|case| {
            matches!(case.verdict, reparse::Verdict::Killed(_))
                || (!case.stated
                    && case.verdict == reparse::Verdict::Run
                    && distinguished(&case.program))
        })
        .map(|case| case.program.clone())
        .collect::<Vec<_>>();
    row["killed_by"] = json!(killed_by);
}

/// The stated cases of a grammar mutation and their runs alone ([`Search::run_alone`]): the
/// row's cases, each stated one judged once it ran; the runs' executed entries; the call with
/// its wall time; whether the call was made.
#[derive(Clone, Default)]
pub(super) struct Alone {
    pub(super) cases: Vec<reparse::Case>,
    pub(super) executed: Vec<Value>,
    pub(super) calls: Vec<(Value, Value)>,
    pub(super) ran: bool,
    /// The runs were made for the row's own status (O kills nothing, its recorded killer is a
    /// stated case, or a full row's cells), so they are the row's `executed` and `calls`; else
    /// only for its projections, whose `projection_search` lists them (R3).
    pub(super) for_row: bool,
}

/// A row's `calls` and `call_wall_ms` (the same order).
pub(super) type RowCalls = (Vec<Value>, Vec<Value>);

/// Complete a mutation row: killer, killer_source, killer_from_cache, executed, calls, their
/// wall times and the survivor report's action (`rules` is null unless the mutation resolved
/// and was not killed; `killed_by` is null unless a full row's fold decided it).
pub(super) fn finish(
    mut row: Map<String, Value>,
    killer: Option<String>,
    source: Option<&str>,
    (calls, call_wall_ms): RowCalls,
    executed: Vec<Value>,
) -> Value {
    row.entry("reason").or_insert(Value::Null);
    row.entry("witnesses").or_insert(Value::Null);
    row.entry("witnesses_global").or_insert(Value::Null);
    row.entry("rules").or_insert(Value::Null);
    row.entry("identity").or_insert(Value::Null);
    row.entry("unusable_killer").or_insert(Value::Null);
    row.entry("weakening").or_insert(Value::Null);
    row.entry("killed_by").or_insert(Value::Null);
    // An `equivalent` mutant denotes the specification's theory (every edited equation keeps its
    // axiom, `valid-condition`, or it compiles to the baseline's definition,
    // `equivalent-compilation`), so every claim of the specification holds of it: it withdraws
    // none, whatever the edit's scope would withdraw from another edit.
    if row.get("status").and_then(Value::as_str) == Some("equivalent")
        && row.contains_key("removed_claims")
    {
        row.insert(
            "removed_claims".into(),
            json!({"removed": [], "unsupported": []}),
        );
    }
    // A survivor some program of which agreed only up to its baseline's horizon says so
    // (`horizon`, absent otherwise), and so does its action.
    let horizons = if row.get("status").and_then(Value::as_str) == Some("survived") {
        survivor_horizons(&executed)
    } else {
        Vec::new()
    };
    let action = action(
        row["status"].as_str().unwrap_or_default(),
        if horizons.is_empty() {
            row["reason"].as_str()
        } else {
            Some(horizon_reason(&horizons))
        },
    );
    if !horizons.is_empty() {
        row.insert("horizon".into(), json!(horizons));
    }
    row.insert("action".into(), json!(action));
    // A kill that rests on the mutant's ticket on a program that owes a value (a8's ruling Q30)
    // is reported apart from a kill by value, so that it can be counted: `owed`, present only on
    // a `killed` row some executed entry of which kills that way.
    if row.get("status").and_then(Value::as_str) == Some("killed")
        && let Some(owed) = owed_kill(&executed, killer.as_deref())
    {
        row.insert("owed".into(), owed);
    }
    row.insert("killer".into(), json!(killer));
    row.insert("killer_source".into(), json!(source));
    row.insert(
        "killer_from_cache".into(),
        json!(source == Some(SOURCE_OUTCOME_CACHE)),
    );
    row.insert("executed".into(), json!(executed));
    row.insert("calls".into(), json!(calls));
    row.insert("call_wall_ms".into(), json!(call_wall_ms));
    Value::Object(row)
}

/// A `killed` row's `owed` member, from its executed entries `executed` and its killer `killer`:
/// `{killer, programs}`, where `programs` names, in the entries' order, each program whose entry
/// kills by the mutant's ticket on a program that owes a value (the entry's `owed`, a8's ruling
/// Q30), and `killer` says whether the row's killer is one of them, so that its kill is such a
/// kill and no kill by value; `None` where no entry kills that way. Under first-kill the entries
/// end at the first kill, so a kill by value before an owed one hides it: the count of owed kills
/// over every cell is `run --full`'s.
fn owed_kill(executed: &[Value], killer: Option<&str>) -> Option<Value> {
    let programs = executed
        .iter()
        .filter(|entry| entry["outcome"] == "distinguish" && entry.get("owed").is_some())
        .filter_map(|entry| entry["program"].as_str())
        .collect::<Vec<_>>();
    if programs.is_empty() {
        return None;
    }
    Some(json!({
        "killer": killer.is_some_and(|killer| programs.contains(&killer)),
        "programs": programs,
    }))
}

/// The `reading` of a stored [`EditWitness`]: the edit as a ground program witnesses it.
const GROUND_READING: &str = "ground-programs";

/// A mutant's compiled edit as a ground program witnesses it (kink-campaign
/// [`CompiledEdit::for_ground_tests`]: [`CompiledEdit::between`] on the side the programs run
/// on, the rule kink-campaign's coverage selection reads, or on the mutant as written when kink
/// withdrew only definedness claims from it, whose withdrawal adds no witness through a ground
/// program's coverage) read through the baseline's
/// [`RuleAuthors`], since kink-flow's result records keep coverage by baseline sentence: the
/// baseline sentences behind the removed compiled ids that a run witnesses by k-rust `matched`
/// (a rewrite rule id whose edit is not confined to its right-hand side or `ensures`, an equation
/// id whose edit changed its condition; [`Witness::Matched`]) and those it witnesses by `applied`
/// (an id whose edit is confined to its right-hand side or `ensures`). The outcome file keeps it
/// (`witness`, [`crate::outcomes`]), so that a row
/// tier 1 decides with no compile still has its `witnesses`.
///
/// Reading by baseline sentence differs from kink-campaign's reading by compiled id in two ways,
/// both in which programs come first only, never in a status: a removed id with no baseline
/// sentence (a generated axiom, [`Authorship::Unmapped`]) is witnessed by no program, and a
/// sentence behind several compiled ids is witnessed by a program that matched or applied any of
/// them, not only the removed one.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct EditWitness {
    /// The edit is not site-local: every program witnesses it.
    pub(super) global: bool,
    pub(super) matched: BTreeSet<(String, u64)>,
    pub(super) applied: BTreeSet<(String, u64)>,
    /// Baseline sentences whose paired compiled axiom changed its `requires` condition
    /// (`Change::Condition` or `Change::Both`), populated even when `global` is true.
    pub(super) condition_edited: BTreeSet<(String, u64)>,
}

impl EditWitness {
    pub(super) fn of(edit: &CompiledEdit, authors: &RuleAuthors) -> Self {
        let mut witness = Self {
            global: edit.global,
            ..Self::default()
        };
        for id in &edit.condition_changed_ids {
            let Some(Authorship::Sentences(sentences)) = authors.get(id) else {
                continue;
            };
            witness.condition_edited.extend(
                sentences
                    .iter()
                    .map(|at| (at.module.clone(), u64::from(at.index))),
            );
        }
        if edit.global {
            return witness;
        }
        for id in &edit.removed_rule_ids {
            let Some(Authorship::Sentences(sentences)) = authors.get(id) else {
                continue;
            };
            let into = match edit.witness(id) {
                Witness::Matched => &mut witness.matched,
                Witness::Applied => &mut witness.applied,
            };
            into.extend(
                sentences
                    .iter()
                    .map(|at| (at.module.clone(), u64::from(at.index))),
            );
        }
        witness
    }

    /// Whether the mutation edits a rule's `requires` condition (even when `global` is true, such
    /// as an `owise`-touching condition edit or a Tier-2 condition flip), intersected with
    /// `target.edited_sentences` so an induced `owise` guard change on an unedited sibling during
    /// a deletion does not trigger polarity interleaving.
    pub(super) fn interleaves_polarity(&self, target: &EditTarget) -> bool {
        !self.condition_edited.is_disjoint(&target.edited_sentences)
    }

    /// `{reading, global, matched: [{module, index}], applied: [{module, index}]}`, with optional
    /// `condition_edited` when non-empty; each list sorted; `reading` is [`GROUND_READING`].
    pub(super) fn value(&self) -> Value {
        let sentences = |set: &BTreeSet<(String, u64)>| {
            set.iter()
                .map(|(module, index)| json!({"module": module, "index": index}))
                .collect::<Vec<_>>()
        };
        let mut map = Map::new();
        map.insert("reading".into(), json!(GROUND_READING));
        map.insert("global".into(), json!(self.global));
        map.insert("matched".into(), json!(sentences(&self.matched)));
        map.insert("applied".into(), json!(sentences(&self.applied)));
        if !self.condition_edited.is_empty() {
            map.insert(
                "condition_edited".into(),
                json!(sentences(&self.condition_edited)),
            );
        }
        Value::Object(map)
    }

    /// The inverse of [`Self::value`]; `None` for null or a value of another shape.
    ///
    /// A value without `reading` was written before the edit was read as a ground program
    /// witnesses it (kink-campaign [`CompiledEdit::for_ground_tests`]), from the claim-free side
    /// alone. That is the ground reading exactly when the mutant as written is not read instead:
    /// when kink withdrew no claim from the mutant (the two sides are one definition) or a claim
    /// other than a definedness claim (kink-campaign [`ground_reading_is_as_written`]). It is
    /// read only then, which `removed_claims`, the row's (`report::claims_value`, a function of
    /// the specification and the mutation, as the stored edit is), tells. Otherwise the
    /// claim-free side's edit can be wider than the author's: a withdrawn `total` or
    /// `functional` changes a declaration, which makes it `global`, and a withdrawn
    /// `preserves-definedness`, a rule attribute, makes a rule the author did not edit, or one
    /// whose right-hand side alone the author edited, witnessed by `matched`. A row whose
    /// `removed_claims` does not decode reads no value without `reading`.
    pub(super) fn from_value(value: &Value, removed_claims: &Value) -> Option<Self> {
        match value.get("reading") {
            None => {
                let keys = removed_claims["removed"]
                    .as_array()?
                    .iter()
                    .map(|claim| claim["key"].as_str())
                    .collect::<Option<Vec<_>>>()?;
                if !keys.is_empty() && ground_reading_is_as_written(keys) {
                    return None;
                }
            }
            Some(reading) if reading == GROUND_READING => {}
            Some(_) => return None,
        }
        let sentences = |key: &str| {
            value[key]
                .as_array()?
                .iter()
                .map(|at| Some((at["module"].as_str()?.to_owned(), at["index"].as_u64()?)))
                .collect::<Option<BTreeSet<_>>>()
        };
        let condition_edited = match value.get("condition_edited") {
            Some(_) => sentences("condition_edited")?,
            None => BTreeSet::new(),
        };
        Some(Self {
            global: value["global"].as_bool()?,
            matched: sentences("matched")?,
            applied: sentences("applied")?,
            condition_edited,
        })
    }
}

/// Whether the candidate's cached coverage witnesses the mutant's compiled edit
/// ([`EditWitness`]): every program witnesses an edit that is `global`, and a program whose
/// coverage is not complete witnesses every edit; otherwise a program witnesses the edit when it
/// matched (k-rust `matched`: began to decide the condition) a sentence of `matched`, or applied
/// (`applied`: built a candidate, defined or rolled back) one of `applied`
/// ([`CompiledEdit::witness`]). A program that only matched a rule whose guard it refuted cannot
/// witness a change of what the rule does once it applies, but can witness a change of its
/// `requires` or left-hand side, under which that guard can hold; an attribute edit or a deletion
/// it witnesses only where it left the guard undecided, which `matched` does not tell from a
/// refuted guard (kink-campaign `selection`, module doc). One whose candidate was rolled back
/// can witness any of these, since an edit can make that candidate defined.
pub(super) fn witnesses(candidate: &Candidate<'_>, witness: &EditWitness) -> bool {
    witness.global
        || !candidate.complete
        || !witness.matched.is_disjoint(&candidate.matches)
        || !witness.applied.is_disjoint(&candidate.applies)
}

/// Universal ranking key for candidate search order C:
/// `(tier, baseline_polls, corpus_index)`.
///
/// Always ranks candidates into tiers using already-loaded baseline metadata, even when
/// `witness.global` is true (e.g. deleted equations, `owise` edits, attribute edits, grammar
/// edits), without ever skipping any program:
/// - Tier 0: grammar reparse changed start term (`starts`).
/// - Tier 1: site-local `applied` witness, or baseline applied an edited/deleted sentence
///   (`target.edited_sentences`).
/// - Tier 2: site-local `matched` witness, or baseline matched an edited/deleted sentence
///   without applying it (`refuted = matched \ applied`).
/// - Tier 3: incomplete baseline coverage (`!candidate.complete`).
/// - Tier 4: baseline applied/matched a sibling equation of an edited function head
///   (`target.sibling_sentences`), or baseline parse used an edited grammar production
///   (`target.edited_productions`).
/// - Tier 5: remaining candidates.
///
/// Within each tier, programs are ordered by shortest baseline `polls` (`u64::MAX` when absent),
/// then by `candidate.index` (manifest corpus order).
///
/// When [`EditWitness::interleaves_polarity`] is true (an edited rule's `requires` condition
/// changed, including `owise`-touching guard edits and Tier-2 condition flips), [`rank_candidates`]
/// round-robin interleaves the Tier 1 (`applied`) and Tier 2 (`refuted`) buckets over full `O`,
/// rarer bucket first (`applied` first on a tie), so guard-weakening edits hit `refuted`
/// immediately instead of exhausting `applied` first while keeping at most 2x overhead for
/// strengthening edits. For pure RHS edits and deletions, Tier 1 (`applied`) precedes Tier 2
/// (`refuted`).
pub(super) fn candidate_rank(
    candidate: &Candidate<'_>,
    witness: &EditWitness,
    target: &EditTarget,
    starts: &kink_campaign::MutantStarts,
) -> (u8, u64, usize) {
    let tier = if starts.contains_key(candidate.id) {
        0
    } else if (!witness.global && !witness.applied.is_disjoint(&candidate.applies))
        || !target.edited_sentences.is_disjoint(&candidate.applies)
    {
        1
    } else if (!witness.global && !witness.matched.is_disjoint(&candidate.matches))
        || !target.edited_sentences.is_disjoint(&candidate.matches)
    {
        2
    } else if !candidate.complete {
        3
    } else if !target.sibling_sentences.is_disjoint(&candidate.applies)
        || !target.sibling_sentences.is_disjoint(&candidate.matches)
        || !target
            .edited_productions
            .is_disjoint(&candidate.parsed_productions)
    {
        4
    } else {
        5
    };
    (tier, candidate.polls.unwrap_or(u64::MAX), candidate.index)
}

/// Orders `items` according to [`candidate_rank`], round-robin interleaving Tier 1 (`applied`) and
/// Tier 2 (`refuted`) rarer-bucket-first when `witness.interleaves_polarity(target)` holds.
fn rank_items<'c, 'a: 'c, T: Copy>(
    items: &[T],
    candidate_of: impl Fn(T) -> &'c Candidate<'a>,
    witness: &EditWitness,
    target: &EditTarget,
    starts: &kink_campaign::MutantStarts,
) -> Vec<T> {
    if !witness.interleaves_polarity(target) {
        let mut ranked = items.to_vec();
        ranked.sort_by_key(|&item| candidate_rank(candidate_of(item), witness, target, starts));
        return ranked;
    }
    let mut buckets: [Vec<T>; 6] = Default::default();
    for &item in items {
        let tier = candidate_rank(candidate_of(item), witness, target, starts).0 as usize;
        buckets[tier].push(item);
    }
    for bucket in &mut buckets {
        bucket.sort_by_key(|&item| {
            let c = candidate_of(item);
            (c.polls.unwrap_or(u64::MAX), c.index)
        });
    }
    let [starts_b, applied_b, refuted_b, incomplete_b, sibling_b, rest_b] = buckets;
    let mut out = Vec::with_capacity(items.len());
    out.extend(starts_b);
    let (first, second) = if refuted_b.len() < applied_b.len() {
        (&refuted_b, &applied_b)
    } else {
        (&applied_b, &refuted_b)
    };
    let max_len = first.len().max(second.len());
    for i in 0..max_len {
        if let Some(&item) = first.get(i) {
            out.push(item);
        }
        if let Some(&item) = second.get(i) {
            out.push(item);
        }
    }
    out.extend(incomplete_b);
    out.extend(sibling_b);
    out.extend(rest_b);
    out
}

/// Rank candidate indices `order` (full `O`) by [`candidate_rank`] with polarity interleaving on
/// `requires` edits.
pub(super) fn rank_candidates(
    order: &[usize],
    candidates: &[Candidate<'_>],
    witness: &EditWitness,
    target: &EditTarget,
    starts: &kink_campaign::MutantStarts,
) -> Vec<usize> {
    rank_candidates_in_context(order, order, candidates, witness, target, starts)
}

/// Rank candidate indices `order` (a subset of `full_order`, e.g. uncached programs or a slice)
/// using the exact canonical order computed over `full_order` so polarity-interleaved slices,
/// `--jobs` workers, and `tier1_decision` always agree on relative order.
pub(super) fn rank_candidates_in_context(
    order: &[usize],
    full_order: &[usize],
    candidates: &[Candidate<'_>],
    witness: &EditWitness,
    target: &EditTarget,
    starts: &kink_campaign::MutantStarts,
) -> Vec<usize> {
    if !witness.interleaves_polarity(target) || order == full_order {
        return rank_items(
            order,
            |c| &candidates[c],
            witness,
            target,
            starts,
        );
    }
    let wanted: BTreeSet<usize> = order.iter().copied().collect();
    let canonical = rank_items(full_order, |c| &candidates[c], witness, target, starts);
    let mut out = Vec::with_capacity(order.len());
    let mut seen = BTreeSet::new();
    for c in canonical {
        if wanted.contains(&c) {
            seen.insert(c);
            out.push(c);
        }
    }
    // Any candidate outside `full_order` (for example a waived program) follows in rank order.
    let mut extras: Vec<usize> = order
        .iter()
        .copied()
        .filter(|c| !seen.contains(c))
        .collect();
    extras.sort_by_key(|&c| candidate_rank(&candidates[c], witness, target, starts));
    out.extend(extras);
    out
}

/// Rank candidate references `candidates` using the exact canonical order computed over
/// `full_candidates` (full `O`), returning their program IDs in order.
pub(super) fn rank_candidate_refs_in_context(
    candidates: &[&Candidate<'_>],
    full_candidates: &[Candidate<'_>],
    witness: &EditWitness,
    target: &EditTarget,
    starts: &kink_campaign::MutantStarts,
) -> Vec<String> {
    if !witness.interleaves_polarity(target) {
        return rank_items(candidates, |c| c, witness, target, starts)
            .into_iter()
            .map(|c| c.id.to_owned())
            .collect();
    }
    let wanted: BTreeSet<usize> = candidates.iter().map(|c| c.index).collect();
    let full_refs: Vec<&Candidate<'_>> = full_candidates.iter().collect();
    let canonical = rank_items(&full_refs, |c| c, witness, target, starts);
    let mut out = Vec::with_capacity(candidates.len());
    let mut seen = BTreeSet::new();
    for c in canonical {
        if wanted.contains(&c.index) {
            seen.insert(c.index);
            out.push(c.id.to_owned());
        }
    }
    let mut extras: Vec<&Candidate<'_>> = candidates
        .iter()
        .copied()
        .filter(|c| !seen.contains(&c.index))
        .collect();
    extras.sort_by_key(|c| candidate_rank(c, witness, target, starts));
    out.extend(extras.into_iter().map(|c| c.id.to_owned()));
    out
}

/// The run document's accounting of the command: `outcome_cache`, `mismatches`,
/// `baseline_runs`, the `schedule` and `untargeted_rules` (outside every digest and key).
pub(super) struct Accounting<'m> {
    pub(super) outcome_cache: Value,
    pub(super) mismatches: &'m [Value],
    pub(super) baseline_runs: Value,
    /// [`schedule_name`] of the run's schedule; under `full` the document carries the `matrix`.
    pub(super) schedule: Value,
    pub(super) untargeted_rules: Value,
    /// The baseline's data facts (kink-native `DataFacts::value`): the premises and findings.
    pub(super) data: Value,
    /// The specification's definition exclusion, as `spec.exclusion` prints it
    /// (`crate::exclusion::definition_exclusion`).
    pub(super) exclusion: Value,
    /// The slots and the cells the programs' second slot compares
    /// (`crate::observed::ResultProjection::value`), so that every survivor is reported with the
    /// cells it was compared on.
    pub(super) result: Value,
    /// The execution digest `{kind, digest}` that keyed the result cache and tier 1
    /// (`digest::execution_digest`), so a reader can see why a store hit or missed.
    pub(super) execution: Value,
    /// The manifest, when it declares `[stop]`: the document names the stop (`stop`), and each
    /// survivor that edits a rule the stop stops before says so (`stop_hides_edit`).
    pub(super) stop: Option<&'m FlowManifest>,
    /// The manifest's observation declaration (`FlowManifest::observe_value`), which the document
    /// names (`observe`); `None` without `[observe]`.
    pub(super) observe: Option<Value>,
    /// The manifest's projections (`FlowManifest::projections_value`), which the document names
    /// (`projections`); `None` when it declares none.
    pub(super) projections: Option<Value>,
    /// What the runs compare their states up to where they look for a return
    /// (`crate::report::cycle_cells_value` of `AdmittedSpec::cycle_cells`), which the document
    /// names (`cycle_cells`); `None` without `[observe]` or an admitted specification.
    pub(super) cycle_cells: Option<Value>,
    /// The document's `lock`: null without a lock ([`crate::lock`]).
    pub(super) lock: Value,
    /// The coverage of the programs' current records (`crate::check::rows_coverage`), from which a
    /// survivor's `stop_hides_edit` is read under a stop condition; `None` where no run judged
    /// the programs.
    pub(super) coverage: Option<&'m crate::check::CorpusCoverage>,
    /// The mutations of the run's list, whose expectations without a row the document lists as
    /// unchecked (`crate::report::check_expectations`); empty where no list decoded.
    pub(super) list: &'m [Mutation],
    /// The list's `pending` markers ([`crate::mutation::PendingMarker`]), which each row's
    /// expectation reads (`crate::report::check_expectations`).
    pub(super) pending: &'m [crate::mutation::PendingMarker],
    /// The flow's mutation waivers ([`FlowManifest::mutation_waivers`]), which each row's
    /// expectation reads (`crate::report::check_expectations`).
    pub(super) waivers: &'m [crate::manifest::MutationWaiver],
    /// The flow's programs ([`FlowManifest::programs`]), whose expectation waivers each mutation
    /// waiver's `while_waived` is read against (`crate::report::check_expectations`).
    pub(super) programs: &'m [crate::manifest::Program],
    /// k-rust's whole-text answer about the admitted definition ([`crate::whole_text`]), which
    /// the document names (`definition_whole_text`); `None` where no specification was admitted.
    pub(super) whole_text: Option<&'m crate::whole_text::WholeText>,
    /// The flow's `[owed]` list and which of its programs owe a value in this run
    /// (`crate::results::owed_value`; a8's ruling Q30), which the document names (`owed`, with
    /// the rows whose kill rests on an owed ticket); `None` where the flow declares no `[owed]`.
    pub(super) owed: Option<Value>,
    /// The flow's `[ruled]` list and which of its programs are judged by their ruling in this
    /// run (`crate::results::ruled_value`), which the document names (`ruled`, with every
    /// difference that met the ruling, `beside`); `None` where the flow declares no `[ruled]`.
    pub(super) ruled: Option<Value>,
}

impl Accounting<'_> {
    pub(super) const NONE: Accounting<'static> = Accounting {
        outcome_cache: Value::Null,
        mismatches: &[],
        baseline_runs: Value::Null,
        schedule: Value::Null,
        untargeted_rules: Value::Null,
        data: Value::Null,
        exclusion: Value::Null,
        result: Value::Null,
        execution: Value::Null,
        stop: None,
        observe: None,
        projections: None,
        cycle_cells: None,
        lock: Value::Null,
        coverage: None,
        list: &[],
        pending: &[],
        waivers: &[],
        programs: &[],
        whole_text: None,
        owed: None,
        ruled: None,
    };
}
