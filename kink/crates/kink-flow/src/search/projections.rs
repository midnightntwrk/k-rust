//! The listed projections: each program's need, its judge, and a row's statuses.

use super::*;

/// `run`'s judgement under each projection it lists ([`crate::projected`]), for a flow that
/// declares `[[projection]]`: the listed projections with how each is judged, and what judging a
/// program reads besides the row (the front end's comparison, the baselines' ends).
pub(super) struct Projected<'a> {
    pub(super) listed: Vec<(ProjectionSection, Judge)>,
    /// The front end's comparison of ends under a projection (`None` for kink-flow's own, which
    /// compares a K flow's cells natively).
    vocabulary: Option<&'a (dyn Vocabulary + Sync)>,
    /// The execution digest and the cache directory a stored baseline record is read from.
    execution: ExecutionDigest,
    cache: PathBuf,
    /// Each candidate's baseline ends as its record keeps them, read on first use.
    baselines: BTreeMap<usize, Result<BTreeSet<Pattern>, String>>,
    /// The recorded killer of each (mutation, projection), by mutation id then projection name
    /// (program ids): tried first while it kills under that projection (decision U2, per
    /// projection), from the lock's rows ([`Lock::projection_killers`]); never read from the
    /// cache, whose hints U2 rejects.
    pub(super) recorded: BTreeMap<String, BTreeMap<String, String>>,
}

impl<'a> Projected<'a> {
    /// The judgement of `manifest`'s listed projections (`[run] projections`), or `None` when the
    /// flow declares no projection: its one projection, `default`, is the run's own.
    pub(super) fn of(
        manifest: &FlowManifest,
        vocabulary: Option<&'a (dyn Vocabulary + Sync)>,
        execution: ExecutionDigest,
        cache: &Path,
        recorded: BTreeMap<String, BTreeMap<String, String>>,
    ) -> Option<Self> {
        if manifest.projections.is_empty() {
            return None;
        }
        Some(Self {
            listed: listed_judges(manifest),
            vocabulary,
            execution,
            cache: cache.to_path_buf(),
            baselines: BTreeMap::new(),
            recorded,
        })
    }
}

/// The projections `run` lists (`[run] projections`), each with how it is judged
/// ([`Judge::of`]). An `accepts` projection is judged per program whatever the definition
/// declares: where it declares no `finished` end, a program whose ends are off the stop and of
/// no declared `refused` class is `unknown` under it (`no-finished-end`), and every other
/// program is decided ([`crate::projected`]). Empty for a flow that declares no projection.
pub(super) fn listed_judges(manifest: &FlowManifest) -> Vec<(ProjectionSection, Judge)> {
    if manifest.projections.is_empty() {
        return Vec::new();
    }
    manifest
        .run_projections()
        .into_iter()
        .map(|projection| {
            let judge = Judge::of(&projection, manifest);
            (projection, judge)
        })
        .collect()
}

/// Whether the definition declares a `finished` end: a K flow's own `[[end]]` says so
/// (`declared`, `FlowManifest::declares_finished_end`), else the front end is asked (`vocabulary`,
/// `compare`'s, which reads the definition's declared ends) once, where a reading of acceptance
/// first needs it; `false` where neither says so.
pub(super) struct Finished<'a> {
    vocabulary: Option<&'a (dyn Vocabulary + Sync)>,
    declared: bool,
    known: OnceLock<bool>,
}

impl<'a> Finished<'a> {
    pub(super) fn new(
        vocabulary: Option<&'a (dyn Vocabulary + Sync)>,
        manifest: &FlowManifest,
    ) -> Self {
        Self {
            vocabulary,
            declared: manifest.declares_finished_end(),
            known: OnceLock::new(),
        }
    }

    pub(super) fn get(&self) -> bool {
        *self.known.get_or_init(|| {
            self.declared
                || self
                    .vocabulary
                    .is_some_and(Vocabulary::declares_finished_end)
        })
    }
}

/// Each candidate's stop set (Foldiboy round 2, R2-1): the channels of `[observe]` a decided
/// difference on which decides every projection judged on its program, so that the mutant's
/// request of it may end there ([`crate::results::BaselineRunner::call_ordered`]); a candidate
/// absent from the map has every channel, and its request ends at its first decided difference,
/// as before stop sets existed.
///
/// The projections judged on a program are the row's own search, which reads every channel, and
/// each listed projection whose domain holds the program and that observes something (`listed`,
/// [`listed_judges`]; a program of undecided membership is judged as one outside the domain, so
/// no projection judged there reads it). A decided difference on a channel `c` kills under the
/// run's own judgement and under every `end` or `trace` projection reading `c`, whatever the
/// mutant does next: a kill rests on facts of a prefix of the mutant's path. It decides nothing
/// under a projection that does not read `c`: an `end` projection reads the mutant's ends, which
/// only the run past the difference reaches, and another channel may still differ; an `accepts`
/// projection reads the ends alone; a definition metric reads its channel's count, which only
/// the channel's closure fixes. So the stop set is the channels read by every projection judged
/// on the program, and it is empty where one of them is an `accepts` projection, a definition
/// metric, or an `end` projection reading no channel. A `trace` projection reading no channel
/// reads nothing a run decides, and constrains nothing. A set naming every channel is no set:
/// such a program's requests are the ones a flow without projections makes.
///
/// An `accepts` projection reads a program's run to its end only where the baseline's acceptance
/// of it is decided (`rows`, `finished`): where it is not, no mutant run decides the verdict
/// ([`Search::prejudge`]), so the projection asks nothing of that program's request.
pub(super) fn stop_sets(
    manifest: &FlowManifest,
    listed: &[(ProjectionSection, Judge)],
    candidates: &[Candidate<'_>],
    rows: &[ProgramRow],
    finished: &Finished<'_>,
) -> BTreeMap<usize, BTreeSet<String>> {
    let every = manifest
        .observe
        .as_ref()
        .map(|observe| {
            observe
                .channel_names()
                .map(str::to_owned)
                .collect::<BTreeSet<_>>()
        })
        .unwrap_or_default();
    if every.is_empty() {
        return BTreeMap::new();
    }
    candidates
        .iter()
        .enumerate()
        .filter_map(|(c, candidate)| {
            let decided = || {
                !matches!(
                    projected::baseline_acceptance(&rows[candidate.index].row, finished.get()),
                    crate::compare::Acceptance::NotCompared(_)
                )
            };
            program_stops(&every, listed, &manifest.programs[candidate.index], decided)
                .map(|set| (c, set))
        })
        .collect()
}

/// [`stop_sets`] of one program, whose `[observe]` has the channels `every`: `None` where the set
/// is every channel. `decided`: whether the baseline's acceptance of the program is decided,
/// asked only where an `accepts` projection holds it; one that is not constrains nothing.
pub(super) fn program_stops(
    every: &BTreeSet<String>,
    listed: &[(ProjectionSection, Judge)],
    program: &Program,
    decided: impl Fn() -> bool,
) -> Option<BTreeSet<String>> {
    let mut set = every.clone();
    for (projection, judge) in listed {
        if !projection.holds(program) {
            continue;
        }
        match judge {
            Judge::Run | Judge::Unobservable(_) => {}
            Judge::Accepts if !decided() => {}
            Judge::Accepts | Judge::Count(_) => set.clear(),
            Judge::Flow(flow) => match &flow.channels {
                projected::Channels::Some(names) => {
                    set.retain(|channel| names.contains(channel));
                }
                projected::Channels::None if flow.stop => set.clear(),
                projected::Channels::All | projected::Channels::None => {}
            },
        }
    }
    (set != *every).then_some(set)
}

/// What the mutant's request of a live test tells past the run's own slots (R2-1,
/// [`projected::Request`]), where its run compared channels (kink-campaign `RunNotes::outcome`),
/// for a program whose stop set is `stops` (`None`: every channel): a request with every channel
/// that found a difference stopped reading its channels there, and its own slots are what it
/// tells, as an outcome record of it reads them (`OutcomeRecord::request_for`, step 4c).
fn request_of(
    evidence: Option<&TestEvidence>,
    stops: Option<&BTreeSet<String>>,
) -> Option<projected::Request> {
    evidence
        .and_then(|evidence| {
            let outcome = evidence.notes.outcome.as_deref()?;
            Some(projected::Request::of(outcome, &evidence.notes))
        })
        .filter(|request| stops.is_some() || !request.differs())
}

/// The mutant's observation verdict in `evidence`, where its run compared channels.
fn observation_verdict_of(
    evidence: Option<&TestEvidence>,
) -> Option<&kink_campaign::ObservationVerdict> {
    evidence.and_then(|evidence| observation_verdict(&evidence.notes))
}

/// One program a row's status reads, for the judgement under projections: a valid outcome record
/// (its mutant's ends in the ends store, if anywhere), or a live test with the mutant's evidence.
pub(super) enum Executed<'r> {
    Cached(&'r OutcomeRecord),
    Live(&'r TestRun, Option<&'r TestEvidence>),
    Pruned,
}

impl<'r> Executed<'r> {
    /// A valid outcome record as a program the status read: a pruned record
    /// ([`OutcomeRecord::pruned`]) as the agreement it proved, whose mutant's ends are the
    /// baseline's (no mutant run made them, so the ends store holds none), any other as cached.
    pub(super) fn of_record(record: &'r OutcomeRecord) -> Self {
        if record.pruned {
            Self::Pruned
        } else {
            Self::Cached(record)
        }
    }
}

/// What [`Search::project_row`] judges a row's projections from: O (`order`, corpus order),
/// the search order C when it is known (`search`), the mutation's identity (the ends store's
/// directory), valid tier-1 records of O that the projections may read besides the row's
/// (`records`; one the row read is judged through `executed`), the programs the row's status
/// read (`executed`) and whether a mutant-scope failure of the row's call decided its status
/// (`scope_failure`, that failure: it dominates every test, so no program decides the row).
pub(super) struct ProjectionInput<'r, 'e> {
    pub(super) order: &'r [usize],
    pub(super) search: Option<Vec<usize>>,
    pub(super) target: &'r EditTarget,
    pub(super) identity: Option<Sha256Digest>,
    pub(super) records: &'r [(usize, OutcomeRecord)],
    pub(super) executed: &'r [(usize, Executed<'e>)],
    pub(super) scope_failure: Option<MutantScopeFailure>,
    /// The row's waived phase, where it ran ([`Search::waived_kill`]): the waived programs'
    /// cells the projections judge after O's ([`Search::waived_under`]).
    pub(super) waived: Option<&'r super::waived::WaivedPhase>,
}

/// What the judgement under each listed projection of a grammar row reads besides the row's own
/// search (R3; README, "Grammar edits"). A projection judged per program judges the cases its
/// domain holds by the row's rule: the reparse decides its O part first where its cases decide it
/// (`pre`, by listed index: its status before its stated cases, with the direction of a kill), and
/// otherwise the search under the projections judges the programs of its domain both grammars
/// parse, each run from the configuration the mutant's grammar gives it.
#[derive(Default)]
pub(super) struct GrammarJudge {
    pub(super) pre: Vec<Option<(ProjectionStatus, Option<reparse::Direction>)>>,
    /// The row's own status is decided by its cases with no program executed (a reparse kill or
    /// undecided case, every program of O rejected by both sides), or the row's call ran only to
    /// give a full row its cells: no executed program makes the row's status one no program
    /// decides, and a mutant-scope failure of a call is no conflict with the row's search, which
    /// did not run the mutant ([`Self::failure`]).
    pub(super) cases_decided: bool,
    /// The row's status is one no program decides: every projection has the row's final status
    /// (set by [`Search::project_listed`]).
    pub(super) mutation_level: bool,
    /// The mutant-scope failure of a call of a row whose cases decided it (`cases_decided`): the
    /// projections that needed the call have the status that failure gives their programs
    /// ([`Search::failure_status`]).
    pub(super) failure: Option<MutantScopeFailure>,
}

impl GrammarJudge {
    pub(super) fn pre(
        &self,
        index: usize,
    ) -> Option<&(ProjectionStatus, Option<reparse::Direction>)> {
        self.pre.get(index).and_then(Option::as_ref)
    }
}

/// What one projection judged per program needs before [`kill_decision`] decides it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum ProjectionNeed {
    /// It is decided.
    Nothing,
    /// Its recorded killer, not judged yet, runs alone first (decision U2).
    Alone(usize),
    /// These programs of its domain, not judged under it (empty: none can be judged).
    Run(Vec<usize>),
    /// The search order C, which no record gives (the outcome file keeps no compiled edit) and
    /// the decision needs (several judged kills): a call of this program of its domain, judged
    /// already, gives it, as tier 1's no-witness fallback runs the mutant live.
    Order(usize),
}

/// Programs and pending projection names for one round of [`Search::project_listed`].
struct ProjectionRound {
    programs: Vec<usize>,
    pending: Vec<String>,
    is_alone: bool,
}

/// What [`kill_decision`] decides for one projection judged per program, over its domain `order`
/// (corpus order) from its judged programs (`judged`: a verdict for each program judged under it),
/// in the search order C restricted to the domain (`search`, when C is known), with its recorded
/// killer `recorded` (decision U2), and what it needs judged while it does not decide: under
/// first-kill its recorded killer alone while that is not judged (tried first while it kills),
/// else the programs not judged, in C, before its first judged kill in C (a saving only, as the
/// canonical call is cut before the first cached kill); under `Full` every program not judged.
/// Where the decision needs C and no record gives it (`Call { records: false }`: several judged
/// kills, C unknown), a call of the domain's first judged kill in corpus order gives it (`Order`):
/// "C unknown" is a fact of the cache, which no verdict may rest on.
pub(super) fn projection_need(
    order: &[usize],
    judged: &BTreeMap<usize, Verdict>,
    search: Option<&[usize]>,
    preferred: &[usize],
    schedule: ScheduleMode,
) -> (Tier1, ProjectionNeed) {
    let killed = |c: &usize| judged.get(c) == Some(&Verdict::Killed);
    let decision = kill_decision(
        order,
        |c| judged.contains_key(&c),
        |c| killed(&c),
        search,
        preferred,
        schedule,
    );
    if decision.decides() {
        return (decision, ProjectionNeed::Nothing);
    }
    if decision == (Tier1::Call { records: false }) {
        let first = order.iter().copied().find(killed).unwrap_or(order[0]);
        return (decision, ProjectionNeed::Order(first));
    }
    let open = |c: &usize| order.contains(c) && !judged.contains_key(c);
    let need = match (
        schedule,
        preferred.iter().copied().find(|c| open(c)),
        search,
    ) {
        (ScheduleMode::FirstKill, Some(preferred), _) => ProjectionNeed::Alone(preferred),
        (ScheduleMode::FirstKill, None, Some(search)) => {
            let cut = search.iter().position(killed).unwrap_or(search.len());
            ProjectionNeed::Run(search[..cut].iter().copied().filter(open).collect())
        }
        _ => ProjectionNeed::Run(order.iter().copied().filter(open).collect()),
    };
    (decision, need)
}

/// Where a first-kill row's search under the projections stops under `[run] executed_cells_only`
/// (README, "Kills under each projection"): once some listed projection kills, at `at`, the
/// position in the search order C of the earliest killer some projection is decided killed by
/// (`None` while C is unknown). The other projections are judged on the cells of C up to it
/// ([`executed_killer`]), so the verdict is the same whichever way the row reached its kill: a
/// cold search of C, valid records, or the recorded killers run alone.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct ExecutedCut {
    pub(super) at: Option<usize>,
}

impl ExecutedCut {
    /// The cut of the killers `killers` (candidates) some projection is decided killed by, in
    /// the search order `search` (all of O, when known); `None` where there is none.
    pub(super) fn of(killers: &[usize], search: Option<&[usize]>) -> Option<Self> {
        if killers.is_empty() {
            return None;
        }
        let at = search.and_then(|search| {
            killers
                .iter()
                .filter_map(|killer| search.iter().position(|c| c == killer))
                .min()
        });
        Some(Self { at })
    }
}

/// The killer of a projection judged on the cells already run under `[run]
/// executed_cells_only` ([`ExecutedCut`]), over its domain `order` (corpus order), from its judged
/// programs (`judged`), in the search order `search` (all of O, when known), with its preferred
/// killers `preferred` (decision U2): tier 1's first-kill rule ([`kill_decision`]) over the
/// programs of its domain in C up to the cut, and its preferred killers judged under it. `None`
/// where that decides no kill: the projection is `not-judged` there, never a status that says no
/// program kills it, since the programs after the cut were not judged for it.
pub(super) fn executed_killer(
    order: &[usize],
    judged: &BTreeMap<usize, Verdict>,
    search: Option<&[usize]>,
    preferred: &[usize],
    cut: ExecutedCut,
) -> Option<usize> {
    let before = match (search, cut.at) {
        (Some(search), Some(at)) => &search[..=at],
        _ => &[][..],
    };
    let cells = order
        .iter()
        .copied()
        .filter(|c| before.contains(c) || (preferred.contains(c) && judged.contains_key(c)))
        .collect::<Vec<_>>();
    if cells.is_empty() {
        return None;
    }
    let search = search.map(|search| {
        search
            .iter()
            .copied()
            .filter(|c| cells.contains(c))
            .collect::<Vec<_>>()
    });
    match kill_decision(
        &cells,
        |c| judged.contains_key(&c),
        |c| judged.get(&c) == Some(&Verdict::Killed),
        search.as_deref(),
        preferred,
        ScheduleMode::FirstKill,
    ) {
        Tier1::Decided { killer, .. } => killer,
        _ => None,
    }
}

/// The status of a projection judged per program from what [`kill_decision`] decides over its
/// domain: killed by the decided killer; with no killer, `timeout` where some program of its
/// domain judged under it ran on the mutant with the clock stopping it (`stopped`, why, for the
/// first in C), as the row's own status is `timeout` where no program kills and the clock
/// stopped one, else `unknown` with the reason of the first unknown program in the search order
/// (`in_order`: the domain's verdicts in C), else `survived`; `error` (`no-comparable-program`)
/// for an empty domain; [`projected::UNDECIDED`] (`projection-search`) while it needs a program
/// no call judged.
pub(super) fn decision_status<'v>(
    name: &str,
    decision: &Tier1,
    mut in_order: impl Iterator<Item = &'v Verdict>,
    stopped: Option<&str>,
    id: impl Fn(usize) -> &'v str,
) -> ProjectionStatus {
    let status = |status: &str, killer: Option<&str>, reason: Option<&str>| ProjectionStatus {
        name: name.to_owned(),
        status: status.to_owned(),
        killer: killer.map(str::to_owned),
        reason: reason.map(str::to_owned),
    };
    match decision {
        Tier1::Empty => status("error", None, Some("no-comparable-program")),
        Tier1::Decided {
            killer: Some(killer),
            ..
        } => status("killed", Some(id(*killer)), None),
        Tier1::Decided { killer: None, .. } if stopped.is_some() => {
            status("timeout", None, stopped)
        }
        Tier1::Decided { killer: None, .. } => match in_order.find_map(|verdict| match verdict {
            Verdict::Unknown(reason) => Some(reason),
            _ => None,
        }) {
            Some(reason) => status("unknown", None, Some(reason)),
            None => status("survived", None, None),
        },
        Tier1::Call { .. } => status(
            projected::UNDECIDED,
            None,
            Some(projected::PROJECTION_SEARCH),
        ),
    }
}

/// The reason a grammar row's projection (`judge`) gives for its case `case` left `unknown`
/// with the case's own reason `reason`: under an `accepts` projection, `no-finished-end` where
/// that is why the case is undecided ([`reparse::Case::no_finished_end`]), the code every
/// `accepts` status undecided for that reason carries; the case's reason otherwise.
pub(super) fn case_reason(
    judge: &Judge,
    case: &reparse::Case,
    reason: &'static str,
) -> &'static str {
    if matches!(judge, Judge::Accepts) && case.no_finished_end {
        projected::NO_FINISHED_END
    } else {
        reason
    }
}

/// What a rule row's `accepts` projection holds of the corpus's met stated rejections
/// ([`Search::stated_agreements`]).
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct StatedAgreements {
    /// Its domain holds one: an agreement.
    pub(super) held: bool,
    /// Its behavioral domain leaves the membership of one undecided.
    pub(super) undecided: bool,
}

/// `status` with agreements beside the programs its decision read (`held`): an agreement adds
/// no kill and no undecided program, so it moves only a domain that held no program of O
/// (`error`, `no-comparable-program`), which is then `survived`: every program of the domain
/// agrees.
pub(super) fn with_agreements(mut status: ProjectionStatus, held: bool) -> ProjectionStatus {
    if held && status.status == "error" && status.reason.as_deref() == Some("no-comparable-program")
    {
        status.status = "survived".to_owned();
        status.reason = None;
    }
    status
}

/// `status` under a projection some program of O of which has a membership of its behavioral
/// domain that is not decided (`undecided`, `crate::domain`): such a program is judged as one
/// outside the domain, but it may be held, so a status that rests on every program of the domain
/// (`survived`, or `error` `no-comparable-program` for a domain that holds none of O) is
/// `unknown`, reason [`projected::DOMAIN_UNDECIDED_VERDICT`]. A kill by a held program, a
/// `timeout` and an `unknown` stand.
pub(super) fn undecided_domain(mut status: ProjectionStatus, undecided: bool) -> ProjectionStatus {
    let empty =
        status.status == "error" && status.reason.as_deref() == Some("no-comparable-program");
    if undecided && (status.status == "survived" || empty) {
        status.status = "unknown".to_owned();
        status.reason = Some(projected::DOMAIN_UNDECIDED_VERDICT.to_owned());
    }
    status
}

/// The run document's `projection_domains`: for each listed projection with a `domain`, the ids
/// of the programs of the corpus its domain holds, in the manifest's order, by projection name;
/// `None` where no listed projection has a `domain` (a projection without one holds every
/// program). The lock's clock rule reads it: a baseline the clock stopped matters to an entry
/// under a projection only where its domain holds the program (`crate::clock`).
pub(super) fn projection_domains(manifest: &FlowManifest) -> Option<Value> {
    let domains = manifest
        .run_projections()
        .into_iter()
        .filter(|projection| projection.domain.is_some())
        .map(|projection| {
            let held = manifest
                .programs
                .iter()
                .filter(|program| projection.holds(program))
                .map(|program| json!(program.id))
                .collect::<Vec<_>>();
            (projection.name, Value::Array(held))
        })
        .collect::<Map<_, _>>();
    (!manifest.projections.is_empty() && !domains.is_empty()).then_some(Value::Object(domains))
}

/// The run document's `projection_domains_undecided`: for each listed projection with a
/// behavioral domain (`hits`, `excludes_hit`) that leaves some program's membership undecided,
/// the programs in the manifest's order, `{program, detail, clock_stopped}` (`clock_stopped`
/// `baseline` or `search` where the answer membership rests on is of a run the clock stopped,
/// else null), by projection name; `None` where there is none. Such a program is judged under
/// the projection as one outside its domain is, and is not in `projection_domains`; the lock's
/// clock rule reads one whose membership the clock left undecided as a stopped baseline the
/// projection may hold (`crate::clock`).
pub(super) fn projection_domains_undecided(manifest: &FlowManifest) -> Option<Value> {
    let undecided = manifest
        .run_projections()
        .into_iter()
        .filter(ProjectionSection::is_behavioral)
        .filter_map(|projection| {
            let programs = manifest
                .programs
                .iter()
                .filter_map(|program| match projection.membership(program) {
                    Membership::Undecided {
                        detail,
                        clock_stopped,
                    } => Some(json!({"program": program.id, "detail": detail,
                                     "clock_stopped": clock_stopped})),
                    _ => None,
                })
                .collect::<Vec<_>>();
            (!programs.is_empty()).then_some((projection.name, Value::Array(programs)))
        })
        .collect::<Map<_, _>>();
    (!undecided.is_empty()).then_some(Value::Object(undecided))
}

/// Notes in `stopped` each of `sources` whose run on the mutant the clock stopped (a failed test
/// of kind `time-limit`, or a compared one with a `timeout` slot: what `crate::clock` reads as a
/// stopped run from its executed entry), a later run of a program replacing an earlier; a test
/// skipped after a kill is no run. A cached record never holds a timeout.
/// Whether `judge` reads cells of an end the ruling's patterns are checked against under
/// `projection` (a run-level view over a domain, a flow view), so that a waived program can kill
/// under it; an acceptance, a count and a front end's view read none.
fn reads_cells(projection: &ProjectionSection, judge: &Judge) -> bool {
    match judge {
        Judge::Run => projection.domain.is_some(),
        Judge::Flow(_) => true,
        Judge::Accepts | Judge::Count(_) | Judge::Unobservable(_) => false,
    }
}

fn note_stopped(stopped: &mut BTreeSet<usize>, sources: &[&(usize, Executed<'_>)]) {
    for (c, source) in sources.iter().copied() {
        let clock = match source {
            Executed::Live(TestRun::SkippedAfterKill, _) => continue,
            Executed::Live(TestRun::Failed(kind), _) => kind.status() == MutantStatus::Timeout,
            Executed::Live(TestRun::Compared(outcomes), _) => {
                outcomes.contains(&OracleOutcome::Timeout)
            }
            Executed::Cached(_) | Executed::Pruned => false,
        };
        if clock {
            stopped.insert(*c);
        } else {
            stopped.remove(c);
        }
    }
}

/// Notes in `stopped` each of `sources` whose mutant request the clock stopped past the run's
/// first difference (R2-1: a request a narrower projection needed past it, whose end slots are
/// `timeout` or whose part past it failed by the clock), a later run of a program replacing an
/// earlier. Such a run is not stopped for the run's own slots, which its first difference
/// decided, but it is for a projection that reads past it.
pub(super) fn note_stopped_past(stopped: &mut BTreeSet<usize>, sources: &[&(usize, Executed<'_>)]) {
    for (c, source) in sources.iter().copied() {
        let clock = match source {
            Executed::Live(TestRun::SkippedAfterKill, _) => continue,
            Executed::Live(_, Some(evidence)) => {
                evidence.notes.outcome.as_deref().is_some_and(|outcome| {
                    outcome.outcomes.contains(&OracleOutcome::Timeout)
                        || outcome.evidence.as_ref().is_some_and(|request| {
                            matches!(
                                &request.run,
                                kink_campaign::SideRun::Failed(kind)
                                    if kind.status() == MutantStatus::Timeout
                            )
                        })
                })
            }
            Executed::Live(_, None) | Executed::Cached(_) | Executed::Pruned => false,
        };
        if clock {
            stopped.insert(*c);
        } else {
            stopped.remove(c);
        }
    }
}

/// An entry's `projections` from its verdict names, in listed order.
fn names_value(names: &[(String, &'static str)]) -> Value {
    projected::entry_value(
        &names
            .iter()
            .map(|(name, verdict)| (name.as_str(), *verdict))
            .collect::<Vec<_>>(),
    )
}

/// The mutant's ends of one executed program, for a cells re-judgement.
enum EndsAt {
    /// A complete-or-not record of them.
    Record(MutantEnds),
    /// A live run that gave none to compare: why (a judged program, `unknown`).
    Unusable(String),
    /// A cached program with no ends record: not judged.
    Missing,
}

impl Search<'_, '_> {
    /// Each listed projection's status in `row` (`projections`), and each executed entry's
    /// verdict under each (`projections`); nothing when the flow declares no projection or this
    /// search judges none.
    ///
    /// The programs judged first are those the row's status read (`input.executed`, by candidate;
    /// a later entry for a program replaces an earlier, as its executed entry does) and the valid
    /// tier-1 records the row did not read (`input.records`). Then, while some projection needs a
    /// program of its domain that is not judged under it ([`projection_need`]: the
    /// row's search stopped at its first kill, or a record has no mutant ends record), one
    /// campaign call runs those programs, its records are written as the row's are, and its
    /// tests are judged under every projection; the programs judged only for the projections
    /// are the row's `projection_search` ([`Search::projection_search_value`]). Each projection
    /// judged per program then has the status [`kill_decision`] gives over its domain, with its
    /// recorded killer ([`Projected::recorded`], decision U2). Returns whether a call of the
    /// projections' search met a corpus error: the run then stops after this row, whose own
    /// status, killer and reason stay.
    pub(super) fn project_row(
        &mut self,
        row: &mut Value,
        mutation: &Mutation,
        generation: Option<&CandidateGeneration<'_>>,
        input: &ProjectionInput<'_, '_>,
    ) -> bool {
        let Some(mut projected) = self.projected.take() else {
            return false;
        };
        let listed = std::mem::take(&mut projected.listed);
        let error = self.project_listed(&mut projected, &listed, row, mutation, generation, input);
        projected.listed = listed;
        self.projected = Some(projected);
        self.judge_same_theory(row, input);
        error
    }

    /// The row judged by the invariance pairs that agree at the baseline
    /// ([`crate::invariance::judge_row`]): each pair member's answer under the mutant, from the
    /// row's executed program (its live run's ends, or the ends store for a cached one; a pruned
    /// program has the baseline's ends); a member the row did not execute, or whose ends are not
    /// every end of its run, is undecided.
    fn judge_same_theory(&self, row: &mut Value, input: &ProjectionInput<'_, '_>) {
        if self.same_theory.is_empty() {
            return;
        }
        let Some(projection) = crate::invariance::pair_projection(self.manifest, self.spec) else {
            return;
        };
        let same_theory = &self.same_theory;
        crate::invariance::judge_row(row, same_theory, |id| {
            self.mutant_answer(projection, id, input)
        });
    }

    /// Program `id`'s answer under the row's mutant ([`Search::judge_same_theory`]).
    fn mutant_answer(
        &self,
        projection: &crate::ResultProjection,
        id: &str,
        input: &ProjectionInput<'_, '_>,
    ) -> crate::invariance::Answer {
        use crate::invariance::Answer;
        let Some((c, source)) = input
            .executed
            .iter()
            .find(|(c, _)| self.candidates[*c].id == id)
        else {
            // A program of an earlier slice of the row's call (or of no call): its ends as the
            // ends store holds them, where its run left a record of them.
            let Some(c) = self.candidates.iter().position(|candidate| candidate.id == id) else {
                return Answer::Undecided("the program is no candidate of the run".to_owned());
            };
            return match self.stored_ends(input.identity, c) {
                EndsAt::Record(ends) => self.answer_of_mutant_ends(projection, &ends),
                EndsAt::Unusable(why) => Answer::Undecided(why),
                EndsAt::Missing => Answer::Undecided(
                    "the mutant's run of the program left no ends record (a failed, cut or \
                     unjudged run, or no run)"
                        .to_owned(),
                ),
            };
        };
        let ends = match source {
            // A pruned program's mutant ends are its baseline's (the record proved the agreement).
            Executed::Pruned => {
                return self
                    .same_theory
                    .iter()
                    .find_map(|base| {
                        if base.pair.program == id {
                            Some(base.answers[0].clone())
                        } else if base.pair.same_theory_as == id {
                            Some(base.answers[1].clone())
                        } else {
                            None
                        }
                    })
                    .unwrap_or_else(|| Answer::Undecided("no baseline answer".to_owned()));
            }
            Executed::Live(run @ TestRun::Compared(_), Some(evidence)) => {
                match MutantEnds::of_request(id, run, evidence) {
                    Some(ends) => ends,
                    None => {
                        return Answer::Undecided(
                            "the mutant's run gave no ends to read".to_owned(),
                        );
                    }
                }
            }
            Executed::Live(TestRun::Failed(kind), evidence) => {
                return Answer::Undecided(failed_projection_reason(*kind, *evidence));
            }
            Executed::Live(..) => {
                return Answer::Undecided("the mutant's run gave no ends to read".to_owned());
            }
            Executed::Cached(_) => match self.stored_ends(input.identity, *c) {
                EndsAt::Record(ends) => ends,
                EndsAt::Unusable(why) => return Answer::Undecided(why),
                EndsAt::Missing => {
                    return Answer::Undecided(
                        "the mutant's cached run has no ends record".to_owned(),
                    );
                }
            },
        };
        self.answer_of_mutant_ends(projection, &ends)
    }

    /// A program's answer from the mutant's ends record: undecided where it is not every end.
    fn answer_of_mutant_ends(
        &self,
        projection: &crate::ResultProjection,
        ends: &MutantEnds,
    ) -> crate::invariance::Answer {
        use crate::invariance::Answer;
        if !ends.complete {
            return Answer::Undecided(
                "the mutant's run is not complete (a bound cut a path, a leaf is undecided or an \
                 end has a variable)"
                    .to_owned(),
            );
        }
        match ends.patterns() {
            Ok(patterns) => {
                let projected = patterns
                    .iter()
                    .map(|end| crate::projected::project(&self.spec.result, end))
                    .collect::<Vec<_>>();
                crate::invariance::answer_of_ends(self.manifest, self.spec, projection, &projected)
            }
            Err(why) => Answer::Undecided(why),
        }
    }

    /// [`Search::project_row`] with the listed projections taken out of `projected`.
    fn project_listed(
        &mut self,
        projected: &mut Projected<'_>,
        listed: &[(ProjectionSection, Judge)],
        row: &mut Value,
        mutation: &Mutation,
        generation: Option<&CandidateGeneration<'_>>,
        input: &ProjectionInput<'_, '_>,
    ) -> bool {
        // A row whose status no program decides has it under every projection: no program ran,
        // a status no run gives (invalid, unkillable, equivalent, not-admitted), or a
        // mutant-scope failure, which dominates every test. A `timeout` or an `error` its
        // programs decide is judged per projection, on the projection's domain, as any other.
        // A grammar row its cases decide (R3) is decided by its cases, not by a program: its
        // projections are judged per program whatever ran, and a mutant-scope failure is the
        // failure of the runs its projections need ([`GrammarJudge::failure`]).
        let cases_decided = self
            .grammar
            .as_ref()
            .is_some_and(|grammar| grammar.cases_decided);
        let decisive = |failure: &MutantScopeFailure| {
            !matches!(
                failure,
                MutantScopeFailure::Infrastructure | MutantScopeFailure::LoweringTimeLimit
            )
        };
        // The waived phase's cells are programs that ran too: an empty O's row the phase alone
        // decides ([`Search::waived_alone`]) is judged per projection, its O part empty and its
        // waived programs read after it ([`Self::waived_under`]), as any row's.
        let ran = !input.executed.is_empty()
            || input
                .waived
                .is_some_and(|phase| !phase.cached.is_empty() || phase.call.is_some());
        let mutation_level = !cases_decided
            && (!matches!(
                row["status"].as_str(),
                Some("killed" | "survived" | "unknown" | "timeout" | "error")
            ) || !ran
                || input.scope_failure.is_some());
        if let Some(grammar) = self.grammar.as_mut() {
            grammar.mutation_level = mutation_level;
            if cases_decided {
                grammar.failure = input.scope_failure.filter(decisive);
            }
        }
        let read = input
            .executed
            .iter()
            .map(|(c, _)| *c)
            .collect::<BTreeSet<_>>();
        // The records the row did not read, then the row's programs.
        let extra = input
            .records
            .iter()
            .filter(|(c, _)| !read.contains(c))
            .map(|(c, record)| (*c, Executed::of_record(record)))
            .collect::<Vec<_>>();
        let sources = if mutation_level {
            input.executed.iter().collect::<Vec<_>>()
        } else {
            extra.iter().chain(input.executed).collect::<Vec<_>>()
        };
        let domains = self.domains(listed, input.order);
        let mut judged = vec![BTreeMap::<usize, Verdict>::new(); listed.len()];
        let mut named = self.judge_all(
            projected,
            listed,
            &domains,
            &sources,
            input.identity,
            &mut judged,
        );
        let mut pruned_for_projections: BTreeSet<usize> = input
            .executed
            .iter()
            .filter_map(|(c, exec)| matches!(exec, Executed::Pruned).then_some(*c))
            .collect();
        self.prejudge(listed, &domains, &mut judged);
        // The programs whose run on the mutant the clock stopped, among those judged.
        let mut stopped = BTreeSet::new();
        note_stopped(&mut stopped, &sources);
        let mut stopped_past = BTreeSet::new();
        note_stopped_past(&mut stopped_past, &sources);
        let mut search = input.search.clone();
        let row_killer = (row["status"] == "killed")
            .then(|| row["killer"].as_str().and_then(|id| self.position(id)))
            .flatten();
        let mut calls = Calls::new();
        let mut live = Vec::<(usize, Value)>::new();
        let mut error = None;
        let mut infra_detail: Option<String> = None;
        // Progressive fixed ramp (1, 2, 4, 8, 16, FULL_SLICE_MIN), independent of `--jobs` so
        // serial and parallel runs produce identical `projection_search` calls and records.
        // Each slice runs under `ScheduleMode::Full` so a primary kill never aborts a secondary
        // projection's parallel batch.
        let mut slice_cap = 1usize;
        let mut slice_index = 0usize;
        let mut proj_done = 0usize;
        // `None`: not yet admitted; `Some(None)`: admitted ineligible/refused; `Some(Some(plan))`:
        // eligible prune plan kept across all rounds (e.g. when round 1 only asks `Alone(k)`).
        let mut prune_plan: Option<Option<kink_campaign::PrunePlan>> = None;
        loop {
            if mutation_level {
                break;
            }
            let cut = self.executed_cut(
                projected,
                listed,
                &domains,
                &judged,
                search.as_deref(),
                mutation,
                row_killer,
            );
            let round = self.projection_round(
                projected,
                listed,
                &domains,
                &judged,
                search.as_deref(),
                mutation,
                cut,
            );
            if round.programs.is_empty() {
                break;
            }
            // A memo's row reaches here only when no projection needs a call
            // ([`Search::projections_need_a_call`]).
            let Some(generation) = generation else {
                break;
            };
            if prune_plan.is_none()
                && self.prune
                && self.mode != RunMode::Verify
                && self.starts.is_empty()
                && self.grammar.is_none()
                && !self.in_grammar
            {
                let mut search_learned = false;
                let admitted = match self.admit_mutant(generation) {
                    Ok(kink_campaign::AdmittedMutant::Admitted {
                        prune_plan: plan,
                        ground_witness,
                        ..
                    }) => {
                        if search.is_none()
                            && let Ok(authors) = self.spec.validator.baseline_rule_authors()
                        {
                            let w = EditWitness::of(&ground_witness, &authors);
                            search = Some(self.search_order(input.order, &w, input.target));
                            search_learned = true;
                        }
                        plan.is_eligible().then_some(plan)
                    }
                    _ => None,
                };
                prune_plan = Some(admitted);
                if search_learned {
                    // Recompute `round` under the newly learned canonical `search` order (e.g.
                    // resolving `ProjectionNeed::Order(first)` without a redundant live call).
                    continue;
                }
            }
            if let Some(Some(plan)) = &prune_plan {
                let needed: BTreeSet<usize> = round.programs.iter().copied().collect();
                let pruned_extra = input
                    .order
                    .iter()
                    .copied()
                    .filter(|c| {
                        needed.contains(c)
                            && !read.contains(c)
                            && !extra.iter().any(|(e, _)| e == c)
                            && !pruned_for_projections.contains(c)
                            && !live.iter().any(|(l, _)| l == c)
                    })
                    .filter(|&c| self.candidates[c].pruned_by(plan))
                    .map(|c| (c, Executed::Pruned))
                    .collect::<Vec<_>>();
                if !pruned_extra.is_empty() {
                    let proved = pruned_extra.iter().map(|(c, _)| *c).collect::<Vec<_>>();
                    self.write_pruned(
                        input.identity,
                        mutation,
                        row.as_object_mut().expect("a row is an object"),
                        &proved,
                        None,
                    );
                    pruned_for_projections.extend(pruned_extra.iter().map(|(c, _)| *c));
                    let refs = pruned_extra.iter().collect::<Vec<_>>();
                    let extra_named = self.judge_all(
                        projected,
                        listed,
                        &domains,
                        &refs,
                        input.identity,
                        &mut judged,
                    );
                    for (c, map) in extra_named {
                        named.entry(c).or_default().extend(map);
                    }
                    continue;
                }
            }
            let ordered = search.is_some();
            let total_remaining = round.programs.len();
            let programs = if round.is_alone {
                round.programs
            } else {
                let take = slice_cap.min(total_remaining);
                slice_cap = slice_cap.saturating_mul(2).min(FULL_SLICE_MIN);
                round.programs.into_iter().take(take).collect()
            };
            slice_index += 1;
            let beat = self.progress.projection_slice_started(
                &round.pending,
                proj_done,
                proj_done + total_remaining,
                programs.len(),
            );
            let prev_schedule = std::mem::replace(&mut self.schedule, ScheduleMode::Full);
            let prev_mutant_ran = std::mem::replace(&mut self.mutant_ran, false);
            let call_result = progress::with_heartbeat(beat, calls::programs_finished, || {
                self.call(generation, &programs, input.target)
            });
            self.schedule = prev_schedule;
            self.mutant_ran = prev_mutant_ran;
            let call = match call_result {
                (wall_ms, Err(failure)) => {
                    calls.push((programs, json!("error"), wall_ms));
                    error = Some(failure);
                    break;
                }
                (wall_ms, Ok(call)) => {
                    calls.push((
                        call.order.clone(),
                        json!(status_name(call.mutant.report.status)),
                        wall_ms,
                    ));
                    // The row's search ran this mutant (its own call, or valid outcome records
                    // under the same key), so a failure that stops it before any test, a fact of
                    // the mutant, contradicts it, as `assemble` finds for the row's own calls;
                    // the host's `infrastructure` failure and a lowering time limit (a clock) do
                    // not, and leave the projections that needed the call `undecided`. A grammar
                    // row its cases decided ran no mutant: the failure is that of the runs its
                    // projections need.
                    if let Some(failure) = call.mutant.plan.mutant_failure.filter(decisive) {
                        if cases_decided {
                            if let Some(grammar) = self.grammar.as_mut() {
                                grammar.failure = Some(failure);
                            }
                            break;
                        }
                        error = Some(CorpusError {
                            reason: "outcome-conflict".into(),
                            detail: format!(
                                "a call of the search under the projections over {:?} did not \
                                 run the mutant ({}), which the row's own search ran (its call or \
                                 its cached outcomes): run `{} --verify`",
                                self.ids(&programs),
                                kebab(&format!("{failure:?}")),
                                self.spelling.command(Verb::Run)
                            ),
                        });
                        break;
                    }
                    if infra_detail.is_none() {
                        infra_detail =
                            super::kill::infrastructure_detail(&call.mutant).map(str::to_owned);
                    }
                    call
                }
            };
            if search.is_none() {
                search = call
                    .witness
                    .as_ref()
                    .map(|w| self.search_order(input.order, w, input.target));
            }
            let causes = entry_causes(
                &call,
                self.runner.end_reader(),
                &self.slot_names(),
                self.manifest.budget,
            );
            let opens = entry_opens(&call);
            let records = self.live_records(&call.mutant, &call.differences, &causes, &opens);
            let ends = self.live_ends(&call.mutant);
            self.write_records(
                input.identity,
                mutation,
                row.as_object_mut().expect("a row is an object"),
                &records,
                &ends,
                call.witness.as_ref(),
            );
            let before = judged.iter().map(BTreeMap::len).sum::<usize>();
            let tests = self.live_executed(&call.mutant);
            let tests = tests.iter().collect::<Vec<_>>();
            let verdicts = self.judge_all(
                projected,
                listed,
                &domains,
                &tests,
                input.identity,
                &mut judged,
            );
            note_stopped(&mut stopped, &tests);
            note_stopped_past(&mut stopped_past, &tests);
            let ran = call
                .mutant
                .plan
                .tests
                .iter()
                .filter(|test| test.run != TestRun::SkippedAfterKill)
                .count();
            proj_done += ran;
            self.progress.chains(&call.recording);
            let stuck = judged.iter().map(BTreeMap::len).sum::<usize>() == before
                && (ordered || search.is_none());
            let next_cut = self.executed_cut(
                projected,
                listed,
                &domains,
                &judged,
                search.as_deref(),
                mutation,
                row_killer,
            );
            let next_round = self.projection_round(
                projected,
                listed,
                &domains,
                &judged,
                search.as_deref(),
                mutation,
                next_cut,
            );
            let last = stuck || next_round.programs.is_empty();
            let total = if last {
                proj_done
            } else {
                proj_done + next_round.programs.len()
            };
            self.progress.projection_slice_done(
                &round.pending,
                slice_index,
                proj_done,
                total,
                ran,
                last,
            );
            if self.manifest.run_projections.is_none()
                && row["status"] == "killed"
                && proj_done >= 16
            {
                self.progress
                    .projection_scan_hint(&round.pending, proj_done);
            }
            // A projection's search entry: no KORE, its kill is not the row's. A test the call
            // skipped after its kill is judged under no projection and listed nowhere.
            for mut entry in executed_entries(
                &call,
                self.runner.end_reader(),
                &self.slot_names(),
                self.manifest.budget,
                None,
            ) {
                let Some(c) = entry["program"].as_str().and_then(|id| self.position(id)) else {
                    continue;
                };
                let Some(names) = verdicts.get(&c).filter(|names| {
                    names
                        .iter()
                        .any(|(_, verdict)| !projected::unjudged_verdict(verdict))
                }) else {
                    continue;
                };
                entry["projections"] = names_value(names);
                live.retain(|(again, _)| *again != c);
                live.push((c, entry));
            }
            if stuck {
                // Nothing new is judged and no search order learnt (a mutant-scope failure ran
                // no test).
                break;
            }
        }
        let ids = search.as_deref().unwrap_or(input.order);
        let cut = if mutation_level {
            None
        } else {
            self.executed_cut(
                projected,
                listed,
                &domains,
                &judged,
                search.as_deref(),
                mutation,
                row_killer,
            )
        };
        let mut statuses = listed
            .iter()
            .enumerate()
            .map(|(index, (projection, judge))| match judge {
                _ if mutation_level => ProjectionStatus::of_row(&projection.name, row),
                Judge::Run if projection.domain.is_none() => {
                    ProjectionStatus::of_row(&projection.name, row)
                }
                Judge::Unobservable(reason) => ProjectionStatus {
                    name: projection.name.clone(),
                    status: "unknown".to_owned(),
                    killer: None,
                    reason: Some((*reason).to_owned()),
                },
                // A grammar row's projection whose O part its cases decide (R3).
                _ if self
                    .grammar
                    .as_ref()
                    .and_then(|grammar| grammar.pre(index))
                    .is_some() =>
                {
                    self.grammar
                        .as_ref()
                        .and_then(|grammar| grammar.pre(index))
                        .map(|(status, _)| status.clone())
                        .expect("a decided O part")
                }
                // Under `[run] executed_cells_only`, once a projection kills: on the cells of C up
                // to the cut and the preferred killers run alone ([`executed_killer`]).
                Judge::Run | Judge::Flow(_) | Judge::Accepts | Judge::Count(_)
                    if let Some(cut) = cut
                        && !domains[index].is_empty() =>
                {
                    let order = domains[index].iter().copied().collect::<Vec<_>>();
                    let preferred =
                        self.preferred_killers(projected, projection, &domains[index], mutation);
                    match executed_killer(
                        &order,
                        &judged[index],
                        search.as_deref(),
                        &preferred,
                        cut,
                    ) {
                        Some(killer) => ProjectionStatus {
                            name: projection.name.clone(),
                            status: "killed".to_owned(),
                            killer: Some(self.candidates[killer].id.to_owned()),
                            reason: None,
                        },
                        None => ProjectionStatus {
                            name: projection.name.clone(),
                            status: projected::NOT_JUDGED.to_owned(),
                            killer: None,
                            reason: None,
                        },
                    }
                }
                Judge::Run | Judge::Flow(_) | Judge::Accepts | Judge::Count(_) => {
                    let (decision, _) = self.projection_decision(
                        projected,
                        projection,
                        &domains[index],
                        &judged[index],
                        search.as_deref(),
                        mutation,
                    );
                    // The clock's rule over the programs judged under it (`crate::clock`); a
                    // projection judged flow-side reads the request past the first difference
                    // too.
                    let past = !matches!(judge, Judge::Run);
                    let clock = ids
                        .iter()
                        .find(|c| {
                            domains[index].contains(c)
                                && judged[index].contains_key(c)
                                && (stopped.contains(c) || (past && stopped_past.contains(c)))
                        })
                        .map(|c| {
                            // R3-2: a request the clock stopped past its first difference says so.
                            let past = if stopped.contains(c) {
                                ""
                            } else {
                                " past its first difference"
                            };
                            format!(
                                "the clock (budget.time_ms) stopped the mutant's run of {}{past}",
                                self.candidates[*c].id
                            )
                        });
                    // Under an `accepts` projection a row's met stated rejections it reads nothing
                    // of are agreements of the domain beside O (`Self::stated_agreements`).
                    let stated = matches!(judge, Judge::Accepts)
                        .then(|| self.stated_agreements(projection, self.grammar.is_some()))
                        .unwrap_or_default();
                    let undecided = input.order.iter().any(|c| {
                        projection
                            .membership(&self.manifest.programs[self.candidates[*c].index])
                            .is_undecided()
                    }) || stated.undecided;
                    let status = decision_status(
                        &projection.name,
                        &decision,
                        ids.iter()
                            .filter(|c| domains[index].contains(c))
                            .filter_map(|c| judged[index].get(c)),
                        clock.as_deref(),
                        |c| self.candidates[c].id,
                    );
                    undecided_domain(with_agreements(status, stated.held), undecided)
                }
            })
            .collect::<Vec<_>>();
        // The waived programs, after O's, as the row's own fold reads them (`search::waived`).
        let mut waived_entries = Vec::new();
        if !mutation_level
            && let Some(failure) = self.waived_under(
                projected,
                listed,
                &mut statuses,
                row,
                mutation,
                generation,
                input,
                &mut calls,
                &mut waived_entries,
                &mut infra_detail,
            )
        {
            error.get_or_insert(failure);
        }
        row["projections"] = json!(
            statuses
                .iter()
                .map(ProjectionStatus::value)
                .collect::<Vec<_>>()
        );
        if let Some(entries) = row["executed"].as_array_mut() {
            for entry in entries {
                if let Some(names) = entry["program"]
                    .as_str()
                    .and_then(|id| self.position(id))
                    .filter(|c| read.contains(c))
                    .and_then(|c| named.get(&c))
                {
                    entry["projections"] = names_value(names);
                }
            }
        }
        let row_executed: BTreeSet<usize> = row["executed"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(|entry| entry["program"].as_str().and_then(|id| self.position(id)))
            .collect();
        let slots = self.slot_names();
        // The records and pruned agreements judged only for the projections, in the search order,
        // then the calls' tests.
        let mut entries = ids
            .iter()
            .filter(|_| !mutation_level)
            .filter(|c| !live.iter().any(|(again, _)| again == *c))
            .filter(|c| judged.iter().any(|verdicts| verdicts.contains_key(c)))
            .filter_map(|c| {
                if !read.contains(c)
                    && let Some((_, record)) = input.records.iter().find(|(r, _)| r == c)
                {
                    let mut entry = self.cached_entry(*c, record);
                    if let Some(names) = named.get(c) {
                        entry["projections"] = names_value(names);
                    }
                    return Some(entry);
                }
                if pruned_for_projections.contains(c) && !row_executed.contains(c) {
                    let mut entry = entries::pruned_entry(self.candidates[*c].id, &slots);
                    if let Some(names) = named.get(c) {
                        entry["projections"] = names_value(names);
                    }
                    return Some(entry);
                }
                None
            })
            .collect::<Vec<_>>();
        entries.extend(live.into_iter().map(|(_, entry)| entry));
        entries.extend(waived_entries);
        if !entries.is_empty() || !calls.is_empty() || error.is_some() || infra_detail.is_some() {
            row["projection_search"] = self.projection_search_value(
                &calls,
                entries,
                error.as_ref(),
                infra_detail.as_deref(),
            );
        }
        error.is_some()
    }

    /// Each listed projection's kill by a waived program (`search::waived`), after its O part:
    /// where that part decides no kill (`survived`, `unknown`, `timeout`, or a domain holding no
    /// program of O), the projection is `killed` by the first waived program of its domain, in
    /// `FLOW.toml`'s order, that kills under it, as the row's fold reads the waived programs after
    /// the counting ones. A waived program kills under a projection by the one decision
    /// ([`Search::waived_verdict_under`]) under the projection's view: its answer differs under the
    /// projection (its verdict there is a proved kill), and the ruling does not hold of the
    /// mutant's ends as the projection sees them, each projected by its cells. A projection that
    /// reads no cell of the end the ruling's patterns are checked against (a `trace` projection,
    /// an acceptance, a count, a front end's views) leaves the ruling undecided, so no waived
    /// program kills under it: there the edit may be the specification's correction for all it
    /// sees. A program judged by its ruling is still read there: it counts, and its cell whose
    /// answer differs is undecided, which keeps the projection `unknown` (`ruled-undecided`)
    /// where nothing kills under it. The waived phase is the row's (`input.waived`), else, for a row it did not run on (a
    /// counting program killed it), one run here, its records written and its cells listed in
    /// `entries` and `calls` (the row's `projection_search`). Returns the corpus error its call
    /// met.
    #[allow(clippy::too_many_arguments)]
    fn waived_under(
        &mut self,
        projected: &mut Projected<'_>,
        listed: &[(ProjectionSection, Judge)],
        statuses: &mut [ProjectionStatus],
        row: &mut Value,
        mutation: &Mutation,
        generation: Option<&CandidateGeneration<'_>>,
        input: &ProjectionInput<'_, '_>,
        calls: &mut Calls,
        entries: &mut Vec<Value>,
        infra_detail: &mut Option<String>,
    ) -> Option<CorpusError> {
        let open = |status: &ProjectionStatus| match status.status.as_str() {
            "survived" | "unknown" | "timeout" => true,
            "error" => status.reason.as_deref() == Some("no-comparable-program"),
            _ => false,
        };
        // A projection that reads no cell of the end (an acceptance, a count, a front end's view)
        // gives no waived program a kill, but a program judged by its ruling counts, and its cell
        // there is undecided wherever the mutant's answer differs (DEEPREVIEW K016): so such a
        // projection reads the ruled programs of its domain alone, which keep it `unknown`
        // (`ruled-undecided`) where nothing kills under it.
        let wanted = listed
            .iter()
            .enumerate()
            .filter(|(index, _)| open(&statuses[*index]))
            .filter_map(|(index, (projection, judge))| {
                let reads = reads_cells(projection, judge);
                let domain = self
                    .waived_order()
                    .into_iter()
                    .filter(|c| {
                        (reads || self.ruled(*c))
                            && projection.holds(&self.manifest.programs[self.candidates[*c].index])
                    })
                    .collect::<Vec<_>>();
                (!domain.is_empty()).then_some((index, domain))
            })
            .collect::<Vec<_>>();
        if wanted.is_empty() || self.grammar.is_some() {
            return None;
        }
        let owned;
        let phase = match input.waived {
            Some(phase) => phase,
            None => {
                // A memo's row reaches here only where the stores decide every waived program
                // ([`Search::projections_need_a_call`]).
                if !self.waived_phase()
                    || (generation.is_none() && !self.waived_cells(input.identity).1.is_empty())
                {
                    return None;
                }
                owned = match self.waived_kill(generation, input.identity) {
                    Ok(phase) => phase,
                    Err(error) => return Some(error),
                };
                entries.extend(
                    owned
                        .cached
                        .iter()
                        .map(|(c, record)| self.cached_entry(*c, record)),
                );
                if let Some((order, wall_ms, live)) = &owned.call {
                    if infra_detail.is_none() {
                        *infra_detail =
                            super::kill::infrastructure_detail(&live.mutant).map(str::to_owned);
                    }
                    calls.push((
                        order.clone(),
                        json!(status_name(live.mutant.report.status)),
                        *wall_ms,
                    ));
                    entries.extend(executed_entries(
                        live,
                        self.runner.end_reader(),
                        &self.slot_names(),
                        self.manifest.budget,
                        None,
                    ));
                }
                self.write_records(
                    input.identity,
                    mutation,
                    row.as_object_mut().expect("a row is an object"),
                    &owned.records,
                    &owned.ends,
                    None,
                );
                &owned
            }
        };
        let mut sources = phase
            .cached
            .iter()
            .map(|(c, record)| (*c, Executed::of_record(record)))
            .collect::<Vec<_>>();
        if let Some((_, _, live)) = &phase.call {
            sources.extend(self.live_executed(&live.mutant));
        }
        for (index, domain) in wanted {
            let (projection, judge) = &listed[index];
            let view = match judge {
                Judge::Run => Some(&self.spec.result),
                Judge::Flow(flow) if flow.cells && self.manifest.definition.is_none() => self
                    .spec
                    .projections
                    .get(&projection.name)
                    .and_then(|cells| cells.as_ref().ok()),
                _ => None,
            };
            // The first program judged by its ruling whose cell under the projection the document
            // neither kills nor sets beside (no answer under it, or a difference whose answer the
            // document neither accepts nor refutes under its view): such a cell keeps the
            // projection undecided where nothing kills, as the row's fold does (`ruled_fold`).
            let mut undecided = None;
            let killer = domain.into_iter().find(|&c| {
                let Some((_, source)) = sources.iter().find(|(s, _)| *s == c) else {
                    return false;
                };
                let verdict = self.judge(projected, projection, judge, c, source, input.identity);
                let differs = verdict == Some(Verdict::Killed);
                let ends = match source {
                    Executed::Cached(_) => match self.stored_ends(input.identity, c) {
                        EndsAt::Record(ends) => Some(ends),
                        EndsAt::Unusable(_) | EndsAt::Missing => None,
                    },
                    Executed::Live(run, evidence) => evidence.and_then(|evidence| {
                        MutantEnds::of_request(self.candidates[c].id, run, evidence)
                    }),
                    Executed::Pruned => None,
                };
                let waived = self.waived_verdict_under(c, differs, ends.as_ref(), view);
                if self.ruled(c)
                    && (matches!(verdict, Some(Verdict::Unknown(_)))
                        || waived == super::waived::WaivedVerdict::Undecided)
                {
                    undecided.get_or_insert(c);
                }
                waived == super::waived::WaivedVerdict::Kills
            });
            if let Some(killer) = killer {
                let status = &mut statuses[index];
                status.status = "killed".to_owned();
                status.killer = Some(self.candidates[killer].id.to_owned());
                status.reason = None;
            } else if undecided.is_some() && statuses[index].status == "survived" {
                let status = &mut statuses[index];
                status.status = "unknown".to_owned();
                status.reason = Some(RULED_UNDECIDED.to_owned());
            }
        }
        None
    }

    /// The row's `projection_search`: the calls of the projections' search (`calls`,
    /// `call_wall_ms`, as the row's own), the programs judged only for the projections
    /// (`executed`), when a call met a corpus error (`error`, `{reason, detail}`), and when a call
    /// stopped at mutant-scope `Infrastructure` (`detail`).
    fn projection_search_value(
        &self,
        calls: &Calls,
        executed: Vec<Value>,
        error: Option<&CorpusError>,
        infra_detail: Option<&str>,
    ) -> Value {
        let (calls, wall_ms) = self.calls(calls);
        let mut value = json!({
            "calls": calls,
            "call_wall_ms": wall_ms,
            "executed": executed,
        });
        if let Some(error) = error {
            value["error"] = json!({"reason": error.reason, "detail": error.detail});
        }
        if let Some(detail) = infra_detail {
            value["detail"] = json!(detail);
        }
        value
    }

    /// The programs of `order` (O, corpus order) each listed projection's `domain` holds.
    fn domains(
        &self,
        listed: &[(ProjectionSection, Judge)],
        order: &[usize],
    ) -> Vec<BTreeSet<usize>> {
        listed
            .iter()
            .map(|(projection, _)| {
                order
                    .iter()
                    .copied()
                    .filter(|c| {
                        projection.holds(&self.manifest.programs[self.candidates[*c].index])
                    })
                    .collect()
            })
            .collect()
    }

    /// Judges each of `sources` (a later one for a program replaces an earlier) under every
    /// listed projection whose domain holds its program, into `judged` (one map per projection);
    /// returns, by program, each projection's verdict name ([`Verdict::name`], or
    /// [`projected::OUTSIDE_DOMAIN_VERDICT`] outside its domain) in listed order, for the entries.
    fn judge_all(
        &self,
        projected: &mut Projected<'_>,
        listed: &[(ProjectionSection, Judge)],
        domains: &[BTreeSet<usize>],
        sources: &[&(usize, Executed<'_>)],
        identity: Option<Sha256Digest>,
        judged: &mut [BTreeMap<usize, Verdict>],
    ) -> BTreeMap<usize, Vec<(String, &'static str)>> {
        let mut last = BTreeMap::<usize, &Executed<'_>>::new();
        for (c, source) in sources.iter().copied() {
            if matches!(source, Executed::Live(TestRun::SkippedAfterKill, _)) {
                continue;
            }
            last.insert(*c, source);
        }
        let mut named = BTreeMap::<usize, Vec<(String, &'static str)>>::new();
        for (index, (projection, judge)) in listed.iter().enumerate() {
            for (&c, source) in &last {
                if !domains[index].contains(&c) {
                    // As `compare` names a view outside its domain (`outside-domain`): neither
                    // judged nor counted. A program whose membership of a behavioral domain is
                    // not decided is judged so too, and named apart (`domain-undecided`).
                    if !matches!(judge, Judge::Unobservable(_)) {
                        let program = &self.manifest.programs[self.candidates[c].index];
                        let verdict = if projection.membership(program).is_undecided() {
                            projected::DOMAIN_UNDECIDED_VERDICT
                        } else {
                            projected::OUTSIDE_DOMAIN_VERDICT
                        };
                        named
                            .entry(c)
                            .or_default()
                            .push((projection.name.clone(), verdict));
                    }
                    continue;
                }
                if let Some(verdict) = self.judge(projected, projection, judge, c, source, identity)
                {
                    named
                        .entry(c)
                        .or_default()
                        .push((projection.name.clone(), verdict.name()));
                    judged[index].insert(c, verdict);
                }
            }
        }
        named
    }

    /// The verdict of candidate `c` under `projection` from `source`; `None` where it is not
    /// judged (a projection that observes nothing, a test skipped after the run's kill, a cells
    /// difference or an acceptance whose mutant ends no store holds).
    ///
    /// An `unknown` verdict judged from a request that something ended past the run's first
    /// difference (the work bound, the clock, a failure, or an exclusion of its run past that
    /// point) gives that as its reason, with, under a metric, the count the request reached and
    /// the baseline's (Foldiboy round 3, R3-2, [`projected::Request::past_reason`]): live and
    /// cached alike, since both read the request's members. Where that is not why the verdict is
    /// undecided (a metric whose baseline has no count, a point the request reached that is not
    /// decided, [`projected::Request::past_explains`]) the verdict keeps its own reason.
    fn judge(
        &self,
        projected: &mut Projected<'_>,
        projection: &ProjectionSection,
        judge: &Judge,
        c: usize,
        source: &Executed<'_>,
        identity: Option<Sha256Digest>,
    ) -> Option<Verdict> {
        let verdict = self.judge_source(projected, projection, judge, c, source, identity)?;
        // An acceptance the definition's missing `finished` end leaves undecided is undecided
        // however far the request went.
        if !matches!(verdict, Verdict::Unknown(_))
            || matches!(judge, Judge::Run | Judge::Unobservable(_))
            || verdict == Verdict::Unknown(projected::NO_FINISHED_END.to_owned())
        {
            return Some(verdict);
        }
        let request = match source {
            Executed::Live(TestRun::Compared(_), evidence) => {
                request_of(*evidence, self.stops_of(c))
            }
            Executed::Cached(record) => record.request_for(self.stops_of(c)).cloned(),
            Executed::Live(..) | Executed::Pruned => None,
        };
        let Some(request) = request else {
            return Some(verdict);
        };
        let baseline = match judge {
            Judge::Count(count) => self.rows[self.candidates[c].index]
                .record
                .as_ref()
                .and_then(|record| crate::metric::definition_value(count, record).ok()),
            _ => None,
        };
        if !request.past_explains(judge, baseline.is_some()) {
            return Some(verdict);
        }
        let then = match judge {
            Judge::Count(count) => {
                let reached = request
                    .channel(count.channel())
                    .and_then(|channel| channel.count)
                    .map(|(reached, _)| format!("count {reached}"));
                let baseline = baseline.map(|baseline| format!("baseline {baseline}"));
                let parts = reached.into_iter().chain(baseline).collect::<Vec<_>>();
                (!parts.is_empty()).then(|| parts.join(", "))
            }
            _ => None,
        };
        Some(
            request
                .past_reason(self.candidates[c].id, then.as_deref())
                .map_or(verdict, Verdict::Unknown),
        )
    }

    /// [`Self::judge`] before an `unknown` reason names what ended the request past its first
    /// difference.
    fn judge_source(
        &self,
        projected: &mut Projected<'_>,
        projection: &ProjectionSection,
        judge: &Judge,
        c: usize,
        source: &Executed<'_>,
        identity: Option<Sha256Digest>,
    ) -> Option<Verdict> {
        let id = self.candidates[c].id;
        match (judge, source) {
            (Judge::Unobservable(_), _) | (_, Executed::Live(TestRun::SkippedAfterKill, _)) => None,
            (_, Executed::Live(TestRun::Failed(kind), evidence)) => {
                Some(Verdict::Unknown(failed_projection_reason(*kind, *evidence)))
            }
            (Judge::Run, Executed::Live(TestRun::Compared(outcomes), _)) => {
                Some(Verdict::of_run(outcomes))
            }
            (Judge::Run, Executed::Cached(record)) => Some(Verdict::of_run(&record.slots)),
            (Judge::Run, Executed::Pruned) | (Judge::Flow(_), Executed::Pruned) => {
                Some(Verdict::Agree)
            }
            (Judge::Accepts, Executed::Pruned) => {
                let baseline = projected::baseline_acceptance(
                    &self.rows[self.candidates[c].index].row,
                    self.finished.get(),
                );
                Some(match baseline {
                    crate::compare::Acceptance::NotCompared(reason) => {
                        Verdict::Unknown(projected::unknown_reason(&reason))
                    }
                    _ => Verdict::Agree,
                })
            }
            (Judge::Count(count), Executed::Pruned) => {
                let baseline = self.rows[self.candidates[c].index]
                    .record
                    .as_ref()
                    .ok_or_else(|| {
                        "the baseline's run of the program has no result record".to_owned()
                    })
                    .and_then(|record| crate::metric::definition_value(count, record));
                Some(match baseline {
                    Ok(_) => Verdict::Agree,
                    Err(reason) => Verdict::Unknown(reason),
                })
            }
            (Judge::Accepts, Executed::Live(run @ TestRun::Compared(_), evidence)) => self
                .accepts_verdict(c, || {
                    evidence
                        .and_then(|evidence| MutantEnds::of_request(id, run, evidence))
                        .map_or_else(
                            || {
                                EndsAt::Unusable(
                                    "the mutant's run gave no ends to read (a slot or side timed \
                                     out or failed, or its judgement was refused)"
                                        .to_owned(),
                                )
                            },
                            EndsAt::Record,
                        )
                }),
            (Judge::Accepts, Executed::Cached(record)) => self.accepts_verdict(c, || {
                if record.slots.is_empty()
                    || record.slots.iter().any(|slot| {
                        matches!(
                            slot,
                            OracleOutcome::Timeout
                                | OracleOutcome::Error
                                | OracleOutcome::Incomparable
                        )
                    })
                {
                    // No run with such a slot has an ends record (`MutantEnds::of`).
                    return EndsAt::Unusable(
                        "the mutant's run gave no ends to read (a slot timed out, failed or \
                             was incomparable)"
                            .to_owned(),
                    );
                }
                self.stored_ends(identity, c)
            }),
            (Judge::Count(count), Executed::Live(run @ TestRun::Compared(outcomes), evidence)) => {
                let position =
                    observation_verdict_of(*evidence).and_then(|verdict| verdict.position.as_ref());
                let request = request_of(*evidence, self.stops_of(c));
                let read = request
                    .as_ref()
                    .and_then(|request| request.channel(count.channel()));
                let slot = read.map_or_else(
                    || projected::ObservationSlot {
                        outcome: outcomes.get(2).copied(),
                        channel: position.map(|position| position.channel.clone()),
                        index: position.map(|position| position.index),
                        at_end: position.is_some_and(|position| position.at_end),
                        of_sets: position.is_some_and(|position| position.outside.is_some()),
                        horizon: observation_verdict_of(*evidence)
                            .is_some_and(|verdict| verdict.horizon.contains_key(count.channel())),
                        log: self.counts_a_log(count),
                        undefined: None,
                        count: None,
                        passed: None,
                        reached: None,
                    },
                    |read| projected::ObservationSlot::of_channel(read, self.counts_a_log(count)),
                );
                self.count_verdict(c, count, slot, || {
                    evidence
                        .and_then(|evidence| MutantEnds::of_request(id, run, evidence))
                        .map_or_else(
                            || {
                                EndsAt::Unusable(
                                    "the mutant's run gave no record of its ends (a slot or side \
                                     timed out or failed, or its judgement was refused)"
                                        .to_owned(),
                                )
                            },
                            EndsAt::Record,
                        )
                })
            }
            (Judge::Count(count), Executed::Cached(record)) => {
                let position = &record.observation["position"];
                let read = record
                    .request_for(self.stops_of(c))
                    .and_then(|request| request.channel(count.channel()));
                let slot = read.map_or_else(
                    || projected::ObservationSlot {
                        outcome: record.slots.get(2).copied(),
                        channel: position["channel"].as_str().map(str::to_owned),
                        index: position["index"]
                            .as_u64()
                            .and_then(|index| usize::try_from(index).ok()),
                        at_end: position["at_end"] == true,
                        of_sets: position
                            .get("outside")
                            .is_some_and(|outside| !outside.is_null()),
                        horizon: record.observation["horizon"].get(count.channel()).is_some(),
                        log: self.counts_a_log(count),
                        undefined: None,
                        count: None,
                        passed: None,
                        reached: None,
                    },
                    |read| projected::ObservationSlot::of_channel(read, self.counts_a_log(count)),
                );
                self.count_verdict(c, count, slot, || self.stored_ends(identity, c))
            }
            (Judge::Flow(flow), Executed::Live(run @ TestRun::Compared(outcomes), evidence)) => {
                let channel = evidence
                    .and_then(|evidence| observation_verdict(&evidence.notes))
                    .and_then(|verdict| verdict.position.as_ref())
                    .map(|position| position.channel.clone());
                let request = request_of(*evidence, self.stops_of(c));
                projected::verdict_of(flow, outcomes, channel.as_deref(), request.as_ref(), || {
                    let ends = evidence
                        .and_then(|evidence| MutantEnds::of_request(id, run, evidence))
                        .map_or_else(
                            || {
                                EndsAt::Unusable(
                                    "the mutant's run gave no ends to compare (a slot or side \
                                     timed out or failed, or its judgement was refused)"
                                        .to_owned(),
                                )
                            },
                            EndsAt::Record,
                        );
                    self.cells_verdict(projected, projection, c, ends)
                })
            }
            (Judge::Flow(flow), Executed::Cached(record)) => {
                let channel = record.observation["position"]["channel"].as_str();
                let request = record.request_for(self.stops_of(c));
                // A record whose request this program's own (cut) request does not reach holds
                // ends that request does not reach either: the program is then judged live where
                // a cells difference needs its ends (step 4c).
                let reached = request.is_some() || record.request.is_none();
                projected::verdict_of(flow, &record.slots, channel, request, || {
                    let ends = if reached {
                        self.stored_ends(identity, c)
                    } else {
                        EndsAt::Missing
                    };
                    self.cells_verdict(projected, projection, c, ends)
                })
            }
        }
    }

    /// What [`kill_decision`] decides for `projection` over its domain (`domain`, candidates)
    /// from its judged programs (`judged`), in the search order `search` restricted to the
    /// domain, with the projection's recorded killer for `mutation` (decision U2), and what it
    /// needs judged while it does not decide ([`projection_need`]).
    fn projection_decision(
        &self,
        projected: &Projected<'_>,
        projection: &ProjectionSection,
        domain: &BTreeSet<usize>,
        judged: &BTreeMap<usize, Verdict>,
        search: Option<&[usize]>,
        mutation: &Mutation,
    ) -> (Tier1, ProjectionNeed) {
        let order = domain.iter().copied().collect::<Vec<_>>();
        let search = search.map(|search| {
            search
                .iter()
                .copied()
                .filter(|c| domain.contains(c))
                .collect::<Vec<_>>()
        });
        let preferred = self.preferred_killers(projected, projection, domain, mutation);
        projection_need(&order, judged, search.as_deref(), &preferred, self.schedule)
    }

    /// The preferred killers of `projection` for `mutation` over its domain `domain`, in the
    /// order [`kill_decision`] tries them: the `--try` hint, then its recorded killer.
    fn preferred_killers(
        &self,
        projected: &Projected<'_>,
        projection: &ProjectionSection,
        domain: &BTreeSet<usize>,
        mutation: &Mutation,
    ) -> Vec<usize> {
        let proj_lock = projected
            .recorded
            .get(&mutation.id)
            .and_then(|killers| killers.get(&projection.name))
            .map(String::as_str);
        let row_lock = self.recorded.get(&mutation.id).map(String::as_str);
        // Smart-seed `--try` ahead of `proj_lock` (never overwriting `proj_lock`) when the hinted
        // program is a comparable candidate in this projection's domain and this projection has no
        // distinct projection-specific lock killer; if `--try` agrees under this projection,
        // `kill_decision` / `projection_need` falls back to `proj_lock` before scanning `C`.
        let mut preferred = Vec::with_capacity(2);
        if let Some(t) = self.try_candidate(&mutation.id)
            && domain.contains(&t)
            && (proj_lock.is_none() || proj_lock == row_lock)
        {
            preferred.push(t);
        }
        if let Some(k) = proj_lock.and_then(|program| self.position(program))
            && domain.contains(&k)
            && !preferred.contains(&k)
        {
            preferred.push(k);
        }
        preferred
    }

    /// Where the search under the projections stops under `[run] executed_cells_only`
    /// ([`ExecutedCut`]): a first-kill row of a rule mutation some listed projection is decided
    /// killed in, by [`kill_decision`] over its judged programs, or, for a projection whose
    /// observation is the search's own, by the row's killer (`row_killer`). `None` without the
    /// key, under `--full` (every cell is run), for a grammar row (judged by its cases, as
    /// before the key), and where no projection is killed yet.
    #[allow(clippy::too_many_arguments)]
    fn executed_cut(
        &self,
        projected: &Projected<'_>,
        listed: &[(ProjectionSection, Judge)],
        domains: &[BTreeSet<usize>],
        judged: &[BTreeMap<usize, Verdict>],
        search: Option<&[usize]>,
        mutation: &Mutation,
        row_killer: Option<usize>,
    ) -> Option<ExecutedCut> {
        if !self.manifest.run_executed_cells_only
            || self.schedule != ScheduleMode::FirstKill
            || self.grammar.is_some()
        {
            return None;
        }
        let mut killers = Vec::new();
        for (index, (projection, judge)) in listed.iter().enumerate() {
            match judge {
                Judge::Unobservable(_) => {}
                Judge::Run if projection.domain.is_none() => killers.extend(row_killer),
                Judge::Run | Judge::Flow(_) | Judge::Accepts | Judge::Count(_) => {
                    if let (
                        Tier1::Decided {
                            killer: Some(killer),
                            ..
                        },
                        _,
                    ) = self.projection_decision(
                        projected,
                        projection,
                        &domains[index],
                        &judged[index],
                        search,
                        mutation,
                    ) {
                        killers.push(killer);
                    }
                }
            }
        }
        ExecutedCut::of(&killers, search)
    }

    /// The programs the next call of the projections' search runs, in the search order `search`
    /// (corpus order while C is unknown): the recorded killers some projection needs alone, else
    /// every program some projection needs; empty when no projection needs one. Past a cut
    /// (`cut`, [`ExecutedCut`]) only the recorded killers alone.
    fn projection_round(
        &self,
        projected: &Projected<'_>,
        listed: &[(ProjectionSection, Judge)],
        domains: &[BTreeSet<usize>],
        judged: &[BTreeMap<usize, Verdict>],
        search: Option<&[usize]>,
        mutation: &Mutation,
        cut: Option<ExecutedCut>,
    ) -> ProjectionRound {
        let mut alone = BTreeSet::new();
        let mut run = BTreeSet::new();
        let mut alone_pending = Vec::new();
        let mut run_pending = Vec::new();
        for (index, (projection, judge)) in listed.iter().enumerate() {
            let searched = match judge {
                Judge::Flow(_) | Judge::Accepts | Judge::Count(_) => true,
                Judge::Run => projection.domain.is_some(),
                Judge::Unobservable(_) => false,
            };
            // A grammar row's projection whose O part its cases decide needs no run, but under
            // `Full`, where each run of its domain is a cell (R3).
            let decided = self
                .grammar
                .as_ref()
                .is_some_and(|grammar| grammar.pre(index).is_some());
            if !searched || (decided && self.schedule != ScheduleMode::Full) {
                continue;
            }
            match self
                .projection_decision(
                    projected,
                    projection,
                    &domains[index],
                    &judged[index],
                    search,
                    mutation,
                )
                .1
            {
                ProjectionNeed::Nothing => {}
                // Past the cut a projection runs only its preferred killer, alone, which keeps
                // its recorded kill as a cold search of C up to the cut finds it.
                ProjectionNeed::Run(_) | ProjectionNeed::Order(_) if cut.is_some() => {}
                ProjectionNeed::Alone(c) => {
                    alone.insert(c);
                    alone_pending.push(projection.name.clone());
                }
                ProjectionNeed::Run(programs) => {
                    if !programs.is_empty() {
                        run.extend(programs);
                        run_pending.push(projection.name.clone());
                    }
                }
                ProjectionNeed::Order(c) => {
                    run.insert(c);
                    run_pending.push(projection.name.clone());
                }
            }
        }
        let is_alone = !alone.is_empty();
        let (programs, pending) = if is_alone {
            (alone, alone_pending)
        } else {
            (run, run_pending)
        };
        let mut programs = programs.into_iter().collect::<Vec<_>>();
        if let Some(search) = search {
            programs.sort_by_key(|c| search.iter().position(|s| s == c));
        }
        ProjectionRound {
            programs,
            pending,
            is_alone,
        }
    }

    /// Whether the projections' search of a row tier 1 decides from `records` (every valid record
    /// of O) needs a campaign call: a memo's facts carry no generation, so such a row is resolved
    /// live ([`Search::search_facts`]). The same judgement [`Search::project_row`] makes.
    pub(super) fn projections_need_a_call(
        &mut self,
        mutation: &Mutation,
        order: &[usize],
        search: Option<&[usize]>,
        identity: Option<Sha256Digest>,
        records: &[(usize, OutcomeRecord)],
        row_killer: Option<usize>,
    ) -> bool {
        let Some(mut projected) = self.projected.take() else {
            return false;
        };
        let listed = std::mem::take(&mut projected.listed);
        let sources = records
            .iter()
            .map(|(c, record)| (*c, Executed::of_record(record)))
            .collect::<Vec<_>>();
        let domains = self.domains(&listed, order);
        let mut judged = vec![BTreeMap::<usize, Verdict>::new(); listed.len()];
        self.judge_all(
            &mut projected,
            &listed,
            &domains,
            &sources.iter().collect::<Vec<_>>(),
            identity,
            &mut judged,
        );
        self.prejudge(&listed, &domains, &mut judged);
        // A projection whose O part kills nothing reads the waived programs of its domain
        // ([`Self::waived_under`]), which run live where the stores do not decide them.
        let waived = self.grammar.is_none()
            && self.waived_phase()
            && listed.iter().any(|(projection, judge)| {
                reads_cells(projection, judge)
                    || self.waived_order().into_iter().any(|c| {
                        self.ruled(c)
                            && projection.holds(&self.manifest.programs[self.candidates[c].index])
                    })
            })
            && !self.waived_cells(identity).1.is_empty();
        let cut = self.executed_cut(
            &projected, &listed, &domains, &judged, search, mutation, row_killer,
        );
        let waived = waived && cut.is_none();
        let need = waived
            || !self
                .projection_round(
                    &projected, &listed, &domains, &judged, search, mutation, cut,
                )
                .programs
                .is_empty();
        projected.listed = listed;
        self.projected = Some(projected);
        need
    }

    /// Each program of an `accepts` projection's domain (`domains`) whose baseline acceptance is
    /// not decided, judged with no run into `judged` where nothing judged it: an `accepts`
    /// verdict needs both sides decided, so no mutant run decides it, and it is `unknown` with
    /// the baseline's reason ([`Self::accepts_verdict`], [`projected::unknown_reason`]:
    /// `no-finished-end` where the definition's missing `finished` end is why). So the search
    /// under the projections runs no such program for it, and its stop set does not wait on it
    /// ([`stop_sets`]).
    fn prejudge(
        &self,
        listed: &[(ProjectionSection, Judge)],
        domains: &[BTreeSet<usize>],
        judged: &mut [BTreeMap<usize, Verdict>],
    ) {
        for (index, (_, judge)) in listed.iter().enumerate() {
            if !matches!(judge, Judge::Accepts) {
                continue;
            }
            for &c in &domains[index] {
                if judged[index].contains_key(&c) {
                    continue;
                }
                let row = &self.rows[self.candidates[c].index].row;
                if let crate::compare::Acceptance::NotCompared(reason) =
                    projected::baseline_acceptance(row, self.finished.get())
                {
                    judged[index].insert(c, Verdict::Unknown(projected::unknown_reason(&reason)));
                }
            }
        }
    }

    /// The tests of a live call's run, each with the mutant's evidence of its pair, by candidate.
    pub(super) fn live_executed<'r>(&self, run: &'r MutantRun) -> Vec<(usize, Executed<'r>)> {
        run.plan
            .tests
            .iter()
            .filter_map(|test| {
                let evidence = run
                    .evidence
                    .iter()
                    .find(|evidence| evidence.test_id == test.test_id);
                Some((
                    self.position(&test.test_id)?,
                    Executed::Live(&test.run, evidence),
                ))
            })
            .collect()
    }

    /// A row with no `projections` yet (a row no program decides: invalid, unkillable,
    /// equivalent, a corpus error, ...) gets the row's own status under every listed projection,
    /// when this search judges under projections.
    pub(super) fn fill_projections(&self, row: &mut Value) {
        let Some(projected) = &self.projected else {
            return;
        };
        if row.get("projections").is_none() {
            row["projections"] = json!(
                projected
                    .listed
                    .iter()
                    .map(|(projection, _)| ProjectionStatus::of_row(&projection.name, row).value())
                    .collect::<Vec<_>>()
            );
        }
        ensure_directions(row);
    }

    /// The mutant's ends record of candidate `c` in the ends store, where it serves the program's
    /// bound of polls; [`EndsAt::Missing`] otherwise.
    fn stored_ends(&self, identity: Option<Sha256Digest>, c: usize) -> EndsAt {
        self.ends
            .as_ref()
            .zip(identity)
            .and_then(|(store, identity)| {
                store.read(identity, &self.candidates[c].digest.to_string())
            })
            .filter(|ends| ends.polls.serves(self.poll_bound(&self.candidates[c])))
            .map_or(EndsAt::Missing, EndsAt::Record)
    }

    /// The verdict of candidate `c` under an `accepts` projection ([`projected::accepts_verdict`]):
    /// the baseline's acceptance from its program row first, so that a program whose baseline
    /// accepts nothing knowable reads no mutant end; then the mutant's from its ends (`ends`),
    /// classed by the front end's renderer, the baseline definition's functions of its ends.
    /// `None` where the mutant's ends are not at hand (a cached program with no ends record).
    fn accepts_verdict(&self, c: usize, ends: impl FnOnce() -> EndsAt) -> Option<Verdict> {
        let finished = self.finished.get();
        let baseline =
            projected::baseline_acceptance(&self.rows[self.candidates[c].index].row, finished);
        if let crate::compare::Acceptance::NotCompared(reason) = &baseline {
            return Some(Verdict::Unknown(projected::unknown_reason(reason)));
        }
        let (mutant, ends) = match ends() {
            EndsAt::Record(ends) => (
                projected::mutant_acceptance(
                    &ends,
                    &self.spec.result,
                    self.manifest.stop.is_some(),
                    finished,
                    |ends| {
                        self.spec.declared_ends(
                            &self.manifest.end_renderer,
                            ends,
                            &self.spec.result.observable_left_out,
                        )
                    },
                ),
                Some(ends),
            ),
            EndsAt::Unusable(reason) => (Err(reason), None),
            EndsAt::Missing => return None,
        };
        let verdict = projected::accepts_verdict(&baseline, mutant);
        // The same ticket on both sides agrees; a difference beside it is unknown (a8's ruling).
        Some(match &ends {
            Some(ends) => projected::at_same_ticket(ends, verdict),
            None => verdict,
        })
    }

    /// Whether the channel `count` counts is a log of `[observe]` (read again where a path
    /// ends, `projected::ObservationSlot::log`).
    fn counts_a_log(&self, count: &crate::manifest::Count) -> bool {
        self.manifest
            .observe
            .as_ref()
            .is_some_and(|observe| observe.logs.iter().any(|log| log.name == count.channel()))
    }

    /// The verdict of candidate `c` under a definition-sourced metric counting `count`
    /// ([`projected::count_verdict`]): the baseline's count from the program's current result
    /// record, and the mutant's observation slot (`slot`), which a live run and an outcome record
    /// state alike; where the slot reads a closure below the baseline's count
    /// ([`projected::ObservationSlot::reads_closure`]), whether the mutant's every path takes an
    /// undefined step, from its ends record (`ends`; the runner closes the channel by UNDEF
    /// exactly where the run's ends are empty and a path takes one). `None` where that record is
    /// not at hand (a cached program with no ends record), so the program runs again where the
    /// projection needs it.
    fn count_verdict(
        &self,
        c: usize,
        count: &crate::manifest::Count,
        mut slot: projected::ObservationSlot,
        ends: impl FnOnce() -> EndsAt,
    ) -> Option<Verdict> {
        let baseline = self.rows[self.candidates[c].index]
            .record
            .as_ref()
            .ok_or_else(|| "the baseline's run of the program has no result record".to_owned())
            .and_then(|record| crate::metric::definition_value(count, record));
        if let Ok(value) = &baseline
            && slot.reads_closure(count.channel(), *value)
        {
            match ends() {
                EndsAt::Record(ends) => {
                    slot.undefined = Some(ends.undefined_steps && ends.ends.is_empty());
                }
                EndsAt::Unusable(reason) => return Some(Verdict::Unknown(reason)),
                EndsAt::Missing => return None,
            }
        }
        Some(projected::count_verdict(count, baseline, &slot))
    }

    /// The verdict under `projection` of candidate `c`'s cells slot, which distinguished the
    /// mutant: the baseline's ends and the mutant's (`ends`) compared under the projection's
    /// cells and views; `None` when the mutant's ends are not at hand.
    fn cells_verdict(
        &self,
        projected: &mut Projected<'_>,
        projection: &ProjectionSection,
        c: usize,
        ends: EndsAt,
    ) -> Option<Verdict> {
        let ends = match ends {
            EndsAt::Record(ends) => ends,
            EndsAt::Unusable(reason) => return Some(Verdict::Unknown(reason)),
            EndsAt::Missing => return None,
        };
        let mutant = match projected::mutant_side(&ends, &self.spec.result) {
            Ok(mutant) => mutant,
            Err(reason) => return Some(Verdict::Unknown(reason)),
        };
        // A difference beside one ticket on both sides is never a kill (a8's ruling).
        let at_ticket = |verdict| projected::at_same_ticket(&ends, verdict);
        let baseline = match projected
            .baselines
            .entry(c)
            .or_insert_with(|| self.baseline_ends(c, projected.execution, &projected.cache))
        {
            Ok(baseline) => &*baseline,
            Err(reason) => return Some(Verdict::Unknown(reason.clone())),
        };
        if self.manifest.definition.is_none() {
            return Some(match self.spec.projections.get(&projection.name) {
                Some(Ok(cells)) => at_ticket(projected::native_cells(cells, baseline, &mutant)),
                Some(Err(reason)) => Verdict::Unknown(format!(
                    "the projection's cells name no comparison: {reason}"
                )),
                None => Verdict::Unknown("the projection compares no cells of the end".to_owned()),
            });
        }
        let Some(vocabulary) = projected.vocabulary else {
            return Some(Verdict::Unknown(
                "the front end compares no ends under a projection".to_owned(),
            ));
        };
        Some(
            match vocabulary.compare_ends(&EndsQuestion {
                projection,
                baseline,
                mutant: &mutant,
                not_compared: &self.spec.result.not_compared,
            }) {
                Ok(EndsJudged::Equal) => Verdict::Agree,
                Ok(EndsJudged::Different(_)) => at_ticket(Verdict::Killed),
                Ok(EndsJudged::Inconclusive(reason)) | Err(reason) => Verdict::Unknown(reason),
            },
        )
    }

    /// Candidate `c`'s baseline ends as its record keeps them (each left-out cell `\top`, the
    /// counter erased): this command's live run of it when it made one, else its stored record,
    /// as `compare` reads the definition's side.
    fn baseline_ends(
        &self,
        c: usize,
        execution: ExecutionDigest,
        cache: &Path,
    ) -> Result<BTreeSet<Pattern>, String> {
        let candidate = &self.candidates[c];
        let row = &self.rows[candidate.index];
        // The stored record first, so that a baseline is never run again only for its ends.
        let stored = row.inputs.as_ref().and_then(|inputs| {
            crate::results::current_record(
                self.manifest,
                execution,
                &self.manifest.programs[candidate.index],
                inputs,
                cache,
            )
            .and_then(|record| {
                crate::results::record_final_configuration(&record)
                    .map(|terms| terms.into_iter().map(str::to_owned).collect::<Vec<_>>())
            })
        });
        let texts = stored.or_else(|| {
            row.test.as_ref().and_then(|test| {
                self.runner
                    .run(test.clone())
                    .final_terms()
                    .map(|terms| terms.into_iter().map(str::to_owned).collect())
            })
        });
        let texts = texts.ok_or_else(|| {
            "the baseline's record holds no ends this command can read".to_owned()
        })?;
        texts
            .iter()
            .map(|text| {
                k_rust::kore::parser::parse_pattern(text)
                    .map_err(|error| format!("a baseline end does not parse: {error}"))
            })
            .collect()
    }
}

/// The `Unknown` reason for a failed live test under a secondary projection (`judge_source`).
pub(super) fn failed_projection_reason(
    kind: kink_campaign::ExecutionFailureKind,
    evidence: Option<&TestEvidence>,
) -> String {
    let base = format!("the mutant's run failed (`{}`)", kebab(&format!("{kind:?}")));
    if kind == kink_campaign::ExecutionFailureKind::Infrastructure {
        crate::report::append_infrastructure_detail(
            base,
            evidence.and_then(|evidence| evidence.notes.infrastructure_detail.as_deref()),
        )
    } else {
        base
    }
}
