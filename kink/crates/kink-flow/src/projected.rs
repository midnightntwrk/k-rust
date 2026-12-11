//! Kills judged under each projection `run` lists (projections package, PJ-11; `[run]
//! projections`, [`crate::FlowManifest::run_projections`]).
//!
//! `run`'s search compares every mutant with the baseline by the run's own slots: the exit stop,
//! the record's cells (the union of the cells the declared projections compare, every observable
//! cell when one keeps them all) and every channel of `[observe]`. A projection observes a
//! function of what those slots compare: some of the record's cells, functions of those cells
//! evaluated in one fixed observer (`views`, `observer`), some of the channels. So a difference
//! under an `end` or `trace` projection is a difference under the run's slots, and an agreement
//! of the run's slots is an agreement under it; such a projection can turn a kill into a
//! survival, never the reverse. An `accepts` projection is the exception: under `[stop]` whether
//! an end is accepted depends on how a path reached it (`halt`), which no slot compares.
//!
//! How each listed projection is judged ([`Judge`]):
//!
//! - A projection whose observation is the run's own ([`Judge::Run`]: kind `end`, no `views` or
//!   `observer`, the record's cells, every `[observe]` channel) takes the row's status, killer
//!   and reason as they are: the runner's slot verdict is its verdict, one-sided kills included.
//!   The implicit `default` of a flow that declares no projection is judged by nothing in this
//!   module: such a flow's rows carry no `projections` member at all.
//! - Any other `end` or `trace` projection is judged flow-side per executed program
//!   ([`verdict_of`]). The mutant's request of the program went on past its first decided
//!   difference wherever a projection judged there does not read that difference's channel
//!   (Foldiboy round 2, R2-1: the program's stop set, `crate::search`'s `stop_sets`), so the
//!   projection reads the request ([`Request`], kink-campaign `Outcome`): its end slots (the exit
//!   stop, which every `end` projection reads, and the cells slot) and each channel it reads,
//!   judged alone. A decided difference on a channel it reads kills, on the facts of the point it
//!   was found at (the mark kink-campaign latched it at, or the leaf the request ended at),
//!   whatever the request met after it; an agreement of every slot and channel it reads is an
//!   agreement; a difference on a channel it does not read decides nothing by itself, and the end
//!   slots the request reached decide. Where the request's cells slot distinguished and the
//!   projection reads cells, the two sides' ends decide: the baseline's as its record keeps them,
//!   the mutant's request's as the live call's evidence or the mutant ends store holds them
//!   ([`crate::mutant_ends`]), compared under the projection's cells and views by the front end
//!   ([`crate::compare::Vocabulary::compare_ends`]), or, in a K flow, natively by the
//!   projection's own cell projection ([`crate::admit::AdmittedSpec::projections`]). A mutant
//!   whose request proved its run never ends (a settled return of its one path) has the empty set
//!   of ends, which differs from a baseline with ends. A work bound, the clock or a failure past
//!   the first difference leaves what the request did not reach `unknown`.
//!   The mutant's ends are compared only where they are every end of its run ([`mutant_side`]),
//!   so a one-sided kill (a run its work budget cut, kink-campaign `OneSided`) is never re-judged
//!   through the projection's cells or views: a one-sided difference of the cells slot is
//!   `unknown` under it. A one-sided difference of the exit stop slot kills under every `end`
//!   projection, which reads that slot as the search does, with no view applied.
//!   Where no request is at hand (a flow without `[observe]`, whose run's own slots are its whole
//!   run, or an outcome record of a request its first difference ended, `cut`, which serves only
//!   a program every projection judged on which reads every channel) the run's own slots are
//!   read.
//! - An `accepts` projection ([`Judge::Accepts`]) is judged per executed program from the two
//!   sides' ends, whatever the slots say: a program kills under it where the baseline and the
//!   mutant differ in whether they accept it ([`accepts_verdict`]), each side's acceptance by
//!   phase 0's rule (`crate::compare::ends_acceptance_of`: an end reached at the stop, or of a
//!   declared `finished` class, is accepted; one of a declared `refused` class is rejected; any
//!   other end, a gap, is rejected where the definition declares a `finished` end, and decides
//!   nothing where it declares none, since a completed run is then not told from one with no
//!   rule, reason [`NO_FINISHED_END`]). So a program both sides end at the stop agrees, and one
//!   a declared refusal ends on one side and the stop on the other kills, whatever the
//!   definition declares. The class of each end is read by the baseline definition's own
//!   declared-end functions (the front end's renderer, `crate::evidence::EndRenderer::
//!   declared_ends`) for both sides, one fixed observer, so an edit of a declared end's function
//!   changes no class. The mutant's ends are its request's, which went on to its end (an
//!   `accepts` projection empties the program's stop set); a request proven never to end has the
//!   empty set of ends, whose acceptance no rule defines, so the program is `unknown` there.
//!   A program the definition rejects before it runs, as its met statement says (`expect =
//!   { rejected = "parse" | "input" }`), is rejected by a rule mutant too, at the same stage,
//!   since neither stage reads a rule, and by a grammar mutant at `input`, since the decoder
//!   reads no grammar: under an `accepts` projection it is an agreement there (`crate::search`),
//!   and a grammar mutant's run alone of a `parse` rejection it parses decides it for a grammar
//!   row (`crate::reparse`). A program whose baseline's acceptance is undecided is `unknown`
//!   whatever the mutant does, so `crate::search` judges it with no run.
//! - A definition-sourced `metric` projection ([`Judge::Count`]) counts the elements of an
//!   `[observe]` channel of the definition's run (`crate::metric`), so a mutant may be killed
//!   under it where the slots it does not read agree: it is judged per executed program
//!   ([`count_verdict`]), killed where both counts are decided to differ. The baseline's count is
//!   its result record's ([`crate::metric::definition_value`]). A metric empties the program's
//!   stop set, so the mutant's request goes on past its first difference and the counted channel
//!   is judged alone: where the request is one path and closed the channel by its end or a cycle,
//!   the mutant's count is decided, equal or not; otherwise its count is read from the channel's
//!   verdict as from the observation slot: an agreement is an agreement of the counts; a first
//!   difference on the channel, a content of the mutant at the index where the baseline's channel
//!   closes, is a kill (the mutant's count exceeds the baseline's), and so is a point channel's
//!   closure on the mutant's path before the baseline's count by its end or a cycle (the mutant's
//!   count is the index; a closure by an undefined step decides no count); every other difference
//!   leaves the count undecided. Without a request the run's own observation slot is read so, and
//!   only a closure below the baseline's count reads the mutant's ends record.
//! - A snapshot projection and an implementation's `metric` projection are `compare`'s alone and
//!   are never listed ([`crate::FlowManifest::run_projections`]).
//!
//! Under `[run] determinacy` (kink-campaign `RunOptions::determinacy`) every pair has a
//! determinacy slot after every other; a projection judged per program reads the end slots by
//! their index and the observation slot, index 2, only where it reads a channel, which only
//! `[observe]` gives, so none reads the determinacy slot: whether a run reaches a value the
//! definition leaves open is no function of the ends or channels a projection observes, and a
//! determinacy kill is `unknown` under it. A [`Judge::Run`] projection, whose observation is the
//! run's own, has the row's status, a determinacy kill's included.
//!
//! The killer under a projection judged per program is its recorded killer while it kills under
//! it, else the first program of its domain in the search order that kills under it (decision U2,
//! per projection); where the run's search stopped before judging a program that decides it, `run`
//! runs the programs it needs (`crate::search`, the search under the projections).
//!
//! Nothing is cached: a verdict under a projection is recomputed from each side's stored raw
//! result on every run (projections package README, "Storage"), so no key names a projection;
//! an outcome record names only how far its request went (`crate::outcomes`, "Extent").

use crate::compare::{Acceptance, NotCompared, ends_acceptance_of};
use crate::declared_ends::EndReport;
use crate::evidence::DeclaredEnd;
use crate::manifest::{Count, FlowManifest, ProjectionKind, ProjectionSection};
use crate::mutant_ends::MutantEnds;
use crate::observed::ResultProjection;
use crate::outcomes::slot_name;
use crate::results::ResultClass;
use k_rust::kore::ast::Pattern;
use kink_campaign::{Closure, OracleOutcome, Outcome};
use serde_json::{Map, Value, json};
use std::collections::BTreeSet;

/// The reason of an `accepts` projection's `unknown` verdict where a side's acceptance is not
/// decided only because the definition declares no `finished` end: an end of it off the stop
/// and of no declared `refused` class is not told from one it has no rule for
/// ([`crate::compare::NotCompared::NoFinishedEnd`], as `compare` names it).
pub const NO_FINISHED_END: &str = crate::compare::NO_FINISHED_END_REASON;

/// The reason of a `metric` projection under `run`, which never lists one: no side of a run
/// states a metric, which is an implementation's measurement.
pub const METRIC_NOT_OBSERVED: &str = "metric-not-observed";

/// The reason of an `undecided` status: some program of the projection's domain that its
/// decision needs was not judged under it, because a call of the search under the projections
/// failed (a corpus error, which stops the run, or the host's `infrastructure` failure of the
/// mutant or a lowering time limit; any other mutant-scope failure there contradicts the row's
/// own search and is a corpus error, `crate::search`), an event of the host, not a function of the run's inputs.
/// The only `undecided` there is, so a lock keeps the recorded entry over it (`crate::clock`).
pub const PROJECTION_SEARCH: &str = "projection-search";

/// The reason a `run --verify` names, in `lock.failed`, each recorded entry under a projection
/// of a row whose programs decide its status: `--verify` judges no projection, so it neither
/// confirms nor contradicts the entry (`crate::clock`), and `--locked` is `undecided` there.
pub const VERIFY_JUDGES_NO_PROJECTION: &str = "verify-judges-no-projection";

/// An executed entry's verdict under a projection whose domain does not hold its program, as
/// `compare` names a view outside its domain: the program is neither judged nor counted.
pub const OUTSIDE_DOMAIN_VERDICT: &str = "outside-domain";

/// An executed entry's verdict under a projection whose behavioral domain (`hits`,
/// `excludes_hit`) leaves its program's membership undecided (`crate::domain`): the program is
/// judged as one outside the domain is, neither judged nor counted, and the run document lists
/// it in `projection_domains_undecided`.
pub const DOMAIN_UNDECIDED_VERDICT: &str = "domain-undecided";

/// Whether an executed entry's verdict under a projection says that the projection did not judge
/// the program ([`OUTSIDE_DOMAIN_VERDICT`], [`DOMAIN_UNDECIDED_VERDICT`]).
#[must_use]
pub fn unjudged_verdict(verdict: &str) -> bool {
    verdict == OUTSIDE_DOMAIN_VERDICT || verdict == DOMAIN_UNDECIDED_VERDICT
}

/// The status of a projection judged flow-side whose programs do not decide it.
pub const UNDECIDED: &str = "undecided";

/// The status, under `[run] executed_cells_only`, of a projection no cell run up to the row's
/// first kill under some listed projection kills (README, "Kills under each projection"): the
/// mutant is detected, and this projection was not judged past that point, so it says neither
/// that the projection kills the mutant nor that it does not. Diagnostic only.
pub const NOT_JUDGED: &str = "not-judged";

/// How `run` judges one listed projection.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Judge {
    /// Its observation is the run's own: the row's verdict is its verdict.
    Run,
    /// Judged flow-side, per executed program ([`verdict`]).
    Flow(FlowJudge),
    /// An `accepts` projection: judged per executed program from both sides' ends
    /// ([`accepts_verdict`]).
    Accepts,
    /// A definition-sourced `metric` projection: judged per executed program from both sides'
    /// counts ([`count_verdict`]).
    Count(Count),
    /// It observes nothing of the flow's runs: every status under it is `unknown` with this
    /// reason, no program is judged or run for it.
    Unobservable(&'static str),
}

/// What a projection judged flow-side reads of a run's slots.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FlowJudge {
    /// The exit stop (slot 0): every `end` projection reads it, a `trace` projection does not.
    pub stop: bool,
    /// The record's cells (slot 1), re-judged under the projection's cells and views.
    pub cells: bool,
    /// The channels it reads of the observation slot (slot 2).
    pub channels: Channels,
}

/// The channels of `[observe]` a projection reads.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Channels {
    None,
    /// Every channel: the observation slot's verdict is its verdict.
    All,
    /// Some channels, by name: a decided difference on one of them kills; one on another channel
    /// decides nothing by itself (the mutant's request goes on past it where the projection is
    /// judged, [`Request`]).
    Some(Vec<String>),
}

impl Judge {
    /// How `run` judges `projection` of `manifest`.
    #[must_use]
    pub fn of(projection: &ProjectionSection, manifest: &FlowManifest) -> Self {
        let every = manifest
            .observe
            .as_ref()
            .map(|observe| observe.channel_names().collect::<BTreeSet<_>>())
            .unwrap_or_default();
        let named = projection
            .channels
            .iter()
            .flatten()
            .map(String::as_str)
            .collect::<BTreeSet<_>>();
        let channels = if named.is_empty() {
            Channels::None
        } else if named == every {
            Channels::All
        } else {
            Channels::Some(projection.channels.clone().unwrap_or_default())
        };
        match projection.kind {
            ProjectionKind::Accepts => Self::Accepts,
            // Never listed (`FlowManifest::run_projections`, the `[run] projections` refusal):
            // a metric is an implementation's, and no side of `run` states one.
            ProjectionKind::Metric => projection
                .definition_count()
                .map_or(Self::Unobservable(METRIC_NOT_OBSERVED), |count| {
                    Self::Count(count.clone())
                }),
            ProjectionKind::Trace => Self::Flow(FlowJudge {
                stop: false,
                cells: false,
                channels,
            }),
            ProjectionKind::End => {
                // The record's cells: every observable cell for a projection without `compare`
                // when nothing narrows the record; else as many cells as the record keeps, which,
                // since the record is the union of the projections' cells and a projection names
                // no cell twice, are the record's cells. A front end that reads a cell under two
                // spellings keeps that: krs refuses one projection naming a cell by its path and
                // its K name (`result-cell-repeated`) and keeps each bound cell once in the
                // record, before the manifest reaches `run` (krs-cli `kink::cells::bind`).
                let record = match (&projection.compare, &manifest.record_cells) {
                    (None, None) => true,
                    (Some(compare), Some(kept)) => compare.len() == kept.len(),
                    _ => false,
                };
                let every_channel = named == every;
                if record && every_channel && !projection.has_front_end_keys() {
                    Self::Run
                } else {
                    Self::Flow(FlowJudge {
                        stop: true,
                        cells: true,
                        channels,
                    })
                }
            }
        }
    }
}

/// The verdict of one executed program under one projection.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Verdict {
    /// A slot the projection reads proves a difference of its observed values.
    Killed,
    /// Every slot the projection reads agrees.
    Agree,
    /// Some slot it reads is undecided under it: why.
    Unknown(String),
}

impl Verdict {
    /// The verdict as an executed entry's `projections` names it.
    #[must_use]
    pub const fn name(&self) -> &'static str {
        match self {
            Self::Killed => "killed",
            Self::Agree => "agree",
            Self::Unknown(_) => "unknown",
        }
    }

    /// The verdict of a test's slot `outcomes` under the run's own observation: killed when some
    /// slot distinguishes (kink-campaign kills through one), agree when every slot agrees.
    #[must_use]
    pub fn of_run(outcomes: &[OracleOutcome]) -> Self {
        if outcomes.contains(&OracleOutcome::Distinguish) {
            Self::Killed
        } else if let Some(other) = outcomes.iter().find(|o| **o != OracleOutcome::Agree) {
            Self::Unknown(format!("a slot of the run is `{}`", slot_name(*other)))
        } else {
            Self::Agree
        }
    }
}

/// The slot names of the reasons, by slot index.
const SLOTS: [&str; 3] = ["exit-stop", "cells", "observations"];

/// What a mutant's request of a program tells past the run's own slots (Foldiboy round 2, R2-1):
/// kink-campaign's [`Outcome`], as a live call's evidence holds it (any extent) or a `complete`
/// outcome record keeps it ([`crate::outcomes`]). Under a stop set the request goes on past a
/// difference on a channel outside the set (kink-campaign latches it), so its end slots, its
/// channels and its ends are what the run past that difference reached; the run's own slots
/// stay those of its first decided difference.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Request {
    /// The request's end slots (exit stop, then cells or the whole term) as the pair compares a
    /// run's ([`Outcome::outcomes`]: a prefix program's agree, a one-sided difference counts, a
    /// mutant proven to diverge has the empty set of ends); empty where the request gave no sides
    /// to compare (a bound, the clock or a failure ended it past its first difference).
    pub slots: Vec<OracleOutcome>,
    /// Whether the request proved that the mutant's run never ends ([`Outcome::diverged`]).
    pub diverged: bool,
    /// Each channel of `[observe]` judged alone ([`Outcome::channels`]).
    pub channels: Vec<ChannelReading>,
    /// What ended the request past the run's first decided difference, where that was not its
    /// paths' ends or a return (Foldiboy round 3, R3-2): a cut (the work bound, the clock, a
    /// failure) or an exclusion of the run past the point. `None` where the request did not go
    /// past its first difference or went to its end.
    pub past: Option<PastEnd>,
}

/// What ended a mutant's request past its first decided difference ([`Request::past`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PastEnd {
    /// The work bound (`[budget] work_factor`): the request's polls and the bound.
    WorkBound { polls: u64, bound: u64 },
    /// The clock (`budget.time_ms`).
    Clock,
    /// A failure that left no value (`indeterminate`, `resource-limit`, `infrastructure`).
    Failure(String),
    /// The request ran on, but its run is excluded (`contradicted-claim`, `stack-stop`, ...): no
    /// end slot past the point is judged.
    Excluded(String),
}

impl PastEnd {
    /// What ended the request of `outcome` past its first difference, from the request's own
    /// evidence where it went past a mark that kills ([`Outcome::evidence`]); where no mark of it
    /// kills (A2: an undecided difference ends nothing) the run's own evidence is the request's,
    /// whose notes are `own`, and only what they say (the work bound, the clock in an end slot)
    /// is read, where some channel's first difference was latched at a mark.
    #[must_use]
    pub fn of(outcome: &Outcome, own: &kink_campaign::RunNotes) -> Option<Self> {
        use kink_campaign::{ExecutionFailureKind, MutantStatus, SideRun};
        let Some(request) = outcome.evidence.as_ref() else {
            let latched = outcome
                .channels
                .iter()
                .any(|channel| channel.difference.is_some_and(|d| d.mark.is_some()));
            if !latched {
                return None;
            }
            if outcome.outcomes.contains(&OracleOutcome::Timeout) {
                return Some(Self::Clock);
            }
            return own.poll_bound.then(|| {
                let bound = own.max_polls.unwrap_or_default();
                Self::WorkBound {
                    polls: own.polls.unwrap_or(bound),
                    bound,
                }
            });
        };
        if let SideRun::Failed(kind) = &request.run {
            let name = crate::results::kebab(&format!("{kind:?}"));
            return Some(match kind {
                _ if kind.status() == MutantStatus::Timeout => Self::Clock,
                ExecutionFailureKind::Indeterminate
                | ExecutionFailureKind::ResourceLimit
                | ExecutionFailureKind::Infrastructure => Self::Failure(name),
                _ => Self::Excluded(name),
            });
        }
        if outcome.outcomes.contains(&OracleOutcome::Timeout) {
            return Some(Self::Clock);
        }
        request.notes.poll_bound.then(|| {
            let bound = request.notes.max_polls.unwrap_or_default();
            Self::WorkBound {
                polls: request.notes.polls.unwrap_or(bound),
                bound,
            }
        })
    }

    /// Whether it is a cut of the request (not an exclusion of its run).
    #[must_use]
    pub fn is_cut(&self) -> bool {
        !matches!(self, Self::Excluded(_))
    }

    /// As a record and an executed entry (`cut_past`) keep it: `{by: work-bound, polls, bound}`,
    /// `{by: clock}`, `{by: <failure>}` or `{excluded: <failure>}`.
    #[must_use]
    pub fn value(&self) -> Value {
        match self {
            Self::WorkBound { polls, bound } => {
                json!({"by": "work-bound", "polls": polls, "bound": bound})
            }
            Self::Clock => json!({"by": "clock"}),
            Self::Failure(kind) => json!({"by": kind}),
            Self::Excluded(kind) => json!({"excluded": kind}),
        }
    }

    /// The end [`Self::value`] gives; `None` where it is not one.
    #[must_use]
    pub fn from_value(value: &Value) -> Option<Self> {
        if let Some(kind) = value.get("excluded") {
            return Some(Self::Excluded(kind.as_str()?.to_owned()));
        }
        Some(match value.get("by")?.as_str()? {
            "work-bound" => Self::WorkBound {
                polls: value.get("polls")?.as_u64()?,
                bound: value.get("bound")?.as_u64()?,
            },
            "clock" => Self::Clock,
            kind => Self::Failure(kind.to_owned()),
        })
    }

    /// The subject of a reason: `the work bound (195 polls) cut`, `the clock (budget.time_ms)
    /// cut`, `a failure (`infrastructure`) cut`, or for an exclusion `the run past it is excluded
    /// (`contradicted-claim`), which ends`.
    fn clause(&self, program: &str, at: &str) -> String {
        match self {
            Self::WorkBound { bound, .. } => format!(
                "the work bound ({bound} polls) cut the mutant's run of `{program}` past its first \
                 difference{at}"
            ),
            Self::Clock => format!(
                "the clock (budget.time_ms) cut the mutant's run of `{program}` past its first \
                 difference{at}"
            ),
            Self::Failure(kind) => format!(
                "a failure (`{kind}`) cut the mutant's run of `{program}` past its first \
                 difference{at}"
            ),
            Self::Excluded(kind) => format!(
                "the mutant's run of `{program}` past its first difference{at} is excluded \
                 (`{kind}`), so nothing past that point is judged"
            ),
        }
    }
}

/// One channel of a [`Request`], judged alone (kink-campaign `ChannelOutcome`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ChannelReading {
    pub name: String,
    /// The channel's verdict alone: `Distinguish` at its first decided difference (on the facts
    /// of the mark it was latched at, or of the leaf it was read at), `Agree` to its end or to
    /// the baseline's horizon, `Unknown` (open: the request did not reach where it closes, or the
    /// difference rests on an unsettled point).
    pub outcome: OracleOutcome,
    /// The first difference, on `Distinguish`: its index, whether it was read where the mutant's
    /// path ended, whether it is a difference of prefix sets.
    pub index: Option<usize>,
    pub at_end: bool,
    pub of_sets: bool,
    /// The mark the first difference was latched at, where it was.
    pub mark: Option<usize>,
    /// Whether the probe found a difference on the channel at all (kink-campaign
    /// `ChannelOutcome::difference`), decided or not (R2-1 step 4c).
    pub differs: bool,
    /// Whether the channel's agreement rests on the baseline's horizon.
    pub horizon: bool,
    /// On `Unknown`, why, where the slot says.
    pub cause: Option<String>,
    /// Where the request is one path: the mutant's number of elements on the channel and how its
    /// path closed it, where it did (kink-campaign `ChannelOutcome::count`).
    pub count: Option<(usize, Option<Closure>)>,
    /// Where the request is one path: the baseline's closed count the mutant's path first held
    /// more elements than, and whether that point is decided on the facts known there (Foldiboy
    /// round 3, R3-1; kink-campaign `ChannelOutcome::passed`).
    pub passed: Option<(usize, bool)>,
}

impl Request {
    /// The request of a mutant's run as kink-campaign's outcome record states it, the run's own
    /// notes being `own`.
    #[must_use]
    pub fn of(outcome: &Outcome, own: &kink_campaign::RunNotes) -> Self {
        Self {
            slots: outcome.outcomes.clone(),
            diverged: outcome.diverged,
            channels: outcome
                .channels
                .iter()
                .map(|channel| {
                    let position = channel.verdict.position.as_ref();
                    ChannelReading {
                        name: channel.name.clone(),
                        outcome: channel.verdict.outcome,
                        index: position.map(|position| position.index),
                        at_end: position.is_some_and(|position| position.at_end),
                        of_sets: position.is_some_and(|position| position.outside.is_some()),
                        mark: channel.difference.and_then(|difference| difference.mark),
                        differs: channel.difference.is_some(),
                        horizon: !channel.verdict.horizon.is_empty(),
                        cause: channel.verdict.cause.clone(),
                        count: channel.count,
                        passed: channel
                            .passed
                            .map(|passed| (passed.baseline, passed.decided)),
                    }
                })
                .collect(),
            past: PastEnd::of(outcome, own),
        }
    }

    /// The request as a `complete` outcome record keeps it: `{slots, diverged, channels: [{name,
    /// outcome, index?, at_end?, of_sets?, mark?, horizon?, cause?, count?, closure?, passed?}],
    /// past?}` (`passed`: `{baseline, decided}`; `past`: [`PastEnd::value`]), each optional
    /// member only where it holds.
    #[must_use]
    pub fn value(&self) -> Value {
        let channels = self
            .channels
            .iter()
            .map(|channel| {
                let mut value =
                    json!({"name": channel.name, "outcome": slot_name(channel.outcome)});
                if let Some(index) = channel.index {
                    value["index"] = json!(index);
                    value["at_end"] = json!(channel.at_end);
                    value["of_sets"] = json!(channel.of_sets);
                }
                if let Some(mark) = channel.mark {
                    value["mark"] = json!(mark);
                }
                if channel.differs {
                    value["differs"] = json!(true);
                }
                if channel.horizon {
                    value["horizon"] = json!(true);
                }
                if let Some(cause) = &channel.cause {
                    value["cause"] = json!(cause);
                }
                if let Some((count, closure)) = channel.count {
                    value["count"] = json!(count);
                    value["closure"] = json!(closure.map(Closure::name));
                }
                if let Some((baseline, decided)) = channel.passed {
                    value["passed"] = json!({"baseline": baseline, "decided": decided});
                }
                value
            })
            .collect::<Vec<_>>();
        let mut value = json!({
            "slots": self.slots.iter().map(|slot| slot_name(*slot)).collect::<Vec<_>>(),
            "diverged": self.diverged,
            "channels": channels,
        });
        if let Some(past) = &self.past {
            value["past"] = past.value();
        }
        value
    }

    /// The request a record's `value` ([`Self::value`]) holds; `None` where it is not one.
    #[must_use]
    pub fn from_value(value: &Value) -> Option<Self> {
        let slot = |value: &Value| crate::outcomes::parse_slot(value.as_str()?);
        let slots = value
            .get("slots")?
            .as_array()?
            .iter()
            .map(slot)
            .collect::<Option<Vec<_>>>()?;
        let channels = value
            .get("channels")?
            .as_array()?
            .iter()
            .map(|channel| {
                let index = match channel.get("index") {
                    None => None,
                    Some(index) => Some(usize::try_from(index.as_u64()?).ok()?),
                };
                let flag = |key: &str| match channel.get(key) {
                    None => Some(false),
                    Some(Value::Bool(flag)) => Some(*flag),
                    Some(_) => None,
                };
                let count = match channel.get("count") {
                    None => None,
                    Some(count) => {
                        let count = usize::try_from(count.as_u64()?).ok()?;
                        let closure = match channel.get("closure")? {
                            Value::Null => None,
                            Value::String(name) => Some(
                                [Closure::End, Closure::Undefined, Closure::Cycle]
                                    .into_iter()
                                    .find(|closure| closure.name() == name)?,
                            ),
                            _ => return None,
                        };
                        Some((count, closure))
                    }
                };
                Some(ChannelReading {
                    name: channel.get("name")?.as_str()?.to_owned(),
                    outcome: slot(channel.get("outcome")?)?,
                    index,
                    at_end: flag("at_end")?,
                    of_sets: flag("of_sets")?,
                    mark: match channel.get("mark") {
                        None => None,
                        Some(mark) => Some(usize::try_from(mark.as_u64()?).ok()?),
                    },
                    horizon: flag("horizon")?,
                    differs: flag("differs")?,
                    cause: match channel.get("cause") {
                        None => None,
                        Some(cause) => Some(cause.as_str()?.to_owned()),
                    },
                    count,
                    passed: match channel.get("passed") {
                        None => None,
                        Some(passed) => Some((
                            usize::try_from(passed.get("baseline")?.as_u64()?).ok()?,
                            passed.get("decided")?.as_bool()?,
                        )),
                    },
                })
            })
            .collect::<Option<Vec<_>>>()?;
        Some(Self {
            slots,
            diverged: value.get("diverged")?.as_bool()?,
            channels,
            past: match value.get("past") {
                None => None,
                Some(past) => Some(PastEnd::from_value(past)?),
            },
        })
    }

    /// Whether the request went on past the run's first decided difference: some channel's
    /// first difference was latched at a mark.
    #[must_use]
    pub fn past_a_mark(&self) -> bool {
        self.channels.iter().any(|channel| channel.mark.is_some())
    }

    /// Whether what ended the request past its first difference ([`Self::past`]) is why an
    /// `unknown` verdict under `judge` is not decided, so its reason names it
    /// ([`Self::past_reason`]): not where nothing ended it, not under a metric whose baseline has
    /// no count (`counted` false: no longer run would decide it), and not where the projection
    /// reads a point the request reached that is not decided (a channel's first difference at a
    /// mark whose leaf is not settled, a metric's pass at such a point), which the verdict's own
    /// reason names.
    #[must_use]
    pub fn past_explains(&self, judge: &Judge, counted: bool) -> bool {
        if self.past.is_none() {
            return false;
        }
        let undecided_mark = |channel: &ChannelReading| {
            channel.mark.is_some()
                && !matches!(
                    channel.outcome,
                    OracleOutcome::Distinguish | OracleOutcome::Agree
                )
        };
        match judge {
            Judge::Run | Judge::Unobservable(_) => false,
            Judge::Accepts => true,
            Judge::Count(count) => {
                counted
                    && !self
                        .channel(count.channel())
                        .is_some_and(|channel| matches!(channel.passed, Some((_, false))))
            }
            Judge::Flow(flow) => match &flow.channels {
                Channels::None => true,
                Channels::All => !self.channels.iter().any(undecided_mark),
                Channels::Some(names) => !names
                    .iter()
                    .filter_map(|name| self.channel(name))
                    .any(undecided_mark),
            },
        }
    }

    /// The reason of an `unknown` verdict judged from this request where something ended it past
    /// the run's first difference ([`Self::past`], Foldiboy round 3, R3-2): what ended it, the
    /// program `program`, and the first difference (the channel latched at the first mark, with
    /// its index where it was decided), followed by `then` (for a metric, the count reached and
    /// the baseline's). `None` where nothing ended the request past its first difference.
    #[must_use]
    pub fn past_reason(&self, program: &str, then: Option<&str>) -> Option<String> {
        let past = self.past.as_ref()?;
        let first = self
            .channels
            .iter()
            .filter(|channel| channel.mark.is_some())
            .min_by_key(|channel| channel.mark);
        let at = match first {
            Some(ChannelReading {
                name,
                index: Some(index),
                ..
            }) => format!(" at `{name}` {index}"),
            Some(ChannelReading { name, .. }) => format!(" on `{name}`"),
            None => String::new(),
        };
        let clause = past.clause(program, &at);
        Some(match then {
            Some(then) => format!("{clause}; {then}"),
            None => clause,
        })
    }

    /// Whether the probe found a difference on some channel (R2-1 step 4c): a request with every
    /// channel stops reading its channels at the first, so it is not this request there.
    #[must_use]
    pub fn differs(&self) -> bool {
        self.channels.iter().any(|channel| channel.differs)
    }

    /// The channel `name`'s reading, where the request judged it.
    #[must_use]
    pub fn channel(&self, name: &str) -> Option<&ChannelReading> {
        self.channels.iter().find(|channel| channel.name == name)
    }

    /// The verdict under a projection reading the channels `names` (none of which may be
    /// missing from the request): killed where one of them differs, decided (on the facts of the
    /// mark or leaf it was found at, whatever the request met later); agree where every one
    /// agrees; else the first undecided one's reason.
    fn channels_verdict(&self, names: &[String]) -> Verdict {
        let read = names
            .iter()
            .map(|name| match self.channel(name) {
                Some(channel) => match channel.outcome {
                    OracleOutcome::Distinguish => Verdict::Killed,
                    OracleOutcome::Agree => Verdict::Agree,
                    other => Verdict::Unknown(match &channel.cause {
                        Some(cause) => format!(
                            "the observations slot is `{}` on channel `{name}`: {cause}",
                            slot_name(other)
                        ),
                        None => format!(
                            "the observations slot is `{}` on channel `{name}`",
                            slot_name(other)
                        ),
                    }),
                },
                None => {
                    Verdict::Unknown(format!("the mutant's request judged no channel `{name}`"))
                }
            })
            .collect();
        fold(read)
    }
}

/// The verdict under `judge` of a test whose slot outcomes are `outcomes` (the end slots, then
/// the observation slot under `[observe]`), whose observation slot, where it distinguished,
/// located the first difference on `channel`, and whose request past that difference is
/// `request` (Foldiboy round 2, R2-1), where it is at hand; `cells` re-judges the cells slot
/// under the projection from the two sides' ends (the request's, where it went on), asked only
/// where that slot distinguished and nothing else the projection reads kills, and is `None` where
/// the mutant's ends are not at hand (a program tier 1 decided with no ends record): the program
/// is then not judged under the projection.
///
/// With the request, the end slots read are the request's, and each channel is read alone: a
/// projection is killed by a decided difference on a channel it reads, wherever the run's first
/// difference was, and agrees where every channel and end slot it reads agrees. Without it (a
/// run under no `[observe]`, whose own slots are its whole run, or a record of a request cut at
/// its first difference, whose own slots are what it tells) the run's own slots are read: a
/// difference the observation slot locates on a channel the projection does not read leaves it
/// `unknown`, since the request ended there.
pub fn verdict_of(
    judge: &FlowJudge,
    outcomes: &[OracleOutcome],
    channel: Option<&str>,
    request: Option<&Request>,
    cells: impl FnOnce() -> Option<Verdict>,
) -> Option<Verdict> {
    if let Some(request) = request {
        return request_verdict(judge, outcomes, request, cells);
    }
    let slot = |index: usize| outcomes.get(index).copied();
    let unknown = |index: usize, outcome: Option<OracleOutcome>| {
        Verdict::Unknown(match outcome {
            Some(outcome) => format!("the {} slot is `{}`", SLOTS[index], slot_name(outcome)),
            None => format!("the run has no {} slot", SLOTS[index]),
        })
    };
    let plain = |index: usize| match slot(index) {
        Some(OracleOutcome::Agree) => Verdict::Agree,
        Some(OracleOutcome::Distinguish) => Verdict::Killed,
        other => unknown(index, other),
    };
    let mut read = Vec::new();
    if judge.stop {
        read.push(plain(0));
    }
    match &judge.channels {
        Channels::None => {}
        Channels::All => read.push(plain(2)),
        Channels::Some(names) => read.push(match slot(2) {
            Some(OracleOutcome::Agree) => Verdict::Agree,
            Some(OracleOutcome::Distinguish) => match channel {
                Some(at) if names.iter().any(|name| name == at) => Verdict::Killed,
                Some(at) => Verdict::Unknown(format!(
                    "the observations slot differs first on channel `{at}`, which the projection \
                     does not read; whether its channels differ is not recorded"
                )),
                None => Verdict::Unknown(
                    "the observations slot differs at no recorded channel".to_owned(),
                ),
            },
            other => unknown(2, other),
        }),
    }
    if judge.cells && !read.contains(&Verdict::Killed) {
        read.push(match slot(1) {
            Some(OracleOutcome::Agree) => Verdict::Agree,
            Some(OracleOutcome::Distinguish) => cells()?,
            other => unknown(1, other),
        });
    }
    Some(fold(read))
}

/// [`verdict_of`] with no request: the run's own slots alone.
pub fn verdict(
    judge: &FlowJudge,
    outcomes: &[OracleOutcome],
    channel: Option<&str>,
    cells: impl FnOnce() -> Option<Verdict>,
) -> Option<Verdict> {
    verdict_of(judge, outcomes, channel, None, cells)
}

/// [`verdict_of`] from the mutant's request past its first difference.
fn request_verdict(
    judge: &FlowJudge,
    outcomes: &[OracleOutcome],
    request: &Request,
    cells: impl FnOnce() -> Option<Verdict>,
) -> Option<Verdict> {
    let slot = |index: usize| request.slots.get(index).copied();
    let past = request.past_a_mark();
    let plain = |index: usize| match slot(index) {
        Some(OracleOutcome::Agree) => Verdict::Agree,
        Some(OracleOutcome::Distinguish) => Verdict::Killed,
        // Past a mark, the slot is the request's past the run's first difference (R3-2: not the
        // reason of a request cut there). Otherwise worded as the run's own slot is, so a live
        // request and an outcome record that keeps only the run's slots give one reason where
        // they read one slot.
        Some(outcome) if past => Verdict::Unknown(format!(
            "the {} slot of the mutant's request past its first difference is `{}`",
            SLOTS[index],
            slot_name(outcome)
        )),
        Some(outcome) => Verdict::Unknown(format!(
            "the {} slot is `{}`",
            SLOTS[index],
            slot_name(outcome)
        )),
        None => Verdict::Unknown(format!(
            "the mutant's request gave no {} slot past its first difference (a bound, the \
             clock or a failure ended it, or it gave no sides)",
            SLOTS[index]
        )),
    };
    let mut read = Vec::new();
    if judge.stop {
        read.push(plain(0));
    }
    match &judge.channels {
        Channels::None => {}
        // Every channel: the run's own observation slot is its verdict, and a decided
        // difference on any channel the request went on to find is a kill too.
        Channels::All => {
            let every = request
                .channels
                .iter()
                .map(|channel| channel.name.clone())
                .collect::<Vec<_>>();
            read.push(
                if outcomes.get(2) == Some(&OracleOutcome::Distinguish)
                    || request.channels_verdict(&every) == Verdict::Killed
                {
                    Verdict::Killed
                } else {
                    match outcomes.get(2).copied() {
                        Some(OracleOutcome::Agree) => Verdict::Agree,
                        Some(outcome) => Verdict::Unknown(format!(
                            "the observations slot is `{}`",
                            slot_name(outcome)
                        )),
                        None => Verdict::Unknown("the run has no observations slot".to_owned()),
                    }
                },
            );
        }
        Channels::Some(names) => read.push(request.channels_verdict(names)),
    }
    if judge.cells && !read.contains(&Verdict::Killed) {
        read.push(match slot(1) {
            Some(OracleOutcome::Agree) => Verdict::Agree,
            Some(OracleOutcome::Distinguish) => cells()?,
            _ => plain(1),
        });
    }
    Some(fold(read))
}

/// What the observation slot of a mutant's run says of a channel, for a channel count
/// ([`count_verdict`]): the slot's outcome, its first difference where it distinguished (the
/// channel, the index, whether it was read where the mutant's path ended, `at_end`, and whether
/// it is a difference of prefix sets, `outside`), whether the channel's agreement rests on the
/// baseline's horizon, whether the counted channel is a log (`[[observe.log]]`), which is read
/// again where a path ends, and, where a closure below the baseline's count is read
/// ([`ObservationSlot::reads_closure`]), whether the mutant's every path takes an undefined step
/// (`undefined`, from its ends record: the closure is then UNDEF, which is no end), `None` where
/// that was not read.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ObservationSlot {
    pub outcome: Option<OracleOutcome>,
    pub channel: Option<String>,
    pub index: Option<usize>,
    pub at_end: bool,
    pub of_sets: bool,
    pub horizon: bool,
    pub log: bool,
    pub undefined: Option<bool>,
    /// Where the mutant's request went on past its first difference and is one path (R2-1): the
    /// mutant's number of elements on the channel, where its path closed it by its end or a cycle
    /// (kink-campaign `ChannelOutcome::count`), which decides its count.
    pub count: Option<usize>,
    /// Where the mutant's request is one path: the baseline's closed count its path first held
    /// more elements than at a point, and whether that point is decided (Foldiboy round 3, R3-1).
    pub passed: Option<(usize, bool)>,
    /// Where the mutant's request went on past its first difference and is one path: the number
    /// of elements its channel holds where the request ended, closed or not (R3-2: a count read
    /// from such a request is never "not recorded").
    pub reached: Option<usize>,
}

impl ObservationSlot {
    /// What the mutant's request says of the counted channel `channel` (`log`: whether it is a
    /// log of `[observe]`), judged alone: its verdict and first difference, its horizon, its
    /// count where its path closed it by its end or a cycle, and whether it closed by an undefined
    /// step.
    #[must_use]
    pub fn of_channel(channel: &ChannelReading, log: bool) -> Self {
        let decided =
            |closure: &Option<Closure>| matches!(closure, Some(Closure::End | Closure::Cycle));
        Self {
            outcome: Some(channel.outcome),
            channel: (channel.outcome == OracleOutcome::Distinguish).then(|| channel.name.clone()),
            index: channel.index,
            at_end: channel.at_end,
            of_sets: channel.of_sets,
            horizon: channel.horizon,
            log,
            undefined: channel.count.and_then(|(_, closure)| match closure {
                Some(Closure::Undefined) => Some(true),
                Some(Closure::End | Closure::Cycle) => Some(false),
                None => None,
            }),
            count: channel
                .count
                .filter(|(_, closure)| decided(closure))
                .map(|(count, _)| count),
            passed: channel.passed,
            reached: channel.count.map(|(count, _)| count),
        }
    }

    /// Whether the slot's first difference is a point channel `name`'s closure on the mutant's
    /// one path below the baseline's count `baseline` ([`count_verdict`]), whose kind (by the
    /// path's end or a cycle, or by an undefined step) the slot does not keep.
    #[must_use]
    pub fn reads_closure(&self, name: &str, baseline: u64) -> bool {
        self.outcome == Some(OracleOutcome::Distinguish)
            && self.channel.as_deref() == Some(name)
            && !self.of_sets
            && self.at_end
            && !self.log
            && self
                .index
                .is_some_and(|index| u64::try_from(index).unwrap_or(u64::MAX) < baseline)
    }
}

/// The verdict of one executed program under a definition-sourced metric counting `count`: the
/// baseline's count (`baseline`, [`crate::metric::definition_value`], or why it is not decided)
/// and what the mutant's observation slot says of the channel (`slot`).
///
/// The mutant's run keeps no record of its channels past the slot's first difference (its probe
/// ends the run there), so its count is read from the slot, given the baseline's count `c` (its
/// record of one path, its channel closed by the path's end):
/// - the slot agreeing on the channel to its end is agree: every path of the mutant closes the
///   channel as the baseline's does, after the same elements, so the counts are equal;
/// - a first difference on the channel, of the two sides' one paths (no prefix sets), at index
///   `c`, where the mutant's path holds a content (a difference read during the run, not at the
///   path's end) is killed: the baseline's channel closes there, so the mutant's path has more
///   than `c` elements, and whether or where it ends, its count is decided to differ;
/// - a first difference on a point class's channel, of the two sides' one paths, at an index
///   `k < c` read where the mutant's path ended is the mutant's channel closed after `k`
///   elements (a point class is read only at the run's steps; a path a bound or the clock cut
///   leaves its channel open, which is no difference): killed where the closure is by the path's
///   end or by a cycle that observes nothing new (each keeps `k` elements for good, so the
///   mutant's count is `k`), unknown where the mutant's path takes an undefined step (`undefined`:
///   an undefined step is no end in kink's record, and the definition does not say what the run
///   does there, so the count is not decided by it, as the baseline's count needs a closure by
///   its end);
/// - any other outcome is unknown: a difference below `c` read during the run is a content (the
///   count unknown); a log's difference read where the path ended may be a content of the log's
///   last read rather than its closure (an outcome record keeps the position, not the element);
///   one at index `c` read where the path ended may be another closure after the same `c`
///   elements; one on another channel says nothing of this one; and a difference of prefix sets
///   compares no one path's count.
#[must_use]
pub fn count_verdict(
    count: &Count,
    baseline: Result<u64, String>,
    slot: &ObservationSlot,
) -> Verdict {
    let baseline = match baseline {
        Ok(baseline) => baseline,
        Err(why) => return Verdict::Unknown(why),
    };
    let name = count.channel();
    // The mutant's count, where its request went on and its one path closed the channel by its
    // end or a cycle (R2-1): each keeps its elements for good, so the counts are decided.
    if let Some(mutant) = slot.count {
        return if u64::try_from(mutant).ok() == Some(baseline) {
            Verdict::Agree
        } else {
            Verdict::Killed
        };
    }
    // The mutant's one path held element `c + 1` at a point (Foldiboy round 3, R3-1): its count,
    // if it has one, exceeds `c`, and if it has none its channel is not closed at `c`, so the
    // counts differ whatever later ended the request, on the facts known at that point.
    if let Some((passed, decided)) = slot.passed
        && u64::try_from(passed).ok() == Some(baseline)
    {
        return if decided {
            Verdict::Killed
        } else {
            Verdict::Unknown(format!(
                "the mutant's channel `{name}` holds more than the baseline's {baseline} \
                 element(s) at a point that is not decided"
            ))
        };
    }
    // A request past its first difference holds the mutant's count where it ended (R3-2): a count
    // not decided there is named, never "not recorded".
    let reached = |otherwise: String| {
        Verdict::Unknown(slot.reached.map_or(otherwise, |reached| {
            format!(
                "the mutant's request ended with {reached} element(s) on channel `{name}`, which \
                 it did not close, against the baseline's {baseline}: its count is not decided"
            )
        }))
    };
    match slot.outcome {
        Some(OracleOutcome::Agree) if !slot.horizon => Verdict::Agree,
        Some(OracleOutcome::Distinguish)
            if slot.channel.as_deref() == Some(name)
                && !slot.of_sets
                && !slot.at_end
                && slot
                    .index
                    .is_some_and(|index| u64::try_from(index).ok() == Some(baseline)) =>
        {
            Verdict::Killed
        }
        _ if slot.reads_closure(name, baseline) => match slot.undefined {
            Some(false) => Verdict::Killed,
            Some(true) => Verdict::Unknown(format!(
                "the mutant's channel `{name}` closes where its path takes an undefined step, \
                 which is no end: its count is not decided"
            )),
            None => Verdict::Unknown(format!(
                "the mutant's channel `{name}` closes below the baseline's count, and how it \
                 closes (an end or an undefined step) was not read"
            )),
        },
        Some(OracleOutcome::Distinguish) => reached(match &slot.channel {
            Some(at) if at == name => format!(
                "the observations slot differs first on channel `{name}` at {} of the \
                 baseline's {baseline} element(s): whether the mutant's count differs is not \
                 recorded",
                slot.index
                    .map_or_else(|| "a position".to_owned(), |index| index.to_string())
            ),
            Some(at) => format!(
                "the observations slot differs first on channel `{at}`: the mutant's count of \
                 channel `{name}` is not recorded"
            ),
            None => "the observations slot differs at no recorded channel".to_owned(),
        }),
        Some(OracleOutcome::Agree) => reached(format!(
            "the observations slot agrees on channel `{name}` only up to a horizon"
        )),
        Some(other) => reached(format!("the observations slot is `{}`", slot_name(other))),
        None => Verdict::Unknown("the run has no observations slot".to_owned()),
    }
}

/// Killed when one is, else the first unknown, else agree.
fn fold(verdicts: Vec<Verdict>) -> Verdict {
    if verdicts.contains(&Verdict::Killed) {
        return Verdict::Killed;
    }
    verdicts
        .into_iter()
        .find(|verdict| matches!(verdict, Verdict::Unknown(_)))
        .unwrap_or(Verdict::Agree)
}

/// The mutant's ends of `ends` as the baseline's record keeps a program's ends (`result`, the
/// run's second slot: each left-out cell `\top`, the counter erased), when they are every end of
/// the mutant's run and data under the baseline's definition; else why they cannot be compared.
///
/// # Errors
///
/// Why the record's ends are no complete side under the baseline's definition.
pub fn mutant_side(
    ends: &MutantEnds,
    result: &ResultProjection,
) -> Result<BTreeSet<Pattern>, String> {
    whole(ends)?;
    Ok(ends
        .patterns()?
        .iter()
        .map(|end| project(result, end))
        .collect())
}

/// Whether `ends` are every end of the mutant's run, data under the baseline's definition and
/// the reverse ([`mutant_side`]); else why not.
fn whole(ends: &MutantEnds) -> Result<(), String> {
    // A ticket answer is never a kill (a8's ruling): a side at a ticket the other side does not
    // end in is no value to compare under any projection (kink-campaign `judge_tickets`). Both
    // sides at one ticket are compared as any pair ([`at_same_ticket`]).
    for (side, not) in [
        ("mutant", ends.across.mutant),
        ("baseline", ends.across.baseline),
    ] {
        if not == Some(crate::mutant_ends::NotData::Ticket) {
            return Err(format!(
                "the {side}'s run ends in a ticket, an end the flow declares incomplete: a ticket \
                 answer is never a kill"
            ));
        }
    }
    if let Some(not) = ends.across.mutant {
        return Err(format!(
            "the mutant's ends are not data under the baseline's definition (`{}`)",
            not.as_str()
        ));
    }
    if let Some(not) = ends.across.baseline {
        return Err(format!(
            "the baseline's ends are not data under the mutant's definition (`{}`)",
            not.as_str()
        ));
    }
    if !ends.complete {
        return Err(
            "the mutant's run is not complete (a bound cut a path, a leaf is undecided or an end \
             has a variable): its ends are not every end it has"
                .to_owned(),
        );
    }
    Ok(())
}

/// `verdict`, a program's verdict under a projection that read the mutant's ends record `ends`,
/// under the ticket rule (a8's ruling, 2026-12-01: the same ticket on both sides agrees, and a
/// difference at a ticket is never a kill): where both runs end in one ticket
/// ([`crate::mutant_ends::Across::same_ticket`]) an agreement stands and a kill is `unknown`, as
/// kink-campaign's `ticketed` does to the run's own slots. What the projection observes of the
/// two ends is compared as any pair's: an `accepts` projection their acceptance (the ticket's
/// declared end is a refusal on both sides), a cells projection the cells it keeps.
#[must_use]
pub fn at_same_ticket(ends: &MutantEnds, verdict: Verdict) -> Verdict {
    if ends.across.same_ticket && verdict == Verdict::Killed {
        Verdict::Unknown(
            "both runs end in one ticket, an end the flow declares incomplete, and differ beside \
             it: a difference at a ticket is never a kill"
                .to_owned(),
        )
    } else {
        verdict
    }
}

/// `end` as `projection`'s slot reads it: its cells left out as `\top`, the counter erased.
#[must_use]
pub fn project(projection: &ResultProjection, end: &Pattern) -> Pattern {
    match projection.cells() {
        Some(cells) => cells.project(end).into_owned(),
        None => k_rust::backend::counter_erased(end).into_owned(),
    }
}

/// `end` as declared-end classification reads it: only unobservable cells left out as `\top`
/// (`ResultProjection::observable_cells`), the counter erased.
#[must_use]
pub fn project_observable(projection: &ResultProjection, end: &Pattern) -> Pattern {
    match projection.observable_cells() {
        Some(cells) => cells.project(end).into_owned(),
        None => k_rust::backend::counter_erased(end).into_owned(),
    }
}

/// The comparison of a K flow's ends under a projection's own second slot (`projection`): both
/// sides projected by it, equal or not as sets. The baseline's ends are its record's, already
/// projected by the record's slot, whose left-out cells the projection leaves out too (its cells
/// are some of the record's), so projecting them again gives what projecting the run's ends
/// would.
#[must_use]
pub fn native_cells(
    projection: &ResultProjection,
    baseline: &BTreeSet<Pattern>,
    mutant: &BTreeSet<Pattern>,
) -> Verdict {
    let side = |ends: &BTreeSet<Pattern>| {
        ends.iter()
            .map(|end| project(projection, end))
            .collect::<BTreeSet<_>>()
    };
    if side(baseline) == side(mutant) {
        Verdict::Agree
    } else {
        Verdict::Killed
    }
}

/// The baseline's acceptance of a program, from its program row (`row`, the results' row: its
/// `class`, its `ends` summaries with `halt` under `[stop]` and `declared` where the definition
/// declares ends), as `compare` reads the definition's side (`crate::compare::row_acceptance`):
/// only a `comparable` row has ends, an undefined step's pre-step configuration among them (t02
/// [ruling.kore] (3)), as on the mutant's side ([`mutant_acceptance`]). `finished`: whether the definition
/// declares a `finished` end (`crate::compare::ends_acceptance_of`).
#[must_use]
pub fn baseline_acceptance(row: &Value, finished: bool) -> Acceptance {
    side_of(row).unwrap_or_else(|| crate::compare::row_acceptance(row, finished))
}

/// The acceptance of a program row that is not `comparable` (it has no end); `None` for one that
/// is.
fn side_of(row: &Value) -> Option<Acceptance> {
    let class = row["class"].as_str().unwrap_or("error");
    if class == ResultClass::ComparablePrefix.as_str() {
        return Some(Acceptance::NotCompared(NotCompared::Undecided(
            "the baseline's run of the program is cut by its bounds before it ends \
             (`comparable-prefix`): whether it accepts the program is not known yet"
                .to_owned(),
        )));
    }
    (class != ResultClass::Comparable.as_str()).then(|| {
        Acceptance::NotCompared(NotCompared::Unreadable(format!(
            "the baseline's run of the program is `{class}`: it has no end"
        )))
    })
}

/// The mutant's acceptance of a program from its ends record (`ends`), by the rule the
/// baseline's side follows ([`baseline_acceptance`], `crate::compare`'s acceptance of a
/// definition's ends), read in the same observer: each end projected as the record's second
/// slot keeps the baseline's (`result`); under `[stop]` (`stop`) an end reached at the stop by
/// some path (the projection of one of the run's stop ends) is accepted, and every other end
/// has the class `declared` gives it, the baseline definition's own functions of its ends (the
/// front end's renderer, `None` where it reads none; `finished` whether the definition declares
/// a `finished` end: without one, an end off the stop of no declared `refused` class decides no
/// acceptance, and an end of a definition that declares no end at all has no class). An
/// undefined step is no end in kink's record: a run with no listed end has no acceptance, and
/// one that takes an undefined step beside ends it accepts at is not known to accept (an
/// undefined step may reject); one that rejects at every listed end rejects whatever its
/// undefined steps are.
///
/// # Errors
///
/// Why the record is no side: its ends are not every end of the run, or not data under the
/// other definition ([`mutant_side`]), an end does not parse, the run lists no end, or the
/// front end gives no class where the definition declares a `finished` end.
pub fn mutant_acceptance(
    ends: &MutantEnds,
    result: &ResultProjection,
    stop: bool,
    finished: bool,
    declared: impl FnOnce(&[Pattern]) -> Option<Vec<DeclaredEnd>>,
) -> Result<Acceptance, String> {
    // Acceptance reads the classes alone, never a report beside them.
    let declared = |ends: &[Pattern]| {
        declared(ends).map(|classes| {
            classes
                .into_iter()
                .map(|class| (class, EndReport::default()))
                .collect()
        })
    };
    let (_, _, summaries) = mutant_summaries(ends, result, stop, finished, declared)?;
    let acceptance = ends_acceptance_of(
        &summaries,
        "the mutant's run",
        "whether it accepts the program is a question of inclusion, which no verdict states",
        finished,
    )
    .expect("a run with ends has summaries");
    Ok(acceptance)
}

/// The mutant's distinct ends as the baseline's record keeps a program's ends
/// ([`mutant_side`]), its distinct observable ends (only unobservable cells left out, used for
/// declared-end and refusal classification), and one summary per observable end in their order,
/// as a program row's `ends` summarizes the baseline's: `halt` under `[stop]`, and the class
/// `declared` gives each end off the stop (the reading [`mutant_acceptance`] decides acceptance
/// by, and `compare --explain` judges an answer against, `crate::compare::explain`), with the
/// report a K flow's `[[end]]` gives beside it (its facts, `crate::declared_ends::EndReport`).
///
/// # Errors
///
/// As [`mutant_acceptance`].
pub fn mutant_summaries(
    ends: &MutantEnds,
    result: &ResultProjection,
    stop: bool,
    finished: bool,
    declared: impl FnOnce(&[Pattern]) -> Option<Vec<(DeclaredEnd, EndReport)>>,
) -> Result<(BTreeSet<Pattern>, BTreeSet<Pattern>, Vec<Value>), String> {
    whole(ends)?;
    let raw = ends.patterns()?;
    if raw.is_empty() {
        return Err(
            "the mutant's run lists no end (every path takes an undefined step, which is no end \
             in kink's record): whether it accepts the program is not known"
                .to_owned(),
        );
    }
    let compared = raw
        .iter()
        .map(|end| project(result, end))
        .collect::<BTreeSet<_>>();
    let observable = raw
        .iter()
        .map(|end| project_observable(result, end))
        .collect::<Vec<_>>();
    let stopped = ends
        .stop_ends
        .iter()
        .filter_map(|&index| observable.get(index))
        .collect::<BTreeSet<_>>();
    let distinct_obs = observable.iter().collect::<BTreeSet<_>>();
    let halt = |end: &Pattern| stop.then(|| stopped.contains(end));
    let mut summaries = distinct_obs
        .iter()
        .map(|end| match halt(end) {
            Some(at_stop) => json!({"halt": if at_stop { "stop" } else { "own" }}),
            None => json!({}),
        })
        .collect::<Vec<_>>();
    let own = distinct_obs
        .iter()
        .enumerate()
        .filter(|(_, end)| halt(end) != Some(true))
        .collect::<Vec<_>>();
    if !own.is_empty() {
        let asked = own
            .iter()
            .map(|(_, end)| (**end).clone())
            .collect::<Vec<_>>();
        match declared(&asked).filter(|classes| classes.len() == asked.len()) {
            Some(classes) => {
                for ((index, _), (class, report)) in own.iter().zip(&classes) {
                    class.annotate(&mut summaries[*index]);
                    report.annotate(&mut summaries[*index]);
                }
            }
            // Without a `finished` end an end of no class decides no acceptance, which the
            // rule below says (`no-finished-end`).
            None if !finished => {}
            None => {
                return Err(
                    "the front end reads no declared end of the mutant's ends: whether it \
                     accepts the program is not known"
                        .to_owned(),
                );
            }
        }
    }
    let distinct_obs = distinct_obs.into_iter().cloned().collect();
    Ok((compared, distinct_obs, summaries))
}

/// The verdict under an `accepts` projection of a program whose baseline's acceptance is
/// `baseline` and whose mutant's is `mutant`: killed where both are decided and differ, agree
/// where both are decided and equal, `unknown` with the reason otherwise ([`unknown_reason`]).
#[must_use]
pub fn accepts_verdict(baseline: &Acceptance, mutant: Result<Acceptance, String>) -> Verdict {
    let decided = |acceptance: &Acceptance| match acceptance {
        Acceptance::Accepted => Ok(true),
        Acceptance::Rejected => Ok(false),
        Acceptance::NotCompared(reason) => Err(unknown_reason(reason)),
    };
    match (
        decided(baseline),
        mutant.and_then(|mutant| decided(&mutant)),
    ) {
        (Err(reason), _) | (_, Err(reason)) => Verdict::Unknown(reason),
        (Ok(baseline), Ok(mutant)) if baseline == mutant => Verdict::Agree,
        (Ok(_), Ok(_)) => Verdict::Killed,
    }
}

/// The reason an `accepts` verdict that `why` leaves undecided carries, which a projection's
/// `unknown` status copies: [`NO_FINISHED_END`] where the definition's missing `finished` end is
/// why, a code the status names as such; what the reason says otherwise.
#[must_use]
pub fn unknown_reason(why: &NotCompared) -> String {
    match why {
        NotCompared::NoFinishedEnd(_) => NO_FINISHED_END.to_owned(),
        other => other.detail(),
    }
}

/// One listed projection's status for one mutation (the run row's `projections` entry).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProjectionStatus {
    pub name: String,
    /// A status of the run document's (`killed`, `survived`, `unknown`, or the row's own where
    /// no program decides it), or [`UNDECIDED`].
    pub status: String,
    /// The killing program under the projection.
    pub killer: Option<String>,
    pub reason: Option<String>,
}

impl ProjectionStatus {
    /// The row's own status, killer and reason.
    #[must_use]
    pub fn of_row(name: &str, row: &Value) -> Self {
        let text = |key: &str| row[key].as_str().map(str::to_owned);
        Self {
            name: name.to_owned(),
            status: text("status").unwrap_or_else(|| "error".to_owned()),
            killer: text("killer"),
            reason: text("reason"),
        }
    }

    /// The entry as the row's `projections` holds it: `{name, status, killer, reason}`.
    #[must_use]
    pub fn value(&self) -> Value {
        json!({
            "name": self.name,
            "status": self.status,
            "killer": self.killer,
            "reason": self.reason,
        })
    }
}

/// `row` with its `projections` (where it has them) restated from its own status, killer and
/// reason, each entry as a row whose status no program decides has under every projection: for
/// a row whose status is rewritten after its projections were judged (`crate::search`: a
/// corpus error met after the row's search, which makes the row `error`).
pub fn restate(row: &mut Value) {
    let Some(names) = row["projections"].as_array().map(|entries| {
        entries
            .iter()
            .filter_map(|entry| entry["name"].as_str().map(str::to_owned))
            .collect::<Vec<_>>()
    }) else {
        return;
    };
    let entries = names
        .iter()
        .map(|name| ProjectionStatus::of_row(name, row).value())
        .collect::<Vec<_>>();
    row["projections"] = json!(entries);
}

/// An executed entry's `projections`: each projection's verdict of its program, by name
/// ([`Verdict::name`], [`OUTSIDE_DOMAIN_VERDICT`] or [`DOMAIN_UNDECIDED_VERDICT`]).
#[must_use]
pub fn entry_value(verdicts: &[(&str, &str)]) -> Value {
    Value::Object(
        verdicts
            .iter()
            .map(|(name, verdict)| ((*name).to_owned(), json!(verdict)))
            .collect::<Map<_, _>>(),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use OracleOutcome::{Agree, Distinguish, Timeout, Unknown};

    fn end(channels: Channels) -> FlowJudge {
        FlowJudge {
            stop: true,
            cells: true,
            channels,
        }
    }

    fn reading(name: &str, outcome: OracleOutcome) -> ChannelReading {
        ChannelReading {
            name: name.to_owned(),
            outcome,
            index: (outcome == Distinguish).then_some(0),
            at_end: false,
            of_sets: false,
            mark: (outcome == Distinguish).then_some(0),
            differs: outcome == Distinguish,
            horizon: false,
            cause: (outcome == Unknown).then(|| "open".to_owned()),
            count: None,
            passed: None,
        }
    }

    /// Foldiboy round 2, R2-1: with the mutant's request past its first difference, a projection
    /// reads the request's end slots and each channel it reads alone: a decided difference on a
    /// channel it reads kills, wherever the run's first difference was; one on a channel it does
    /// not read decides nothing by itself, and the end slots decide; an open channel it reads
    /// leaves it unknown. A work bound past the first difference (no end slot) leaves an `end`
    /// projection unknown. The run's own slots are what it reads without the request.
    #[test]
    fn a_projection_reads_the_request_past_the_first_difference() {
        let never = || -> Option<Verdict> { panic!("asked") };
        // The run's first difference is on `notes`, which `out` and `emits-trace` do not read.
        let run = [Unknown, Unknown, Distinguish];
        let request = |slots: Vec<OracleOutcome>, emits: OracleOutcome| Request {
            slots,
            diverged: false,
            channels: vec![reading("emits", emits), reading("notes", Distinguish)],
            past: None,
        };
        let out = end(Channels::None);
        // Without the request, the end slots are the run's own: unknown.
        assert!(matches!(
            verdict(&out, &run, Some("notes"), never),
            Some(Verdict::Unknown(reason)) if reason == "the exit-stop slot is `unknown`"
        ));
        // The request reached its end: the end slots decide.
        let agree = request(vec![Agree, Agree], Agree);
        assert_eq!(
            verdict_of(&out, &run, Some("notes"), Some(&agree), never),
            Some(Verdict::Agree)
        );
        let cells = request(vec![Agree, Distinguish], Agree);
        assert_eq!(
            verdict_of(&out, &run, Some("notes"), Some(&cells), || Some(
                Verdict::Killed
            )),
            Some(Verdict::Killed)
        );
        assert_eq!(
            verdict_of(&out, &run, Some("notes"), Some(&cells), || Some(
                Verdict::Agree
            )),
            Some(Verdict::Agree)
        );
        // A work bound past the first difference: no end slot, unknown.
        let cut = request(Vec::new(), Unknown);
        assert!(matches!(
            verdict_of(&out, &run, Some("notes"), Some(&cut), never),
            Some(Verdict::Unknown(_))
        ));
        // A trace of `emits`: killed by a decided difference on it, agree where it agrees,
        // unknown where it is open, whatever the end slots are.
        let trace = FlowJudge {
            stop: false,
            cells: false,
            channels: Channels::Some(vec!["emits".into()]),
        };
        for (emits, expected) in [
            (Distinguish, Some(Verdict::Killed)),
            (Agree, Some(Verdict::Agree)),
        ] {
            assert_eq!(
                verdict_of(
                    &trace,
                    &run,
                    Some("notes"),
                    Some(&request(Vec::new(), emits)),
                    never
                ),
                expected
            );
        }
        assert!(matches!(
            verdict_of(&trace, &run, Some("notes"), Some(&cut), never),
            Some(Verdict::Unknown(reason)) if reason.contains("channel `emits`: open")
        ));
        // Every channel: the run's own slot or any channel of the request.
        let all = FlowJudge {
            channels: Channels::All,
            ..trace
        };
        assert_eq!(
            verdict_of(&all, &[Agree, Agree, Unknown], None, Some(&agree), never),
            Some(Verdict::Killed)
        );
    }

    /// R2-1: the request's reading of a counted channel decides the mutant's count where its one
    /// path closed the channel by its end or a cycle; a closure by an undefined step or an open
    /// channel falls back to the channel's verdict; a record keeps the request as it reads it.
    #[test]
    fn a_count_is_decided_where_the_request_closed_its_channel() {
        let channel = Count::Channel("emits".into());
        let closed = |count: usize, closure: Option<Closure>| ChannelReading {
            count: Some((count, closure)),
            ..reading("emits", Agree)
        };
        let judged = |reading: &ChannelReading| {
            count_verdict(
                &channel,
                Ok(1),
                &ObservationSlot::of_channel(reading, false),
            )
        };
        assert_eq!(judged(&closed(1, Some(Closure::End))), Verdict::Agree);
        assert_eq!(judged(&closed(2, Some(Closure::End))), Verdict::Killed);
        assert_eq!(judged(&closed(0, Some(Closure::Cycle))), Verdict::Killed);
        // Undefined: no count; the channel agreed, which agrees.
        assert_eq!(judged(&closed(1, Some(Closure::Undefined))), Verdict::Agree);
        let open = ChannelReading {
            count: Some((1, None)),
            ..reading("emits", Unknown)
        };
        assert!(matches!(judged(&open), Verdict::Unknown(_)));
        // A record keeps the request whole.
        let request = Request {
            slots: vec![Agree, Distinguish],
            diverged: true,
            channels: vec![
                closed(2, Some(Closure::Cycle)),
                open,
                reading("notes", Distinguish),
                ChannelReading {
                    horizon: true,
                    ..reading("bus", Agree)
                },
                ChannelReading {
                    passed: Some((1, true)),
                    ..reading("boundary", Distinguish)
                },
            ],
            past: Some(PastEnd::WorkBound {
                polls: 195,
                bound: 195,
            }),
        };
        assert_eq!(Request::from_value(&request.value()), Some(request));
        for past in [
            PastEnd::Clock,
            PastEnd::Failure("infrastructure".into()),
            PastEnd::Excluded("contradicted-claim".into()),
        ] {
            assert_eq!(PastEnd::from_value(&past.value()), Some(past));
        }
        assert_eq!(Request::from_value(&json!({"slots": ["agree"]})), None);
    }

    /// R2-1, cycle reading B: a mutant whose run is proven never to end (kink-campaign's
    /// `Outcome::diverged`) has the empty set of ends, complete, with no undefined step. No rule
    /// defines the acceptance of a run with no end: the ends' summaries decide nothing
    /// (`ends_acceptance_of` of none is `None`), the mutant's side is no acceptance, and an
    /// `accepts` projection stays unknown against either answer of the baseline.
    #[test]
    fn a_run_with_no_end_has_no_acceptance() {
        use crate::mutant_ends::{Across, MutantEnds};
        use crate::outcomes::RunPolls;
        assert_eq!(
            ends_acceptance_of(&[], "the mutant's run", "several", false),
            None
        );
        let none = MutantEnds {
            program_id: "p".into(),
            ends: Vec::new(),
            stop_ends: Vec::new(),
            one_sided_ends: Vec::new(),
            undefined_steps: false,
            complete: true,
            across: Across::default(),
            stuck_leaves: Vec::new(),
            polls: RunPolls {
                count: 10,
                bound: 100,
                cut: false,
            },
        };
        let whole = ResultProjection {
            state: kink_campaign::StateProjection::WholeTerm,
            compared: None,
            not_compared: Vec::new(),
            unobservable: Vec::new(),
            observable_state: kink_campaign::StateProjection::WholeTerm,
            observable_left_out: Vec::new(),
        };
        let mutant =
            || mutant_acceptance(&none, &whole, false, true, |_: &[Pattern]| Some(Vec::new()));
        assert!(mutant().is_err());
        for baseline in [Acceptance::Accepted, Acceptance::Rejected] {
            assert!(matches!(
                accepts_verdict(&baseline, mutant()),
                Verdict::Unknown(_)
            ));
        }
    }

    /// The cells re-judgement is asked only where the cells slot distinguished and nothing else
    /// the projection reads kills; an agreement of every slot is an agreement under every
    /// projection.
    #[test]
    fn a_projection_reads_its_slots_and_rejudges_only_a_cells_difference() {
        let never = || -> Option<Verdict> { panic!("asked") };
        let judge = end(Channels::None);
        assert_eq!(
            verdict(&judge, &[Agree, Agree], None, never),
            Some(Verdict::Agree)
        );
        assert_eq!(
            verdict(&judge, &[Distinguish, Distinguish], None, never),
            Some(Verdict::Killed)
        );
        assert_eq!(
            verdict(&judge, &[Agree, Distinguish], None, || Some(Verdict::Agree)),
            Some(Verdict::Agree)
        );
        assert_eq!(
            verdict(&judge, &[Agree, Distinguish], None, || Some(
                Verdict::Killed
            )),
            Some(Verdict::Killed)
        );
        assert!(matches!(
            verdict(&judge, &[Agree, Timeout], None, never),
            Some(Verdict::Unknown(_))
        ));
        // A kill by the exit stop is a kill whatever the cells slot is.
        assert_eq!(
            verdict(&judge, &[Distinguish, Unknown], None, never),
            Some(Verdict::Killed)
        );
        // A projection reading no channel ignores the observation slot.
        assert_eq!(
            verdict(&judge, &[Agree, Agree, Distinguish], Some("log"), never),
            Some(Verdict::Agree)
        );
    }

    /// A channel subset is killed by a difference the slot locates on one of its channels; one
    /// located elsewhere, or nowhere, decides nothing; a trace projection reads no end slot.
    #[test]
    fn a_channel_subset_is_killed_only_where_the_difference_is_located() {
        let never = || -> Option<Verdict> { panic!("asked") };
        let trace = FlowJudge {
            stop: false,
            cells: false,
            channels: Channels::Some(vec!["log".into()]),
        };
        assert_eq!(
            verdict(
                &trace,
                &[Distinguish, Distinguish, Distinguish],
                Some("log"),
                never
            ),
            Some(Verdict::Killed)
        );
        assert!(matches!(
            verdict(
                &trace,
                &[Distinguish, Distinguish, Distinguish],
                Some("bus"),
                never
            ),
            Some(Verdict::Unknown(_))
        ));
        assert!(matches!(
            verdict(&trace, &[Agree, Agree, Distinguish], None, never),
            Some(Verdict::Unknown(_))
        ));
        assert_eq!(
            verdict(&trace, &[Distinguish, Distinguish, Agree], None, never),
            Some(Verdict::Agree)
        );
        let all = FlowJudge {
            channels: Channels::All,
            ..trace
        };
        assert_eq!(
            verdict(&all, &[Agree, Agree, Distinguish], None, never),
            Some(Verdict::Killed)
        );
    }

    /// Which projection takes the row's verdict, which is judged flow-side, which is not judged.
    #[test]
    fn a_projection_is_judged_by_the_run_only_where_it_observes_what_the_run_does() {
        let judges = |projections: &str| {
            let manifest = FlowManifest::decode(
                &format!(
                    "[spec]\nentry = \"calc.k\"\nmain_module = \"CALC\"\n\n\
                     [[observe.point]]\nname = \"emits\"\nafter = [\"CALC.emit\"]\nstutter = \"count\"\n\
                     cells = [\"out\"]\n\n[[observe.point]]\nname = \"notes\"\n\
                     after = [\"CALC.note\"]\nstutter = \"count\"\ncells = [\"out\"]\n\n{projections}"
                ),
                std::path::Path::new("corpus"),
            )
            .unwrap();
            manifest
                .run_projections()
                .iter()
                .map(|projection| Judge::of(projection, &manifest))
                .collect::<Vec<_>>()
        };
        let both = || Channels::Some(vec!["emits".into()]);
        let flow = |stop, cells, channels| {
            Judge::Flow(FlowJudge {
                stop,
                cells,
                channels,
            })
        };
        // The record's cells and every channel: the run's observation.
        assert_eq!(
            judges(
                "[[projection]]\nname = \"a\"\ncompare = [\"out\", \"k\"]\nchannels = [\"notes\", \"emits\"]\n"
            ),
            [Judge::Run]
        );
        // Fewer channels, fewer cells, views, a trace, an acceptance.
        assert_eq!(
            judges(
                "[[projection]]\nname = \"a\"\ncompare = [\"out\", \"k\"]\nchannels = [\"emits\"]\n\n\
                 [[projection]]\nname = \"b\"\ncompare = [\"out\"]\nchannels = [\"emits\", \"notes\"]\n\n\
                 [[projection]]\nname = \"c\"\ncompare = [\"out\", \"k\"]\nchannels = [\"emits\", \"notes\"]\n\
                 views = { out = \"V\" }\n\n\
                 [[projection]]\nname = \"t\"\nkind = \"trace\"\nchannels = [\"emits\"]\n"
            ),
            [
                flow(true, true, both()),
                flow(true, true, Channels::All),
                flow(true, true, Channels::All),
                flow(false, false, both()),
            ]
        );
        // Without `compare` while another projection keeps every cell: the record's cells.
        assert_eq!(
            judges(
                "[[projection]]\nname = \"w\"\nchannels = [\"emits\", \"notes\"]\n\n\
                 [[projection]]\nname = \"a\"\nkind = \"accepts\"\n\n\
                 [[projection]]\nname = \"o\"\ncompare = [\"out\"]\nchannels = [\"emits\", \"notes\"]\n"
            ),
            [Judge::Run, Judge::Accepts, flow(true, true, Channels::All),]
        );
    }

    /// A one-sided kill (a poll-bound mutant run: its ends record is not complete, its one-sided
    /// ends are the clean ground leaves the runner's rule read) is never re-judged through the
    /// projection's cells or views (PJ-11): the record is no side, so a one-sided difference of
    /// the cells slot is `unknown` under a projection judged flow-side. The exit stop slot is read
    /// as the search reads it, with no view applied, so its one-sided difference kills under every
    /// `end` projection, and a projection taking the search's verdict kills on either slot.
    #[test]
    fn a_one_sided_kill_is_taken_through_the_exit_stop_and_never_through_a_view() {
        use crate::mutant_ends::{Across, MutantEnds};
        use crate::outcomes::RunPolls;
        let leaf = r#"\dv{SortInt{}}("8")"#.to_owned();
        let cut = MutantEnds {
            program_id: "start".into(),
            ends: vec![leaf.clone()],
            stop_ends: Vec::new(),
            one_sided_ends: vec![leaf],
            undefined_steps: false,
            complete: false,
            across: Across::default(),
            stuck_leaves: Vec::new(),
            polls: RunPolls {
                count: 11_000,
                bound: 11_000,
                cut: true,
            },
        };
        let whole = ResultProjection {
            state: kink_campaign::StateProjection::WholeTerm,
            compared: None,
            not_compared: Vec::new(),
            unobservable: Vec::new(),
            observable_state: kink_campaign::StateProjection::WholeTerm,
            observable_left_out: Vec::new(),
        };
        let refused = mutant_side(&cut, &whole).unwrap_err();
        assert!(refused.contains("not complete"), "{refused}");
        // The same ends as every end of a complete run are a side: completeness alone decides.
        let complete = MutantEnds {
            complete: true,
            one_sided_ends: Vec::new(),
            ..cut.clone()
        };
        assert_eq!(mutant_side(&complete, &whole).map(|side| side.len()), Ok(1));
        // A projection with views is judged flow-side: exit stop, cells, no channel.
        let views = end(Channels::None);
        let cells = || Some(Verdict::Unknown(mutant_side(&cut, &whole).unwrap_err()));
        // The common shape: the exit stop slot is `unknown` (the run is cut), the cells slot
        // distinguished one-sidedly.
        assert!(matches!(
            verdict(&views, &[Unknown, Distinguish], None, cells),
            Some(Verdict::Unknown(_))
        ));
        assert!(matches!(
            verdict(&views, &[Agree, Distinguish], None, cells),
            Some(Verdict::Unknown(reason)) if reason.contains("not complete")
        ));
        // A one-sided difference of the exit stop slot: killed, the cells never re-judged.
        let never = || -> Option<Verdict> { panic!("asked") };
        assert_eq!(
            verdict(&views, &[Distinguish, Distinguish], None, never),
            Some(Verdict::Killed)
        );
        // A trace projection reads neither end slot.
        let trace = FlowJudge {
            stop: false,
            cells: false,
            channels: Channels::None,
        };
        assert_eq!(
            verdict(&trace, &[Distinguish, Distinguish], None, never),
            Some(Verdict::Agree)
        );
        // The search's own observation (`Judge::Run`, also folded per program under a `domain`).
        assert_eq!(Verdict::of_run(&[Unknown, Distinguish]), Verdict::Killed);
        assert_eq!(
            Verdict::of_run(&[Distinguish, Distinguish]),
            Verdict::Killed
        );
    }

    /// The cells re-judgement without the mutant's ends leaves the program unjudged.
    #[test]
    fn a_cells_difference_without_the_mutants_ends_is_not_judged() {
        let judge = end(Channels::None);
        assert_eq!(verdict(&judge, &[Agree, Distinguish], None, || None), None);
        assert_eq!(
            verdict(&judge, &[Distinguish, Distinguish], None, || None),
            Some(Verdict::Killed)
        );
    }

    /// A mutant's acceptance by phase 0's rule, its ends classed by the baseline definition's
    /// functions (`declared`), against the baseline's from its program row: a kill where the two
    /// differ in whether they accept, `unknown` where either is not decided.
    #[test]
    fn an_acceptance_is_read_from_both_sides_ends_by_one_rule() {
        use crate::mutant_ends::{Across, MutantEnds};
        use crate::outcomes::RunPolls;
        let leaf = |n: u32| format!(r#"\dv{{SortInt{{}}}}("{n}")"#);
        let ends = |count: u32| MutantEnds {
            program_id: "p".into(),
            ends: (0..count).map(leaf).collect(),
            stop_ends: Vec::new(),
            one_sided_ends: Vec::new(),
            undefined_steps: false,
            complete: true,
            across: Across::default(),
            stuck_leaves: Vec::new(),
            polls: RunPolls {
                count: 10,
                bound: 100,
                cut: false,
            },
        };
        let whole = ResultProjection {
            state: kink_campaign::StateProjection::WholeTerm,
            compared: None,
            not_compared: Vec::new(),
            unobservable: Vec::new(),
            observable_state: kink_campaign::StateProjection::WholeTerm,
            observable_left_out: Vec::new(),
        };
        let finished = || DeclaredEnd::Finished {
            item: "crate::halted".into(),
        };
        let refused = || DeclaredEnd::Refused {
            item: "crate::trapped".into(),
            reason: None,
            text: Some("1".into()),
            incomplete: false,
        };
        let classes = |classes: Vec<DeclaredEnd>| move |_: &[Pattern]| Some(classes);
        let of = |record: &MutantEnds, stop: bool, declared: Vec<DeclaredEnd>| {
            mutant_acceptance(record, &whole, stop, true, classes(declared))
        };
        assert_eq!(
            of(&ends(2), false, vec![finished(), finished()]),
            Ok(Acceptance::Accepted)
        );
        assert_eq!(
            of(&ends(2), false, vec![refused(), DeclaredEnd::None]),
            Ok(Acceptance::Rejected)
        );
        assert!(matches!(
            of(&ends(2), false, vec![finished(), refused()]),
            Ok(Acceptance::NotCompared(NotCompared::SeveralEnds(reason)))
                if reason.starts_with("the mutant's run accepts")
        ));
        assert!(matches!(
            of(&ends(1), false, vec![DeclaredEnd::Undecided("open".into())]),
            Ok(Acceptance::NotCompared(NotCompared::Undecided(_)))
        ));
        // Under `[stop]` an end some path reached at the stop is accepted and asks no class;
        // the others have their declared class.
        let stopped = MutantEnds {
            stop_ends: vec![0],
            ..ends(2)
        };
        let asked = |expected: usize, class: DeclaredEnd| {
            move |asked: &[Pattern]| {
                assert_eq!(asked.len(), expected);
                Some(vec![class])
            }
        };
        assert!(matches!(
            mutant_acceptance(&stopped, &whole, true, true, asked(1, refused())),
            Ok(Acceptance::NotCompared(NotCompared::SeveralEnds(_)))
        ));
        assert_eq!(
            mutant_acceptance(&stopped, &whole, true, true, asked(1, finished())),
            Ok(Acceptance::Accepted)
        );
        let every = MutantEnds {
            stop_ends: vec![0, 1],
            ..ends(2)
        };
        assert_eq!(
            mutant_acceptance(
                &every,
                &whole,
                true,
                true,
                |_: &[Pattern]| -> Option<Vec<_>> { panic!("asked") }
            ),
            Ok(Acceptance::Accepted)
        );
        // An undefined step's pre-step configuration is one of the listed ends (kink
        // R1-UNDEF-REVERT): the ends alone decide. kink27 R1-UNDEF: accepted was not known.
        let undefined = MutantEnds {
            undefined_steps: true,
            ..ends(1)
        };
        assert_eq!(
            of(&undefined, false, vec![refused()]),
            Ok(Acceptance::Rejected)
        );
        assert_eq!(
            of(&undefined, false, vec![finished()]),
            Ok(Acceptance::Accepted)
        );
        // No side: no listed end, an incomplete run, no class from the front end.
        let none = MutantEnds {
            undefined_steps: true,
            ..ends(0)
        };
        assert!(
            of(&none, false, Vec::new())
                .unwrap_err()
                .contains("lists no end")
        );
        let cut = MutantEnds {
            complete: false,
            ..ends(1)
        };
        assert!(
            of(&cut, false, vec![refused()])
                .unwrap_err()
                .contains("not complete")
        );
        assert!(
            mutant_acceptance(&ends(1), &whole, false, true, |_: &[Pattern]| None)
                .unwrap_err()
                .contains("no declared end")
        );
        // The baseline's side from its program row.
        let row = |class: &str, ends: Value| json!({"class": class, "ends": ends});
        let accepted =
            baseline_acceptance(&row("comparable", json!([{"declared": "finished"}])), true);
        assert_eq!(accepted, Acceptance::Accepted);
        let rejected = baseline_acceptance(
            &row("comparable", json!([{"halt": "own", "declared": "none"}])),
            true,
        );
        assert_eq!(rejected, Acceptance::Rejected);
        assert_eq!(
            baseline_acceptance(&row("comparable", json!([{"halt": "stop"}])), true),
            Acceptance::Accepted
        );
        assert!(matches!(
            baseline_acceptance(&row("comparable-prefix", json!([])), true),
            Acceptance::NotCompared(NotCompared::Undecided(_))
        ));
        assert!(matches!(
            baseline_acceptance(&row("timeout", Value::Null), true),
            Acceptance::NotCompared(NotCompared::Unreadable(_))
        ));
        // The verdict.
        assert_eq!(
            accepts_verdict(&accepted, Ok(Acceptance::Rejected)),
            Verdict::Killed
        );
        assert_eq!(
            accepts_verdict(&rejected, Ok(Acceptance::Accepted)),
            Verdict::Killed
        );
        assert_eq!(
            accepts_verdict(&rejected, Ok(Acceptance::Rejected)),
            Verdict::Agree
        );
        assert!(matches!(
            accepts_verdict(&accepted, Err("cut".into())),
            Verdict::Unknown(reason) if reason == "cut"
        ));
        assert!(matches!(
            accepts_verdict(
                &Acceptance::NotCompared(NotCompared::SeveralEnds("both".into())),
                Ok(Acceptance::Accepted)
            ),
            Verdict::Unknown(reason) if reason == "both"
        ));
    }

    /// RTB-1: over a definition that declares no `finished` end, an `accepts` verdict is still
    /// decided wherever each side's ends read no missing class: both sides ending at the stop
    /// agree; a declared refusal against the stop kills; an end off the stop of no declared class
    /// (`none`, or none at all where the definition declares no end and the front end gives no
    /// class) leaves that side undecided, and the verdict `unknown` with the code
    /// `no-finished-end`, never a sentence. The same mutant side read by a grammar case's run
    /// alone (`crate::reparse::alone`) is then no agreement.
    #[test]
    fn without_a_finished_end_an_accepts_verdict_is_decided_where_no_class_is_missing() {
        use crate::mutant_ends::{Across, MutantEnds};
        use crate::outcomes::RunPolls;
        let leaf = |n: u32| format!(r#"\dv{{SortInt{{}}}}("{n}")"#);
        let ends = |count: u32, stop_ends: Vec<usize>| MutantEnds {
            program_id: "p".into(),
            ends: (0..count).map(leaf).collect(),
            stop_ends,
            one_sided_ends: Vec::new(),
            undefined_steps: false,
            complete: true,
            across: Across::default(),
            stuck_leaves: Vec::new(),
            polls: RunPolls {
                count: 10,
                bound: 100,
                cut: false,
            },
        };
        let whole = ResultProjection {
            state: kink_campaign::StateProjection::WholeTerm,
            compared: None,
            not_compared: Vec::new(),
            unobservable: Vec::new(),
            observable_state: kink_campaign::StateProjection::WholeTerm,
            observable_left_out: Vec::new(),
        };
        let refused = || DeclaredEnd::Refused {
            item: "crate::trapped".into(),
            reason: None,
            text: Some("1".into()),
            incomplete: false,
        };
        let mutant = |record: &MutantEnds, classes: Option<Vec<DeclaredEnd>>| {
            mutant_acceptance(record, &whole, true, false, move |_: &[Pattern]| classes)
        };
        let row = |ends: Value| json!({"class": "comparable", "ends": ends});
        let stopped = baseline_acceptance(&row(json!([{"halt": "stop"}])), false);
        let gap = baseline_acceptance(&row(json!([{"halt": "own", "declared": "none"}])), false);
        let bare = baseline_acceptance(&row(json!([{"halt": "own"}])), false);
        assert_eq!(stopped, Acceptance::Accepted);
        assert!(matches!(
            &gap,
            Acceptance::NotCompared(NotCompared::NoFinishedEnd(_))
        ));
        assert!(matches!(
            &bare,
            Acceptance::NotCompared(NotCompared::NoFinishedEnd(_))
        ));
        let refusing =
            baseline_acceptance(&row(json!([{"halt": "own", "declared": "refused"}])), false);
        assert_eq!(refusing, Acceptance::Rejected);

        // The mutant's side: at the stop it asks no class; a declared refusal rejects; an end of
        // no class, or of none the front end reads, is undecided.
        let at_stop = mutant(&ends(1, vec![0]), None);
        assert_eq!(at_stop, Ok(Acceptance::Accepted));
        let refusal = mutant(&ends(1, Vec::new()), Some(vec![refused()]));
        assert_eq!(refusal, Ok(Acceptance::Rejected));
        let none = mutant(&ends(1, Vec::new()), Some(vec![DeclaredEnd::None]));
        assert!(matches!(
            &none,
            Ok(Acceptance::NotCompared(NotCompared::NoFinishedEnd(_)))
        ));
        let unread = mutant(&ends(1, Vec::new()), None);
        assert!(matches!(
            &unread,
            Ok(Acceptance::NotCompared(NotCompared::NoFinishedEnd(_)))
        ));

        // The verdicts.
        assert_eq!(accepts_verdict(&stopped, at_stop.clone()), Verdict::Agree);
        assert_eq!(accepts_verdict(&refusing, at_stop.clone()), Verdict::Killed);
        assert_eq!(accepts_verdict(&stopped, refusal.clone()), Verdict::Killed);
        assert_eq!(accepts_verdict(&refusing, refusal), Verdict::Agree);
        let code = Verdict::Unknown(NO_FINISHED_END.to_owned());
        assert_eq!(accepts_verdict(&stopped, none.clone()), code);
        assert_eq!(accepts_verdict(&gap, at_stop.clone()), code);
        assert_eq!(accepts_verdict(&bare, unread), code);

        // A grammar case's run alone ending at such an end is no agreement, as a declared
        // refusal is, and the case notes why for an `accepts` projection judging it.
        let case = || {
            crate::reparse::stated(
                "s",
                crate::admit::Reassembly::Assembled(Pattern::DomainValue {
                    sort: k_rust::kore::ast::Sort::Application {
                        name: "SortInt".into(),
                        arguments: Vec::new(),
                    },
                    value: "1".into(),
                }),
            )
        };
        let mut open = case();
        crate::reparse::alone(&mut open, none);
        assert_eq!(open.value()["verdict"], "unknown");
        assert!(open.no_finished_end);
        let mut accepted = case();
        crate::reparse::alone(&mut accepted, at_stop);
        assert_eq!(accepted.value()["direction"], "mutant-accepts");
    }

    /// FX1 (review run-projection 1), re-pinned by kink R1-UNDEF-REVERT: an undefined step's
    /// pre-step configuration is one of the run's ends, so the row's `ends` list it, and a
    /// baseline whose every listed end is `finished` accepts, its undefined step or not
    /// (`undefined_steps`, a fact of the run). Against a mutant that rejects at its listed end it
    /// is a kill under `accepts`, as without the undefined step. Under kink27 R1-UNDEF the step
    /// was no listed end, the baseline's acceptance was not known, and the pair was `unknown`.
    #[test]
    fn a_baseline_undefined_step_beside_accepted_ends_is_read_by_its_ends_under_accepts() {
        use crate::mutant_ends::{Across, MutantEnds};
        use crate::outcomes::RunPolls;
        let baseline = json!({
            "class": "comparable",
            "ends": [{"declared": "finished"}],
            "undefined_steps": true,
        });
        let side = baseline_acceptance(&baseline, true);
        assert_eq!(side, Acceptance::Accepted);
        let mutant = MutantEnds {
            program_id: "p".into(),
            ends: vec![r#"\dv{SortInt{}}("1")"#.to_owned()],
            stop_ends: Vec::new(),
            one_sided_ends: Vec::new(),
            undefined_steps: true,
            complete: true,
            across: Across::default(),
            stuck_leaves: Vec::new(),
            polls: RunPolls {
                count: 10,
                bound: 100,
                cut: false,
            },
        };
        let whole = ResultProjection {
            state: kink_campaign::StateProjection::WholeTerm,
            compared: None,
            not_compared: Vec::new(),
            unobservable: Vec::new(),
            observable_state: kink_campaign::StateProjection::WholeTerm,
            observable_left_out: Vec::new(),
        };
        let refused = mutant_acceptance(&mutant, &whole, false, true, |_: &[Pattern]| {
            Some(vec![DeclaredEnd::Refused {
                item: "crate::trapped".into(),
                reason: None,
                text: Some("1".into()),
                incomplete: false,
            }])
        });
        assert_eq!(refused, Ok(Acceptance::Rejected));
        assert_eq!(accepts_verdict(&side, refused), Verdict::Killed);
        // A baseline that rejects at every listed end rejects, an undefined step or not.
        let rejecting = json!({
            "class": "comparable",
            "ends": [{"declared": "refused"}],
            "undefined_steps": true,
        });
        assert_eq!(baseline_acceptance(&rejecting, true), Acceptance::Rejected);
        // Without the undefined step the baseline accepts, and the same mutant kills.
        let finished = json!({"class": "comparable", "ends": [{"declared": "finished"}]});
        assert_eq!(baseline_acceptance(&finished, true), Acceptance::Accepted);
        assert_eq!(
            accepts_verdict(
                &baseline_acceptance(&finished, true),
                Ok(Acceptance::Rejected)
            ),
            Verdict::Killed
        );
    }

    /// Feedback R4: a channel count kills where the counts are decided to differ; the mutant's
    /// count is read from its observation slot, which keeps no element past its first difference.
    #[test]
    fn a_count_kills_where_both_sides_are_decided_and_differ() {
        let channel = Count::Channel("out".into());
        let agree = |horizon| ObservationSlot {
            outcome: Some(OracleOutcome::Agree),
            horizon,
            ..ObservationSlot::default()
        };
        let differs = |at: &str, index, at_end, of_sets| ObservationSlot {
            outcome: Some(OracleOutcome::Distinguish),
            channel: Some(at.to_owned()),
            index: Some(index),
            at_end,
            of_sets,
            undefined: Some(false),
            ..ObservationSlot::default()
        };
        let judged = |slot: &ObservationSlot| count_verdict(&channel, Ok(2), slot);
        // Both channels close after the same elements.
        assert_eq!(judged(&agree(false)), Verdict::Agree);
        // The baseline closes at 2 where the mutant holds a content.
        let at_close = differs("out", 2, false, false);
        assert_eq!(judged(&at_close), Verdict::Killed);
        // The mutant's point channel closes after 1 element where the baseline holds a second.
        let closed_early = differs("out", 1, true, false);
        assert_eq!(judged(&closed_early), Verdict::Killed);
        assert_eq!(judged(&differs("out", 0, true, false)), Verdict::Killed);
        for undecided in [
            // Closed by an undefined step, which is no end; or how it closed is not read.
            ObservationSlot {
                undefined: Some(true),
                ..closed_early.clone()
            },
            ObservationSlot {
                undefined: None,
                ..closed_early.clone()
            },
            // A log's difference read where the path ended may be a content of its last read.
            ObservationSlot {
                log: true,
                ..closed_early.clone()
            },
            // Below the baseline's count, read during the run: a content.
            differs("out", 1, false, false),
            // At the baseline's count, read where the path ended: maybe another closure.
            differs("out", 2, true, false),
            // On another channel first.
            differs("log", 2, false, false),
            // Differences of prefix sets.
            differs("out", 2, false, true),
            differs("out", 1, true, true),
            // An agreement up to a horizon.
            agree(true),
            ObservationSlot {
                outcome: Some(OracleOutcome::Unknown),
                ..ObservationSlot::default()
            },
        ] {
            assert!(
                matches!(judged(&undecided), Verdict::Unknown(_)),
                "{undecided:?}"
            );
        }
        // The baseline's count undecided decides nothing, whatever the slot says.
        assert_eq!(
            count_verdict(&channel, Err("open".into()), &at_close),
            Verdict::Unknown("open".into())
        );
    }

    /// Foldiboy round 3, R3-1: a count is decided where the mutant's one path passes the
    /// baseline's closed count, on the facts at that point, whatever later ended the request; an
    /// undecided count read from a request past its first difference names the count reached
    /// (R3-2), never "not recorded".
    #[test]
    fn a_count_is_decided_where_the_mutants_path_passes_the_baselines() {
        let channel = Count::Channel("out".into());
        // The first difference, a content below the baseline's count 2, latched; the request is
        // then cut with no closure.
        let early = ObservationSlot {
            outcome: Some(OracleOutcome::Distinguish),
            channel: Some("out".to_owned()),
            index: Some(0),
            reached: Some(5),
            ..ObservationSlot::default()
        };
        let judged = |slot: &ObservationSlot| count_verdict(&channel, Ok(2), slot);
        let passed = |at, decided| ObservationSlot {
            passed: Some((at, decided)),
            ..early.clone()
        };
        assert_eq!(judged(&passed(2, true)), Verdict::Killed);
        assert!(
            matches!(judged(&passed(2, false)), Verdict::Unknown(reason) if reason.contains("not decided")),
            "an undecided point decides nothing"
        );
        // A pass of another count than the record's is not this count's.
        assert!(matches!(judged(&passed(1, true)), Verdict::Unknown(_)));
        let Verdict::Unknown(reason) = judged(&ObservationSlot {
            reached: Some(1),
            ..early.clone()
        }) else {
            panic!("an open count is not decided");
        };
        assert!(
            reason.contains("ended with 1 element(s)") && reason.contains("baseline's 2"),
            "{reason}"
        );
        assert!(!reason.contains("not recorded"), "{reason}");
    }

    /// Foldiboy round 3, R3-2: a cut past the first difference is named only where it is why the
    /// verdict is undecided: not under a metric whose baseline has no count, not where the point a
    /// projection reads (a channel's first difference at a mark, a count's pass) is not decided.
    #[test]
    fn a_cut_past_the_first_difference_is_named_only_where_it_is_why() {
        let cut = |channels: Vec<ChannelReading>| Request {
            slots: Vec::new(),
            diverged: false,
            channels,
            past: Some(PastEnd::WorkBound { polls: 9, bound: 9 }),
        };
        let metric = Judge::Count(Count::Channel("emits".into()));
        let latched = reading("emits", Distinguish);
        let request = cut(vec![latched.clone()]);
        assert!(request.past_explains(&metric, true));
        assert!(!request.past_explains(&metric, false), "no baseline count");
        let pass_undecided = cut(vec![ChannelReading {
            passed: Some((1, false)),
            ..latched.clone()
        }]);
        assert!(!pass_undecided.past_explains(&metric, true));
        let out = Judge::Flow(end(Channels::None));
        assert!(request.past_explains(&out, true));
        let unsettled = ChannelReading {
            mark: Some(0),
            ..reading("emits", Unknown)
        };
        let trace = Judge::Flow(end(Channels::Some(vec!["emits".into()])));
        assert!(!cut(vec![unsettled]).past_explains(&trace, true));
        assert!(request.past_explains(&Judge::Accepts, true));
        assert!(!request.past_explains(&Judge::Run, true));
        let whole = Request {
            past: None,
            ..request.clone()
        };
        assert!(!whole.past_explains(&out, true), "nothing ended it");
        assert_eq!(
            request.past_reason("go", Some("count 3, baseline 1")),
            Some(
                "the work bound (9 polls) cut the mutant's run of `go` past its first difference \
                 at `emits` 0; count 3, baseline 1"
                    .to_owned()
            )
        );
    }

    /// When a narrowed projection omits `<k>`, two raw mutant ends that differ only in `<k>`
    /// (one stopped, one own) collapse to one compared end while remaining distinct in
    /// `observable_ends` and `summaries`, so the own end is still classified without being masked
    /// by the stopped end.
    #[test]
    fn mutant_summaries_keeps_observable_ends_distinct_when_compared_ends_collapse() {
        use crate::mutant_ends::{Across, MutantEnds};
        use crate::outcomes::RunPolls;
        use k_rust::kore::ast::Sort;
        use kink_campaign::{CellProjection, StateProjection, UnobservedPosition};

        let projection = CellProjection::new(vec![UnobservedPosition {
            path: vec![0],
            symbols: vec!["LblT".into()],
            cell: "k".into(),
            sort: Sort::Application {
                name: "SortKCell".into(),
                arguments: Vec::new(),
            },
            heads: vec!["LblK".into()],
            through: Vec::new(),
        }])
        .unwrap();
        let narrowed = ResultProjection {
            state: StateProjection::Cells(projection),
            compared: Some(vec!["out".into()]),
            not_compared: vec!["k".into()],
            unobservable: Vec::new(),
            observable_state: StateProjection::WholeTerm,
            observable_left_out: Vec::new(),
        };
        let mutant = MutantEnds {
            program_id: "p".into(),
            ends: vec![
                "LblT{}(LblK{}(\\dv{SortInt{}}(\"1\")), LblOut{}(\\dv{SortInt{}}(\"7\")))"
                    .to_owned(),
                "LblT{}(LblK{}(\\dv{SortInt{}}(\"2\")), LblOut{}(\\dv{SortInt{}}(\"7\")))"
                    .to_owned(),
            ],
            stop_ends: vec![0],
            one_sided_ends: Vec::new(),
            stuck_leaves: Vec::new(),
            undefined_steps: false,
            complete: true,
            across: Across::default(),
            polls: RunPolls {
                count: 5,
                bound: 50,
                cut: false,
            },
        };
        let mut classified = Vec::new();
        let (compared, observable, summaries) =
            mutant_summaries(&mutant, &narrowed, true, true, |ends| {
                classified.extend(ends.iter().map(ToString::to_string));
                Some(
                    ends.iter()
                        .map(|_| {
                            (
                                DeclaredEnd::Refused {
                                    item: "crate::trapped".into(),
                                    reason: None,
                                    text: Some("2".into()),
                                    incomplete: false,
                                },
                                crate::declared_ends::EndReport::default(),
                            )
                        })
                        .collect(),
                )
            })
            .unwrap();
        // Both raw ends collapse to one compared end (`<k> -> \top`), while observable ends keep
        // both distinct so only the non-stopped own end (`2`) is classified.
        assert_eq!(compared.len(), 1, "{compared:?}");
        assert_eq!(observable.len(), 2, "{observable:?}");
        assert_eq!(summaries.len(), 2, "{summaries:#?}");
        assert_eq!(summaries[0]["halt"], "stop", "{summaries:#?}");
        assert_eq!(summaries[1]["halt"], "own", "{summaries:#?}");
        assert_eq!(summaries[1]["declared"], "refused", "{summaries:#?}");
        assert_eq!(classified.len(), 1, "{classified:?}");
        assert!(classified[0].contains("\"2\""), "{classified:?}");
    }
}
