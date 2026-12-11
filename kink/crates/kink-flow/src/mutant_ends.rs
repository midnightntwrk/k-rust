//! The mutant ends store (PJ-11, gate G1): the ends of each mutant run `run` makes live, kept
//! under the mutant's own key, with no projection in the key or the value, so that a judgement
//! of the same mutant under another projection can read them instead of running the mutant again.
//!
//! It is evidence beside tier 1 ([`crate::outcomes`]), written at the same sites, for a later
//! reader: the judgement under projections, and a waived program's kill (`search::waived`),
//! whose ruling reads the mutant's ends; every other status, killer, exit status, lock row and
//! outcome record is decided as without it.
//!
//! **What is stored.** For one test of one mutant: the ends of the mutant's request (Foldiboy round
//! 2, R2-1: under a stop set it goes on past its first decided difference, and its evidence is
//! kink-campaign's `Outcome::evidence`, [`MutantEnds::of_request`]; a request proven never to end
//! has the empty set of ends, complete), as kink-campaign's evidence
//! holds them (`TestEvidence::ends`: the terminals of the run's complete paths, an undefined
//! step's pre-step configuration included, each in its own definition's canonical form, before any slot projects it, so
//! with the generated counter and every cell's content as the run left them), as KORE text in the
//! set's order; which of them a path reached at its last stop (`stop_ends`, indices into `ends`);
//! the poll-bound run's one-sided terminals the pair kept (`one_sided_ends`); whether a complete
//! path is an undefined step (`undefined_steps`); whether the ends are the whole set
//! ([`MutantEnds::complete`]); what the pair's cross-definition judgement said of each side's ends
//! ([`Across`]); and the polls of the run ([`RunPolls`]).
//!
//! **When a record is written** ([`MutantEnds::of`]): for a test the call compared, whose slots
//! hold no `timeout`, `error` or `incomparable` outcome and whose mutant sides hold no `timeout` or
//! `error` side (under `[observe]` a prefix program's end slots agree whatever the mutant's sides
//! are, so the slots alone do not show a path the watchdog stopped), whose run was judged (no
//! judgement of it refused by the backend, `RunNotes::unjudged`; no contradicted claim; no counting
//! short-circuit reading) and that counted its polls under a bound. So a run the watchdog stopped
//! stores nothing (it is the host's clock), nor does a failed run (an exclusion, a stack stop, an
//! allowance refusal, infrastructure, an undecided stop condition), which has no ends. A run whose
//! ends are not its whole ground set is stored with `complete` false: a path a deterministic bound
//! cut (the poll bound, which also sets `polls.cut`, or `max_depth`, `max_breadth`), a leaf left
//! undecided, or an end with a variable; its `ends` are those of its complete paths only. A record
//! is written only for a program whose tier-1 outcome record the same call writes (its outcome is
//! cacheable, [`crate::outcomes::cacheable`]); an outcome record need not have an ends record.
//! No record is written for a call whose plan carries a mutant-scope failure, after a corpus
//! error, under `run --verify`, or where tier 1 is off (`search::tier1_store`).
//!
//! **The key.** `<cache>/mutant-ends/<context digest>/<mutation identity>/<program digest>.json`.
//! The context ([`crate::digest::mutant_ends_context`]) is tier 1's with every member that names a
//! projection removed (`oracles`, `not_compared`, `evidence`) and an execution digest without
//! `[result] cells` ([`crate::digest::ends_execution_digest`]): it names kink's build and semantics
//! identity, the solver profile, the loaded definition up to positions (its `unobservable`
//! declarations included), the bounds and, under the Z3 profile, the solver and its build, the
//! classifier, and the stop and observation declarations, both of which are part of every run's
//! request. The mutation identity names one patch against the baseline, so, with the context's
//! claim-removal and compiled-reading versions, one compiled claim-free mutant (compile
//! determinism, the premise tier 1 rests on); it is used rather than the compiled mutant's digest
//! because that digest exists only after the mutant compiles, and a reader should not have to
//! compile it. The baseline's run digest is not in the key: it digests the baseline's projected
//! sides, and every input the mutant's run and the pair's judgement take from the baseline is a
//! function of the context and the program digest, except the bound of polls, which the record
//! names ([`RunPolls::serves`]).
//!
//! **Reading.** [`MutantEndStore::read`] returns a record only when its schema, version, context
//! digest, mutation identity and program digest are the current ones and its `record_sha256`
//! recomputes; a reader must also check that the record serves the request's bound of polls
//! ([`RunPolls::serves`]) and that the program is a comparable program of the current results.
//! Anything else is ignored, never trusted, and deleting `mutant-ends/` is always safe.

use crate::outcomes::RunPolls;
use k_rust::kore::{ast::Pattern, parser::parse_pattern};
use kink_campaign::{
    CrossCause, CrossEnd, OracleOutcome, OracleSide, RunNotes, SideRun, TestEvidence, TestRun,
};
use kink_corpus::{Store, StoreError};
use kink_patch::{Sha256Digest, canonical_json, payload_digest};
use serde_json::{Value, json};
use std::{
    fs,
    path::{Path, PathBuf},
};

/// The `schema` field of a mutant ends record.
pub const MUTANT_ENDS_SCHEMA: &str = "kink-flow-mutant-ends";
/// Domain of a mutant ends record's integrity digest.
pub const MUTANT_ENDS_DOMAIN: &str = "kink-flow/mutant-ends-record/v1";
/// The store's directory in the cache directory.
pub const MUTANT_ENDS_DIRECTORY: &str = "mutant-ends";

/// Why one side's ends are not data under the other side's definition, as the pair's judgement
/// found it (kink-campaign `CrossCause`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NotData {
    /// The side's state value has no ends to judge.
    NoEnds,
    /// The other definition admits no end as data.
    NoData,
    /// An end is not its own terminal value under the other definition.
    NotData,
    /// The side's run ends in a ticket, an end the flow declares incomplete (kink-campaign
    /// `judge_tickets`), and the other side's does not end in that ticket: no value to compare
    /// (a8's ruling: a ticket answer is never a kill).
    Ticket,
}

impl NotData {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::NoEnds => "no-ends",
            Self::NoData => "no-data",
            Self::NotData => "not-data",
            Self::Ticket => "ticket",
        }
    }

    fn parse(text: &str) -> Option<Self> {
        [Self::NoEnds, Self::NoData, Self::NotData, Self::Ticket]
            .into_iter()
            .find(|cause| cause.as_str() == text)
    }

    /// The cause `cause` names, `None` for [`CrossCause::SameTicket`] and
    /// [`CrossCause::OwedTicket`], which say nothing of whether a side's ends are data
    /// ([`Across::same_ticket`], [`Across::owed_ticket`]).
    const fn of(cause: &CrossCause) -> Option<Self> {
        Some(match cause {
            CrossCause::NoEnds => Self::NoEnds,
            CrossCause::NoData => Self::NoData,
            CrossCause::NotData(_) => Self::NotData,
            CrossCause::Ticket(_) => Self::Ticket,
            CrossCause::SameTicket(_) | CrossCause::OwedTicket(_) => return None,
        })
    }
}

/// What the pair's cross-definition judgement (kink-campaign `judge_across`, then its ticket
/// rule, `judge_tickets`) said of each side's ends: `None` where they are data under the other
/// side's definition, or where they were not judged (the mutant's, when its ends are not
/// [`MutantEnds::complete`]); and whether both sides end in one ticket.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Across {
    /// The baseline's ends under the mutant's definition.
    pub baseline: Option<NotData>,
    /// The mutant's ends under the baseline's definition.
    pub mutant: Option<NotData>,
    /// Both sides' runs end in one ticket, an end the flow declares incomplete (kink-campaign
    /// `CrossCause::SameTicket`). Being one ticket says nothing of whether the ends are data, so
    /// it is apart from [`Self::baseline`] and [`Self::mutant`], which keep the judgement's own
    /// cause: a projection compares such a pair as any pair, and a difference it finds there is
    /// never a kill (a8's ruling, 2026-12-01; `crate::projected::at_same_ticket`). In the record
    /// only where true, so a record of no ticket keeps its bytes.
    pub same_ticket: bool,
    /// The mutant's run ends in a ticket on a program that owes a value, where the baseline's
    /// gives one (kink-campaign `CrossCause::OwedTicket`; a8's ruling Q30): the pair is compared
    /// as any pair, under every projection too, and a difference kills. In the record only where
    /// true, so a record of no owed ticket keeps its bytes.
    pub owed_ticket: bool,
}

impl Across {
    /// The terminal refusals of the mutant's evidence of a pair (`RunNotes::across`), by side:
    /// each side's first cause that is not the same ticket, and whether the pair is at one.
    fn of(notes: &RunNotes) -> Self {
        let terminal = || {
            notes
                .across
                .iter()
                .filter(|refusal| refusal.end == CrossEnd::Terminal)
        };
        let side = |baseline_end: bool| {
            terminal()
                .filter(|refusal| refusal.baseline_end == baseline_end)
                .find_map(|refusal| NotData::of(&refusal.cause))
        };
        Self {
            baseline: side(true),
            mutant: side(false),
            same_ticket: terminal()
                .any(|refusal| matches!(refusal.cause, CrossCause::SameTicket(_))),
            owed_ticket: terminal()
                .any(|refusal| matches!(refusal.cause, CrossCause::OwedTicket(_))),
        }
    }

    fn value(self) -> Value {
        let mut value = json!({
            "baseline": self.baseline.map(NotData::as_str),
            "mutant": self.mutant.map(NotData::as_str),
        });
        if self.same_ticket {
            value["same_ticket"] = json!(true);
        }
        if self.owed_ticket {
            value["owed_ticket"] = json!(true);
        }
        value
    }

    fn from_value(value: &Value) -> Option<Self> {
        let side = |key: &str| match value.get(key)? {
            Value::Null => Some(None),
            Value::String(text) => NotData::parse(text).map(Some),
            _ => None,
        };
        Some(Self {
            baseline: side("baseline")?,
            mutant: side("mutant")?,
            same_ticket: match value.get("same_ticket") {
                None => false,
                Some(same) => same.as_bool().filter(|same| *same)?,
            },
            owed_ticket: match value.get("owed_ticket") {
                None => false,
                Some(owed) => owed.as_bool().filter(|owed| *owed)?,
            },
        })
    }
}

/// The ends of one mutant's run of one program (module documentation).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MutantEnds {
    /// The program's id when the record was written (informational: outside the digest).
    pub program_id: String,
    /// The run's ends (`TestEvidence::ends`) as KORE text, in the set's order.
    pub ends: Vec<String>,
    /// The indices in [`Self::ends`] of the ends some path reached at its last stop
    /// (`TestEvidence::stop_ends`), ascending.
    pub stop_ends: Vec<usize>,
    /// The poll-bound run's one-sided terminals the pair kept (`TestEvidence::one_sided_ends`),
    /// as KORE text, in the set's order; empty for a run the bound did not cut.
    pub one_sided_ends: Vec<String>,
    /// Whether a complete path of the run is an undefined step (`TestEvidence::undefined_steps`),
    /// whose pre-step configuration is one of the ends (R1-UNDEF-REVERT): with no ends, the run
    /// has no start.
    pub undefined_steps: bool,
    /// Whether [`Self::ends`] are every end of the run, each ground: the runner gave the mutant a
    /// state side with a value (every path complete, the path collection exhausted, no end with a
    /// variable; kink-campaign `state_side`), or the pair refused such a side because its ends are
    /// not data under the baseline's definition ([`Across::mutant`]). kink-flow's slots are state
    /// slots whose having a value does not depend on the cells they project, so this is a fact of
    /// the run. False wherever that does not hold: a path a deterministic bound cut (polls, depth,
    /// breadth), a leaf left undecided, an end with a variable; the ends are then the complete
    /// paths' only. A reader branches on this flag, never on `polls.cut`.
    pub complete: bool,
    pub across: Across,
    /// The polls of the run: which bounds of polls the record serves ([`RunPolls::serves`]).
    pub polls: RunPolls,
    /// The run's stuck leaves ([`StuckEnd`]; kink-campaign `RunNotes::stuck_leaves`): each leaf
    /// at which the run has no successor and whose `<k>` cell holds something other than `.K`
    /// ([`k_work`]), or whose path the bridge left incomplete, in the set's order. A stuck leaf whose
    /// term has no terminal value, or that is diagnosed, is in no end, and its path leaves the
    /// run not [`Self::complete`]; one whose term has a value is also among [`Self::ends`]. In
    /// the record only where non-empty, so a record of no stuck leaf keeps its bytes, and a
    /// record written before the member existed reads as having none ([`Self::stuck`]).
    pub stuck_leaves: Vec<StuckEnd>,
}

/// One stuck leaf of a mutant's run ([`MutantEnds::stuck_leaves`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StuckEnd {
    /// The leaf's whole configuration, as KORE text, printed as [`MutantEnds::ends`] are.
    pub state: String,
    /// The leaf is an undefined step's pre-step configuration (halt `Trivial`): a rule's step
    /// from it has no element. Otherwise no rule applies to it (halt `Stuck`).
    pub undefined_step: bool,
    /// The leaf carries a backend diagnostic that bears on it: k-rust did not decide every step
    /// from it, so that it has no successor is not shown.
    pub diagnosed: bool,
    /// The bridge left the leaf's path incomplete: the leaf is in no end.
    pub incomplete: bool,
    /// [`k_work`] of the leaf's state: whether its `<k>` cell holds work, `None` for no `<k>`.
    pub k_work: Option<bool>,
}

impl StuckEnd {
    fn value(&self) -> Value {
        json!({
            "state": self.state,
            "undefined_step": self.undefined_step,
            "diagnosed": self.diagnosed,
            "incomplete": self.incomplete,
            "k_work": self.k_work,
        })
    }

    fn from_value(value: &Value) -> Option<Self> {
        Some(Self {
            state: value.get("state")?.as_str()?.to_owned(),
            undefined_step: value.get("undefined_step")?.as_bool()?,
            diagnosed: value.get("diagnosed")?.as_bool()?,
            incomplete: value.get("incomplete")?.as_bool()?,
            k_work: match value.get("k_work")? {
                Value::Null => None,
                work => Some(work.as_bool()?),
            },
        })
    }
}

/// Whether the configuration `state` has a `<k>` cell, the first application of k-rust's
/// `<k>` symbol in pre-order (through the conjuncts of a constrained state), that holds work:
/// `Some(true)` when its content is anything but `.K` (`dotk`), `Some(false)` when it is `.K`,
/// `None` when `state` has no `<k>` cell.
#[must_use]
pub fn k_work(state: &Pattern) -> Option<bool> {
    const K_CELL: &str = "Lbl'-LT-'k'-GT-'";
    const DOT_K: &str = "dotk";
    match state {
        Pattern::Application { symbol, arguments } if symbol.name == K_CELL => {
            Some(!matches!(
                arguments.as_slice(),
                [Pattern::Application { symbol, arguments }]
                    if symbol.name == DOT_K && arguments.is_empty()
            ))
        }
        Pattern::Application { arguments, .. } | Pattern::And { arguments, .. } => {
            arguments.iter().find_map(k_work)
        }
        _ => None,
    }
}

impl MutantEnds {
    /// The record of a test whose run a live call compared as `run`, from the mutant's evidence
    /// of the pair `evidence`, when one is written (module documentation, "When a record is
    /// written"); `None` otherwise.
    pub fn of(program_id: &str, run: &TestRun, evidence: &TestEvidence) -> Option<Self> {
        let TestRun::Compared(slots) = run else {
            return None;
        };
        if slots.is_empty()
            || slots.iter().any(|slot| {
                matches!(
                    slot,
                    OracleOutcome::Timeout | OracleOutcome::Error | OracleOutcome::Incomparable
                )
            })
        {
            return None;
        }
        Self::of_evidence(program_id, evidence, true)
    }

    /// The record of the mutant's request of a test (Foldiboy round 2, R2-1): under a stop set
    /// the request goes on past a difference on a channel outside the set, and its ends are those
    /// of the run past that difference (kink-campaign `Outcome::evidence`, read by the rules
    /// [`Self::of`] reads a pair's mutant evidence by, the request's own end slots in place of the
    /// run's); a request that proved the mutant's run never ends (`Outcome::diverged`) has the
    /// empty set of ends, every end it has. Where the request is the run's own (no mark, or no
    /// outcome record), [`Self::of`] of the run, with the empty set of a proven divergence.
    #[must_use]
    pub fn of_request(program_id: &str, run: &TestRun, evidence: &TestEvidence) -> Option<Self> {
        let outcome = evidence.notes.outcome.as_deref();
        let latched = outcome.and_then(|outcome| {
            outcome
                .evidence
                .as_ref()
                .map(|request| (request, &outcome.outcomes))
        });
        let mut record = match latched {
            Some((request, slots)) => {
                if slots.is_empty()
                    || slots.iter().any(|slot| {
                        matches!(
                            slot,
                            OracleOutcome::Timeout
                                | OracleOutcome::Error
                                | OracleOutcome::Incomparable
                        )
                    })
                {
                    return None;
                }
                Self::of_evidence(program_id, request, true)?
            }
            None => Self::of(program_id, run, evidence)?,
        };
        if outcome.is_some_and(|outcome| outcome.diverged) {
            record.ends.clear();
            record.stop_ends.clear();
            record.one_sided_ends.clear();
            record.undefined_steps = false;
            record.complete = true;
            record.stuck_leaves.clear();
            // No end is left to judge under the baseline's definition.
            record.across.mutant = None;
        }
        Some(record)
    }

    /// The record of a test the mutant ran alone, with no baseline run beside it (kink-campaign
    /// `run_mutant_alone`, PJ-34 `mutant-accepts`), read from its evidence by the rules
    /// [`Self::of`] reads a pair's mutant evidence by; `None` where those rules write none. Its
    /// [`Across::baseline`] is `None`, since there is no baseline end, and an unbounded run alone
    /// (`notes.max_polls == None` and `!notes.poll_bound`, never cached) is accepted when it
    /// counted polls.
    #[must_use]
    pub fn alone(program_id: &str, evidence: &TestEvidence) -> Option<Self> {
        Self::of_evidence(program_id, evidence, false)
    }

    /// [`Self::of`] once the pair's slots are known to give a record: from the mutant's evidence,
    /// `None` where a side timed out or failed, a judgement was refused, a claim was contradicted,
    /// a short-circuit reading counted or no polls were counted.
    fn of_evidence(program_id: &str, evidence: &TestEvidence, require_bound: bool) -> Option<Self> {
        let SideRun::Sides { sides } = &evidence.run else {
            return None;
        };
        if sides
            .iter()
            .any(|side| matches!(side, OracleSide::Timeout | OracleSide::Error))
        {
            return None;
        }
        let notes = &evidence.notes;
        if notes.unjudged
            || kink_native::execution::contradicts_a_claim(&notes.contradicted_claims)
            || !notes.short_circuit_readings.is_empty()
        {
            return None;
        }
        let polls = RunPolls::of(notes).or_else(|| {
            if !require_bound && !notes.poll_bound {
                let count = notes.polls?;
                Some(RunPolls {
                    count,
                    bound: count,
                    cut: false,
                })
            } else {
                None
            }
        })?;
        let across = Across::of(notes);
        let complete = across.mutant.is_some()
            || sides
                .iter()
                .any(|side| matches!(side, OracleSide::Normal(_) | OracleSide::SemanticCrash(_)));
        let stop_ends = evidence
            .ends
            .iter()
            .enumerate()
            .filter(|(_, end)| evidence.stop_ends.contains(end))
            .map(|(index, _)| index)
            .collect();
        Some(Self {
            program_id: program_id.to_owned(),
            ends: evidence.ends.iter().map(Pattern::to_string).collect(),
            stop_ends,
            one_sided_ends: evidence
                .one_sided_ends
                .iter()
                .map(Pattern::to_string)
                .collect(),
            undefined_steps: evidence.undefined_steps,
            complete,
            across,
            polls,
            stuck_leaves: notes
                .stuck_leaves
                .iter()
                .map(|leaf| (leaf, k_work(&leaf.state)))
                .filter(|(leaf, work)| *work == Some(true) || leaf.incomplete)
                .map(|(leaf, work)| StuckEnd {
                    state: leaf.state.to_string(),
                    undefined_step: leaf.undefined_step,
                    diagnosed: leaf.diagnosed,
                    incomplete: leaf.incomplete,
                    k_work: work,
                })
                .collect(),
        })
    }

    /// Whether the run is stuck: some leaf of it that is not diagnosed is one at which the run has
    /// no successor with work left in its `<k>` cell ([`Self::stuck_leaves`]), and the mutant's run ends in no ticket
    /// ([`Across`]: its ends are not refused as a ticket, the pair is not at one ticket, and the
    /// mutant's ticket is not owed a value). A stuck run may also be [`Self::complete`] (each stuck leaf
    /// has a terminal value) or cut by a bound of polls ([`RunPolls::cut`]); a reader that needs
    /// the run's whole set of leaves checks those too.
    #[must_use]
    pub fn stuck(&self) -> bool {
        self.stuck_leaves
            .iter()
            .any(|leaf| !leaf.diagnosed && leaf.k_work == Some(true))
            && !self.across.same_ticket
            && !self.across.owed_ticket
            && self.across.mutant != Some(NotData::Ticket)
    }

    /// The ends as patterns, or the first one that does not parse.
    pub fn patterns(&self) -> Result<Vec<Pattern>, String> {
        self.ends
            .iter()
            .map(|text| {
                parse_pattern(text).map_err(|e| format!("a stored mutant end does not parse: {e}"))
            })
            .collect()
    }

    /// The members the record digest holds, in the record's JSON form.
    fn payload(&self) -> Value {
        let mut payload = json!({
            "ends": self.ends,
            "stop_ends": self.stop_ends,
            "one_sided_ends": self.one_sided_ends,
            "undefined_steps": self.undefined_steps,
            "complete": self.complete,
            "across": self.across.value(),
            "polls": self.polls.value(),
        });
        if !self.stuck_leaves.is_empty() {
            payload["stuck_leaves"] = self.stuck_leaves.iter().map(StuckEnd::value).collect();
        }
        payload
    }

    /// Whether `other` records the same run: every member but the informational `program_id`
    /// and the bound of polls the run was asked under. A run that ended serves every bound at
    /// least the smaller of its bound and its count ([`RunPolls::serves`]), so the record a
    /// request reads may have run under another bound; a cut run serves its own bound only, so
    /// two records of it that serve one request have one bound (`run --verify`).
    #[must_use]
    pub fn same_run(&self, other: &Self) -> bool {
        self.ends == other.ends
            && self.stop_ends == other.stop_ends
            && self.one_sided_ends == other.one_sided_ends
            && self.undefined_steps == other.undefined_steps
            && self.complete == other.complete
            && self.across == other.across
            && self.polls.count == other.polls.count
            && self.polls.cut == other.polls.cut
            && self.stuck_leaves == other.stuck_leaves
    }

    /// The record's integrity digest under its context, mutation and program:
    /// `payload_digest(MUTANT_ENDS_DOMAIN, canonical JSON of {context_sha256, mutation_identity,
    /// program_digest, ends, stop_ends, one_sided_ends, undefined_steps, complete, across,
    /// polls, and stuck_leaves where non-empty})`. It detects corruption and a record moved under
    /// another key, not forgery.
    pub fn digest(
        &self,
        context_sha256: &str,
        mutation_identity: &str,
        program_digest: &str,
    ) -> Sha256Digest {
        let mut payload = self.payload();
        payload["context_sha256"] = json!(context_sha256);
        payload["mutation_identity"] = json!(mutation_identity);
        payload["program_digest"] = json!(program_digest);
        payload_digest(MUTANT_ENDS_DOMAIN, canonical_json(&payload).as_bytes())
    }

    fn from_value(value: &Value) -> Option<Self> {
        let texts = |key: &str| {
            value
                .get(key)?
                .as_array()?
                .iter()
                .map(|text| text.as_str().map(str::to_owned))
                .collect::<Option<Vec<_>>>()
        };
        let ends = texts("ends")?;
        let stop_ends = value
            .get("stop_ends")?
            .as_array()?
            .iter()
            .map(|index| usize::try_from(index.as_u64()?).ok())
            .collect::<Option<Vec<_>>>()?;
        if stop_ends.iter().any(|index| *index >= ends.len())
            || stop_ends.windows(2).any(|pair| pair[0] >= pair[1])
        {
            return None;
        }
        let record = Self {
            program_id: value.get("program_id")?.as_str()?.to_owned(),
            ends,
            stop_ends,
            one_sided_ends: texts("one_sided_ends")?,
            undefined_steps: value.get("undefined_steps")?.as_bool()?,
            complete: value.get("complete")?.as_bool()?,
            across: Across::from_value(value.get("across")?)?,
            polls: RunPolls::from_value(value.get("polls")?)?,
            stuck_leaves: match value.get("stuck_leaves") {
                None => Vec::new(),
                Some(leaves) => Some(
                    leaves
                        .as_array()?
                        .iter()
                        .map(StuckEnd::from_value)
                        .collect::<Option<Vec<_>>>()?,
                )
                .filter(|leaves| !leaves.is_empty())?,
            },
        };
        // Only a complete run's ends are judged across.
        (record.complete || record.across.mutant.is_none()).then_some(record)
    }
}

/// The mutant ends store of one command: its context and the directory the context's digest
/// names.
#[derive(Clone, Debug)]
pub struct MutantEndStore {
    directory: PathBuf,
    context: Value,
    context_sha256: String,
}

impl MutantEndStore {
    /// The store of `context` ([`crate::digest::mutant_ends_context`]) under the cache directory
    /// `cache`.
    pub fn new(cache: &Path, context: Value) -> Self {
        let context_sha256 = crate::digest::context_sha256(&context).to_string();
        Self {
            directory: cache.join(MUTANT_ENDS_DIRECTORY).join(&context_sha256),
            context,
            context_sha256,
        }
    }

    pub fn context(&self) -> &Value {
        &self.context
    }

    pub fn context_sha256(&self) -> &str {
        &self.context_sha256
    }

    /// The record file of the mutation with `identity` on the program with digest `program`.
    pub fn path(&self, identity: Sha256Digest, program: &str) -> PathBuf {
        self.directory
            .join(identity.to_string())
            .join(format!("{program}.json"))
    }

    /// The stored ends of the mutation with `identity` on the program with digest `program`,
    /// when the record passes every check that needs no corpus (module documentation,
    /// "Reading"). A missing or unreadable record is `None`.
    pub fn read(&self, identity: Sha256Digest, program: &str) -> Option<MutantEnds> {
        Sha256Digest::parse(program)?;
        let text = fs::read_to_string(self.path(identity, program)).ok()?;
        let value = kink_patch::parse_json(&text).ok()?;
        let identity = identity.to_string();
        let current = value["schema"] == MUTANT_ENDS_SCHEMA
            && value["context_sha256"] == self.context_sha256.as_str()
            && value["mutation_identity"] == identity.as_str()
            && value["program_digest"] == program;
        if !current {
            return None;
        }
        let record = MutantEnds::from_value(&value)?;
        let digest = record.digest(&self.context_sha256, &identity, program);
        (value.get("record_sha256")?.as_str()? == digest.to_string()).then_some(record)
    }

    /// Write the records (by program digest) of the mutation with `identity`, each to its own
    /// file, atomically (kink-corpus `Store`), replacing what was there. Returns the number of
    /// files written.
    pub fn write(
        &self,
        store: &Store,
        identity: Sha256Digest,
        mutation_id: &str,
        records: &[(String, MutantEnds)],
    ) -> Result<usize, StoreError> {
        let identity_text = identity.to_string();
        for (program, record) in records {
            let mut value = record.payload();
            value["schema"] = json!(MUTANT_ENDS_SCHEMA);
            value["context_sha256"] = json!(self.context_sha256);
            value["mutation_identity"] = json!(identity_text);
            value["program_digest"] = json!(program);
            value["mutation_id"] = json!(mutation_id);
            value["program_id"] = json!(record.program_id);
            value["record_sha256"] = json!(
                record
                    .digest(&self.context_sha256, &identity_text, program)
                    .to_string()
            );
            store.write_json(&self.path(identity, program), &value)?;
        }
        Ok(records.len())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use kink_campaign::{CrossRefusal, FinalResult, OracleValue, StuckLeaf};
    use std::collections::BTreeSet;

    fn int(value: i64) -> Pattern {
        parse_pattern(&format!("\\dv{{SortInt{{}}}}(\"{value}\")")).unwrap()
    }

    fn normal(ends: &BTreeSet<Pattern>) -> OracleSide {
        OracleSide::Normal(OracleValue::FinalResult(FinalResult::WholeTerm(
            ends.clone(),
        )))
    }

    fn notes(count: u64, bound: u64, cut: bool) -> RunNotes {
        RunNotes {
            polls: Some(count),
            max_polls: Some(bound),
            poll_bound: cut,
            ..RunNotes::default()
        }
    }

    /// The evidence of a run that ended at `ends`, every side a value.
    fn ended(ends: &[i64]) -> TestEvidence {
        let ends = ends
            .iter()
            .map(|value| int(*value))
            .collect::<BTreeSet<_>>();
        TestEvidence {
            test_id: "p".into(),
            run: SideRun::Sides {
                sides: vec![normal(&ends), normal(&ends)],
            },
            notes: notes(40, 145, false),
            stop_ends: ends.iter().take(1).cloned().collect(),
            ends,
            undefined_steps: false,
            one_sided_ends: BTreeSet::new(),
            end_readings: std::collections::BTreeMap::new(),
            payloads: std::collections::BTreeMap::new(),
        }
    }

    fn compared(slots: &[OracleOutcome]) -> TestRun {
        TestRun::Compared(slots.to_vec())
    }

    fn identity() -> Sha256Digest {
        kink_patch::sha256(b"mutation")
    }

    fn program() -> String {
        kink_patch::sha256(b"program").to_string()
    }

    /// A run that ended is stored with every end, complete, with its polls; a run the poll bound
    /// cut is stored with the ends of its complete paths, not complete, and serves only its own
    /// bound; a run with no end but undefined steps is stored as the empty set, which differs from
    /// no record.
    #[test]
    fn a_record_states_whether_its_ends_are_the_whole_set() {
        let agree = compared(&[OracleOutcome::Agree, OracleOutcome::Agree]);
        let record = MutantEnds::of("p", &agree, &ended(&[1, 2])).unwrap();
        assert_eq!(record.ends.len(), 2);
        assert_eq!(record.stop_ends, vec![0]);
        assert!(record.complete);
        assert_eq!(record.across, Across::default());
        assert!(record.polls.serves(145) && record.polls.serves(40) && !record.polls.serves(39));
        assert_eq!(record.patterns().unwrap(), vec![int(1), int(2)]);

        let mut cut = ended(&[3]);
        cut.run = SideRun::Sides {
            sides: vec![OracleSide::Unknown, OracleSide::Unknown],
        };
        cut.notes = notes(145, 145, true);
        cut.one_sided_ends = BTreeSet::from([int(9)]);
        let unknown = compared(&[OracleOutcome::Unknown, OracleOutcome::Unknown]);
        let record = MutantEnds::of("p", &unknown, &cut).unwrap();
        assert!(!record.complete);
        assert_eq!(record.ends, vec![int(3).to_string()]);
        assert_eq!(record.one_sided_ends, vec![int(9).to_string()]);
        assert!(record.polls.serves(145) && !record.polls.serves(146));

        let mut undefined = ended(&[]);
        undefined.undefined_steps = true;
        let record = MutantEnds::of("p", &agree, &undefined).unwrap();
        assert!(record.complete && record.undefined_steps && record.ends.is_empty());
    }

    /// No record for a run the watchdog stopped (a `timeout` side or slot, even where a prefix
    /// program's slots agree), a failed or skipped test, a run whose judgement was refused or
    /// that carries no polls; a pair's refusal of the mutant's ends keeps the record complete and
    /// says why.
    #[test]
    fn only_a_run_that_is_a_function_of_its_key_is_stored() {
        let agree = compared(&[OracleOutcome::Agree, OracleOutcome::Agree]);
        let mut timed_out = ended(&[1]);
        timed_out.run = SideRun::Sides {
            sides: vec![OracleSide::Timeout, OracleSide::Timeout],
        };
        assert_eq!(MutantEnds::of("p", &agree, &timed_out), None);
        let killed_with_timeout = compared(&[OracleOutcome::Distinguish, OracleOutcome::Timeout]);
        assert_eq!(
            MutantEnds::of("p", &killed_with_timeout, &ended(&[1])),
            None
        );
        let failed = TestRun::Failed(kink_campaign::ExecutionFailureKind::TimeLimit);
        assert_eq!(MutantEnds::of("p", &failed, &ended(&[1])), None);
        assert_eq!(
            MutantEnds::of("p", &TestRun::SkippedAfterKill, &ended(&[1])),
            None
        );
        let mut unjudged = ended(&[1]);
        unjudged.notes.unjudged = true;
        assert_eq!(MutantEnds::of("p", &agree, &unjudged), None);
        let mut unbounded = ended(&[1]);
        unbounded.notes.max_polls = None;
        assert_eq!(MutantEnds::of("p", &agree, &unbounded), None);

        let mut refused = ended(&[1]);
        refused.run = SideRun::Sides {
            sides: vec![OracleSide::Unknown, OracleSide::Unknown],
        };
        refused.notes.across = [0, 1]
            .into_iter()
            .map(|slot| CrossRefusal {
                slot,
                baseline_end: false,
                end: CrossEnd::Terminal,
                cause: CrossCause::NoData,
            })
            .collect();
        let unknown = compared(&[OracleOutcome::Unknown, OracleOutcome::Unknown]);
        let record = MutantEnds::of("p", &unknown, &refused).unwrap();
        assert!(record.complete);
        assert_eq!(
            record.across,
            Across {
                baseline: None,
                mutant: Some(NotData::NoData),
                same_ticket: false,
                owed_ticket: false,
            }
        );
    }

    /// The store's context is tier 1's without what a projection compares: two tier-1 contexts
    /// that differ only in their slots, cells left out or evidence give one ends context, and
    /// every other member (an input of the run) still keys it.
    #[test]
    fn the_context_names_no_projection() {
        use crate::digest::{EXECUTION_DIGEST_KIND, ExecutionDigest, mutant_ends_context};
        let execution = ExecutionDigest {
            kind: EXECUTION_DIGEST_KIND,
            digest: kink_patch::sha256(b"definition"),
        };
        let outcome = json!({
            "evaluation": "b",
            "kink": {"one_sided": 5},
            "profile": "portable",
            "execution_digest": {"kind": "x", "digest": "with result cells"},
            "budget": {"max_depth": 10},
            "oracles": ["exit-stop", "whole-term"],
            "classifier": "all-normal",
            "stop": {"rules": ["r"]},
            "observe": {"logs": []},
        });
        let mut projected = outcome.clone();
        projected["oracles"] = json!(["exit-stop", "cells"]);
        projected["not_compared"] = json!(["<k>"]);
        projected["evidence"] = json!({"format": "krs", "identity": "i"});
        let context = mutant_ends_context(&outcome, execution);
        assert_eq!(context, mutant_ends_context(&projected, execution));
        assert_eq!(
            context,
            json!({
                "ends_schema": MUTANT_ENDS_SCHEMA,
                "evaluation": "b",
                "kink": {"one_sided": 5},
                "profile": "portable",
                "execution_digest": execution.value(),
                "budget": {"max_depth": 10},
                "classifier": "all-normal",
                "stop": {"rules": ["r"]},
                "observe": {"logs": []},
            })
        );
        let mut other = outcome.clone();
        other["budget"] = json!({"max_depth": 11});
        assert_ne!(context, mutant_ends_context(&other, execution));
    }

    /// A record reads back as written; it is not read under another context, mutation or
    /// program, nor once any member is altered.
    #[test]
    fn a_record_is_read_only_under_its_own_key_and_unaltered() {
        let directory = std::env::temp_dir().join(format!(
            "kink-flow-mutant-ends-{}-{}",
            std::process::id(),
            line!()
        ));
        let _ = fs::remove_dir_all(&directory);
        let store = Store::new(&directory);
        let ends = MutantEndStore::new(&directory, json!({"test": "u11a"}));
        let agree = compared(&[OracleOutcome::Agree, OracleOutcome::Agree]);
        let record = MutantEnds::of("p", &agree, &ended(&[1, 2])).unwrap();
        let written = ends
            .write(&store, identity(), "m", &[(program(), record.clone())])
            .unwrap();
        assert_eq!(written, 1);
        assert_eq!(ends.read(identity(), &program()), Some(record));

        let other = MutantEndStore::new(&directory, json!({"test": "other"}));
        assert_eq!(other.read(identity(), &program()), None);
        assert_eq!(ends.read(kink_patch::sha256(b"other"), &program()), None);
        assert_eq!(
            ends.read(identity(), &kink_patch::sha256(b"other").to_string()),
            None
        );
        // A record moved under another program's name is not that program's.
        let path = ends.path(identity(), &program());
        let moved = ends.path(identity(), &kink_patch::sha256(b"moved").to_string());
        fs::copy(&path, &moved).unwrap();
        assert_eq!(
            ends.read(identity(), &kink_patch::sha256(b"moved").to_string()),
            None
        );
        // An altered end, or completeness, is ignored.
        let text = fs::read_to_string(&path).unwrap();
        let mut value: Value = serde_json::from_str(&text).unwrap();
        value["ends"][0] = json!(int(7).to_string());
        fs::write(&path, value.to_string()).unwrap();
        assert_eq!(ends.read(identity(), &program()), None);
        let mut value: Value = serde_json::from_str(&text).unwrap();
        value["complete"] = json!(false);
        fs::write(&path, value.to_string()).unwrap();
        assert_eq!(ends.read(identity(), &program()), None);
        let _ = fs::remove_dir_all(&directory);
    }

    /// A configuration `<generatedTop>(<k>(content))`.
    fn config(content: &str) -> Pattern {
        parse_pattern(&format!(
            "Lbl'-LT-'generatedTop'-GT-'{{}}(Lbl'-LT-'k'-GT-'{{}}({content}))"
        ))
        .unwrap()
    }

    fn leaf(state: Pattern) -> StuckLeaf {
        StuckLeaf {
            undefined_step: false,
            diagnosed: false,
            incomplete: false,
            state,
        }
    }

    fn stuck_end(state: Pattern) -> StuckEnd {
        StuckEnd {
            state: state.to_string(),
            undefined_step: false,
            diagnosed: false,
            incomplete: false,
            k_work: Some(true),
        }
    }

    /// `<k>` holding one item, a stuck run's work.
    fn working() -> Pattern {
        config(r#"kseq{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1")), dotk{}())"#)
    }

    /// A stuck run whose stuck leaf has no terminal value has no end and is not complete, and its
    /// record keeps the leaf's configuration and reads back with it; a leaf whose `<k>` is `.K`
    /// (a final configuration) or that has no `<k>` cell is no stuck leaf; a stuck leaf that is
    /// also an end makes a complete record stuck; a run cut at its bound of polls keeps its stuck
    /// leaves beside the cut; a ticket is never stuck.
    #[test]
    fn a_record_keeps_a_stuck_runs_leaves() {
        assert_eq!(k_work(&working()), Some(true));
        assert_eq!(k_work(&config("dotk{}()")), Some(false));
        assert_eq!(k_work(&int(1)), None);
        let constrained = Pattern::And {
            sort: k_rust::kore::ast::Sort::Variable("S".into()),
            arguments: vec![working(), int(1)],
        };
        assert_eq!(k_work(&constrained), Some(true));

        let unknown = compared(&[OracleOutcome::Unknown, OracleOutcome::Unknown]);
        let mut stuck = ended(&[]);
        stuck.run = SideRun::Sides {
            sides: vec![OracleSide::Unknown, OracleSide::Unknown],
        };
        stuck.notes.stuck_leaves = BTreeSet::from([
            leaf(working()),
            leaf(config("dotk{}()")),
            leaf(int(4)),
        ]);
        let record = MutantEnds::of("p", &unknown, &stuck).unwrap();
        assert!(!record.complete && record.ends.is_empty() && !record.polls.cut);
        assert_eq!(record.stuck_leaves, vec![stuck_end(working())]);
        assert!(record.stuck());
        assert_eq!(
            record.payload()["stuck_leaves"],
            json!([{
                "state": working().to_string(),
                "undefined_step": false,
                "diagnosed": false,
                "incomplete": false,
                "k_work": true,
            }])
        );

        let directory = std::env::temp_dir().join(format!(
            "kink-flow-mutant-ends-{}-{}",
            std::process::id(),
            line!()
        ));
        let _ = fs::remove_dir_all(&directory);
        let store = Store::new(&directory);
        let ends = MutantEndStore::new(&directory, json!({"test": "k236"}));
        ends.write(&store, identity(), "m", &[(program(), record.clone())])
            .unwrap();
        assert_eq!(ends.read(identity(), &program()), Some(record.clone()));
        // An altered stuck leaf, or one dropped, is ignored; an empty list is no record's.
        let path = ends.path(identity(), &program());
        let text = fs::read_to_string(&path).unwrap();
        let altered_end = json!([{
            "state": config("dotk{}()").to_string(),
            "undefined_step": false,
            "diagnosed": false,
            "incomplete": false,
            "k_work": false,
        }]);
        for altered in [altered_end, json!([])] {
            let mut value: Value = serde_json::from_str(&text).unwrap();
            value["stuck_leaves"] = altered;
            fs::write(&path, value.to_string()).unwrap();
            assert_eq!(ends.read(identity(), &program()), None);
        }
        let mut value: Value = serde_json::from_str(&text).unwrap();
        value.as_object_mut().unwrap().remove("stuck_leaves");
        fs::write(&path, value.to_string()).unwrap();
        assert_eq!(ends.read(identity(), &program()), None);
        let _ = fs::remove_dir_all(&directory);

        // A final configuration alone: no stuck leaf, and no member in the record.
        let agree = compared(&[OracleOutcome::Agree, OracleOutcome::Agree]);
        let mut finished = ended(&[1]);
        finished.notes.stuck_leaves = BTreeSet::from([leaf(config("dotk{}()"))]);
        let record = MutantEnds::of("p", &agree, &finished).unwrap();
        assert!(record.complete && record.stuck_leaves.is_empty() && !record.stuck());
        assert!(record.payload().get("stuck_leaves").is_none());

        // A stuck leaf with a value is an end too: complete and stuck.
        let mut ended_stuck = ended(&[1]);
        ended_stuck.notes.stuck_leaves = BTreeSet::from([leaf(working())]);
        let record = MutantEnds::of("p", &agree, &ended_stuck).unwrap();
        assert!(record.complete && record.stuck());

        // Cut at the bound of polls: the stuck leaves explored are kept beside the cut.
        let mut cut = stuck.clone();
        cut.notes = RunNotes {
            stuck_leaves: BTreeSet::from([leaf(working())]),
            ..notes(145, 145, true)
        };
        let record = MutantEnds::of("p", &unknown, &cut).unwrap();
        assert!(!record.complete && record.polls.cut && record.stuck());

        // A diagnosed leaf is kept, but does not make the run stuck; an undefined step does.
        let mut diagnosed = stuck.clone();
        diagnosed.notes.stuck_leaves = BTreeSet::from([StuckLeaf {
            diagnosed: true,
            ..leaf(working())
        }]);
        let kept = MutantEnds::of("p", &unknown, &diagnosed).unwrap();
        assert!(kept.stuck_leaves[0].diagnosed && !kept.stuck());
        diagnosed.notes.stuck_leaves = BTreeSet::from([StuckLeaf {
            undefined_step: true,
            ..leaf(working())
        }]);
        let undefined = MutantEnds::of("p", &unknown, &diagnosed).unwrap();
        assert!(undefined.stuck_leaves[0].undefined_step && undefined.stuck());
        // A leaf in no end is kept whatever its `<k>` holds, and is stuck only with work left.
        diagnosed.notes.stuck_leaves = BTreeSet::from([StuckLeaf {
            incomplete: true,
            ..leaf(config("dotk{}()"))
        }]);
        let open = MutantEnds::of("p", &unknown, &diagnosed).unwrap();
        assert_eq!(open.stuck_leaves[0].k_work, Some(false));
        assert!(open.stuck_leaves[0].incomplete && !open.stuck());

        // A ticket is not stuck, whatever its `<k>` holds.
        for across in [
            Across {
                mutant: Some(NotData::Ticket),
                ..Across::default()
            },
            Across {
                same_ticket: true,
                ..Across::default()
            },
            Across {
                owed_ticket: true,
                ..Across::default()
            },
        ] {
            let ticket = MutantEnds {
                across,
                ..record.clone()
            };
            assert!(!ticket.stuck_leaves.is_empty() && !ticket.stuck());
        }
    }

    /// A record of no stuck leaf, written before the member existed, reads back unchanged: its
    /// bytes and digest are those of the earlier format.
    #[test]
    fn a_record_without_stuck_leaves_keeps_the_earlier_format() {
        let agree = compared(&[OracleOutcome::Agree, OracleOutcome::Agree]);
        let record = MutantEnds::of("p", &agree, &ended(&[1, 2])).unwrap();
        let earlier = json!({
            "ends": record.ends,
            "stop_ends": record.stop_ends,
            "one_sided_ends": record.one_sided_ends,
            "undefined_steps": record.undefined_steps,
            "complete": record.complete,
            "across": record.across.value(),
            "polls": record.polls.value(),
        });
        assert_eq!(record.payload(), earlier);
        let mut value = earlier;
        value["program_id"] = json!("p");
        assert_eq!(MutantEnds::from_value(&value), Some(record));
    }
}
