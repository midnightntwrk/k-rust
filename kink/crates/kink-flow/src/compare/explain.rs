//! `compare --explain` (KN-COMPARE; README, "Explaining a difference"): beside each difference
//! between a leg and the specification, or between the subjects of a `[[check]]`, the mutants of
//! a mutation list whose own end at the program matches the leg's answer.
//!
//! A mutant is the specification with one alternative reading, so "mutant M explains the
//! difference of leg L on program p" is the hypothesis that L reads the text as M does. It is
//! supported exactly where M, standing where the specification stands, gives L's answer the
//! verdict `equal` under the same view: compare's own judgement ([`answered_rows`]) with the
//! mutant's side in the definition's place, so no equality is introduced that compare does not
//! already use.
//!
//! **Where a mutant's ends come from.** The mutant ends store `run` keeps
//! ([`crate::mutant_ends`]), under the key `run` computes ([`crate::search::tier1_store`],
//! [`crate::search::ends_store`], [`crate::digest::resolved_identity`], the program's digest),
//! read with every obligation of a reader: the record validates, serves the program's bound of
//! polls as `run` computes it, and is of a comparable program of the current results, and its
//! ends are every end of the mutant's run and data under both definitions
//! ([`projected::mutant_summaries`]). Nothing is run: a cell `run` did not record (first-kill
//! stops at the first kill; `run --full` records every cacheable cell) is `unread`, as is a
//! mutation that has no record at all (one that does not resolve, an unkillable weakening, one
//! without a tier-1 identity). A generated grammar set is not read.
//!
//! **Outcomes.** Each mutant `matches`, `differs` or is `unread` (with why). A difference is
//! `explained` where some mutant matches, `unexplained` only where every mutant of the list
//! differs, and `open` otherwise: missing evidence never reads as a finding. A trace view's
//! difference is `not-recorded` (the store keeps no channel values), a crash's `no-answer`.
//!
//! An explanation is derived evidence, a function of the cache: it changes no verdict, no
//! status, no waiver outcome, no lock row and no answer record.

use super::*;
use crate::admit::AdmittedSpec;
use crate::mutant_ends::MutantEndStore;
use crate::mutation::MutationList;
use crate::projected;
use kink_patch::Sha256Digest;

/// The outcome of a difference some mutant's end matches.
pub const EXPLAINED: &str = "explained";
/// The outcome of a difference every mutant's end was read at and none matches.
pub const UNEXPLAINED: &str = "unexplained";
/// The outcome of a difference no mutant read matches, where some mutant's end is not read.
pub const OPEN: &str = "open";
/// The outcome of a trace view's difference: the store keeps no mutant's channel values.
pub const NOT_RECORDED: &str = "not-recorded";
/// The outcome of a difference that rests on no answer (a crash its acceptance views judge).
pub const NO_ANSWER: &str = "no-answer";

/// The document member that states what `--explain` read and counts its outcomes.
pub const EXPLANATIONS: &str = "explanations";

/// One mutation of the list, and the identity its ends are keyed by (or why it has none).
struct Entry {
    id: String,
    identity: Result<Sha256Digest, String>,
}

/// A mutant's side of one program, from its ends record as the definition's is from its result
/// record ([`definition_side`]).
struct MutantSide {
    ends: BTreeSet<Pattern>,
    observable_ends: BTreeSet<Pattern>,
    words: BTreeSet<&'static str>,
    summaries: Vec<Value>,
    acceptance: Acceptance,
    refused_everywhere: bool,
}

/// What one mutant says of one difference.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Standing {
    /// The view is `equal` with the mutant's side in the definition's place.
    Matches,
    /// It is `different`.
    Differs,
    /// The mutant's end is not read, or the view compares nothing against it: why.
    Unread(String),
}

/// The outcome of a difference from its mutants' standings, in the list's order: `explained`
/// with the matching ids, `unexplained` where every one differs, `open` otherwise.
#[must_use]
pub fn outcome(standings: &[(String, Standing)]) -> Value {
    let matching = standings
        .iter()
        .filter(|(_, standing)| *standing == Standing::Matches)
        .map(|(id, _)| id.as_str())
        .collect::<Vec<_>>();
    let unread = standings
        .iter()
        .filter_map(|(id, standing)| match standing {
            Standing::Unread(reason) => Some(json!({"mutation": id, "reason": reason})),
            _ => None,
        })
        .collect::<Vec<_>>();
    let outcome = if !matching.is_empty() {
        EXPLAINED
    } else if unread.is_empty() {
        UNEXPLAINED
    } else {
        OPEN
    };
    json!({"outcome": outcome, "matching": matching, "unread": unread})
}

/// Why a pruned cell ([`Explainer::pruned`]) is not read where the answer's own view entry is not
/// `different` against the specification: its ends are the specification's, which settle only
/// such an entry.
const PRUNED: &str = "pruned (agrees by coverage): the mutant runs the baseline's trace on the \
                      program, and the answer's view entry is not `different` against the \
                      specification";

/// The explanations of one compare command.
pub(super) struct Explainer<'a> {
    manifest: &'a FlowManifest,
    spec: &'a AdmittedSpec,
    cache: std::path::PathBuf,
    execution: crate::digest::ExecutionDigest,
    store: Result<MutantEndStore, String>,
    /// The tier-1 store the ends store was opened beside, for a cell agreement pruning decided
    /// ([`Self::pruned`]).
    tier1: Result<crate::outcomes::OutcomeStore, String>,
    /// Lazily opened per-program ends stores for `scope = "compare"` programs, matching the
    /// narrowed context that `run --full --program <id>` writes under when `[stop]` counts,
    /// `[owed]`, or `[ruled]` differ from the verification corpus context.
    compare_stores: BTreeMap<String, Result<MutantEndStore, String>>,
    entries: Vec<Entry>,
    /// `P_max`: the largest baseline polls of the comparable verification programs, the floor of
    /// every mutant's bound of polls, as `run` computes it.
    floor: u64,
    lists: Value,
    records_read: usize,
    counts: BTreeMap<&'static str, usize>,
}

impl<'a> Explainer<'a> {
    /// The explainer of a command on `spec` whose results update gave `rows` and `execution`,
    /// over the list `options` names, else the flow's `[mutations] lists`; `Err` is the
    /// refusal's `(reason, detail)`.
    pub(super) fn new(
        manifest: &'a FlowManifest,
        options: &CompareOptions,
        spec: &'a AdmittedSpec,
        cache: &Path,
        execution: crate::digest::ExecutionDigest,
        rows: &[ProgramRow],
    ) -> Result<Self, (&'static str, String)> {
        let (list, lists) = match &options.mutations {
            Some(path) => (
                MutationList::read(path).map_err(|e| ("mutations", e.to_string()))?,
                json!([path.display().to_string()]),
            ),
            None if !manifest.mutation_lists.is_empty() => (
                crate::prune::declared_list(manifest).map_err(|e| ("mutations", e))?,
                json!(manifest.mutation_lists),
            ),
            None => {
                return Err((
                    "no-mutations",
                    "--explain needs a mutation list: give --mutations MUTATIONS, or name the \
                     flow's lists in [mutations] lists"
                        .to_owned(),
                ));
            }
        };
        let verification;
        let store_manifest = if manifest.has_compare_only_programs() {
            verification = manifest.verification_manifest();
            &verification
        } else {
            manifest
        };
        let owed = crate::results::owed_programs(manifest, rows);
        let ruled = crate::results::ruled_programs(manifest, rows);
        let tier1 =
            crate::search::tier1_store(store_manifest, spec, cache, execution, &owed, Some(&ruled));
        let store = tier1.as_ref().map_err(Clone::clone).map(|tier1| {
            crate::search::ends_store(store_manifest, spec, cache, Some(tier1))
                .expect("a tier-1 store gives an ends store")
        });
        let entries = list
            .mutations
            .iter()
            .map(|mutation| Entry {
                id: mutation.id.clone(),
                identity: match crate::mutation::resolve(manifest, &spec.loaded, mutation) {
                    Ok(resolved) => {
                        crate::digest::resolved_identity(&spec.loaded.baseline, &resolved)
                            .ok_or_else(|| {
                                "the mutation has no tier-1 identity, so `run` keeps no ends of it"
                                    .to_owned()
                            })
                    }
                    Err(invalid) => Err(format!(
                        "the mutation does not resolve (`{}`), so it has no ends",
                        invalid.reason.as_str()
                    )),
                },
            })
            .collect();
        let floor = manifest
            .programs
            .iter()
            .zip(rows)
            .filter(|(program, row)| program.scope.includes_verification() && row.counts())
            .filter_map(|(_, row)| row.record.as_ref()?["polls"].as_u64())
            .max()
            .unwrap_or(0);
        Ok(Self {
            manifest,
            spec,
            cache: cache.to_path_buf(),
            execution,
            store,
            tier1,
            compare_stores: BTreeMap::new(),
            entries,
            floor,
            lists,
            records_read: 0,
            counts: BTreeMap::new(),
        })
    }

    /// The per-program ends store for a `scope = "compare"` program `program`, matching what
    /// `run --full --program <id>` (and multi-program `--program` / `--programs-from` mirroring)
    /// writes.
    fn compare_store(
        &mut self,
        program: &crate::manifest::Program,
    ) -> &Result<MutantEndStore, String> {
        let manifest = self.manifest;
        let spec = self.spec;
        let cache = &self.cache;
        let execution = self.execution;
        self.compare_stores
            .entry(program.id.clone())
            .or_insert_with(|| {
                crate::search::compare_program_ends_store(manifest, spec, cache, execution, program)
            })
    }

    /// Whether agreement pruning decided the mutant `identity`'s cell of the program whose results
    /// row is `row` (digest `digest`): a pruned outcome record of the program's current baseline
    /// run, in the run's tier-1 store or, for a `scope = "compare"` program, the narrowed one
    /// `run --full --program` writes. A pruned cell keeps no ends record: the mutant runs the
    /// baseline's own trace on the program, so no run of it was made to record.
    fn pruned(
        &self,
        identity: Sha256Digest,
        digest: &str,
        row: &ProgramRow,
        compare_program: Option<&crate::manifest::Program>,
    ) -> bool {
        let run = row
            .record
            .as_ref()
            .and_then(|record| record["run_sha256"].as_str());
        let holds = |store: &crate::outcomes::OutcomeStore| {
            store.read(identity).get(digest).is_some_and(|record| {
                record.pruned && Some(record.baseline_run_sha256.as_str()) == run
            })
        };
        if self.tier1.as_ref().is_ok_and(holds) {
            return true;
        }
        compare_program.is_some_and(|program| {
            let narrowed = FlowManifest {
                programs: vec![program.clone()],
                ..self.manifest.clone()
            };
            let empty = std::collections::BTreeSet::new();
            crate::search::tier1_store(
                &narrowed,
                self.spec,
                &self.cache,
                self.execution,
                &empty,
                Some(&empty),
            )
            .is_ok_and(|store| holds(&store))
        })
    }

    /// The mutant `entry`'s side of the program whose results row is `row`, from its ends
    /// record; `None` where agreement pruning decided the cell ([`Self::pruned`]), whose side is
    /// the specification's own; why not where the record is missing or no side.
    fn side(
        &mut self,
        entry: usize,
        row: &ProgramRow,
        finished: bool,
    ) -> Result<Option<MutantSide>, String> {
        if !row.counts() {
            return Err("the program is no comparable program of the current results".to_owned());
        }
        let digest = row
            .digest
            .ok_or("the program has no digest in the current results")?;
        let identity = self.entries[entry].identity.clone()?;
        let digest_str = digest.to_string();
        let polls = row
            .record
            .as_ref()
            .and_then(|record| record["polls"].as_u64())
            .unwrap_or(0);
        let compare_program = row.row["id"].as_str().and_then(|id| {
            self.manifest
                .programs
                .iter()
                .find(|program| program.id == id && program.scope.is_compare_only())
        });
        let record = match compare_program {
            Some(program) => {
                // Ensure tier 1 is enabled (same refusal reason as `self.store`).
                if let Err(error) = &self.store {
                    return Err(error.clone());
                }
                // A `scope = "compare"` program is recorded via `run --full --program` /
                // `--programs-from` (or an earlier `scope = "all"` run). Any uncut record is an
                // exact, complete mutant run regardless of which selection `P_max` ran it
                // (`outcomes::RunPolls`). Check the canonical per-program store first so a stale
                // non-serving record in `self.store` cannot shadow a fresh compare record.
                let min_bound = self.manifest.budget.poll_bound(polls, polls);
                let primary = match self.compare_store(program) {
                    Ok(store) => store.read(identity, &digest_str),
                    Err(error) => return Err(error.clone()),
                };
                // Only fall back to `self.store` (verification context) when `[stop]` cannot
                // mismatch: if `program` has its own `stop_count`, `self.store` omitted it; if
                // `program` uses the default stop count, reject any fallback record whose writer
                // program had a per-program `stop_count` override.
                let fallback = if self.manifest.stop.is_some() && program.stop_count.is_some() {
                    None
                } else {
                    match &self.store {
                        Ok(store) => store.read(identity, &digest_str).filter(|rec| {
                            if rec.across.owed_ticket {
                                return false;
                            }
                            if self.manifest.stop.is_none() {
                                return true;
                            }
                            self.manifest
                                .programs
                                .iter()
                                .find(|p| p.id == rec.program_id)
                                .is_none_or(|writer| writer.stop_count.is_none())
                        }),
                        Err(_) => None,
                    }
                };
                // Prefer a complete (uncut) record from either store before a cut record serving
                // `min_bound`, since `projected::mutant_summaries` rejects incomplete/cut ends.
                match (primary, fallback) {
                    (Some(rec), _) if !rec.polls.cut => rec,
                    (_, Some(rec)) if !rec.polls.cut => rec,
                    (Some(rec), _) if rec.polls.serves(min_bound) => rec,
                    (_, Some(rec)) if rec.polls.serves(min_bound) => rec,
                    (Some(_), _) | (_, Some(_)) => {
                        return Err(
                            "the ends record does not serve the program's bound of polls"
                                .to_owned(),
                        );
                    }
                    (None, None) if self.pruned(identity, &digest_str, row, Some(program)) => {
                        return Ok(None);
                    }
                    (None, None) => {
                        return Err(
                            "no ends record: `run` did not record the mutant's run of the program \
                             (`run --full` records every cacheable cell)"
                                .to_owned(),
                        );
                    }
                }
            }
            None => {
                let store = self.store.as_ref().map_err(Clone::clone)?;
                let Some(record) = store.read(identity, &digest_str) else {
                    if self.pruned(identity, &digest_str, row, None) {
                        return Ok(None);
                    }
                    return Err(
                        "no ends record: `run` did not record the mutant's run of the program \
                         (`run --full` records every cacheable cell)"
                            .to_owned(),
                    );
                };
                if !record
                    .polls
                    .serves(self.manifest.budget.poll_bound(polls, self.floor))
                {
                    return Err(
                        "the ends record does not serve the program's bound of polls".to_owned(),
                    );
                }
                record
            }
        };
        self.records_read += 1;
        let (manifest, spec) = (self.manifest, self.spec);
        let (ends, observable_ends, summaries) = projected::mutant_summaries(
            &record,
            &spec.result,
            manifest.stop.is_some(),
            finished,
            |ends| {
                spec.reported_ends(
                    &manifest.end_renderer,
                    ends,
                    &spec.result.observable_left_out,
                )
            },
        )?;
        let words = if manifest.stop.is_none() {
            BTreeSet::from([EndWord::Final.as_str()])
        } else {
            summaries
                .iter()
                .map(|summary| match summary["halt"].as_str() {
                    Some("stop") => EndWord::Stopped.as_str(),
                    _ => EndWord::Final.as_str(),
                })
                .collect()
        };
        let acceptance = ends_acceptance_of(
            &summaries,
            "the mutant's run",
            "one answer against both is a question of inclusion, which compare does not decide",
            finished,
        )
        .ok_or("the mutant's run lists no end")?;
        Ok(Some(MutantSide {
            refused_everywhere: refused_everywhere(&summaries),
            ends,
            observable_ends,
            words,
            summaries,
            acceptance,
        }))
    }

    /// The standing of mutant `entry` on the answer `stated` (its canonical refusal
    /// `canonical`) of `implementation` under `view`, on the program whose results row is `row`.
    fn standing(
        &mut self,
        question: &Judging<'_>,
        entry: usize,
        view: &ViewSection,
        answer: (&Stated, Option<&Value>),
    ) -> Standing {
        let (stated, canonical) = answer;
        let side = match self.side(entry, question.row, question.finished) {
            Ok(Some(side)) => side,
            // A pruned cell: the mutant runs the baseline's own trace on the program, so its ends
            // are the specification's, and an answer whose view entry is `different` against
            // those differs from the mutant's as well. Judging the mutant's ends, as a
            // `--prune off` run records them, gives the same standing.
            Ok(None) if question.differs => return Standing::Differs,
            Ok(None) => return Standing::Unread(PRUNED.to_owned()),
            Err(reason) => return Standing::Unread(reason),
        };
        let definition = Definition::Ends {
            ends: side.ends.clone(),
            observable_ends: side.observable_ends.clone(),
            words: side.words.clone(),
            refused: side.refused_everywhere,
        };
        if Silence::of(
            question.incomplete,
            &definition,
            &side.summaries,
            &side.acceptance,
            stated,
            canonical,
        )
        .is_some()
        {
            return Standing::Unread(
                "a side ends at an end the flow declares incomplete: it gives no value to match"
                    .to_owned(),
            );
        }
        let refusal = match (&stated.end, canonical) {
            (
                StatedEnd::Rejected {
                    refused: Some(written),
                    ..
                },
                Some(canonical),
            ) if side.acceptance == Acceptance::Rejected => {
                match question.vocabulary.judge_refusal(&RefusalQuestion {
                    refused: written,
                    ends: &side.observable_ends,
                    not_compared: &self.spec.result.observable_left_out,
                }) {
                    Ok(judged) => Some((canonical.clone(), judged)),
                    Err(reason) => return Standing::Unread(reason),
                }
            }
            _ => None,
        };
        let one = ImplementationSection {
            views: vec![view.clone()],
            ..question.implementation.clone()
        };
        let judged = answered_rows(
            question.vocabulary,
            &one,
            stated,
            Some((&side.ends, &side.words)),
            question.not_compared,
            None,
            Some(&AcceptanceSide {
                definition: &side.acceptance,
                refused_everywhere: side.refused_everywhere,
                refusal_undecided: refused_everywhere_undecided(&side.summaries),
                refusal: refusal.as_ref(),
                silence: None,
            }),
        );
        match judged.as_deref() {
            Ok([row]) => match row["verdict"].as_str() {
                Some("equal") => Standing::Matches,
                Some("different") => Standing::Differs,
                verdict => Standing::Unread(format!(
                    "the view is `{}` against the mutant's end{}",
                    verdict.unwrap_or("unjudged"),
                    row["detail"]
                        .as_str()
                        .or_else(|| row["reason"].as_str())
                        .map(|why| format!(": {why}"))
                        .unwrap_or_default()
                )),
            },
            Ok(_) => Standing::Unread("the view was not judged against the mutant".to_owned()),
            Err(reason) => Standing::Unread(reason.to_owned()),
        }
    }

    /// The explanation of a difference of `question.implementation`'s answer under `view`.
    fn explain(
        &mut self,
        question: &Judging<'_>,
        view: &ViewSection,
        side: &claims::Side,
    ) -> Value {
        let explanation = if view.is_trace() {
            json!({"outcome": NOT_RECORDED})
        } else if let Some((stated, canonical)) = side {
            let standings = (0..self.entries.len())
                .map(|entry| {
                    let standing =
                        self.standing(question, entry, view, (stated, canonical.as_ref()));
                    (self.entries[entry].id.clone(), standing)
                })
                .collect::<Vec<_>>();
            let mut explanation = outcome(&standings);
            explanation["readings"] = json!(stated.readings);
            explanation
        } else {
            json!({"outcome": NO_ANSWER})
        };
        let name = match explanation["outcome"].as_str() {
            Some(EXPLAINED) => EXPLAINED,
            Some(UNEXPLAINED) => UNEXPLAINED,
            Some(OPEN) => OPEN,
            Some(NOT_RECORDED) => NOT_RECORDED,
            _ => NO_ANSWER,
        };
        *self.counts.entry(name).or_default() += 1;
        explanation
    }

    /// Explain one program's differences: each view entry of `rows` (the program's rows, one per
    /// implementation of `selected`) whose verdict is `different`, and each class without the
    /// specification of each of `checked` (the program's check rows) that does not hold.
    /// `answers` are the implementations' answers, in `selected`'s order.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn program(
        &mut self,
        vocabulary: &dyn Vocabulary,
        selected: &[&ImplementationSection],
        rows: &mut [Value],
        answers: &[claims::Side],
        checked: &mut [Value],
        row: &ProgramRow,
        not_compared: &[String],
        incomplete: &[&str],
        finished: bool,
    ) {
        for ((out, implementation), side) in rows.iter_mut().zip(selected).zip(answers) {
            let question = Judging {
                vocabulary,
                implementation,
                row,
                not_compared,
                incomplete,
                finished,
                differs: true,
            };
            let Some(entries) = out["views"].as_array_mut() else {
                continue;
            };
            for entry in entries {
                if entry["verdict"] != "different" {
                    continue;
                }
                let Some(view) = implementation
                    .views
                    .iter()
                    .find(|view| entry["view"] == view.name.as_str())
                else {
                    continue;
                };
                if snapshot_kind(self.manifest, view).is_some()
                    || metric_of(self.manifest, view).is_some()
                {
                    continue;
                }
                entry["explain"] = self.explain(&question, view, side);
            }
        }
        // The verdict of `implementation`'s view entry under `view` against the specification.
        let entry_differs = |rows: &[Value], implementation: &str, view: &str| {
            selected
                .iter()
                .zip(rows)
                .find(|(selected, _)| selected.name == implementation)
                .and_then(|(_, out)| out["views"].as_array())
                .into_iter()
                .flatten()
                .any(|entry| entry["view"] == view && entry["verdict"] == "different")
        };
        for check_row in checked {
            if !matches!(
                check_row["verdict"].as_str(),
                Some("does-not-hold" | "waived")
            ) {
                continue;
            }
            let projection = check_row["projection"]
                .as_str()
                .unwrap_or_default()
                .to_owned();
            // A `relation = "peers"` projection has no specification side and keeps no cells in
            // mutant end records, so leave it unexplained (`without-explain`).
            if self
                .manifest
                .projection(&projection)
                .is_some_and(|projection| projection.is_peers())
            {
                continue;
            }
            let classes = check_row["classes"].as_array().cloned().unwrap_or_default();
            let mut explained = Vec::new();
            for class in &classes {
                let subjects = class["subjects"].as_array().cloned().unwrap_or_default();
                if subjects
                    .iter()
                    .any(|subject| subject == crate::manifest::SPECIFICATION)
                {
                    continue;
                }
                // Equality is transitive on the row's common part, so the class's first subject
                // stands for it.
                let first = subjects.first().and_then(Value::as_str).unwrap_or_default();
                let found = selected
                    .iter()
                    .zip(answers)
                    .find(|(implementation, _)| implementation.name == first)
                    .and_then(|(implementation, side)| {
                        implementation
                            .views
                            .iter()
                            .find(|view| view.projection.as_deref() == Some(projection.as_str()))
                            .map(|view| (*implementation, view, side))
                    });
                let mut explanation = match found {
                    Some((implementation, view, side)) => self.explain(
                        &Judging {
                            vocabulary,
                            implementation,
                            row,
                            not_compared,
                            incomplete,
                            finished,
                            differs: entry_differs(rows, &implementation.name, &view.name),
                        },
                        view,
                        side,
                    ),
                    None => json!({"outcome": NO_ANSWER}),
                };
                explanation["subjects"] = json!(subjects);
                explained.push(explanation);
            }
            check_row["explain"] = json!(explained);
        }
    }

    /// The document's [`EXPLANATIONS`] member.
    pub(super) fn value(&self) -> Value {
        let count = |name| self.counts.get(name).copied().unwrap_or(0);
        json!({
            "mutations": self.lists,
            "mutation_count": self.entries.len(),
            "store": self.store.as_ref().err(),
            "records_read": self.records_read,
            "summary": {
                EXPLAINED: count(EXPLAINED),
                UNEXPLAINED: count(UNEXPLAINED),
                OPEN: count(OPEN),
                NOT_RECORDED: count(NOT_RECORDED),
                NO_ANSWER: count(NO_ANSWER),
            },
        })
    }
}

/// What every mutant of one difference is judged against.
struct Judging<'q> {
    vocabulary: &'q dyn Vocabulary,
    implementation: &'q ImplementationSection,
    row: &'q ProgramRow,
    not_compared: &'q [String],
    incomplete: &'q [&'q str],
    finished: bool,
    /// Whether the answer's view entry is `different` against the specification on the program,
    /// which settles a pruned mutant's standing ([`Explainer::standing`]).
    differs: bool,
}

/// The text line of an entry's explanation, `None` where it has none.
#[must_use]
pub fn text(explanation: &Value) -> Option<String> {
    let outcome = explanation["outcome"].as_str()?;
    let ids = |member: &str| {
        explanation[member]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(|value| value.as_str().or_else(|| value["mutation"].as_str()))
            .collect::<Vec<_>>()
            .join(", ")
    };
    Some(match outcome {
        EXPLAINED => format!("explained by: {}", ids("matching")),
        OPEN => format!(
            "open: no mutant read matches; {} not read ({})",
            explanation["unread"].as_array().map_or(0, Vec::len),
            ids("unread")
        ),
        other => other.to_owned(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn standings(of: &[(&str, Standing)]) -> Vec<(String, Standing)> {
        of.iter()
            .map(|(id, standing)| ((*id).to_owned(), standing.clone()))
            .collect()
    }

    #[test]
    fn a_difference_is_unexplained_only_where_every_mutant_was_read() {
        let unread = || Standing::Unread("no ends record".to_owned());
        let explained = outcome(&standings(&[
            ("a", Standing::Differs),
            ("b", Standing::Matches),
            ("c", unread()),
        ]));
        assert_eq!(explained["outcome"], EXPLAINED);
        assert_eq!(explained["matching"], json!(["b"]));
        assert_eq!(explained["unread"][0]["mutation"], "c");
        let open = outcome(&standings(&[("a", Standing::Differs), ("c", unread())]));
        assert_eq!(open["outcome"], OPEN, "{open:#}");
        let unexplained = outcome(&standings(&[
            ("a", Standing::Differs),
            ("b", Standing::Differs),
        ]));
        assert_eq!(unexplained["outcome"], UNEXPLAINED);
        assert_eq!(
            outcome(&[])["outcome"],
            UNEXPLAINED,
            "an empty list decides every mutant"
        );
        assert_eq!(
            text(&explained).as_deref(),
            Some("explained by: b"),
            "{explained:#}"
        );
        assert_eq!(
            text(&open).as_deref(),
            Some("open: no mutant read matches; 1 not read (c)")
        );
        assert_eq!(text(&unexplained).as_deref(), Some("unexplained"));
    }
}
