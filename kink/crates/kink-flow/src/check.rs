//! The resolve-only check of a mutation list (`kink-flow check FLOW.toml --mutations LIST`): every
//! mutation is resolved against the current specification, exactly as `run` resolves it, and no
//! program runs. It is the compile step of an author's loop: each mutation is shown as the rules
//! it edits (before and after, label, file and lines), refused with its reason and next step when
//! it does not resolve, and warned about when it resolves but is likely to mislead.
//!
//! Refusals are resolution's ([`InvalidReason`]): a stale anchor (`unknown-label`,
//! `find-not-found`, `source-changed`, ...), overlapping edits, a sentence that is not a rule, an
//! edit that changes nothing (`no-change`), and the others of the reason table. A refused
//! mutation is one `run` gives the status `invalid-mutation`.
//!
//! The check compiles no mutant, so `ok` means that the mutation resolves, not that `run` will
//! judge it: a mutant that kink does not compile (an unbound variable in the replacement, say) or
//! whose equations may have no model (`inconsistent-mutant`, a pair shown to differ, or
//! `consistency-open`, a pair the check could not decide), or that declares a plain symbol no
//! written sentence states to have one value (`plain-one-value`), is found only by `run`, as the
//! status `not-admitted`.
//!
//! Warnings change no status:
//! - `line-anchor`: an edit addressed by `line`, and `text-anchor`: one addressed by `find` alone.
//!   Neither anchor names the rule, so an edit of the specification can move the mutation onto
//!   another rule that happens to hold the same text at that place; the next step names the
//!   rule's label when it has one (the rule the edit alone is addressed to, also when its
//!   mutation is refused for another reason).
//! - `no-coverage-signal`: an edited rule k-rust's coverage cannot record, so no program can be
//!   shown to match it.
//! - `unmatched-rule`: an edited rule no comparable program matched (k-rust `matched`: began to
//!   decide a matched instance's condition) in the cached results, so no program exercises it.
//!   Which programs witness the mutant's edit is read from the compiled mutant (`run`'s program
//!   order), and `check` compiles none: a program can still witness it through what else the
//!   edit changes, such as a widened left-hand side or a claim it withdraws.
//! - `unapplied-rule`: an edited rule some comparable program matched but none applied (k-rust
//!   `applied`: built a candidate of it, defined or rolled back), so every program that matches
//!   it refutes its `requires`. An edit of only the rule's right-hand side or `ensures` keeps its
//!   left-hand side, condition and attributes, so each program's run of the mutant refutes the
//!   edited rule where its baseline run refuted the rule, and no program of the corpus can kill
//!   the edit except through a claim it withdraws or another rule the mutation edits. The
//!   warning is about the edited rule, not the edit, which `check` does not compile: an edit of
//!   the `requires` or the left-hand side can still be killed by a program that matches the
//!   rule, since the edited guard, or the old guard under the edited bindings, can hold where
//!   the old one was refuted. An attribute edit or a deletion keeps the guard wherever the rule
//!   stays, and a rule whose guard is refuted takes no step and blocks no lower priority group
//!   wherever it is placed, so no program's run of the mutant differs at a state where it
//!   matched the rule: such an edit shows only at a state where the rule was a candidate whose
//!   condition the run did not decide (k-rust `offered`, which kink does not collect), such as
//!   one where a higher priority group took the step a raised priority now gives the rule.
//! - `stop-hides-edit`: an edited rule that `[stop]` stops before, where some program's count is
//!   one. Such a program's run ends at the state from which the rule's step is the one successor,
//!   before the step, so the rule's right-hand side and `ensures` build nothing any end holds:
//!   an edit of only those survives on that program whatever it changes. With a count `N` above
//!   1 the run takes the rule's first `N - 1` steps, and an edit of the rule's left-hand side,
//!   `requires` or attributes changes where the stops are, so either can still be killed. Like
//!   `unapplied-rule`, the warning is about the edited rule, since `check` compiles no mutant to
//!   tell which part an edit changes; the run document repeats it on a survivor
//!   (`stop_hides_edit`). Under a stop condition (`[stop] when`) a path takes the rule's step at
//!   every arrival where the condition fails, so the count alone does not say whether a step is
//!   taken: the warning is given for such a rule exactly when the coverage decides (as for
//!   `unmatched-rule`) and no comparable program's run took its step (k-rust `committed`, the
//!   record's `fired_sentences`), which is the case where every arrival of every path was an event
//!   and the path ended at the first.
//! - `stop-rule-deleted`: the mutation deletes a rule `[stop]` names. A deleted rule takes its
//!   label with it, so the stop names no rule of the mutant, and `run` reports the mutant
//!   `not-admitted` (`stop-unresolved`) instead of judging it; the edit's other changes are never
//!   observed. Given in place of `stop-hides-edit` for that rule.
//! - `point-rule-deleted`: the mutation deletes a rule a point class of `[observe]` names. The
//!   class then has no rule on the mutant, so `run` reports it `not-admitted`
//!   (`point-unresolved`) instead of judging it: no kill may rest on an edit of a label. A
//!   point rule's right-hand side needs no such warning: its step is taken, so an edit of it is
//!   visible.
//!
//! The two coverage warnings, `unmatched-rule` and `unapplied-rule`, are given only when every
//! program has a current result record and every comparable program's coverage is complete;
//! otherwise the document's `coverage` says why there is no such warning. A program whose result
//! is never cached (a timeout, an error, an `unknown` the host caused, or every program where the
//! result cache is off, `results::result_store`) has no record, so while the corpus holds one
//! neither warning is given: which programs are comparable is then a fact of the host's run, not
//! of the cached results.
//!
//! [`check_mutations`] returns the typed result, so that a front end can add findings of its own
//! before the document is rendered: a finding with `refusal: true` refuses its mutation as a
//! resolution failure does. The whole command is
//! [`crate::cli::check_corpus_mutations`] (admission, coverage and this check, as data) followed
//! by [`crate::cli::check_mutations_document`] (the document and the exit status), so a front
//! end adds its findings between the two and renders the document `kink-flow check` renders. The KRS front end adds there what only it
//! can judge (edits of nodes KRS generated, overlap by KRS's rules, claim helpers); kink-flow
//! itself knows only K.

use crate::{
    admit::{AdmittedSpec, FlowAdmission, InputSession, ProgramAdmission},
    cli::{CommandSpelling, Verb},
    digest::execution_digest,
    manifest::{FlowManifest, ManifestFile, Membership, ProjectionSection},
    mutation::{
        EditedKind, InvalidMutation, Mutation, MutationList, ResolvedMutation, addressed_item,
        resolve,
    },
    report::rules_value,
    results::{ResultClass, cache_directory, current_record, no_coverage_signal, result_store},
    snapshot,
};
use kink_corpus::LoadedSource;
use kink_patch::SentenceRef;
use serde_json::{Map, Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Path, PathBuf},
};

/// One finding of the check about a mutation: a warning, or a refusal a front end adds.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Finding {
    /// Whether the finding refuses the mutation (a front end's check); kink-flow's own findings
    /// are warnings, and its refusals are the resolution's.
    pub refusal: bool,
    /// A kebab-case name (`line-anchor`, `unmatched-rule`, ...).
    pub reason: String,
    /// The index of the edit the finding is about, when one is.
    pub edit: Option<usize>,
    /// The baseline sentence the finding is about, when one is.
    pub at: Option<SentenceRef>,
    pub detail: String,
    /// What the author does next.
    pub next: Option<String>,
}

impl Finding {
    /// A warning.
    pub fn warning(
        reason: &str,
        edit: Option<usize>,
        at: Option<SentenceRef>,
        detail: String,
        next: Option<String>,
    ) -> Self {
        Self {
            refusal: false,
            reason: reason.to_owned(),
            edit,
            at,
            detail,
            next,
        }
    }

    /// A refusal: a front end's check that refuses the mutation, as a resolution failure does.
    pub fn refused(
        reason: &str,
        edit: Option<usize>,
        at: Option<SentenceRef>,
        detail: String,
        next: Option<String>,
    ) -> Self {
        Self {
            refusal: true,
            ..Self::warning(reason, edit, at, detail, next)
        }
    }

    fn value(&self) -> Value {
        json!({
            "reason": self.reason,
            "edit": self.edit,
            "rule": self.at.as_ref().map(|at| json!({"module": at.module, "index": at.index})),
            "detail": self.detail,
            "next": self.next,
        })
    }
}

/// The check of one mutation.
#[derive(Clone, Debug)]
pub struct MutationCheckRow {
    pub id: String,
    pub misunderstanding: String,
    /// The resolution `run` would compute.
    pub resolution: Result<ResolvedMutation, InvalidMutation>,
    /// kink-flow's warnings, then those a front end adds.
    pub findings: Vec<Finding>,
    /// A front end's own keys of the row (the krs front end's `krs`), rendered after kink-flow's
    /// keys; a key kink-flow's row already has is not rendered. Empty for kink-flow.
    pub extra: Map<String, Value>,
    /// The row's `generated` member, for a row a generated grammar set expands into
    /// ([`crate::grammar_set`]); `None` for a written mutation, whose row has no such member.
    pub generated: Option<Value>,
}

impl MutationCheckRow {
    /// Whether the mutation is refused: it does not resolve, or a finding refuses it.
    pub fn refused(&self) -> bool {
        self.resolution.is_err() || self.findings.iter().any(|finding| finding.refusal)
    }

    /// The row of the check document: `{id, misunderstanding, outcome, digest, rules, refusals,
    /// warnings}`, then the keys of [`Self::extra`]. `outcome` is `ok`, `refused`, or `error` for a
    /// resolution the host refused (`host-stack-refused`, not a fault of the mutation); `rules` is
    /// null when the mutation does not resolve; each refusal and warning is `{reason, edit, rule,
    /// detail, next}`.
    pub fn value(&self) -> Value {
        let mut refusals = Vec::new();
        let (outcome, digest, rules) = match &self.resolution {
            Ok(resolved) => (
                "ok",
                json!(resolved.digest.to_string()),
                rules_value(&resolved.rules),
            ),
            Err(invalid) => {
                refusals.push(json!({
                    "reason": invalid.reason.as_str(),
                    "edit": invalid.edit,
                    "rule": null,
                    "detail": invalid.detail,
                    "next": invalid.reason.next_step(),
                }));
                (
                    if invalid.reason.status() == "error" {
                        "error"
                    } else {
                        "refused"
                    },
                    Value::Null,
                    Value::Null,
                )
            }
        };
        refusals.extend(
            self.findings
                .iter()
                .filter(|finding| finding.refusal)
                .map(Finding::value),
        );
        let outcome = if outcome == "ok" && !refusals.is_empty() {
            "refused"
        } else {
            outcome
        };
        let mut row = json!({
            "id": self.id,
            "misunderstanding": self.misunderstanding,
            "outcome": outcome,
            "digest": digest,
            "rules": rules,
            "refusals": refusals,
            "warnings": self
                .findings
                .iter()
                .filter(|finding| !finding.refusal)
                .map(Finding::value)
                .collect::<Vec<_>>(),
        });
        if let Value::Object(row) = &mut row {
            if let Some(generated) = &self.generated {
                row.insert("generated".into(), generated.clone());
            }
            for (key, value) in &self.extra {
                if !row.contains_key(key) {
                    row.insert(key.clone(), value.clone());
                }
            }
        }
        row
    }
}

/// The check of a whole mutation list, in list order: the written mutations, then the rows each
/// generated grammar set expands into.
#[derive(Clone, Debug)]
pub struct MutationCheck {
    pub rows: Vec<MutationCheckRow>,
    /// The check document's `grammar_sets`: one entry per generated grammar set of the list
    /// ([`crate::grammar_set::Expansion::summary`]); empty, and the member absent, for a list
    /// with none.
    pub grammar_sets: Vec<Value>,
}

impl MutationCheck {
    /// Whether some mutation is refused.
    pub fn refused(&self) -> bool {
        self.rows.iter().any(MutationCheckRow::refused)
    }

    /// The check document's `mutations`.
    pub fn value(&self) -> Value {
        Value::Array(self.rows.iter().map(MutationCheckRow::value).collect())
    }
}

/// Which rules the corpus's cached results show programs witness, read without running
/// anything ([`corpus_coverage`]).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct CorpusCoverage {
    /// Why the result cache is off (`results::result_store`), when it is: no program then has a
    /// record.
    pub cache_off: Option<&'static str>,
    /// The programs that run with no current result record: never run under this specification
    /// and build, refused before a record could be made, or with a result that is never cached
    /// (a timeout, an error, an `unknown` the host caused), which every command computes again.
    /// A program whose entry states that it is rejected before it runs is never among them: it
    /// runs nothing, whether admission meets the statement or not, so it has no record to wait
    /// for and witnesses no rule.
    pub without_record: Vec<String>,
    /// The comparable programs whose recorded coverage is incomplete (their run stopped before
    /// it explored everything, so it may use rules it does not list).
    pub incomplete: Vec<String>,
    /// The rules some comparable program matched (k-rust `matched`).
    pub matched: BTreeSet<SentenceRef>,
    /// The rules some comparable program applied (k-rust `applied`), a subset of `matched`.
    pub applied: BTreeSet<SentenceRef>,
    /// The rules some comparable program fired (k-rust `committed` for a rewrite rule: some path
    /// of its run took the rule's step), a subset of `applied`.
    pub fired: BTreeSet<SentenceRef>,
    /// The rules k-rust's coverage cannot record, with the reason.
    pub no_signal: BTreeMap<SentenceRef, &'static str>,
}

impl CorpusCoverage {
    /// Whether the coverage decides that a rule is unmatched: every program that runs has a
    /// current record and every comparable program's coverage is complete.
    pub fn decides(&self) -> bool {
        self.without_record.is_empty() && self.incomplete.is_empty()
    }

    /// The check document's `coverage`: `{decides, without_record, incomplete, detail}`, its
    /// next step spelled by `spelling`.
    pub fn value(&self, spelling: &dyn CommandSpelling) -> Value {
        let detail = if self.decides() {
            Value::Null
        } else if let Some(reason) = self.cache_off {
            json!(format!(
                "no unmatched-rule or unapplied-rule warning is given: it needs a current result \
                 record of every program that runs, and {reason}"
            ))
        } else {
            json!(format!(
                "no unmatched-rule or unapplied-rule warning is given: it needs a current result \
                 record of every program that runs (every program but those whose entry states \
                 that they are rejected before they run) and complete coverage of every \
                 comparable program. A \
                 program without a record has not run under this specification (run `{}`), or its result is never \
                 cached (a timeout, an error, or an unknown the host caused; its row in `coverage` \
                 says `not_cached`): bound baselines by work with [budget] baseline_max_work (states) \
                 or baseline_max_polls (polls, the work inside a step included), so that a run \
                 that does not finish is a cached unknown, and fix an error",
                spelling.command(Verb::Coverage)
            ))
        };
        json!({
            "decides": self.decides(),
            "without_record": self.without_record,
            "incomplete": self.incomplete,
            "detail": detail,
        })
    }
}

/// The admission of `manifest` (`crate::admit::admit`) with each case's expectation checked
/// against its current result record in the cache directory `cache` (default `.kink-flow/` next
/// to `FLOW.toml`), read without running a program or writing anything ([`expect_recorded`]).
pub fn admit_checked(manifest: &FlowManifest, cache: Option<&Path>) -> FlowAdmission {
    let cache_dir = cache_directory(manifest, cache);
    let mut admission_mismatches = Vec::new();
    let (record, admitted) = crate::admit::admit_spec_cached(
        manifest,
        Some(crate::admit::AdmissionCache {
            cache: &cache_dir,
            read_only: true,
            verify: false,
        }),
        crate::memo::MemoUse::On,
        &mut admission_mismatches,
    );
    let Some((spec, mut inputs)) = admitted else {
        return FlowAdmission {
            record,
            spec: None,
            programs: Vec::new(),
            stop: manifest.stop_value(),
            observe: manifest.observe_value(),
            projections: manifest.projections_value(),
            with: None,
            definition_metrics: None,
        };
    };
    let (programs, definition_metrics) = {
        let mut session = inputs.session(&spec);
        let mut programs = manifest
            .programs
            .iter()
            .map(|program| session.admit(program))
            .collect::<Vec<_>>();
        let cache = cache_directory(manifest, cache);
        expect_recorded(&spec, manifest, &session, &cache, &mut programs);
        let metrics = definition_metrics(&spec, manifest, &session, &cache, &programs);
        (programs, metrics)
    };
    FlowAdmission {
        record,
        spec: Some(spec),
        programs,
        stop: manifest.stop_value(),
        observe: manifest.observe_value(),
        projections: manifest.projections_value(),
        with: None,
        definition_metrics,
    }
}

/// The check document's `implementations`, `None` where the flow declares none: per declared
/// `[[implementation]]`, in the order written, `{implementation, outcome, stage, reason,
/// detail}`, `outcome` `ok` where its front end can compare it, else `refused` with the stage,
/// reason and detail `compare` refuses it with ([`crate::compare::front_end_compares`], the one
/// rule both apply; stage `implementation`). An implementation is a promise of `compare` verdicts,
/// and `check` asks whether the verdicts the corpus promises are possible, so it reports one
/// `compare` cannot give as a question that cannot be asked (exit 2,
/// [`implementations_status`]). It concerns `compare` and `accept` alone: `run`, `coverage` and
/// `admit` read no implementation, so the specification is still admitted, the programs parsed
/// and the mutations resolved as without it.
#[must_use]
pub fn implementations_checked(
    manifest: &FlowManifest,
    vocabulary: Option<&dyn crate::compare::Vocabulary>,
) -> Option<Value> {
    if manifest.implementations.is_empty() {
        return None;
    }
    Some(Value::Array(
        manifest
            .implementations
            .iter()
            .map(|implementation| {
                match crate::compare::front_end_compares(manifest, implementation, vocabulary) {
                    Ok(()) => json!({
                        "implementation": implementation.name,
                        "outcome": "ok",
                        "stage": null,
                        "reason": null,
                        "detail": null,
                    }),
                    Err(refusal) => json!({
                        "implementation": implementation.name,
                        "outcome": "refused",
                        "stage": "implementation",
                        "reason": refusal.reason,
                        "detail": refusal.detail,
                    }),
                }
            })
            .collect(),
    ))
}

/// The check document's `checks`, `None` where the flow declares none: per declared `[[check]]`,
/// in the order written, `{check, outcome, stage, reason, detail}`, `outcome` `ok` where the front
/// end can compare its subjects with each other, else `refused` with the stage, reason and detail
/// `compare` refuses it with ([`crate::compare::checks_compare`], the one rule both apply; stage
/// `check`). A check is a promise of `compare` determinations, so one `compare` cannot give is a
/// question that cannot be asked (exit 2, [`implementations_status`], which reads entries of
/// either list alike).
#[must_use]
pub fn checks_checked(
    manifest: &FlowManifest,
    vocabulary: Option<&dyn crate::compare::Vocabulary>,
) -> Option<Value> {
    if manifest.checks.is_empty() {
        return None;
    }
    Some(Value::Array(
        manifest
            .checks
            .iter()
            .map(
                |check| match crate::compare::checks_compare(manifest, [check], vocabulary) {
                    Ok(()) => json!({
                        "check": check.name,
                        "outcome": "ok",
                        "stage": null,
                        "reason": null,
                        "detail": null,
                    }),
                    Err(refusal) => json!({
                        "check": check.name,
                        "outcome": "refused",
                        "stage": "check",
                        "reason": refusal.reason,
                        "detail": refusal.detail,
                    }),
                },
            )
            .collect(),
    ))
}

/// The status the check document's `implementations` adds: [`crate::cli::EXIT_UNASKED`] where
/// one is refused (`compare` could not be asked about it), else [`crate::cli::EXIT_YES`].
#[must_use]
pub fn implementations_status(entries: Option<&Value>) -> u8 {
    if entries
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .any(|entry| entry["outcome"] == "refused")
    {
        crate::cli::EXIT_UNASKED
    } else {
        crate::cli::EXIT_YES
    }
}

/// The reason of a definition metric's row whose case has no current result record.
pub const NO_RECORD_REASON: &str = "no-record";
/// The reason of a definition metric's row whose case's record decides no count.
pub const VALUE_UNDECIDED_REASON: &str = "value-undecided";
/// The reason of a definition metric's row whose case is rejected before it runs, as its entry
/// states: it has no run to count, as `compare` leaves a view of such a case
/// (`rejected-before-run`).
pub const REJECTED_BEFORE_RUN_REASON: &str = "rejected-before-run";

/// The rows of each definition-sourced metric projection of `manifest` (`source =
/// "definition"`, in declared order), `None` where it declares none: each case of the
/// projection's domain judged against the baseline a user accepted for it
/// (`snapshots/<projection>/<case id>.json`, `{metric, value}`), its value read from the case's
/// current result record in `cache` without running anything, as expectations are read
/// ([`expect_recorded`]; `crate::metric::definition_value`).
///
/// Each row is `compare`'s metric view row for the case, with its `status`: `improved`,
/// `regressed` or `stayed` in the projection's direction (`crate::metric::judge`, `exceeded`
/// where the projection has `max_regression`), 0, or 1 for a regression beyond it; `pending`
/// where no baseline is accepted, 3; or `not-compared` with `snapshot-unreadable` (the file is no
/// baseline of the count), 2, `value-undecided` (the record decides no count: no end, several
/// paths, an open channel), 3, as `compare` gives a view whose baseline has no end or several
/// paths, `no-record` (no current record: `compare` would run the baseline, `check` runs nothing,
/// so there is no answer), 3, a refused case, 2, as `compare` refuses one, or
/// `rejected-before-run` (a case its entry states is rejected before it runs), 0. Each entry is
/// `{projection, count, direction, max_regression, cases, counts}`; only an entry with
/// `max_regression` decides `check`'s status ([`definition_metric_status`]), as only such a
/// projection's view may be `required` in `compare`.
pub fn definition_metrics(
    spec: &AdmittedSpec,
    manifest: &FlowManifest,
    inputs: &InputSession<'_>,
    cache: &Path,
    programs: &[ProgramAdmission],
) -> Option<Value> {
    let projections = manifest
        .projections
        .iter()
        .filter(|projection| projection.is_definition_metric())
        .collect::<Vec<_>>();
    if projections.is_empty() {
        return None;
    }
    let execution = execution_digest(manifest, spec);
    let records = manifest
        .programs
        .iter()
        .zip(programs)
        .map(|(program, admission)| match &admission.outcome {
            Err(_) if admission.rejected.is_some() => Err(NoValue {
                reason: REJECTED_BEFORE_RUN_REASON,
                detail: "the case's entry states that the definition rejects it before it runs, \
                         so it has no run to count"
                    .to_owned(),
                status: crate::cli::EXIT_YES,
            }),
            Err(_) => Err(NoValue {
                reason: NO_RECORD_REASON,
                detail: "the case is refused, so it has no baseline run".to_owned(),
                status: crate::cli::EXIT_UNASKED,
            }),
            Ok(_) => inputs
                .admitted_inputs(program)
                .ok()
                .and_then(|case| current_record(manifest, execution, program, &case, cache))
                .ok_or_else(|| NoValue {
                    reason: NO_RECORD_REASON,
                    detail: METRIC_NO_RECORD.to_owned(),
                    status: crate::cli::EXIT_UNANSWERED,
                }),
        })
        .collect::<Vec<_>>();
    Some(Value::Array(
        projections
            .into_iter()
            .map(|projection| {
                let cases = manifest
                    .programs
                    .iter()
                    .zip(&records)
                    .filter_map(|(program, record)| match projection.membership(program) {
                        Membership::Held => Some(definition_metric_row(
                            manifest,
                            projection,
                            &program.id,
                            record.as_ref(),
                        )),
                        Membership::Outside => None,
                        // `check` runs nothing, and a behavioral domain's membership rests on the
                        // patterns' answers (`crate::domain`), which it does not ask.
                        Membership::Undecided { .. } => Some(definition_metric_row(
                            manifest,
                            projection,
                            &program.id,
                            Err(&NoValue {
                                reason: crate::compare::DOMAIN_UNDECIDED_REASON,
                                detail: CHECK_ASKS_NO_PATTERN.to_owned(),
                                status: crate::cli::EXIT_UNANSWERED,
                            }),
                        )),
                    })
                    .collect::<Vec<_>>();
                definition_metric_entry(projection, cases)
            })
            .collect(),
    ))
}

/// Why a definition metric's case has no record to read its value from, with the row's reason
/// and status.
struct NoValue {
    reason: &'static str,
    detail: String,
    status: u8,
}

/// Why a definition metric's case of a domain that names patterns (`hits`, `excludes_hit`) is
/// not judged by `check`: membership rests on the patterns' answers on the case's baseline
/// (`crate::domain`), and `check` runs nothing.
const CHECK_ASKS_NO_PATTERN: &str = "the projection's domain names patterns, and `check` runs \
     nothing, so it does not decide whether the domain holds the case: `compare` and `accept` \
     decide it";

/// Why a definition metric's case has no value to judge: no current record.
const METRIC_NO_RECORD: &str = "the case has no current result record to read its count from: it \
     has not run under this specification and build (run `coverage`, or `accept`), or its result \
     is never cached (a timeout, an error, or an unknown the host caused)";

/// The entry of `projection` with its `cases` rows and their counts per verdict.
fn definition_metric_entry(projection: &ProjectionSection, cases: Vec<Value>) -> Value {
    let count = |verdict: &str| {
        cases
            .iter()
            .filter(|case| case["verdict"] == verdict)
            .count()
    };
    let metric = projection.metric.as_ref();
    json!({
        "projection": projection.name,
        "count": projection.definition_count().map(crate::manifest::Count::value),
        "direction": metric.map(|metric| metric.direction.as_str()),
        "max_regression": metric
            .and_then(|metric| metric.max_regression)
            .map(crate::manifest::MaxRegression::value),
        "counts": {
            "improved": count("improved"),
            "regressed": count("regressed"),
            "stayed": count("stayed"),
            "pending": count("pending"),
            "not_compared": count("not-compared"),
            "exceeded": cases
                .iter()
                .filter(|case| case["metric"]["exceeded"] == true)
                .count(),
        },
        "cases": cases,
    })
}

/// The row of `case` under the definition metric `projection`, its record `record` (or why it
/// has none): module documentation of [`definition_metrics`].
fn definition_metric_row(
    manifest: &FlowManifest,
    projection: &ProjectionSection,
    case: &str,
    record: Result<&Value, &NoValue>,
) -> Value {
    let mut row = json!({
        "case": case,
        "snapshot": snapshot::relative(&projection.name, case),
        "verdict": "not-compared",
        "reason": null,
        "detail": null,
        "status": crate::cli::EXIT_UNASKED,
        "metric": null,
    });
    let (Some(metric), Some(count)) = (&projection.metric, projection.definition_count()) else {
        return row;
    };
    let value = match record {
        Err(none) => {
            row["reason"] = json!(none.reason);
            row["detail"] = json!(none.detail);
            row["status"] = json!(none.status);
            return row;
        }
        Ok(record) => match crate::metric::definition_value(count, record) {
            Ok(value) => value,
            Err(why) => {
                row["reason"] = json!(VALUE_UNDECIDED_REASON);
                row["detail"] = json!(why);
                row["status"] = json!(crate::cli::EXIT_UNANSWERED);
                return row;
            }
        },
    };
    row["metric"] = json!({
        "value": value,
        "baseline": null,
        "change": null,
        "exceeded": null,
    });
    match snapshot::read(&snapshot::path(&manifest.directory, &projection.name, case)) {
        snapshot::Reference::Missing => {
            row["verdict"] = json!("pending");
            row["status"] = json!(crate::cli::EXIT_UNANSWERED);
        }
        snapshot::Reference::Unreadable(why) => {
            row["reason"] = json!("snapshot-unreadable");
            row["detail"] = json!(format!("the baseline file {why}"));
        }
        snapshot::Reference::Value(accepted) => {
            match crate::metric::baseline_of(&accepted, &metric.name) {
                Ok(baseline) => {
                    let judged = crate::metric::judge(metric, value, baseline);
                    row["verdict"] = json!(judged.verdict);
                    row["metric"]["baseline"] = json!(baseline);
                    row["metric"]["change"] = json!(judged.change);
                    row["metric"]["exceeded"] = json!(judged.exceeded);
                    row["status"] = json!(if judged.exceeded == Some(true) {
                        crate::cli::EXIT_NO
                    } else {
                        crate::cli::EXIT_YES
                    });
                }
                Err(why) => {
                    row["reason"] = json!("snapshot-unreadable");
                    row["detail"] = json!(format!("the baseline file: {why}"));
                }
            }
        }
    }
    row
}

/// The status the definition metric rows of `entries` (the check document's
/// `definition_metrics`) add to `check`'s: the join of the rows' statuses
/// (`crate::cli::exit_join`) of every projection with `max_regression`, the gate that makes a
/// metric decide a status (in `compare`, only such a projection's view may be `required`); 0 where
/// there is none.
#[must_use]
pub fn definition_metric_status(entries: Option<&Value>) -> u8 {
    entries
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .filter(|entry| !entry["max_regression"].is_null())
        .flat_map(|entry| entry["cases"].as_array().into_iter().flatten())
        .map(|case| {
            case["status"]
                .as_u64()
                .and_then(|status| u8::try_from(status).ok())
                .unwrap_or(crate::cli::EXIT_UNASKED)
        })
        .fold(crate::cli::EXIT_YES, crate::cli::exit_join)
}

/// Why the check document has no baseline to check a case's expectation against.
const NO_RECORD: &str = "the case has no current result record to check the expectation \
     against: it has not run under this specification and build (run `coverage`), or its result is \
     never cached (a timeout, an error, or an unknown the host caused)";

/// Each admission of `programs` (one per manifest program, in order) whose program has an
/// expectation its flow checks (`expect`, or one scoped to the flow's definition), with it
/// checked against the program's current result record in the cache directory `cache`, read
/// without running anything (`crate::expect`): inconclusive for a refused program and for one
/// without a record.
pub fn expect_recorded(
    spec: &AdmittedSpec,
    manifest: &FlowManifest,
    inputs: &InputSession<'_>,
    cache: &Path,
    programs: &mut [ProgramAdmission],
) {
    // A program has an expectation its flow checks when it has `expect` or one scoped to the
    // flow's definition (`crate::expect::expectations`).
    if manifest
        .programs
        .iter()
        .all(|program| crate::expect::expectations(program).is_empty())
    {
        return;
    }
    let execution = execution_digest(manifest, spec);
    for (program, admission) in manifest.programs.iter().zip(programs) {
        if crate::expect::expectations(program).is_empty() {
            continue;
        }
        let record = match &admission.outcome {
            Err(_) => None,
            Ok(_) => inputs
                .admitted_inputs(program)
                .ok()
                .and_then(|case| current_record(manifest, execution, program, &case, cache)),
        };
        let baseline = match (&admission.outcome, &record) {
            (Err(_), _) => Err("the case is refused, so it has no baseline run"),
            (Ok(_), None) => Err(NO_RECORD),
            (Ok(_), Some(record)) => Ok(crate::expect::Baseline::of_record(record)),
        };
        admission.expectation = inputs.expectation(program, baseline, manifest.stop.as_ref());
    }
}

/// Another flow a `check` names (`check FLOW.toml FLOW.toml...`): a manifest decoded without binding its specification, so nothing
/// of its definition is built, read for its definition name and the cases it reads.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GivenFlow {
    /// The manifest's path as the command line gives it.
    pub path: PathBuf,
    /// What `check` reads of it, or why it is refused (it does not decode, or it reads its cases
    /// from another tree than the checked flow's corpus root).
    pub read: Result<GivenDefinition, String>,
}

/// What `check` reads of another flow it names.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GivenDefinition {
    /// Its definition name ([`crate::manifest::SpecDecl::expect_scope`]).
    pub definition: String,
    /// The id of every case of a case document it reads (ids are paths relative to the corpus
    /// root, so they name the same cases in every flow on the root).
    pub cases: BTreeSet<String>,
}

/// The other flows a `check` names, in the order given.
///
/// Which flows read a corpus root is known to no flow: a flow names its root by a relative path
/// from its own directory, which may climb above it, so a flow anywhere can name the root, and no
/// directory scan finds every one. The command line states the flows instead, and what `check`
/// says from them is a statement about the flows given.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FlowsGiven {
    pub flows: Vec<GivenFlow>,
}

impl FlowsGiven {
    /// Read each manifest of `paths` without binding it, refusing one that does not decode or
    /// whose cases are read from another directory than `manifest`'s (both resolved, links
    /// followed).
    #[must_use]
    pub fn read(manifest: &FlowManifest, paths: &[PathBuf]) -> Self {
        let own = manifest.case_root();
        let own_directory = own.canonical().map(|root| root.directory);
        let flows = paths
            .iter()
            .map(|path| {
                let read = ManifestFile::read(path)
                    .map_err(|error| format!("the manifest does not decode: {error}"))
                    .and_then(|file| {
                        let theirs = file.case_root();
                        let own_directory = own_directory.as_ref().map_err(|error| {
                            format!("{} of this flow cannot be resolved: {error}", own.name)
                        })?;
                        let same = theirs
                            .canonical()
                            .is_ok_and(|root| &root.directory == own_directory);
                        if !same {
                            return Err(format!(
                                "it reads its cases from {} of its manifest, which is not {} of \
                                 this flow: the flows a check names read one corpus root",
                                theirs.name, own.name
                            ));
                        }
                        Ok(GivenDefinition {
                            definition: file.spec.expect_scope().to_owned(),
                            cases: file
                                .programs
                                .iter()
                                .filter(|program| program.case.is_some())
                                .map(|program| program.id.clone())
                                .collect(),
                        })
                    });
                GivenFlow {
                    path: path.clone(),
                    read,
                }
            })
            .collect();
        Self { flows }
    }

    /// Whether some flow given is refused.
    #[must_use]
    pub fn refused(&self) -> bool {
        self.flows.iter().any(|flow| flow.read.is_err())
    }

    /// The check document's `with`: one entry per flow given, `{flow, outcome, definition,
    /// detail}`, `outcome` `ok` (with its definition name) or `refused` (with why).
    #[must_use]
    pub fn value(&self) -> Value {
        Value::Array(
            self.flows
                .iter()
                .map(|flow| match &flow.read {
                    Ok(given) => json!({
                        "flow": flow.path.display().to_string(),
                        "outcome": "ok",
                        "definition": given.definition,
                        "detail": null,
                    }),
                    Err(detail) => json!({
                        "flow": flow.path.display().to_string(),
                        "outcome": "refused",
                        "definition": null,
                        "detail": detail,
                    }),
                })
                .collect(),
        )
    }
}

/// A warning of the check document about a case, on the case's row.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CaseWarning {
    /// A kebab-case name (`unread-scope`).
    pub reason: String,
    /// The definition the warning is about.
    pub definition: String,
    pub detail: String,
    /// What the author does next.
    pub next: String,
}

impl CaseWarning {
    /// The warning as the case's row shows it: `{reason, definition, detail, next}`.
    #[must_use]
    pub fn value(&self) -> Value {
        json!({
            "reason": self.reason,
            "definition": self.definition,
            "detail": self.detail,
            "next": self.next,
        })
    }
}

/// The other flows `paths` names (`check FLOW.toml FLOW.toml...`) read into `admission` ([`FlowsGiven::read`]), and,
/// when none is refused, each case's `unread-scope` warnings ([`unread_scopes`]). Nothing is
/// read, and `admission` is unchanged, when `paths` is empty.
pub fn with_flows(manifest: &FlowManifest, paths: &[PathBuf], admission: &mut FlowAdmission) {
    if paths.is_empty() {
        return;
    }
    let given = FlowsGiven::read(manifest, paths);
    if !given.refused() {
        unread_scopes(manifest, &given, &mut admission.programs);
    }
    admission.with = Some(given);
}

/// Warn, on the row of each case of `programs` (one admission per manifest program, in order, or
/// none when the specification is refused), of each definition the case scopes an expectation
/// to (`expect_for`) that no flow given reads on that case: neither `manifest`'s flow (which
/// reads its own definition's) nor a flow of `given` has that definition and reads the case.
/// A flow reads a scoped expectation exactly where it checks it, so such an expectation is
/// checked by no flow given; a flow not given may still read it, which the warning says.
pub fn unread_scopes(
    manifest: &FlowManifest,
    given: &FlowsGiven,
    programs: &mut [ProgramAdmission],
) {
    let readers = given
        .flows
        .iter()
        .filter_map(|flow| Some((flow, flow.read.as_ref().ok()?)))
        .collect::<Vec<_>>();
    let named = std::iter::once(format!(
        "this flow (definition `{}`)",
        manifest.expect_scope
    ))
    .chain(readers.iter().map(|(flow, read)| {
        format!(
            "`{}` (definition `{}`)",
            flow.path.display(),
            read.definition
        )
    }))
    .collect::<Vec<_>>()
    .join(", ");
    for (program, admission) in manifest.programs.iter().zip(programs) {
        for definition in &program.expect_for.definitions {
            if *definition == manifest.expect_scope {
                continue;
            }
            let of_definition = readers
                .iter()
                .filter(|(_, read)| read.definition == *definition)
                .collect::<Vec<_>>();
            if of_definition
                .iter()
                .any(|(_, read)| read.cases.contains(&program.id))
            {
                continue;
            }
            let besides = if of_definition.is_empty() {
                String::new()
            } else {
                format!(
                    " ({} {})",
                    of_definition
                        .iter()
                        .map(|(flow, _)| format!("`{}`", flow.path.display()))
                        .collect::<Vec<_>>()
                        .join(", "),
                    if of_definition.len() == 1 {
                        "has that definition but does not read the case"
                    } else {
                        "have that definition but do not read the case"
                    }
                )
            };
            admission.warnings.push(CaseWarning {
                reason: "unread-scope".to_owned(),
                definition: definition.clone(),
                detail: format!(
                    "no flow given reads `expect_for.{definition}` of this case: of the flows \
                     given, {named}, none has the definition `{definition}` and reads the \
                     case{besides}, so none checks the expectation; a flow not given may read it"
                ),
                next: format!(
                    "correct the definition name if it is mistyped (a K flow's [spec] \
                     main_module, a KRS flow's facet), or name the flow of `{definition}` that \
                     reads the case beside this one (check FLOW.toml FLOW.toml...)"
                ),
            });
        }
    }
}

/// The coverage of the cached results of `manifest`'s programs under the admitted `spec`, in the
/// cache directory `cache`, read without running a program. `admissions` are the programs'
/// admissions, one per program in order, with their expectations checked ([`expect_recorded`]):
/// a program whose run refutes its own expectation counts for nothing, as in `run`
/// (`crate::results::counts`).
pub fn corpus_coverage(
    spec: &AdmittedSpec,
    manifest: &FlowManifest,
    inputs: &InputSession<'_>,
    cache: &Path,
    admissions: &[ProgramAdmission],
) -> CorpusCoverage {
    let execution = execution_digest(manifest, spec);
    let mut coverage = CorpusCoverage {
        cache_off: result_store(manifest.budget.backend_options()).err(),
        no_signal: no_coverage_signal(spec),
        ..CorpusCoverage::default()
    };
    for (program, admission) in manifest.programs.iter().zip(admissions) {
        if admission
            .expectation
            .as_ref()
            .is_some_and(crate::expect::refutes)
        {
            continue;
        }
        // A program stated rejected before it runs runs nothing (met or unmet): no record, and
        // no rule it could witness. A `scope = "compare"` program does not participate in `run`
        // or `coverage`, so its baseline record is neither required nor counted toward rule hits.
        if program.rejected.is_some() || program.scope.is_compare_only() {
            continue;
        }
        let record = inputs
            .read(program)
            .ok()
            .and_then(|case| current_record(manifest, execution, program, &case, cache));
        let Some(record) = record else {
            coverage.without_record.push(program.id.clone());
            continue;
        };
        if !ResultClass::can_kill(&record["class"]) {
            continue;
        }
        if record["coverage"]["complete"] != true {
            coverage.incomplete.push(program.id.clone());
        }
        for (key, into) in [
            ("sentences", &mut coverage.matched),
            ("applied_sentences", &mut coverage.applied),
            ("fired_sentences", &mut coverage.fired),
        ] {
            for sentence in record["coverage"][key].as_array().into_iter().flatten() {
                if let (Some(module), Some(index)) = (
                    sentence["module"].as_str(),
                    sentence["index"]
                        .as_u64()
                        .and_then(|i| u32::try_from(i).ok()),
                ) {
                    into.insert(SentenceRef::new(module, index));
                }
            }
        }
    }
    coverage
}

/// The coverage of the programs of a command that holds each program's current record
/// (`results::ProgramRow::record`), as [`corpus_coverage`] reads it from the cache: `rows` are
/// one per program of `programs`, in order; a program whose entry states that it is rejected
/// before it runs is skipped, another without a record is `without_record`, and a comparable
/// one's record gives its coverage. A run document reads `stop-hides-edit` under a condition from
/// it ([`StopHides::of`]).
pub(crate) fn rows_coverage(
    programs: &[crate::manifest::Program],
    rows: &[crate::results::ProgramRow],
) -> CorpusCoverage {
    debug_assert_eq!(programs.len(), rows.len());
    let mut coverage = CorpusCoverage::default();
    for (program, row) in programs.iter().zip(rows) {
        if program.rejected.is_some() {
            continue;
        }
        let Some(record) = &row.record else {
            coverage
                .without_record
                .push(row.row["id"].as_str().unwrap_or_default().to_owned());
            continue;
        };
        if !row.counts() {
            continue;
        }
        if record["coverage"]["complete"] != true {
            coverage
                .incomplete
                .push(row.row["id"].as_str().unwrap_or_default().to_owned());
        }
        for (key, into) in [
            ("sentences", &mut coverage.matched),
            ("applied_sentences", &mut coverage.applied),
            ("fired_sentences", &mut coverage.fired),
        ] {
            for sentence in record["coverage"][key].as_array().into_iter().flatten() {
                if let (Some(module), Some(index)) = (
                    sentence["module"].as_str(),
                    sentence["index"]
                        .as_u64()
                        .and_then(|i| u32::try_from(i).ok()),
                ) {
                    into.insert(SentenceRef::new(module, index));
                }
            }
        }
    }
    coverage
}

/// Resolve every mutation of `list` against the specification `loaded` (as `run` does; nothing
/// is compiled or run) and add kink-flow's warnings, with `coverage` deciding `unmatched-rule` and `unapplied-rule`.
/// Each generated grammar set is expanded as `run` expands it ([`crate::grammar_set`]): its rows
/// follow the written mutations, each with its `generated` member and no warning (it has no
/// anchor, and its sites are grammar sentences), and the set's summary is in
/// [`MutationCheck::grammar_sets`].
pub fn check_mutations(
    manifest: &FlowManifest,
    loaded: &LoadedSource,
    list: &MutationList,
    coverage: Option<&CorpusCoverage>,
) -> MutationCheck {
    let mut rows = list
        .mutations
        .iter()
        .map(|mutation| {
            let resolution = resolve(manifest, loaded, mutation);
            let findings = warnings(manifest, loaded, mutation, &resolution, coverage);
            MutationCheckRow {
                id: mutation.id.clone(),
                misunderstanding: mutation.misunderstanding.clone(),
                resolution,
                findings,
                extra: Map::new(),
                generated: None,
            }
        })
        .collect::<Vec<_>>();
    let mut grammar_sets = Vec::new();
    for expansion in crate::grammar_set::expand_all(manifest, loaded, list) {
        grammar_sets.push(expansion.summary);
        rows.extend(expansion.rows.into_iter().map(|row| MutationCheckRow {
            id: row.mutation.id,
            misunderstanding: row.mutation.misunderstanding,
            resolution: row.resolution,
            findings: Vec::new(),
            extra: Map::new(),
            generated: Some(row.generated),
        }));
    }
    MutationCheck { rows, grammar_sets }
}

/// What a stop before a rule hides (`stop-hides-edit`, module documentation): the rules `[stop]`
/// stops before, by exact label, and why no program takes such a rule's step.
pub(crate) struct StopHides {
    before: BTreeSet<String>,
    hiding: Hiding,
}

/// Why no program's run takes the step of a rule a stop stops before.
enum Hiding {
    /// Without a condition: the programs whose count is 1, whose runs end at their first
    /// arrival, before its step.
    CountOne(Vec<String>),
    /// Under a condition: the rules some comparable program's run fired, read from coverage that
    /// decides. A stop rule outside them took no step on any comparable program.
    Unfired(BTreeSet<SentenceRef>),
}

/// The most program ids a `stop-hides-edit` text names.
const HIDING_PROGRAMS_SHOWN: usize = 5;

impl StopHides {
    /// `None` when `manifest` declares no stop or stops before no rule; without a condition, when
    /// it has no program whose count is 1; under a condition (`[stop] when`), when `coverage` is
    /// not given or does not decide (module documentation): no edit is then shown hidden from
    /// every program by the stop.
    pub(crate) fn of(manifest: &FlowManifest, coverage: Option<&CorpusCoverage>) -> Option<Self> {
        let stop = manifest.stop.as_ref()?;
        if stop.before.is_empty() {
            return None;
        }
        let hiding = if stop.when.is_some() {
            let coverage = coverage.filter(|coverage| coverage.decides())?;
            Hiding::Unfired(coverage.fired.clone())
        } else {
            let count_one = manifest
                .programs
                .iter()
                .filter(|program| {
                    program.scope.includes_verification()
                        && program.stop_count.unwrap_or(stop.count).get() == 1
                })
                .map(|program| program.id.clone())
                .collect::<Vec<_>>();
            if count_one.is_empty() {
                return None;
            }
            Hiding::CountOne(count_one)
        };
        Some(Self {
            before: stop.before.iter().cloned().collect(),
            hiding,
        })
    }

    /// `label`, a rule's label as the loaded specification gives it (`MODULE.x` for a `rule [x]:`,
    /// the attribute's text for `[label(x)]`), the label the backend selects a stop by, when the
    /// stop stops before that rule and no program takes its step; `at` is the rule's sentence.
    pub(crate) fn hidden(&self, label: Option<&str>, at: &SentenceRef) -> Option<String> {
        let label = label?;
        let unfired = match &self.hiding {
            Hiding::CountOne(_) => true,
            Hiding::Unfired(fired) => !fired.contains(at),
        };
        (self.before.contains(label) && unfired).then(|| label.to_owned())
    }

    /// The warning's text for the rule `label`.
    pub(crate) fn detail(&self, label: &str) -> String {
        let count_one = match &self.hiding {
            Hiding::CountOne(count_one) => count_one,
            Hiding::Unfired(_) => {
                return format!(
                    "[stop] stops before {label} under a condition, and no comparable program's \
                     run took its step (each arrival at it was a stop event that ended its path, \
                     or the run met none): an edit of only its right-hand side or ensures changes \
                     no end of those programs (an edit of its left-hand side, requires or \
                     attributes moves the arrivals)"
                );
            }
        };
        let shown = count_one
            .iter()
            .take(HIDING_PROGRAMS_SHOWN)
            .map(|id| format!("{id:?}"))
            .collect::<Vec<_>>()
            .join(", ");
        let more = count_one.len().saturating_sub(HIDING_PROGRAMS_SHOWN);
        let more = if more > 0 {
            format!(" and {more} more")
        } else {
            String::new()
        };
        format!(
            "[stop] stops before {label}, and the run of every program whose count is 1 \
             ({shown}{more}) ends before its step: an edit of only its right-hand side or ensures \
             changes no end of those programs (an edit of its left-hand side, requires or \
             attributes moves the stops, and a count above 1 takes its earlier steps)"
        )
    }

    /// The warning's next step for the rule `label`.
    pub(crate) fn next(&self, label: &str) -> String {
        match self.hiding {
            Hiding::CountOne(_) => format!(
                "stop after {label}, or give the programs a count above 1, if the edit changes \
                 only what the step builds"
            ),
            Hiding::Unfired(_) => format!(
                "stop after {label}, or write a program whose run passes an arrival at it where \
                 the condition fails, if the edit changes only what the step builds"
            ),
        }
    }

    /// `row`, a run document's mutation row, with `stop_hides_edit` when it survived and edits a
    /// rule the stop stops before whose step no program takes: the warning `check` gives,
    /// repeated on the survivor.
    pub(crate) fn annotate_survivor(&self, row: &mut Value) {
        if row["status"] != "survived" {
            return;
        }
        let hidden = row["rules"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(|rule| {
                let at = SentenceRef::new(
                    rule["module"].as_str()?,
                    u32::try_from(rule["index"].as_u64()?).ok()?,
                );
                self.hidden(rule["label"].as_str(), &at)
            })
            .map(|label| self.detail(&label))
            .collect::<Vec<_>>();
        if !hidden.is_empty() {
            row["stop_hides_edit"] = json!(hidden);
        }
    }
}

fn warnings(
    manifest: &FlowManifest,
    loaded: &LoadedSource,
    mutation: &Mutation,
    resolution: &Result<ResolvedMutation, InvalidMutation>,
    coverage: Option<&CorpusCoverage>,
) -> Vec<Finding> {
    let resolved = resolution.as_ref().ok();
    // The rule of an edit and its label: from the resolution, or, when the mutation is refused,
    // from addressing the edit alone.
    let rule_of = |edit: usize| match resolved {
        Some(resolved) => resolved
            .rules
            .iter()
            .find(|rule| rule.edits.contains(&edit))
            .map(|rule| (rule.at.clone(), rule.label.clone(), rule.kind)),
        None => addressed_item(manifest, loaded, &mutation.edits[edit]),
    };
    let mut findings = Vec::new();
    for (index, edit) in mutation.edits.iter().enumerate() {
        if edit.rule.is_some() || edit.production.is_some() {
            continue;
        }
        let rule = rule_of(index);
        let next = Some(match &rule {
            Some((_, Some(label), EditedKind::Rule)) => {
                format!("address the rule by its label: rule = {label:?}")
            }
            Some((_, None, EditedKind::Rule)) => {
                "give the rule a label and address it by `rule = <label>`".to_owned()
            }
            Some((_, Some(name), EditedKind::Grammar)) => {
                format!("address the production by its name: production = {name:?}")
            }
            Some((_, None, EditedKind::Grammar)) => {
                "this grammar declaration names no production: keep the anchor, and check the \
                 mutation after each edit of the specification"
                    .to_owned()
            }
            None => {
                "address the rule by its label, `rule = <label>` (giving the rule a label if it \
                 has none)"
                    .to_owned()
            }
        });
        let (reason, detail) = match edit.line {
            Some(line) => (
                "line-anchor",
                format!(
                    "edit[{index}] addresses its rule by line {line}: a line moves whenever \
                     anything above it changes, and the edit then fails or lands on whichever \
                     rule holds the line and the text"
                ),
            ),
            None => (
                "text-anchor",
                format!(
                    "edit[{index}] addresses its rule by its find text alone: after an edit of \
                     the specification the text can occur once in another rule, and the edit then \
                     lands there"
                ),
            ),
        };
        findings.push(Finding::warning(
            reason,
            Some(index),
            rule.map(|(at, _, _)| at),
            detail,
            next,
        ));
    }
    if let (Some(resolved), Some(stop)) = (resolved, manifest.stop.as_ref()) {
        let hides = StopHides::of(manifest, coverage);
        // The stop, observe and coverage warnings are about rules; a grammar declaration is none.
        for rule in resolved.rules.iter().filter(|r| r.kind == EditedKind::Rule) {
            // A deleted rule takes its label with it (a K label names one rule): the stop then
            // names no rule of the mutant, so `run` does not admit it, and nothing of the edit
            // is hidden from a program, since no program runs it.
            if let (None, Some(label)) = (&rule.after, rule.label.as_deref())
                && stop.names(label)
            {
                findings.push(Finding::warning(
                    "stop-rule-deleted",
                    rule.edits.first().copied(),
                    Some(rule.at.clone()),
                    format!(
                        "the mutation deletes {label}, which [stop] names: no rule of the mutant \
                         has the label, so the stop states no observation of the mutant and \
                         `run` reports it not-admitted (stop-unresolved) rather than judging it"
                    ),
                    Some(format!(
                        "edit {label} rather than deleting it, or stop at another rule"
                    )),
                ));
                continue;
            }
            let hidden = hides
                .as_ref()
                .and_then(|hides| Some((hides, hides.hidden(rule.label.as_deref(), &rule.at)?)));
            if let Some((hides, label)) = hidden {
                findings.push(Finding::warning(
                    "stop-hides-edit",
                    rule.edits.first().copied(),
                    Some(rule.at.clone()),
                    hides.detail(&label),
                    Some(hides.next(&label)),
                ));
            }
        }
    }
    if let (Some(resolved), Some(observe)) = (resolved, manifest.observe.as_ref()) {
        for rule in resolved.rules.iter().filter(|r| r.kind == EditedKind::Rule) {
            // A deleted rule takes its label with it: a class naming it has no rule of the
            // mutant, so `run` does not admit the mutant.
            if let (None, Some(label)) = (&rule.after, rule.label.as_deref())
                && let Some(point) = observe.points.iter().find(|point| {
                    point
                        .before
                        .iter()
                        .chain(&point.after)
                        .any(|name| name == label)
                })
            {
                findings.push(Finding::warning(
                    "point-rule-deleted",
                    rule.edits.first().copied(),
                    Some(rule.at.clone()),
                    format!(
                        "the mutation deletes {label}, which the point class `{}` of [observe] \
                         names: no rule of the mutant has the label, so the class has no events \
                         on it and `run` reports it not-admitted (point-unresolved) rather than \
                         judging it",
                        point.name
                    ),
                    Some(format!(
                        "edit {label} rather than deleting it (`requires false` keeps the label \
                         and states that the rule never fires), or observe another rule"
                    )),
                ));
            }
        }
    }
    let (Some(resolved), Some(coverage)) = (resolved, coverage) else {
        return findings;
    };
    for rule in resolved.rules.iter().filter(|r| r.kind == EditedKind::Rule) {
        let name = rule
            .label
            .clone()
            .unwrap_or_else(|| format!("the rule at {}:{}", rule.file, rule.start_line));
        if let Some(reason) = coverage.no_signal.get(&rule.at) {
            findings.push(Finding::warning(
                "no-coverage-signal",
                rule.edits.first().copied(),
                Some(rule.at.clone()),
                format!("{name}: {reason}, so no program can be shown to match it"),
                None,
            ));
            continue;
        }
        if !coverage.decides() {
            continue;
        }
        let others = if resolved.rules.len() > 1 {
            " (a program that matches another edited rule of the mutation may still kill it)"
        } else {
            ""
        };
        if !coverage.matched.contains(&rule.at) {
            findings.push(Finding::warning(
                "unmatched-rule",
                rule.edits.first().copied(),
                Some(rule.at.clone()),
                format!(
                    "no comparable program matches {name} (begins to decide its requires) in the \
                     cached results, so no program of the corpus exercises this rule{others}"
                ),
                Some(format!(
                    "write a program that matches {name}, or edit a rule the corpus uses"
                )),
            ));
        } else if !coverage.applied.contains(&rule.at) {
            findings.push(Finding::warning(
                "unapplied-rule",
                rule.edits.first().copied(),
                Some(rule.at.clone()),
                format!(
                    "every comparable program that matches {name} refutes its requires in the \
                     cached results (none applies it), so no program of the corpus can kill an \
                     edit of only its right-hand side or ensures, except through a claim the edit \
                     withdraws{others}"
                ),
                Some(format!(
                    "write a program that satisfies the requires of {name}, or edit its requires"
                )),
            ));
        }
    }
    findings
}
