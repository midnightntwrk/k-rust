//! The warm path's memos (re-pin L1-4): what `run` would otherwise recompute, in every command,
//! from inputs that did not change.
//!
//! On `examples/imp` warm, every mutation is decided by tier 1, yet 70 % of the run's wall time
//! was resolution: one full k-rust load of the specification and its prelude per mutation
//! ([`crate::mutation::resolve`]), and most of the rest was the specification's declaration
//! census. Neither has an exact cheaper form inside one process (a load parses every bubble of
//! the definition, and k-rust documents no load of only the edited module), so each gets a
//! persistent memo, under the rule every store kink honours without re-deriving follows (packet
//! CACHE-ID-fix-1): a memo is sound when its key names every input its value depends on and it
//! adds no premise to the ones the uncached path rests on. Then a hit returns exactly what
//! recomputation returns.
//!
//! Both memos are keyed by the exact specification digest, not by the execution digest that keys
//! the result cache, tier 1 and the pattern cache (`digest::execution_digest`, the loaded
//! definition without positions): their values cite positions and file text (a resolution's file
//! names, lines and rule texts; a census finding's source and location), and resolution reads
//! the files' bytes, so a comment or layout edit changes them.
//!
//! **The resolution memo** holds, per mutation, the facts of its resolution that a row decided by
//! tier 1 reads: the patch digest, the edited rules (texts, lines, labels), the tier-1
//! mutation identity, the edited rules' typing diagnostics and
//! the claims the edit leaves unbacked ([`Facts`]). It never holds the patch, and a memo hit is
//! used only for a mutation that tier 1 decides with no call under the run's schedule (a valid
//! killed record, under the first-kill search only, or a valid record for every program of O;
//! `search::tier1_decides`): every mutation that compiles or runs anything is resolved
//! live in this command, so no memo ever feeds a compile, a load of a mutant or an execution
//! (the patch's canonical JSON does not carry k-rust's term metadata, so a decoded patch would
//! not be the patch resolution builds). Its key ([`resolution_key`]) names every input
//! resolution reads:
//! - the specification digest (`digest::spec_digest`): the k-rust revision and solver profile,
//!   the entry, main and syntax modules, the Markdown selector, the include directories and
//!   every source file the load read, by name and SHA-256. Resolution reads the specification
//!   only through them: the admitted load (`loaded`: its baseline, file list and selector, a
//!   function of these by k-rust's load determinism, a premise every kill rests on), each
//!   touched file's bytes, checked against the
//!   recorded SHA-256 (`View::read`, else `source-changed`), and the edited load, which reads the
//!   same files under the same options with the edited views in place of the edited files
//!   (`load_source_with_overlay` with `admit::corpus_source`). Before any record is read, every
//!   source file must still have its recorded SHA-256 ([`sources_unchanged`]), so the files the
//!   uncached path would read are the ones the key names;
//! - the mutation's edits, in order, every field ([`mutation_entry`]: `file`, `rule`,
//!   `production` where an edit has one, `line`, `find`/`replace` or `delete`). Its `id` only names the row and its `note` is never read by
//!   resolution;
//! - kink's code (`evaluation`, `crate::evaluation`, which also fixes the linked k-rust, the
//!   load options and every algorithm with or without a version; `kink_build` until 2026-11-30,
//!   when the versions became resolution v6, census v3, connection v2 and evidence v3) and its
//!   semantics identity (`kink`);
//! - under the Z3 profile, the solver (`smt`, the result key's: kink-native `solver_value` of
//!   `[budget]`, the units, the retries and the Z3 build). k-rust's load infers the sorts of a
//!   term the portable inference does not support by asking Z3, with neither a clock nor a unit
//!   bound, so what a load gives can depend on the Z3 build, never on the host's load. No memo
//!   value depends on the units, so naming them only makes a record miss when they change; the
//!   member is absent under the no-Z3 profile, where no load asks a solver;
//! - the record's format and meaning ([`RESOLUTION_MEMO_VERSION`]).
//!
//! kink-flow `tests/all/memo.rs` builds both keys member by member from these inputs and requires
//! them equal to the keys built here, and `tests/all/coverage.rs` requires the specification digest
//! to change with each `[spec]` field, so a key or digest that drops an input fails a test; so
//! does a run that reads a record after a source file changed (re-pin L1-4-tail, review L1-4-2
//! N1).
//!
//! The facts derived from the resolved patch (identity, typing diagnostics, claims) are
//! functions of the patch and the baseline, so of the same inputs. A typing diagnostic that says
//! a rule was not typed (a stack segment refused by kink's limit or by the host) depends on the
//! host and is never memoised.
//!
//! **The host premise** (re-pin L1-4 fix 1; review L1-4-1 D4 and its new premise). A record exists
//! only because resolution succeeded where it was written, and success itself can depend on the
//! host: the patch codec's native stack segment (live, a refused segment is the row `error`,
//! reason `host-stack-refused`), the heap and address space of the edited load (live, an
//! exhausted allocation aborts the process), and the native stack segment each edited rule is
//! typed on, sized from the rule's depth apart from the codec's (kink-patch `apply`; live, a host
//! that grants the codec's segment and refuses the typing segment resolves the mutation with a
//! typing diagnostic that says the rule was not typed, and the row's status is unchanged). The
//! key does not name the host's capacity, and kink does not try to: a memo hit returns the
//! tier-1-decided row that a host which could resolve the mutation computed for the same mutant
//! identity, where live resolution on a smaller host would end `host-stack-refused`, abort, or
//! give the same row with a typing diagnostic that says the rule was not typed where the memo
//! gives the writer's typing diagnostics (re-pin L1-4-tail; review L1-4-2 N2). That cannot make a
//! false kill or hide a survivor (the row is the verdict of the same mutant, judged where the host
//! granted the stack, as the README recommends for `host-stack-refused`, and typing diagnostics
//! decide nothing), but it is a premise the uncached path does not have: before L1-4 every
//! resolution was recomputed in every command, so nothing stored a success the reading host could
//! not reproduce. So the documents of a run with and without memos are equal on a host that
//! grants the stack and heap resolution needs; on a smaller one, the run with memos can give a
//! decided row where the run without gives `host-stack-refused` or aborts, or the writer's typing
//! diagnostics where the run without says a rule was not typed (kink-flow README, **Memos**).
//!
//! **The census memo** holds the specification's declaration census (kink-native
//! `declaration_census`, the VI-T13 admission gate), a function of the compiled baseline and of
//! kink's build (its reference prelude, the hooks k-rust implements). The compiled baseline is
//! the compile of the admitted load under fixed options, so the key is the specification digest,
//! `evaluation`, `kink` and, under the Z3 profile, the solver `smt` ([`census_key`]); the premise
//! is compile determinism (C-12), the one every kill rests on.
//!
//! Both are off where tier 1 is (`search::tier1_refusal`: under the Z3 profile with a solver the
//! clock bounds, or whose build cannot be named), when kink's build identity is unknown, and with
//! `run --no-memo`. `run --verify` reads no memo: it resolves every mutation and runs every census
//! live and reports each stored record that differs (`resolution-mismatch`, a census mismatch in
//! `mismatches`, also when the live census refuses the specification, and also for a mutation
//! `--only` does not select or a corpus error left unsearched). No memo is ever written by
//! `--verify`, and a memo never enters the run document: on a host that grants the stack and heap
//! resolution needs (the host premise above), a run with and without memos writes the same
//! document, outcomes and lock.

use crate::{
    manifest::Budget,
    mutation::{EditAction, EditSpec, EditedKind, EditedRule, InsertSpec, Mutation},
};
use kink_corpus::{LoadedSource, Store};
use kink_native::DeclarationCensus;
use kink_patch::{SentenceRef, Sha256Digest, canonical_json, parse_json, payload_digest, sha256};
use serde_json::{Value, json};
use std::{fs, path::Path};

/// The format and meaning of a resolution memo record (its key's `version` and its digest's
/// domain).
/// v2 since kink27 R5-WEAKENING added the facts' `weakening`; v3 since the edited rules lost
/// `requires_edited` (the kill search reads the edit from the compiled mutant); v4 since the memo
/// is read and written under the Z3 profile too, its key naming the solver (`smt`); v5 since a
/// rule mutation that edits a macro rule has its cases parsed again (PJ-35) and its facts are
/// never memoised (its `generation` refuses, as a grammar mutation's does), so a v4 record of its
/// facts, which a run from the specification's configurations decided, is not read.
pub const RESOLUTION_MEMO_VERSION: &str = "kink-flow/resolution-memo/v6";
/// The format and meaning of a compiled baseline memo record (its key's `version` and its
/// envelope's domain): the `CompiledKoreArtifacts` of one admitted baseline load, encoded via
/// `kink_native::encode_compiled_artifacts`.
pub const BASELINE_MEMO_VERSION: &str = "kink-flow/baseline-memo/v1";
/// The format and meaning of a census memo record (its key's `version` and its digest's domain).
/// v2 since the memo is read and written under the Z3 profile too, its key naming the solver
/// (`smt`).
pub const CENSUS_MEMO_VERSION: &str = "kink-flow/census-memo/v3";
/// The format and meaning of a whole-text memo record (its key's `version` and its digest's
/// domain): k-rust's whole-text report about one admitted specification (`crate::whole_text`).
pub const WHOLE_TEXT_MEMO_VERSION: &str = "kink-flow/whole-text-memo/v1";
/// The format and meaning of a connection memo record (its key's `version` and its digest's
/// domain): the answer of one connection question of a waived item's invariant
/// ([`connection_key`]).
pub const CONNECTION_MEMO_VERSION: &str = "kink-flow/connection-memo/v2";
/// The format and meaning of an evidence memo record (its key's `version` and its digest's
/// domain): what one program's evidence run read of an invariant ([`evidence_key`]). v2 since an
/// undefined step's pre-step configuration is one of the run's ends, read as any end is (kink
/// R1-UNDEF-REVERT), where a v1 record left such a run undecided.
pub const EVIDENCE_MEMO_VERSION: &str = "kink-flow/evidence-memo/v3";
/// The memos' directory in the cache directory: `memo/resolutions/<spec digest>/<entry
/// digest>.json`, `memo/census/<spec digest>.json`, `memo/baseline/<spec digest>.bin`,
/// `memo/whole_text/<spec digest>.json`, `memo/connections/<key digest>.json` and
/// `memo/evidence/<key digest>.json`.
pub const MEMO_DIRECTORY: &str = "memo";

/// The record schema of both memos.
const MEMO_SCHEMA: &str = "kink-flow-memo";
/// The record schema of the binary-framed compiled baseline memo.
const BASELINE_MEMO_SCHEMA: &str = "kink-flow-baseline-memo";

/// Whether `run` uses the memos (`--no-memo`: never read or written).
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum MemoUse {
    #[default]
    On,
    Off,
}

/// The facts of a mutation's resolution that a row decided by tier 1 reads (`search_one` steps 1
/// to 3): computed from the live resolution, or read from the resolution memo.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Facts {
    /// [`kink_patch::Patch::digest`] of the patch.
    pub digest: Sha256Digest,
    /// The edited rules ([`crate::mutation::ResolvedMutation::rules`]).
    pub rules: Vec<EditedRule>,
    /// The tier-1 mutation identity (`digest::mutation_identity`).
    pub identity: Option<Sha256Digest>,
    /// The row's `typing_diagnostics` (`report::typing_diagnostics_value` of the generation's
    /// candidate).
    pub typing_diagnostics: Value,
    /// The row's `removed_claims` before any call (`report::claims_value` of the patch's
    /// withdrawal, null when there is none).
    pub removed_claims: Value,
    /// The row's `weakening` (`search::weakening_value` of kink-patch
    /// `ClaimSupport::weakening`): null, or the edited equations of a mutation that only weakens
    /// the specification, which makes it `unkillable` (kink27 R5-WEAKENING).
    pub weakening: Value,
}

impl Facts {
    /// The record value of the facts.
    pub fn value(&self) -> Value {
        json!({
            "digest": self.digest.to_string(),
            "rules": self.rules.iter().map(|rule| {
                let EditedRule {
                    at,
                    kind,
                    edits,
                    file,
                    label,
                    start_line,
                    end_line,
                    before,
                    after,
                } = rule;
                let mut value = json!({
                    "module": at.module,
                    "index": at.index,
                    "edits": edits,
                    "file": file,
                    "label": label,
                    "start_line": start_line,
                    "end_line": end_line,
                    "before": before,
                    "after": after,
                });
                // A rule's record is as before grammar edits existed (no `kind` key).
                if *kind == EditedKind::Grammar {
                    value["kind"] = json!("grammar");
                }
                value
            }).collect::<Vec<_>>(),
            "identity": self.identity.map(|identity| identity.to_string()),
            "typing_diagnostics": self.typing_diagnostics,
            "removed_claims": self.removed_claims,
            "weakening": self.weakening,
        })
    }

    /// The facts whose [`Self::value`] is `value`, or `None` for any other value.
    pub fn from_value(value: &Value) -> Option<Self> {
        let text = |v: &Value| v.as_str().map(str::to_owned);
        let rules = value["rules"]
            .as_array()?
            .iter()
            .map(|rule| {
                Some(EditedRule {
                    kind: match rule.get("kind") {
                        None => EditedKind::Rule,
                        Some(kind) if kind == "grammar" => EditedKind::Grammar,
                        Some(_) => return None,
                    },
                    at: SentenceRef::new(
                        rule["module"].as_str()?,
                        u32::try_from(rule["index"].as_u64()?).ok()?,
                    ),
                    edits: rule["edits"]
                        .as_array()?
                        .iter()
                        .map(|edit| usize::try_from(edit.as_u64()?).ok())
                        .collect::<Option<Vec<_>>>()?,
                    file: text(&rule["file"])?,
                    label: if rule["label"].is_null() {
                        None
                    } else {
                        Some(text(&rule["label"])?)
                    },
                    start_line: u32::try_from(rule["start_line"].as_u64()?).ok()?,
                    end_line: u32::try_from(rule["end_line"].as_u64()?).ok()?,
                    before: text(&rule["before"])?,
                    after: if rule["after"].is_null() {
                        None
                    } else {
                        Some(text(&rule["after"])?)
                    },
                })
            })
            .collect::<Option<Vec<_>>>()?;
        let facts = Self {
            digest: Sha256Digest::parse(value["digest"].as_str()?)?,
            rules,
            identity: if value["identity"].is_null() {
                None
            } else {
                Some(Sha256Digest::parse(value["identity"].as_str()?)?)
            },
            typing_diagnostics: value.get("typing_diagnostics")?.clone(),
            removed_claims: value.get("removed_claims")?.clone(),
            weakening: value.get("weakening")?.clone(),
        };
        (facts.value() == *value).then_some(facts)
    }

    /// Whether the facts may be memoised: they depend on the key's inputs alone. A typing
    /// diagnostic that says a rule was not typed (kink-patch `apply`: its stack segment was
    /// refused by kink's limit or by the host) depends on the host's address space, so the
    /// facts that carry one are never written.
    pub fn memoisable(&self) -> bool {
        self.typing_diagnostics
            .as_array()
            .is_some_and(|diagnostics| {
                diagnostics.iter().all(|diagnostic| {
                    !diagnostic["message"]
                        .as_str()
                        .is_some_and(|message| message.starts_with("not typed"))
                })
            })
    }
}

/// Every input of a mutation that resolution reads (module docs): its edits in order, each with
/// every field, then its declared insertions in order, each `{"insert": {file, module, text}}`.
/// The id only names the row, the misunderstanding is prose resolution never reads, and the
/// expectation is checked against the row's status after the search. A mutation without
/// insertions has no insertion entry, so its entry, and every key and identity built from it, is
/// as before insertions existed (`tests/all/mutation_identity.rs` pins them).
pub fn mutation_entry(mutation: &Mutation) -> Value {
    let Mutation {
        id: _,
        misunderstanding: _,
        expect: _,
        edits,
        insertions,
    } = mutation;
    let inserted = insertions.iter().map(|insert| {
        let InsertSpec { file, module, text } = insert;
        json!({"insert": {"file": file, "module": module, "text": text}})
    });
    Value::Array(
        edits
            .iter()
            .map(|edit| {
                let EditSpec {
                    file,
                    rule,
                    production,
                    line,
                    action,
                } = edit;
                let (find, replace, delete) = match action {
                    EditAction::Replace { find, replace } => (json!(find), json!(replace), false),
                    EditAction::Delete => (Value::Null, Value::Null, true),
                };
                let mut entry = json!({
                    "file": file,
                    "rule": rule,
                    "line": line,
                    "find": find,
                    "replace": replace,
                    "delete": delete,
                });
                // Only an edit that has one names it, so every key of an edit without one is as
                // before `production` existed.
                if let Some(production) = production {
                    entry["production"] = json!(production);
                }
                entry
            })
            .chain(inserted)
            .collect(),
    )
}

/// The resolution memo key of `mutation` under the specification digest `spec`, kink's build
/// `build` and the solver of `budget` (module docs: every input resolution reads).
pub fn resolution_key(
    spec: Sha256Digest,
    build: Sha256Digest,
    budget: Budget,
    mutation: &Mutation,
) -> Value {
    with_solver(
        json!({
            "version": RESOLUTION_MEMO_VERSION,
            "evaluation": build.to_string(),
            "kink": kink_campaign::kink_identity(),
            "spec": spec.to_string(),
            "mutation": mutation_entry(mutation),
        }),
        budget,
    )
}

/// The compiled baseline memo key of the specification digest `spec` under kink's build `build`
/// and the solver of `budget`.
pub fn baseline_key(spec: Sha256Digest, build: Sha256Digest, budget: Budget) -> Value {
    with_solver(
        json!({
            "version": BASELINE_MEMO_VERSION,
            "evaluation": build.to_string(),
            "kink": kink_campaign::kink_identity(),
            "spec": spec.to_string(),
        }),
        budget,
    )
}

/// The census memo key of the specification digest `spec` under kink's build `build` and the
/// solver of `budget`.
pub fn census_key(spec: Sha256Digest, build: Sha256Digest, budget: Budget) -> Value {
    with_solver(
        json!({
            "version": CENSUS_MEMO_VERSION,
            "evaluation": build.to_string(),
            "kink": kink_campaign::kink_identity(),
            "spec": spec.to_string(),
        }),
        budget,
    )
}

/// The whole-text memo key of the specification digest `spec` under kink's build `build` and the
/// solver of `budget`.
pub fn whole_text_key(spec: Sha256Digest, build: Sha256Digest, budget: Budget) -> Value {
    with_solver(
        json!({
            "version": WHOLE_TEXT_MEMO_VERSION,
            "evaluation": build.to_string(),
            "kink": kink_campaign::kink_identity(),
            "spec": spec.to_string(),
        }),
        budget,
    )
}

/// `key` with `smt`, the solver of `budget` (kink-native `solver_value`, the result key's member),
/// under the Z3 profile; unchanged under the no-Z3 profile, where no load asks a solver.
fn with_solver(mut key: Value, budget: Budget) -> Value {
    if let Some(solver) = kink_native::solver_value(budget.backend_options()) {
        key["smt"] = solver;
    }
    key
}

/// The connection memo key of one connection question (`crate::coverage`, "Argued
/// obligations"): whether the invariant applied to the cells at `cells` (KORE cell paths) of
/// the axiom `axiom`'s left-hand side, the function `symbol`, excludes `valuation` there, under
/// the execution digest `execution` (the definition the question is asked of, without positions,
/// which no answer reads), kink's build `build` (which fixes kink-native's query, the linked
/// k-rust and its simplifier) and the solver of `budget`. The answer is a function of these: the
/// question is built from the compiled axiom and the function's equations alone, and decided on
/// the proof route by the solver the key names.
pub fn connection_key(
    execution: &Value,
    build: Sha256Digest,
    budget: Budget,
    axiom: &str,
    valuation: &Value,
    symbol: &str,
    cells: &[Vec<String>],
) -> Value {
    with_solver(
        json!({
            "version": CONNECTION_MEMO_VERSION,
            "evaluation": build.to_string(),
            "kink": kink_campaign::kink_identity(),
            "execution": execution,
            "axiom": axiom,
            "valuation": valuation,
            "symbol": symbol,
            "cells": cells,
        }),
        budget,
    )
}

/// Where the connection memo keeps the answer under `key`. The key decides what a record may be
/// used for; the path only finds it.
pub fn connection_path(cache: &Path, key: &Value) -> std::path::PathBuf {
    cache
        .join(MEMO_DIRECTORY)
        .join("connections")
        .join(format!("{}.json", sha256(canonical_json(key).as_bytes())))
}

/// The connection answer stored under exactly `key` at `path`.
pub fn read_connection(path: &Path, key: &Value) -> Option<Value> {
    read(path, CONNECTION_MEMO_VERSION, key)
}

/// Store the connection answer `answer` under `key` at `path`.
pub fn write_connection(store: &Store, path: &Path, key: &Value, answer: &Value) {
    write(store, path, CONNECTION_MEMO_VERSION, key, answer);
}

/// The evidence memo key of one program's evidence run of an invariant (`crate::coverage`,
/// "Waived obligations"): the program's result key `result` (the execution digest, the program,
/// the budget, the stop, kink's build and identity: what its baseline run is a function of), the
/// invariant's `identity` (its function's symbol and its cells' paths in that definition), and
/// the labels of the rules before whose steps it is read, `rules`. What the run reads is a
/// function of these: the run is the program's baseline run with only those points observed,
/// and each value is the function's evaluation on the proof route with no solver.
pub fn evidence_key(result: &Value, identity: &Value, rules: &[String]) -> Value {
    json!({
        "version": EVIDENCE_MEMO_VERSION,
        "result": result,
        "invariant": identity,
        "rules": rules,
    })
}

/// Where the evidence memo keeps the record under `key`. The key decides what a record may be
/// used for; the path only finds it.
pub fn evidence_path(cache: &Path, key: &Value) -> std::path::PathBuf {
    cache
        .join(MEMO_DIRECTORY)
        .join("evidence")
        .join(format!("{}.json", sha256(canonical_json(key).as_bytes())))
}

/// The evidence record stored under exactly `key` at `path`.
pub fn read_evidence(path: &Path, key: &Value) -> Option<Value> {
    read(path, EVIDENCE_MEMO_VERSION, key)
}

/// Store the evidence record `record` under `key` at `path`.
pub fn write_evidence(store: &Store, path: &Path, key: &Value, record: &Value) {
    write(store, path, EVIDENCE_MEMO_VERSION, key, record);
}

/// Where the resolution memo keeps the record of `mutation` under the specification digest
/// `spec`. The key decides what a record may be used for; the path only finds it.
pub fn resolution_path(
    cache: &Path,
    spec: Sha256Digest,
    mutation: &Mutation,
) -> std::path::PathBuf {
    cache
        .join(MEMO_DIRECTORY)
        .join("resolutions")
        .join(spec.to_string())
        .join(format!(
            "{}.json",
            sha256(canonical_json(&mutation_entry(mutation)).as_bytes())
        ))
}

/// Where the compiled baseline memo keeps the compiled artifacts of the specification digest
/// `spec`.
pub fn baseline_path(cache: &Path, spec: Sha256Digest) -> std::path::PathBuf {
    cache
        .join(MEMO_DIRECTORY)
        .join("baseline")
        .join(format!("{spec}.bin"))
}

/// Where the census memo keeps the census of the specification digest `spec`.
pub fn census_path(cache: &Path, spec: Sha256Digest) -> std::path::PathBuf {
    cache
        .join(MEMO_DIRECTORY)
        .join("census")
        .join(format!("{spec}.json"))
}

/// Where the whole-text memo keeps k-rust's whole-text report of the specification digest `spec`.
pub fn whole_text_path(cache: &Path, spec: Sha256Digest) -> std::path::PathBuf {
    cache
        .join(MEMO_DIRECTORY)
        .join("whole_text")
        .join(format!("{spec}.json"))
}

fn record_sha256(domain: &str, key: &Value, value: &Value) -> Sha256Digest {
    payload_digest(
        domain,
        canonical_json(&json!({"key": key, "value": value})).as_bytes(),
    )
}

/// The stored value under exactly `key` at `path`: `None` when the file is missing or
/// unreadable, is not a memo record, names another key, or does not carry its own digest.
pub(crate) fn read(path: &Path, domain: &str, key: &Value) -> Option<Value> {
    let record = parse_json(&fs::read_to_string(path).ok()?).ok()?;
    let value = record.get("value")?;
    (record["schema"] == MEMO_SCHEMA
        && record["key"] == *key
        && record["record_sha256"].as_str()
            == Some(record_sha256(domain, key, value).to_string().as_str()))
    .then(|| value.clone())
}

/// Write `value` under `key` at `path`. A memo that cannot be written is only a later
/// recomputation, so a failure is not reported.
pub(crate) fn write(store: &Store, path: &Path, domain: &str, key: &Value, value: &Value) {
    let _ = store.write_json(
        path,
        &json!({
            "schema": MEMO_SCHEMA,
            "key": key,
            "value": value,
            "record_sha256": record_sha256(domain, key, value).to_string(),
        }),
    );
}

/// The facts stored under exactly `key` at `path`.
pub fn read_facts(path: &Path, key: &Value) -> Option<Facts> {
    Facts::from_value(&read(path, RESOLUTION_MEMO_VERSION, key)?)
}

/// Store `facts` under `key` at `path`, when they are [`Facts::memoisable`].
pub fn write_facts(store: &Store, path: &Path, key: &Value, facts: &Facts) {
    if facts.memoisable() {
        write(store, path, RESOLUTION_MEMO_VERSION, key, &facts.value());
    }
}

/// The outcome of reading a stored compiled baseline memo ([`read_baseline_checked`]).
#[derive(Debug)]
pub enum BaselineRead {
    /// No file exists at the memo path.
    Missing,
    /// A well-formed memo exists at the path, but its header names another key (e.g. an older
    /// build, kink semantics identity, or solver budget).
    OtherKey,
    /// A file exists at the path, but is truncated, unreadable, has an invalid header/schema, or
    /// matches `key` while failing length, SHA-256, or artifact decoding.
    Corrupt(String),
    /// The stored compiled baseline matched `key` and decoded cleanly.
    Hit(Box<k_rust::kompile::CompiledKoreArtifacts>),
}

/// Inspect the compiled baseline memo at `path` against `key`, distinguishing a missing/stale
/// entry from a corrupted one so `--verify` can report corruption without overwriting.
pub fn read_baseline_checked(path: &Path, key: &Value) -> BaselineRead {
    let bytes = match fs::read(path) {
        Ok(bytes) => bytes,
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => return BaselineRead::Missing,
        Err(err) => return BaselineRead::Corrupt(format!("could not read baseline memo: {err}")),
    };
    let Some(prefix) = bytes.get(..8).and_then(|s| <[u8; 8]>::try_from(s).ok()) else {
        return BaselineRead::Corrupt("truncated baseline memo header length".into());
    };
    let Ok(header_len) = usize::try_from(u64::from_le_bytes(prefix)) else {
        return BaselineRead::Corrupt("invalid baseline memo header length".into());
    };
    let Some(body_start) = 8usize.checked_add(header_len) else {
        return BaselineRead::Corrupt("baseline memo header length overflow".into());
    };
    let Some(header_bytes) = bytes.get(8..body_start) else {
        return BaselineRead::Corrupt("truncated baseline memo header".into());
    };
    let Ok(header) = serde_json::from_slice::<Value>(header_bytes) else {
        return BaselineRead::Corrupt("baseline memo header is not valid JSON".into());
    };
    if header.get("schema").and_then(Value::as_str) != Some(BASELINE_MEMO_SCHEMA) {
        return BaselineRead::Corrupt("baseline memo header has unexpected schema".into());
    }
    if header.get("version").and_then(Value::as_str) != Some(BASELINE_MEMO_VERSION)
        || header.get("key") != Some(key)
    {
        return BaselineRead::OtherKey;
    }
    let Some(payload_len) = header
        .get("payload_len")
        .and_then(Value::as_u64)
        .and_then(|n| usize::try_from(n).ok())
    else {
        return BaselineRead::Corrupt("baseline memo header missing payload_len".into());
    };
    let Some(payload) = bytes.get(body_start..) else {
        return BaselineRead::Corrupt("baseline memo missing payload".into());
    };
    if payload.len() != payload_len {
        return BaselineRead::Corrupt(format!(
            "baseline memo payload length {} differs from header {}",
            payload.len(),
            payload_len
        ));
    }
    let expected_sha = header.get("payload_sha256").and_then(Value::as_str);
    if expected_sha != Some(sha256(payload).to_string().as_str()) {
        return BaselineRead::Corrupt("baseline memo payload digest mismatch".into());
    }
    match kink_native::decode_compiled_artifacts(payload) {
        Some(artifacts) => BaselineRead::Hit(Box::new(artifacts)),
        None => BaselineRead::Corrupt("baseline memo payload failed to decode".into()),
    }
}

/// The compiled baseline artifacts stored under exactly `key` at `path`: `None` when missing,
/// unreadable, framed improperly, naming another key, or failing its payload digest or decode.
pub fn read_baseline(path: &Path, key: &Value) -> Option<k_rust::kompile::CompiledKoreArtifacts> {
    match read_baseline_checked(path, key) {
        BaselineRead::Hit(artifacts) => Some(*artifacts),
        BaselineRead::Missing | BaselineRead::OtherKey | BaselineRead::Corrupt(_) => None,
    }
}

/// Atomically store `artifacts` under `key` at `path` using a length-prefixed binary envelope.
/// A memo that cannot be encoded faithfully or written is silently skipped (next run recompiles).
pub fn write_baseline(
    store: &Store,
    path: &Path,
    key: &Value,
    artifacts: &k_rust::kompile::CompiledKoreArtifacts,
    source_table: &k_rust::provenance::SourceTable,
) {
    let Some(payload) = kink_native::encode_compiled_artifacts(artifacts, source_table) else {
        return;
    };
    let header = canonical_json(&json!({
        "schema": BASELINE_MEMO_SCHEMA,
        "version": BASELINE_MEMO_VERSION,
        "key": key,
        "payload_len": payload.len(),
        "payload_sha256": sha256(&payload).to_string(),
    }));
    let header_bytes = header.as_bytes();
    let Some(total) = 8usize
        .checked_add(header_bytes.len())
        .and_then(|n| n.checked_add(payload.len()))
    else {
        return;
    };
    let mut out = Vec::with_capacity(total);
    out.extend_from_slice(&(header_bytes.len() as u64).to_le_bytes());
    out.extend_from_slice(header_bytes);
    out.extend_from_slice(&payload);
    let _ = store.write_bytes(path, &out);
}

/// The census stored under exactly `key` at `path`.
pub fn read_census(path: &Path, key: &Value) -> Option<DeclarationCensus> {
    DeclarationCensus::from_value(&read(path, CENSUS_MEMO_VERSION, key)?)
}

/// Store `census` under `key` at `path`.
pub fn write_census(store: &Store, path: &Path, key: &Value, census: &DeclarationCensus) {
    write(store, path, CENSUS_MEMO_VERSION, key, &census.value());
}

/// The whole-text report stored under exactly `key` at `path`.
pub fn read_whole_text(path: &Path, key: &Value) -> Option<crate::whole_text::WholeText> {
    crate::whole_text::WholeText::from_memo_value(&read(path, WHOLE_TEXT_MEMO_VERSION, key)?)
}

/// Store `whole_text` under `key` at `path`, when it is [`crate::whole_text::WholeText::memoisable`].
pub fn write_whole_text(
    store: &Store,
    path: &Path,
    key: &Value,
    whole_text: &crate::whole_text::WholeText,
) {
    if let Some(value) = whole_text.to_memo_value() {
        write(store, path, WHOLE_TEXT_MEMO_VERSION, key, &value);
    }
}

/// Whether every source file of the admitted load still has, in the manifest's directory
/// `directory`, the SHA-256 the load recorded: the condition under which the files resolution
/// would read are the ones the specification digest names. Read before any resolution record.
pub fn sources_unchanged(directory: &Path, loaded: &LoadedSource) -> bool {
    loaded.files.iter().all(|file| {
        fs::read(directory.join(&file.name)).is_ok_and(|bytes| sha256(&bytes) == file.sha256)
    })
}
