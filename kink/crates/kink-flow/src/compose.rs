//! The run lock composed from runs of parts of a mutation list (`kink-flow run FLOW.toml
//! MUTATIONS --from DOCUMENT... --lock FILE [--locked]`).
//!
//! `run --lock FILE` writes the `[run]` section only after a run that judged every mutation of
//! its list ([`crate::lock`]): a run of `--only` judges its selection, so it writes nothing. A
//! list measured in parts (several `--only` runs, on one host or several) has its verdicts in
//! several run documents. `run --from` writes the lock those parts decide without running
//! anything: it builds the document a run of the whole list gives where the lock reads it (each
//! mutation's row, in list order, and the run's header and program rows) and settles the lock
//! with it exactly as a whole run does ([`Lock::settle`]), so the section is the same rendering,
//! by the same writer, with the same clock rule.
//!
//! This is sound because a run's row is a function of its own mutation's resolution and of the
//! run's inputs (the specification, the corpus, the budget, the solver and the record), never of
//! which other mutations the run selected: `--only` resolves, searches and judges each selected
//! mutation exactly as a run of the whole list does ([`crate::search`]). So the parts compose
//! where they share those inputs, and the composition refuses, writing nothing, unless:
//!
//! - every document is a run of `--only` of the list given (`selection.list_sha256` is the
//!   list's [`MutationList::identity_sha256`], and `selection.list`, every id it judged in list
//!   order, is the same in each), that a corpus error did not stop, that no `--program`
//!   selection narrowed, with an admitted specification and no `--verify` mismatch;
//! - every document agrees with the first on what its verdicts are a function of
//!   ([`AGREED`]): the specification (`spec.digest`, `spec.files`, `spec.execution_digest`),
//!   kink's version map and k-rust's revision, the result schema, the solver `profile` and Z3
//!   build, the work budget, the schedule, the projections and their domains, the definition;
//!   and on each program row the lock reads (its expectation verdict, and whether the clock
//!   stopped its baseline);
//! - the documents together hold a row for every mutation of the list, and a mutation two
//!   documents hold has the same verdict in each ([`verdict`]).
//!
//! kink's own build (`kink_build`, which names the architecture and the compiler) may differ: no
//! row or header line of the section depends on it. The section states the solver `profile` and,
//! under Z3, the Z3 build (`z3_version`, `z3_library_sha256`), which are compared; under the
//! portable profile a verdict is a function of the inputs above, which is why one committed
//! lock is checked by `run --locked` on any host. Each document's build is printed.
//!
//! The parts should be run against the record the composition writes: a run tries each
//! recorded killer first ([`Lock::killers`]), so parts run against another record may name
//! another killing program than a whole run would; such a lock is still a fixed point (each
//! killer kills, so the next run keeps it), but it is not the bytes a whole run writes.
//!
//! `untargeted_rules` is not in the lock: the section states no rule, so a lock composed from
//! parts is the whole run's, and the output says the rules no mutation targets were not
//! computed, as a run of `--only` does.

use crate::{
    lock::{Lock, LockKind, Settle},
    manifest::FlowManifest,
    mutation::MutationList,
    results::cache_directory,
    search::RunOptions,
    verdicts::{expectation_rows, rendered_killed_by, rendered_projection, rendered_reason},
};
use serde_json::{Value, json};
use std::{collections::BTreeMap, path::Path};

/// The member of a run document of `--only` that records the selection and the list it was
/// made from: `{only, list_sha256, list}` ([`MutationList::identity_sha256`]).
pub const SELECTION: &str = "selection";

/// The members of a run document every part must state as the first does, each by its JSON
/// pointer: what a row and the section's header are a function of (module documentation).
pub const AGREED: [&str; 14] = [
    "/schema",
    "/result_schema_version",
    "/kink",
    "/k_rust_revision",
    "/spec/digest",
    "/spec/files",
    "/spec/execution_digest",
    "/profile",
    "/z3",
    "/work_factor",
    "/schedule",
    "/projections",
    "/projection_domains",
    "/definition",
];

/// What the lock reads of a run row, and the clock rule with it: the status, the reason of a
/// mutation its author must fix, the horizon, the killer and the attested set of a killed row,
/// the entries under each projection, and the programs whose run on the mutant the clock
/// stopped. Two parts that hold one mutation must give it the same.
#[must_use]
pub fn verdict(row: &Value) -> Value {
    let killed = row["status"] == "killed";
    json!({
        "status": row["status"],
        "reason": rendered_reason(row),
        "horizon": row["horizon"],
        "killer": if killed { row["killer"].clone() } else { Value::Null },
        "killed_by": rendered_killed_by(row),
        "projections": row["projections"]
            .as_array()
            .map(|entries| entries.iter().map(rendered_projection).collect::<Vec<_>>()),
        "clock_stopped": crate::clock::mutant_timeouts(row),
    })
}

/// What the lock reads of a document's program rows: each expectation row
/// ([`expectation_rows`]), and the programs whose baseline the clock stopped, which the clock
/// rule reads.
fn program_verdicts(document: &Value) -> Value {
    let stopped = document["programs"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|row| crate::clock::baseline_stopped(row))
        .filter_map(|row| row["id"].as_str())
        .collect::<Vec<_>>();
    json!({
        "expectations": expectation_rows(document),
        "baselines_stopped": stopped,
    })
}

/// Why `document` (named `name`) is not a part a lock can be composed from, or `None`.
fn not_a_part(name: &str, document: &Value, list_sha256: &str) -> Option<String> {
    if document["schema"] != crate::report::RUN_SCHEMA {
        return Some(format!("{name}: schema: not a run document"));
    }
    if document["scope"] == crate::search::BASELINES_ONLY {
        return Some(format!(
            "{name}: scope: a baselines-only run judges no mutation"
        ));
    }
    if !document["stopped"].is_null() {
        return Some(format!(
            "{name}: stopped: a corpus error stopped the run, so some selected mutation has no \
             row"
        ));
    }
    if document["spec"]["outcome"] != "admitted" {
        return Some(format!(
            "{name}: spec.outcome: the specification was not admitted"
        ));
    }
    if document["mismatches"]
        .as_array()
        .is_some_and(|mismatches| !mismatches.is_empty())
    {
        return Some(format!(
            "{name}: mismatches: --verify found a stored record that differs"
        ));
    }
    if document["lock"]["reason"] == crate::search::PROGRAMS_REASON
        || !document[crate::search::PROGRAMS_SELECTED].is_null()
    {
        return Some(format!(
            "{name}: programs_selected: a run on a selection of programs decides no whole-corpus \
             verdict"
        ));
    }
    let selection = &document[SELECTION];
    if !selection.is_object() {
        return Some(format!(
            "{name}: {SELECTION}: absent: not a run of --only by a kink that records its list; \
             run the part again"
        ));
    }
    if selection["list_sha256"] != list_sha256 {
        return Some(format!(
            "{name}: {SELECTION}.list_sha256: the run was of another mutation list than the one \
             given ({} here, {list_sha256} given)",
            selection["list_sha256"]
        ));
    }
    if !selection["list"].is_array() {
        return Some(format!("{name}: {SELECTION}.list: not an array of ids"));
    }
    None
}

/// The run document of the whole list that `documents` (each a name and a run document of
/// `--only`) decide together, for the list whose identity is `list_sha256`: the first
/// document's members, its mutation rows replaced by every part's, in list order, with no lock
/// and no selection; or why they do not compose (module documentation).
///
/// # Errors
///
/// The refusal names the document and the member, or the mutation.
pub fn compose(list_sha256: &str, documents: &[(String, Value)]) -> Result<Value, String> {
    let Some((first_name, first)) = documents.first() else {
        return Err("--from needs at least one run document".to_owned());
    };
    for (name, document) in documents {
        if let Some(reason) = not_a_part(name, document, list_sha256) {
            return Err(reason);
        }
    }
    let list = &first[SELECTION]["list"];
    let programs = program_verdicts(first);
    for (name, document) in &documents[1..] {
        for pointer in AGREED {
            if document.pointer(pointer) != first.pointer(pointer) {
                return Err(format!(
                    "{name}: {}: differs from {first_name}'s",
                    pointer.trim_start_matches('/').replace('/', ".")
                ));
            }
        }
        if document[SELECTION]["list"] != *list {
            return Err(format!(
                "{name}: {SELECTION}.list: the list's ids differ from {first_name}'s"
            ));
        }
        if program_verdicts(document) != programs {
            return Err(format!(
                "{name}: programs: a program's expectation verdict, or whether the clock stopped \
                 its baseline, differs from {first_name}'s"
            ));
        }
    }
    let ids = list
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(Value::as_str)
        .collect::<Vec<_>>();
    let mut rows = BTreeMap::<&str, (&str, &Value)>::new();
    for (name, document) in documents {
        for row in document["mutations"].as_array().into_iter().flatten() {
            let Some(id) = row["id"].as_str() else {
                return Err(format!("{name}: mutations: a row has no id"));
            };
            if !ids.contains(&id) {
                return Err(format!(
                    "{name}: mutations: {id} is not a mutation of the list"
                ));
            }
            match rows.get(id) {
                Some((other, held)) if verdict(held) != verdict(row) => {
                    return Err(format!(
                        "{name}: mutations: {id}: its verdict differs from {other}'s"
                    ));
                }
                Some(_) => {}
                None => {
                    rows.insert(id, (name, row));
                }
            }
        }
    }
    let mut mutations = Vec::with_capacity(ids.len());
    for id in &ids {
        let Some((_, row)) = rows.get(id) else {
            return Err(format!(
                "mutation {id}: no document holds its row: run it (--only {id}) and give that \
                 document too"
            ));
        };
        mutations.push((*row).clone());
    }
    let mut whole = first.clone();
    whole["mutations"] = Value::Array(mutations);
    whole["lock"] = Value::Null;
    whole["stopped"] = Value::Null;
    if let Some(object) = whole.as_object_mut() {
        object.remove(SELECTION);
    }
    Ok(whole)
}

/// `kink-flow run FLOW.toml MUTATIONS --from DOCUMENT... --lock FILE [--locked]`: compose the
/// documents ([`compose`]) and settle the lock with the result as a run of the whole list does
/// ([`Lock::settle`]). The document is `{documents, lock, not_checked}`, each document by its
/// path, `kink_build` and number of rows; or `{documents, refused, lock}` where they do not
/// compose, the lock unwritten.
#[must_use]
pub fn command(manifest: &FlowManifest, mutations: &Path, options: &RunOptions) -> (Value, bool) {
    let lock_path = options.lock.as_deref().unwrap_or_else(|| Path::new(""));
    let mut documents = Vec::new();
    let refused = |documents: &[(String, Value)], reason: String| {
        (
            json!({
                "documents": listed(documents),
                "refused": reason,
                "lock": crate::lock::not_written(lock_path, "refused"),
            }),
            false,
        )
    };
    for path in &options.from {
        let name = path.display().to_string();
        let read = std::fs::read_to_string(path)
            .map_err(|e| format!("{name}: cannot read: {e}"))
            .and_then(|text| {
                serde_json::from_str::<Value>(&text)
                    .map_err(|e| format!("{name}: not a JSON document: {e}"))
            });
        match read {
            Ok(document) => documents.push((name, document)),
            Err(reason) => return refused(&documents, reason),
        }
    }
    let list = match MutationList::read(mutations) {
        Ok(list) => list,
        Err(e) => return refused(&documents, format!("{}: {e}", mutations.display())),
    };
    let whole = match compose(&list.identity_sha256(), &documents) {
        Ok(whole) => whole,
        Err(reason) => return refused(&documents, reason),
    };
    let named = whole["definition"]["name"].as_str();
    if named.is_some() && named != manifest.definition.as_deref() {
        return refused(
            &documents,
            format!(
                "definition: the documents are of {}, the flow of {}",
                named.unwrap_or_default(),
                manifest
                    .definition
                    .as_deref()
                    .unwrap_or("no named definition")
            ),
        );
    }
    // The lock as a run reads it (`crate::search::session`), and the store a run writes it
    // with.
    let lock = match Lock::read_for(lock_path, LockKind::Run, manifest.definition.as_deref()) {
        Ok(lock) => lock
            .with_assumed_totals(&manifest.assumed_totals)
            .with_underspecified(&manifest.underspecified_functions)
            .with_hook_modules(&manifest.hook_modules),
        Err(detail) => {
            let mut document = refused(&documents, format!("{}: {detail}", lock_path.display())).0;
            document["lock"] = crate::lock::refused_value(lock_path, &detail);
            return (document, false);
        }
    };
    let store = kink_corpus::Store::new(cache_directory(manifest, options.cache.as_deref()));
    let (value, written) = lock.settle(
        &store,
        &whole,
        Settle {
            locked: options.locked,
            verify: false,
            only: &[],
            stopped: false,
        },
    );
    (
        json!({
            "documents": listed(&documents),
            "lock": value,
            "not_checked": {
                "untargeted_rules": "the rules no mutation targets are not in the lock, and the \
                                     parts (runs of --only) did not compute them: a run without \
                                     --only lists them",
            },
        }),
        written,
    )
}

/// Each document by its path, the build that ran it and its number of rows.
fn listed(documents: &[(String, Value)]) -> Vec<Value> {
    documents
        .iter()
        .map(|(name, document)| {
            json!({
                "path": name,
                "kink_build": document["kink_build"],
                "k_rust_revision": document["k_rust_revision"],
                "mutations": document["mutations"].as_array().map_or(0, Vec::len),
            })
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    const LIST: &str = "list-digest";

    fn part(ids: &[&str], killer: &str) -> Value {
        json!({
            "schema": crate::report::RUN_SCHEMA,
            "result_schema_version": "v",
            "kink": {"a": "1"},
            "k_rust_revision": "r",
            "kink_build": format!("build-{killer}"),
            "spec": {"outcome": "admitted", "digest": "s", "files": [], "execution_digest": "e"},
            "profile": "no-z3",
            "z3": null,
            "work_factor": 4,
            "schedule": "first-kill",
            "stopped": null,
            "mismatches": [],
            "lock": {"reason": "only"},
            "programs": [{"id": "p", "class": "end", "expectation": {"verdict": "holds"}}],
            "mutations": ids.iter().map(|id| json!({
                "id": id, "status": "killed", "killer": killer, "executed": [],
            })).collect::<Vec<_>>(),
            SELECTION: {"only": ids, "list_sha256": LIST, "list": ["a", "b", "c"]},
        })
    }

    fn named(parts: Vec<Value>) -> Vec<(String, Value)> {
        parts
            .into_iter()
            .enumerate()
            .map(|(index, part)| (format!("kill-{index}.json"), part))
            .collect()
    }

    #[test]
    fn parts_compose_in_list_order() {
        let whole = compose(
            LIST,
            &named(vec![part(&["c", "a"], "p"), part(&["b"], "p")]),
        )
        .unwrap();
        let ids = whole["mutations"]
            .as_array()
            .unwrap()
            .iter()
            .map(|row| row["id"].as_str().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(ids, ["a", "b", "c"]);
        assert!(whole.get(SELECTION).is_none());
        assert!(whole["lock"].is_null());
    }

    #[test]
    fn a_mutation_no_part_holds_is_refused() {
        let error = compose(LIST, &named(vec![part(&["a"], "p"), part(&["c"], "p")])).unwrap_err();
        assert!(
            error.starts_with("mutation b: no document holds its row"),
            "{error}"
        );
    }

    #[test]
    fn parts_that_disagree_on_a_row_are_refused() {
        let error = compose(
            LIST,
            &named(vec![part(&["a", "b"], "p"), part(&["b", "c"], "q")]),
        )
        .unwrap_err();
        assert_eq!(
            error,
            "kill-1.json: mutations: b: its verdict differs from kill-0.json's"
        );
        // The same verdict twice composes, whatever else differs (a timing, the build).
        let mut again = part(&["b", "c"], "p");
        again["mutations"][0]["call_wall_ms"] = json!(7);
        assert!(compose(LIST, &named(vec![part(&["a", "b"], "p"), again])).is_ok());
    }

    #[test]
    fn parts_of_another_specification_or_list_are_refused() {
        let mut other = part(&["b", "c"], "p");
        other["spec"]["digest"] = json!("t");
        let error = compose(LIST, &named(vec![part(&["a"], "p"), other])).unwrap_err();
        assert_eq!(
            error,
            "kill-1.json: spec.digest: differs from kill-0.json's"
        );
        let error = compose("another", &named(vec![part(&["a", "b", "c"], "p")])).unwrap_err();
        assert!(
            error.starts_with("kill-0.json: selection.list_sha256:"),
            "{error}"
        );
        let mut unrecorded = part(&["a", "b", "c"], "p");
        unrecorded.as_object_mut().unwrap().remove(SELECTION);
        let error = compose(LIST, &named(vec![unrecorded])).unwrap_err();
        assert!(
            error.starts_with("kill-0.json: selection: absent"),
            "{error}"
        );
        let mut expectation = part(&["b", "c"], "p");
        expectation["programs"][0]["expectation"]["verdict"] = json!("does-not-hold");
        let error = compose(LIST, &named(vec![part(&["a"], "p"), expectation])).unwrap_err();
        assert!(error.starts_with("kill-1.json: programs:"), "{error}");
    }

    #[test]
    fn a_differing_kink_build_composes() {
        let whole = compose(
            LIST,
            &named(vec![part(&["a", "b"], "p"), part(&["c"], "q")]),
        );
        assert!(whole.is_ok(), "{whole:?}");
    }
}
