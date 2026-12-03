//! krust's own record of a native case, run directly (`k_rust::direct_answer`), for an adapter of
//! the native flow (`krs/semantics/kore/native/adapters/krust-direct.mts`). The refusal-reason
//! table, the run and the record's document are k-rust's; this module only hands the document
//! over as JSON, so that the adapter routes the answer and never composes K or KORE text.

use k_rust::backend::ReadingModeArg;
use k_rust::direct_answer::{Budget, direct_record_under};
use napi::{Error, Result};
use napi_derive::napi;

/// krust's record of the native case of the KORE text `definitionKore`, its module `moduleName`
/// and the start pattern `startKore`, by a `final` search bounded at `maxDepth` steps and at
/// `maxBreadth` states of its frontier, in reading mode `readingMode` (`"strict"`, the default,
/// or `"default"`), as the JSON of
/// `k_rust::direct_answer::RecordDocument`: `{answer, finals?, reason?, reasons?, cause?,
/// readings, parameter?, parameters?, sort?, picks}`, `answer` one of `finals`, `refused`, `unsupported`,
/// `exhausted`, `nomodel`, `could-not-apply` (below), `unwritable` (`sort` the collection sort as
/// KORE text, `reason` the entry, the two members `EndKind::Unwritable` reads), `undetermined`
/// (`reason` the entry with its part, `kk:t423-unstated-fact-conditional-end (7)`, the one
/// argument of kore.k's `undetermined(String)`, and no `finals`); each final a KORE JSON v1
/// document (a string); `reason` (of `refused`, `unsupported`, `unwritable` and `undetermined`)
/// the entry's full id or the ticket as `{value, kast, text}` (the K `String` token kore.k's
/// answer holds, as KAST JSON v4 and as K text); `reasons` (of `nomodel` only, in place of `reason`) the
/// set of the entries' full ids, never empty, each once, sorted by `value` in code-point order,
/// each `{value, kast, text}` as `reason` is: the elements of the K `Set` kore.k's `nomodel(_)`
/// holds, a singleton included (`krustNomodelTermNative` writes the whole answer term from their
/// `value`s); `readings` the full ids (`kk:<entry>#<reading>`, or
/// `kk:<entry>/<point>#<reading>` for a parameter with a point) of the readings the run used,
/// sorted, each once; `picks` the distinct ones among them that are krust's own picks at a
/// registry row whose choice gives `rest`, each `{row, pick}` (the row's registry name, the
/// pick's name), sorted, `[]` when none (`readings` lists them too).
///
/// `readings`, when given and not empty, are named readings, each a reading id
/// `kk:<entry>#<reading>` or `kk:<entry>/<point>#<reading>`
/// (`k_rust::direct_answer::direct_record_under`): the run takes each at its point, in either
/// mode, and reads the points they do not name as `readingMode` says; the record's `readings`
/// lists them whole beside those the run took, and `picks` names none of them. Where krust
/// cannot apply one (its code has no path that takes that reading, the definition's load read
/// the parameter by another reading, or a step at it computes by another reading), `answer` is
/// `could-not-apply`, with `cause` and `parameter` (the registry parameter's name), or, where the
/// run stopped at a step open at several named parameters together, `parameters` (their names, in
/// the registry's row order) in place of `parameter`, and `readings` is `[]`.
///
/// A run that gives no answer (a stop of the host, a defect of krust) throws, with the reason,
/// as does a malformed `readings`: an id that names no open point or no reading of it, an entry
/// of several points named without its point, or two readings of one point.
#[napi]
pub fn krust_direct_answer_native(
    definition_kore: String,
    module_name: String,
    start_kore: String,
    max_depth: u32,
    max_breadth: u32,
    reading_mode: Option<String>,
    readings: Option<Vec<String>>,
) -> Result<String> {
    let mode = match reading_mode.as_deref() {
        None | Some("strict") => ReadingModeArg::Strict,
        Some("default") => ReadingModeArg::Default,
        Some(other) => {
            return Err(Error::from_reason(format!(
                "readingMode is {other:?}, not \"strict\" or \"default\""
            )));
        }
    };
    let record = direct_record_under(
        &definition_kore,
        &module_name,
        &start_kore,
        Budget {
            max_depth: u64::from(max_depth),
            max_breadth: usize::try_from(max_breadth).unwrap_or(usize::MAX),
        },
        mode,
        readings.as_deref().unwrap_or_default(),
    )
    .and_then(|record| record.document())
    .map_err(|failure| Error::from_reason(failure.to_string()))?;
    serde_json::to_string(&record).map_err(|error| Error::from_reason(error.to_string()))
}

/// kore.k's answer `nomodel(S)` of a theory with no model, `S` the K `Set` of the entries' full
/// ids `entries` (a nomodel record's `reasons`, by their `value`s), as KAST JSON v4, built by
/// k-rust's one builder (`k_rust::direct_answer::nomodel_term`): a function of the set, so the
/// ids' order and repetitions do not change it. Print it with `printKastNative`. An empty
/// `entries` throws: a theory has no model by at least one ruling.
#[napi]
pub fn krust_nomodel_term_native(entries: Vec<String>) -> Result<String> {
    crate::nomodel_term::nomodel_term_json(&entries).map_err(Error::from_reason)
}
