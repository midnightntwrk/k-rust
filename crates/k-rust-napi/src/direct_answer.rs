//! krust's own record of a native case, run directly (`k_rust::direct_answer`), for an adapter of
//! the native flow (`krs/semantics/kore/native/adapters/krust-direct.mts`). The refusal-reason
//! table, the run and the record's document are k-rust's; this module only hands the document
//! over as JSON, so that the adapter routes the answer and never composes K or KORE text.

use k_rust::backend::ReadingModeArg;
use k_rust::direct_answer::{Budget, direct_record};
use napi::{Error, Result};
use napi_derive::napi;

/// krust's record of the native case of the KORE text `definitionKore`, its module `moduleName`
/// and the start pattern `startKore`, by a `final` search bounded at `maxDepth` steps and at
/// `maxBreadth` states of its frontier, in reading mode `readingMode` (`"strict"`, the default,
/// or `"default"`), as the JSON of
/// `k_rust::direct_answer::RecordDocument`: `{answer, finals?, reason?, cause?, readings,
/// picks}`, `answer` one of `finals`, `refused`, `unsupported`, `exhausted`; each final a KORE
/// JSON v1 document (a string); `reason` the entry's full id or the ticket as
/// `{value, kast, text}` (the K `String` token kore.k's answer holds, as KAST JSON v4 and as K
/// text); `readings` the full ids (`kk:<entry>#<reading>`, or `kk:<entry>/<point>#<reading>`
/// for a parameter with a point) of the readings the run used, sorted, each once; `picks` the
/// distinct ones among them that are krust's own picks at a registry row whose choice gives
/// `rest`, each `{row, pick}` (the row's registry name, the pick's name), sorted, `[]` when none
/// (`readings` lists them too).
///
/// A run that gives no answer (a stop of the host, a defect of krust) throws, with the reason.
#[napi]
pub fn krust_direct_answer_native(
    definition_kore: String,
    module_name: String,
    start_kore: String,
    max_depth: u32,
    max_breadth: u32,
    reading_mode: Option<String>,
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
    let record = direct_record(
        &definition_kore,
        &module_name,
        &start_kore,
        Budget {
            max_depth: u64::from(max_depth),
            max_breadth: usize::try_from(max_breadth).unwrap_or(usize::MAX),
        },
        mode,
    )
    .and_then(|record| record.document())
    .map_err(|failure| Error::from_reason(failure.to_string()))?;
    serde_json::to_string(&record).map_err(|error| Error::from_reason(error.to_string()))
}
