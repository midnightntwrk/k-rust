//! Reading a reference start and a reference search result: one pattern read against a
//! definition's signature, the solutions of a search result, and the heads a pattern applies.
//! Each is a thin wrapper over `k-rust-kore`; patterns cross the binding as KORE JSON v1.

use k_rust::kore::{json as kore_json, query, search_result, validity};
use napi::Result;
use napi_derive::napi;

use crate::{NativeKoreDefinition, napi_error};

#[napi]
impl NativeKoreDefinition {
    /// The KORE JSON v1 pattern `pattern_json` read against the declarations the module `module`
    /// sees (`kore::validity::read_pattern`), as the JSON object `{sort, violation, sortMatches}`:
    /// `sort`, the pattern's sort as KORE JSON v1 writes a sort, or `null` where it cannot be
    /// known; `violation`, its first violation of kore-syntax.md's pattern conditions, shaped as
    /// `validity()`'s but without `sentence`, or `null` where the pattern reads; and
    /// `sortMatches`, whether `sort` is known and is the KORE JSON v1 sort `expected_sort_json`,
    /// compared structurally, or `null` where no sort is expected. A pattern reads only where
    /// `violation` is `null`: a sort is reported beside a violation below the root, and a sort
    /// mismatch is no violation. Throws where the definition declares no module `module`, or
    /// several, or where `expected_sort_json` is no sort.
    #[napi(js_name = "patternViolation")]
    pub fn pattern_violation(
        &self,
        module: String,
        pattern_json: String,
        expected_sort_json: Option<String>,
    ) -> Result<String> {
        let pattern = kore_json::from_str(&pattern_json).map_err(napi_error)?;
        let expected = expected_sort_json
            .as_deref()
            .map(validity::read_sort_json)
            .transpose()
            .map_err(napi_error)?;
        let reading =
            validity::read_pattern(&self.definition, &module, &pattern).map_err(napi_error)?;
        Ok(k_rust::json_tree::to_string(
            &validity::pattern_reading_node(&reading, expected.as_ref()),
            false,
        ))
    }
}

/// The solutions of the search result `result_json` (KORE JSON v1) for the element variable named
/// `variable` (`kore::search_result::solutions`), as a JSON list in written order: each
/// `{configuration, predicate}`, both KORE JSON v1 documents, `predicate` `null` where the
/// solution is a bare binding. `\bottom` gives `[]`. Throws, naming the form and the disjunct,
/// for every other form.
#[napi]
pub fn search_solutions_native(result_json: String, variable: String) -> Result<String> {
    let result = kore_json::from_str(&result_json).map_err(napi_error)?;
    let found = search_result::solutions(&result, &variable).map_err(napi_error)?;
    Ok(k_rust::json_tree::to_string(
        &search_result::solutions_node(&found),
        false,
    ))
}

/// The free variables of the KORE JSON v1 pattern `pattern_json` (`Pattern::free_variables`):
/// each element or set variable with an occurrence that no binder of that variable encloses, once,
/// as a JSON array of KORE JSON v1 variable patterns in the order of `Variable`'s `Ord` (kind, name,
/// sort). The pattern is ground exactly where the array is empty.
#[napi]
pub fn free_variables_native(pattern_json: String) -> Result<String> {
    let pattern = kore_json::from_str(&pattern_json).map_err(napi_error)?;
    let variables = pattern
        .free_variables()
        .into_iter()
        .map(|variable| kore_json::to_value(&k_rust::kore::ast::Pattern::Variable(variable)))
        .collect::<std::result::Result<Vec<_>, _>>()
        .map_err(napi_error)?;
    serde_json::to_string(&variables).map_err(napi_error)
}

/// The distinct names of the heads (symbols or aliases) the KORE JSON v1 pattern `pattern_json`
/// applies anywhere in it, sorted (`kore::query::applied_symbols`).
#[napi]
pub fn applied_symbols_native(pattern_json: String) -> Result<Vec<String>> {
    let pattern = kore_json::from_str(&pattern_json).map_err(napi_error)?;
    Ok(query::applied_symbols(&pattern)
        .into_iter()
        .map(str::to_owned)
        .collect())
}
