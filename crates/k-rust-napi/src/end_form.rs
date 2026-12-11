//! The normal form of a conditioned end and its shape check (SCHEMA.md 2.3, "The normal form of
//! a conditioned end", k-rust-a8's CONDNF): thin wrappers over `k-rust-kore`'s
//! `kore::end_form`. Patterns and sorts cross the binding as KORE JSON v1.

use k_rust::kore::{canonical::CollectionLaws, end_form, json as kore_json, validity};
use napi::Result;
use napi_derive::napi;

use crate::{NativeKoreDefinition, napi_error};

/// Each KORE JSON v1 document of `finals_json` read as a pattern.
fn read_finals(finals_json: &[String]) -> Result<Vec<k_rust::kore::ast::Pattern>> {
    finals_json
        .iter()
        .map(|json| kore_json::from_str(json).map_err(napi_error))
        .collect()
}

#[napi]
impl NativeKoreDefinition {
    /// The normal form of the end `finals_json` (each a KORE JSON v1 pattern) of the start
    /// `start_json` (a KORE JSON v1 pattern) at the end's sort `sort_json` (a KORE JSON v1 sort),
    /// under this definition's collection laws (`kore::end_form::normalize_end`): each final's
    /// normal form, then the list stage (an `\or` at the end's sort split into finals, `\bottom`
    /// at it dropped, each final's bound variables renamed `VarAlpha<n>` and the start's free
    /// variables kept as written, duplicates merged, the list in one order). The finals are
    /// returned as KORE JSON v1 documents. Throws where a document is no pattern, `sort_json` no
    /// sort, or a final has a free variable that is not the start's (an unbound name).
    #[napi(js_name = "normalizeEnd")]
    pub fn normalize_end(
        &self,
        sort_json: String,
        finals_json: Vec<String>,
        start_json: String,
    ) -> Result<Vec<String>> {
        let sort = validity::read_sort_json(&sort_json).map_err(napi_error)?;
        let finals = read_finals(&finals_json)?;
        let start = kore_json::from_str(&start_json).map_err(napi_error)?;
        let laws = CollectionLaws::of(&self.definition);
        end_form::normalize_end(&sort, &finals, &start, &laws)
            .map_err(napi_error)?
            .iter()
            .map(|pattern| kore_json::to_string(pattern).map_err(napi_error))
            .collect()
    }

    /// [`Self::normalize_end`] after each `\dv` at a sort this definition declares with
    /// `hook{}("FLOAT.Float")` is written in kore.k's spelling of its value, a NaN or an infinity
    /// kept as written (`llvm_end::normalize_end_kore_spelling`), as the JSON `{finals, floats}`:
    /// `finals` KORE JSON v1 documents (strings), `floats` each value respelled, `{sort, written,
    /// canonical}`, as `normalizeLlvmEndKoreSpelling` gives them. Throws where a document is no
    /// pattern, `sort_json` no sort, a `\dv` is at an undeclared sort or a sort variable, or a
    /// Float `\dv` is unreadable, or a final has a free variable that is not the start's. An
    /// above-range Float is written as its own rational's exact decimal and `pNxM`.
    #[napi(js_name = "normalizeEndKoreSpelling")]
    pub fn normalize_end_kore_spelling(
        &self,
        sort_json: String,
        finals_json: Vec<String>,
        start_json: String,
    ) -> Result<String> {
        crate::llvm_end::normalize_end_kore_spelling(
            &self.definition,
            &sort_json,
            &finals_json,
            &start_json,
        )
        .map_err(napi_error)
    }

    /// Whether the written end `finals_json` of the start `start_json` at the end's sort
    /// `sort_json` is in normal form up to the names of its bound variables
    /// (`kore::end_form::is_normal_end`): its normal form is the written finals each with its
    /// bound variables renamed, the start's free variables kept, and no law applied, the list's
    /// order not counted. Throws where a document is no pattern, `sort_json` no sort, or a final
    /// has a free variable that is not the start's.
    #[napi(js_name = "isNormalEnd")]
    pub fn is_normal_end(
        &self,
        sort_json: String,
        finals_json: Vec<String>,
        start_json: String,
    ) -> Result<bool> {
        let sort = validity::read_sort_json(&sort_json).map_err(napi_error)?;
        let finals = read_finals(&finals_json)?;
        let start = kore_json::from_str(&start_json).map_err(napi_error)?;
        let laws = CollectionLaws::of(&self.definition);
        end_form::is_normal_end(&sort, &finals, &start, &laws).map_err(napi_error)
    }
}

/// The first final of the end `finals_json` (each a KORE JSON v1 pattern) at the end's sort
/// `sort_json` (a KORE JSON v1 sort) that fails the shape of a final
/// (`kore::end_form::end_shape_violation`), as the JSON object `{index, kind, operand, first,
/// found, message}` (`kore::end_form::shape_violation_node`), or `null` where every final has the
/// shape. A final may stand under `\exists` binders at the end's sort, each binding a variable
/// its state reads (a8, 2026-12-12, ENDFIX and ENDFIX2). Only the sorts a connective or predicate writes are compared; a term's own sort is
/// `KoreDefinition.patternViolation`'s question. Throws where a document is no pattern, or
/// `sort_json` no sort.
#[napi]
pub fn end_shape_violation_native(
    sort_json: String,
    finals_json: Vec<String>,
) -> Result<Option<String>> {
    let sort = validity::read_sort_json(&sort_json).map_err(napi_error)?;
    let finals = read_finals(&finals_json)?;
    Ok(
        end_form::end_shape_violation(&sort, &finals).map(|violation| {
            k_rust::json_tree::to_string(&end_form::shape_violation_node(&violation), false)
        }),
    )
}
