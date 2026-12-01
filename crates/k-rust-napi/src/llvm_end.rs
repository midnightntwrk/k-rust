//! An end the LLVM backend wrote for a native case, read by meaning
//! (`k_rust::llvm_wrap::normalize_llvm_end`), and an end's finals with each Float domain value in
//! kore.k's spelling, then in normal form (`normalize_end_kore_spelling`), as the JSON the binding
//! returns.
//!
//! The module uses no Node-API item, so `tests/llvm_end.rs` compiles it on its own: this crate's
//! library has no test harness (its code links against Node's symbols).

use k_rust::kore::ast::Definition;
use k_rust::kore::{canonical::CollectionLaws, end_form, json as kore_json, validity};
use k_rust::llvm_wrap::{
    FloatRespelled, FloatSpelling, normalize_llvm_end_spelled as normalize_spelled,
    respell_float_dvs,
};
use serde_json::{Value, json};

/// [`k_rust::llvm_wrap::normalize_llvm_end`] as JSON: `finals`, the set of finals the end
/// `end_text` denotes, each a KORE JSON v1 document (a string), each once, in one order (k-rust's
/// `Pattern` order), as krust's own answer gives its `finals`; and `floats`, each Float domain
/// value LLVM wrote in another text than its canonical one, `{sort, written, canonical}`, once per
/// sort and text.
///
/// `sort_json`, a KORE JSON v1 sort, is the end's sort (the start's): a final whose own sort LLVM
/// wrote as `(null)` is read at it (`k_rust::llvm_wrap::normalize_llvm_end_spelled`).
///
/// # Errors
///
/// A definition or an end that does not parse, or `sort_json` no sort; a `\dv` at a sort the
/// definition does not declare; a Float `\dv` with no canonical text; and a sort written `(null)`
/// that is no final's own or with no `sort_json`, each naming the value and why.
pub fn normalize_llvm_end(
    definition_text: &str,
    end_text: &str,
    sort_json: Option<&str>,
) -> Result<String, String> {
    normalize_llvm_end_spelled(
        definition_text,
        end_text,
        sort_json,
        FloatSpelling::Canonical,
    )
}

/// [`normalize_llvm_end`] with each Float domain value in kore.k's spelling
/// (`k_rust::llvm_wrap::FloatSpelling::KoreK`): `floats` gives `{sort, written, canonical}` with
/// `canonical` that spelling (for an above-range literal, its own rational's exact decimal and
/// `pNxM`), and a NaN or an infinity is kept as written.
///
/// # Errors
///
/// As [`normalize_llvm_end`], and a Float `\dv` with no canonical text.
pub fn normalize_llvm_end_kore_spelling(
    definition_text: &str,
    end_text: &str,
    sort_json: Option<&str>,
) -> Result<String, String> {
    normalize_llvm_end_spelled(definition_text, end_text, sort_json, FloatSpelling::KoreK)
}

fn normalize_llvm_end_spelled(
    definition_text: &str,
    end_text: &str,
    sort_json: Option<&str>,
    spelling: FloatSpelling,
) -> Result<String, String> {
    let sort = sort_json
        .map(validity::read_sort_json)
        .transpose()
        .map_err(|error| error.to_string())?;
    let end = normalize_spelled(definition_text, end_text, sort.as_ref(), spelling)
        .map_err(|error| error.to_string())?;
    let finals = documents(&end.finals)?;
    Ok(json!({ "finals": finals, "floats": floats_json(&end.floats) }).to_string())
}

/// The end `finals_json` (each a KORE JSON v1 pattern) of the start `start_json` (a KORE JSON v1
/// pattern) at the end's sort `sort_json` (a KORE JSON v1 sort) of a case whose definition is
/// `definition`, as JSON `{finals, floats}`:
///
/// 1. in each final, every `\dv` at a sort `definition` declares with `hook{}("FLOAT.Float")` is
///    written in kore.k's spelling of its value (`k_rust::llvm_wrap::respell_float_dvs` with
///    `FloatSpelling::KoreK`, as [`normalize_llvm_end_kore_spelling`] writes it), a NaN or an
///    infinity kept as written; every other `\dv` is kept as written. `floats` lists each value
///    respelled, `{sort, written, canonical}`, once per sort and text, as
///    [`normalize_llvm_end_kore_spelling`]'s `floats` does;
/// 2. the respelled finals are put in the normal form of a conditioned end under `definition`'s
///    collection laws (`kore::end_form::normalize_end`, the start's free variables kept as
///    written), so finals told apart only by two spellings of one Float value are merged.
///    `finals` holds them as KORE JSON v1 documents (strings).
///
/// # Errors
///
/// A document that is no pattern, `sort_json` no sort; a `\dv` at a sort `definition` does not
/// declare or at a sort variable; a Float `\dv` that is unreadable, naming it and why; and a
/// final with a free variable that is not the start's, an unbound name.
pub fn normalize_end_kore_spelling(
    definition: &Definition,
    sort_json: &str,
    finals_json: &[String],
    start_json: &str,
) -> Result<String, String> {
    let sort = validity::read_sort_json(sort_json).map_err(|error| error.to_string())?;
    let start = kore_json::from_str(start_json).map_err(|error| error.to_string())?;
    let written = finals_json
        .iter()
        .map(|document| kore_json::from_str(document).map_err(|error| error.to_string()))
        .collect::<Result<Vec<_>, _>>()?;
    let (respelled, floats) = respell_float_dvs(definition, &written, FloatSpelling::KoreK)
        .map_err(|refusal| refusal.0)?;
    let normal = end_form::normalize_end(
        &sort,
        &respelled,
        &start,
        &CollectionLaws::of(definition),
    )
    .map_err(|unbound| unbound.to_string())?;
    let finals = documents(&normal)?;
    Ok(json!({ "finals": finals, "floats": floats_json(&floats) }).to_string())
}

/// Each of `patterns` as a KORE JSON v1 document.
fn documents(patterns: &[k_rust::kore::ast::Pattern]) -> Result<Vec<String>, String> {
    patterns
        .iter()
        .map(|pattern| kore_json::to_string(pattern).map_err(|error| error.to_string()))
        .collect()
}

/// The `floats` entries both ends' JSON gives: `{sort, written, canonical}` each.
fn floats_json(floats: &[FloatRespelled]) -> Vec<Value> {
    floats
        .iter()
        .map(|float| {
            json!({
                "sort": float.sort,
                "written": float.written,
                "canonical": float.canonical,
            })
        })
        .collect()
}
