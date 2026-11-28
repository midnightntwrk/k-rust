//! An end the LLVM backend wrote for a native case, read by meaning
//! (`k_rust::llvm_wrap::normalize_llvm_end`), as the JSON the binding returns.
//!
//! The module uses no Node-API item, so `tests/llvm_end.rs` compiles it on its own: this crate's
//! library has no test harness (its code links against Node's symbols).

use k_rust::kore::json as kore_json;
use k_rust::llvm_wrap::{FloatSpelling, normalize_llvm_end_spelled as normalize_spelled};
use serde_json::{Value, json};

/// [`k_rust::llvm_wrap::normalize_llvm_end`] as JSON: `finals`, the set of finals the end
/// `end_text` denotes, each a KORE JSON v1 document (a string), each once, in one order (k-rust's
/// `Pattern` order), as krust's own answer gives its `finals`; and `floats`, each Float domain
/// value LLVM wrote in another text than its canonical one, `{sort, written, canonical}`, once per
/// sort and text.
///
/// # Errors
///
/// A definition or an end that does not parse; a `\dv` at a sort the definition does not declare;
/// and a Float `\dv` with no canonical text, each naming the value and why.
pub fn normalize_llvm_end(definition_text: &str, end_text: &str) -> Result<String, String> {
    normalize_llvm_end_spelled(definition_text, end_text, FloatSpelling::Canonical)
}

/// [`normalize_llvm_end`] with each Float domain value in kore.k's spelling
/// (`k_rust::llvm_wrap::FloatSpelling::KoreK`): `floats` gives `{sort, written, canonical}` with
/// `canonical` that spelling, and a NaN or an infinity is kept as written.
///
/// # Errors
///
/// As [`normalize_llvm_end`], and a Float `\dv` above range or with no canonical text.
pub fn normalize_llvm_end_kore_spelling(
    definition_text: &str,
    end_text: &str,
) -> Result<String, String> {
    normalize_llvm_end_spelled(definition_text, end_text, FloatSpelling::KoreK)
}

fn normalize_llvm_end_spelled(
    definition_text: &str,
    end_text: &str,
    spelling: FloatSpelling,
) -> Result<String, String> {
    let end = normalize_spelled(definition_text, end_text, spelling)
        .map_err(|error| error.to_string())?;
    let finals = end
        .finals
        .iter()
        .map(|pattern| kore_json::to_string(pattern).map_err(|error| error.to_string()))
        .collect::<Result<Vec<_>, _>>()?;
    let floats: Vec<Value> = end
        .floats
        .iter()
        .map(|float| {
            json!({
                "sort": float.sort,
                "written": float.written,
                "canonical": float.canonical,
            })
        })
        .collect();
    Ok(json!({ "finals": finals, "floats": floats }).to_string())
}
