//! kore.k's spelling of a Float literal's value (`k_rust_domain::kore_k_float_text`), as the JSON
//! the binding returns.
//!
//! The module uses no Node-API item, so `tests/float_text.rs` compiles it on its own: this crate's
//! library has no test harness (its code links against Node's symbols).

use k_rust_domain::kore_k_float_text as spell;
use serde_json::json;

/// [`k_rust_domain::kore_k_float_text`] of `literal` (a Float `\dv`'s string, suffix included) as
/// JSON: `{"text": T}` with kore.k's spelling `T` of the value the literal names (for a literal
/// above its format's range, its own rational's exact decimal, unrounded, and `pNxM`; writing it
/// adds no size bound, so a huge exponent meets the process's memory bound, though the reading
/// still declines a literal beyond `MAX_FLOAT_CANONICAL_BITS` or with a decimal exponent of more
/// than 20 digits as `"unreadable"`), or
/// `{"refused": K, "reason": R}` when it writes none, `K` one of
/// - `"nan"`: a NaN, left raw, since one text would erase a computed NaN's sign (the open point
///   `float-nan-sign-after-negation`, decided `rest`);
/// - `"infinity"`: an infinity, left raw (which value an infinity token names is open in kore.k);
/// - `"unreadable"`: a literal with no canonical Float text (outside FLOAT-SYNTAX, a format field of
///   0, or a format or size k-rust declines), `R` naming which.
#[must_use]
pub fn kore_k_float_text(literal: &str) -> String {
    match spell(literal) {
        Ok(text) => json!({ "text": text }),
        Err(refusal) => json!({ "refused": refusal.kind(), "reason": refusal.to_string() }),
    }
    .to_string()
}
