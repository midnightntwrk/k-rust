//! kore.k's answer of a theory with no model, `nomodel(S)` (`k_rust::direct_answer::nomodel_term`),
//! as the KAST JSON v4 the binding returns, so that an adapter builds the answer from the entries'
//! ids with k-rust's one builder and never composes K text.
//!
//! The module uses no Node-API item, so `tests/nomodel_term.rs` compiles it on its own: this
//! crate's library has no test harness (its code links against Node's symbols).

/// [`k_rust::direct_answer::nomodel_term`] of the entries' full ids `entries`, as KAST JSON v4:
/// `nomodel(S)`, `S` the K `Set` of the ids, each the K `String` the record's `reasons` give an
/// element as. The term is a function of the set: the ids' order and repetitions do not change it.
///
/// # Errors
/// The builder's refusal of an empty `entries` (a theory has no model by at least one ruling, so
/// an answer that names none is a defect of the caller), or the KAST writer's error.
pub fn nomodel_term_json(entries: &[String]) -> Result<String, String> {
    let term = k_rust::direct_answer::nomodel_term(entries.iter().map(String::as_str))
        .map_err(|failure| failure.to_string())?;
    k_rust::kast::json::to_string(&term).map_err(|error| error.to_string())
}
