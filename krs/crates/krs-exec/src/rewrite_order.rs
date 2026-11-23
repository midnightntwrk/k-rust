//! What a host that builds its own backend from a [`CompiledStage`] needs of it to take the run
//! path a run of this crate takes: the main module and the order of the rewrite rules.
//!
//! A step that follows one path where several rules of one priority apply takes the first of
//! them, so the order in which a backend tries them is part of what a run does. This crate orders
//! them by `origin::choice_key`, which reads the sentences' provenance (`backend_in_item_order`
//! in the crate root). A host that has the KORE definition but not the provenance, such as
//! k-rust-wasm in the browser, cannot compute that key, so it is given the order as data:
//! [`CompiledStage::item_rewrite_order`], computed here with that same key.

use crate::{CompiledStage, origin};

impl CompiledStage {
    /// The module of the definition a run's backend is created on.
    #[must_use]
    pub fn main_module(&self) -> &str {
        &self.frontend_definition.main_module
    }

    /// The `UNIQUE_ID`s of the stage's sentences that a KRS item writes, in the order of
    /// `origin::choice_key`: by the first such item in item order, then by `UNIQUE_ID`.
    ///
    /// A run of this crate sorts the rewrite rules of each priority by the key
    /// `(no item, item, UNIQUE_ID)`. That order is given by this list and the rule "a rule whose
    /// `UNIQUE_ID` is at index `i` is keyed `(i, UNIQUE_ID)`, any other `(usize::MAX, UNIQUE_ID)`"
    /// (k-rust-wasm's `createBackendWasm` with `rewriteOrder`):
    ///
    /// - two rules an item writes compare by their places here, and the list is sorted by the
    ///   full key;
    /// - a rule an item writes is listed, so it precedes every rule no item writes, which the key
    ///   puts last;
    /// - two rules no item writes compare by `UNIQUE_ID` under both keys;
    /// - two rules with one `UNIQUE_ID` share one provenance entry, hence one key under both, and
    ///   both sorts are stable.
    ///
    /// The list names every sentence an item writes, claims and equations included, which a
    /// rewrite order never looks up; it is a function of the stage alone.
    #[must_use]
    pub fn item_rewrite_order(&self) -> Vec<String> {
        let mut keyed = self
            .provenance
            .iter()
            .map(|(unique_id, provenance)| origin::choice_key(Some(provenance), unique_id))
            .filter(|(no_item, _, _)| !no_item)
            .collect::<Vec<_>>();
        keyed.sort();
        keyed
            .into_iter()
            .map(|(_, _, unique_id)| unique_id)
            .collect()
    }
}
