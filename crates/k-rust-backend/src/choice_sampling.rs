//! A test-only seeded chooser for the values the definition leaves to the implementation
//! (docs/compatibility.md, "Implementation-chosen hook values").
//!
//! A run whose `implementationChosenValues` list is empty is read as the run of every model of
//! the definition. That holds when every evaluation that takes an open value notes a mark. To
//! test it, each site that computes such a value computes, under [`with_seed`], another value
//! some single model of the definition gives, and a run without a mark must be unchanged.
//!
//! Every choice is a function of the seed and of the application's arguments (the collection's
//! value, whose stored order is canonical; the substitution's terms; the rule), so one seed is
//! one model: one item, one zero, one destination format
//! for operands of two formats, one renaming of the binders of
//! each substitution, one association of each rule's fresh names, one integer per `Float2Int`
//! tie, one value per hook application outside its described domain, and a value of the sort
//! for each `\bottom` k-rust takes there where the hook's arguments give one.
//!
//! The listing order and the item of a map or set of two or more items (classes `order` and
//! `item`) have no site here: they are the open point collection-member-order
//! (kk:t451-collection-member-order), where every evaluation leaves the application unevaluated,
//! its own value in every model (`crate::builtin`'s `member_order`), so no value is taken, seed
//! or none, and a run there is unchanged by every seed.
//!
//! Two classes have no other value here. `literal`: a literal's element is fixed when the
//! definition is loaded, before any seed scope of a run, and the load runs in `Proof`, so no
//! execution computes it. `effect-order` is not a value. (Moved: `String2Token` of a text that
//! names no element of its sort was an `outside-domain` site the chooser left at k-rust's
//! `\bottom`; it is now the open point string-to-token-no-element, a registry reading whose
//! answer is the application left unevaluated, so no value of it is taken.) The matcher's refutation of
//! a list-update pattern (`matching::collections`) reads the evaluator's own `\bottom` through
//! the context-free `builtin::evaluate_hook`, which does not take the sampled value.
//!
//! Only the cargo feature `choice-sampling` (enabled by no shipped crate) has a seed; without it
//! [`seed`] is the constant `None`, every site computes k-rust's value, and nothing changes.

use crate::builtin::ChosenClass;

#[cfg(feature = "choice-sampling")]
use std::{
    cell::{Cell, RefCell},
    collections::BTreeMap,
    num::NonZeroU64,
};

#[cfg(feature = "choice-sampling")]
thread_local! {
    /// The seed of the innermost [`with_seed`] scope on this thread.
    static SEED: Cell<Option<u64>> = const { Cell::new(None) };
    /// Per class name, the open values a site took under a seed on this thread since the last
    /// [`take_counts`].
    static TAKEN: RefCell<BTreeMap<&'static str, u64>> = const { RefCell::new(BTreeMap::new()) };
}

/// Run `action` with every site computing an implementation-chosen value on this thread taking
/// the value `seed` chooses. Compilation and execution run on the calling thread, so the scope
/// must wrap both: a compile-time choice (the fresh counter's association) is read there.
#[cfg(feature = "choice-sampling")]
pub fn with_seed<T>(seed: NonZeroU64, action: impl FnOnce() -> T) -> T {
    struct Restore(Option<u64>);
    impl Drop for Restore {
        fn drop(&mut self) {
            SEED.set(self.0);
        }
    }
    let _restore = Restore(SEED.replace(Some(seed.get())));
    action()
}

/// The seed of the innermost [`with_seed`] scope on this thread, for a site outside this crate.
#[cfg(feature = "choice-sampling")]
pub fn current() -> Option<u64> {
    SEED.get()
}

/// The seed in force on this thread: that of the innermost [`with_seed`] scope, and always `None`
/// without the feature `choice-sampling`.
#[inline(always)]
pub(crate) fn seed() -> Option<u64> {
    #[cfg(feature = "choice-sampling")]
    {
        SEED.get()
    }
    #[cfg(not(feature = "choice-sampling"))]
    {
        None
    }
}

/// Count one value of `class` that a site took under the seed: the site's own condition, under
/// which the definition leaves the value open, held, and the seed chose the value, whichever it
/// chose (k-rust's own included). Nothing without the feature `choice-sampling`.
///
/// A value is counted where its mark is noted. Inside a `suspend`ed evaluation, which reads only
/// whether the application is defined (`crate::path_facts::suspend`), a value of an application
/// every model defines at defined arguments (`ChosenClass::defined_at_defined_arguments`, at the
/// declaration of the application under evaluation, `crate::builtin::declared_total`) decides
/// nothing that depends on which value was taken, so it does not reach the run's result and
/// neither its mark nor its count is kept: an unmarked run then takes no value. No argument
/// condition is needed here: application is pointwise, so over an argument that denotes nothing
/// the application denotes nothing whichever value was taken, and over defined arguments it is
/// defined whichever; either way its definedness is its arguments', not the pick's. One whose
/// definedness is open (`outside-domain` at a partial symbol) is the pick that evaluation reads,
/// so it is marked and counted.
#[inline(always)]
pub(crate) fn taken(class: ChosenClass) {
    #[cfg(feature = "choice-sampling")]
    {
        // The declaration is read last, only where the class may give no value and the
        // evaluation is suspended: nowhere else does the answer depend on it (kk:t400's rule).
        if crate::path_facts::suspended()
            && (!class.may_be_undefined() || crate::builtin::declared_total())
        {
            return;
        }
        TAKEN.with_borrow_mut(|taken| *taken.entry(class.name()).or_default() += 1);
    }
    #[cfg(not(feature = "choice-sampling"))]
    let _ = class;
}

/// [`taken`], for a site outside this crate (the compiler's fresh-counter association).
#[cfg(feature = "choice-sampling")]
pub fn note_taken(class: ChosenClass) {
    taken(class);
}

/// The open values each class's sites took under a seed on this thread since the last call, by
/// class name, and the count reset: a harness reads it around each compilation and run, so that
/// an unmarked run that took one shows a site that computed an open value without its mark.
#[cfg(feature = "choice-sampling")]
pub fn take_counts() -> BTreeMap<&'static str, u64> {
    TAKEN.take()
}

/// The index of the item a choice among `n >= 1` stored items takes.
pub(crate) fn item(seed: u64, n: usize) -> usize {
    (seed % n as u64) as usize
}

/// One binary choice, such as the other zero.
pub(crate) fn bit(seed: u64) -> bool {
    seed & 1 == 1
}

/// A second binary choice, independent of [`bit`]: whether an application k-rust leaves
/// undefined outside the inputs its description covers takes a value of its sort instead
/// (one of the alternatives a served hook's undescribed outcome offers). A site that may itself choose `\bottom` under [`bit`]
/// would compose with it, so that every combination is one model's.
pub(crate) fn defines(seed: u64) -> bool {
    seed & 2 == 2
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn items_stay_in_range() {
        for seed in 0..12 {
            for n in 2..9 {
                assert!(item(seed, n) < n);
            }
        }
    }
}
