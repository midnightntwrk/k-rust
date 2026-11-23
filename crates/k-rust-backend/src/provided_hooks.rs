//! The record of the provided hooks a proof evaluated: the hooks whose values, as some hook table's
//! provider gives them, the proof's verdict may depend on.
//!
//! A provided hook (one a definition's hook table serves, `crate::hook_table`) is a parameter of
//! the proof: its provider is one function among the many its entry admits. Leaving an
//! application of it unevaluated treats it as an uninterpreted function of its arguments, which
//! holds whatever the provider is; reading its value, its `\bottom`, or a definedness its
//! declaration does not state makes the verdict hold of this provider only. A proof states which
//! hooks it read so ([`ProofResult::provided_hooks`](crate::proof::ProofResult::provided_hooks)).
//!
//! # The record
//!
//! A thread-local set of entry names, open while a `Scope` is alive. Every evaluation of a
//! proof runs on the proof's thread (`crate::evaluation`), so the thread's set sees all of them.
//! It only grows while open: no evaluation inside removes a name, whether its work was kept,
//! discarded or set aside, so it over-reports speculative work, which is sound, and never depends
//! on a caller judging which work decided nothing. That is why it is not a
//! [`PathFact`](crate::path_facts::PathFact): a proof opens no path-facts run, the normal-forms
//! memo refuses to record a simplification that noted a fact, and `discarded` and `aside` drop
//! notes by design.
//!
//! A scope opened inside an open one shares its set: it starts with every name the enclosing scope
//! holds, and every name it adds stays when it closes. So a proof inside a proof reports at least
//! what the enclosing proof had read when it began, which covers any result a memo shared by
//! both serves it (an over-report, sound), and the enclosing proof keeps every name the inner one
//! read. The set is dropped only when the outermost scope closes, so nothing passes from one
//! proof to the next on the thread.
//!
//! # What is recorded
//!
//! The composition of a hook's evaluation (`builtin::evaluate_composed`) records the served entry
//! at every exit for an application the table serves, except where the exit reads nothing of the
//! provider beyond its entry's declaration (`records`).

use std::{cell::RefCell, collections::BTreeSet, marker::PhantomData};

use crate::{
    builtin::{BuiltinResult, HookResult, UnsupportedHookReason},
    hook_table::HookHost,
};

/// The provided hooks an evaluation read, each by its entry's name (`KRYPTO.keccak256`, also for
/// an application of its alias `HASH.keccak256`), in order.
pub type ProvidedHooks = BTreeSet<String>;

thread_local! {
    /// The open record: the depth of the open scopes and their shared set; `None` when none is
    /// open.
    static RECORD: RefCell<Option<(usize, ProvidedHooks)>> = const { RefCell::new(None) };
}

/// An open record of the provided hooks evaluated on this thread. It closes when dropped, on every
/// exit of the frame that holds it, an unwinding one included.
#[must_use = "the record is open only while the scope is alive"]
pub(crate) struct Scope {
    /// Not `Send` or `Sync`: the scope closes this thread's record.
    _thread: PhantomData<*const ()>,
}

impl Scope {
    /// Open a record, or enter the open one, whose names this scope then holds too.
    pub(crate) fn open() -> Self {
        RECORD.with_borrow_mut(|record| match record {
            Some((depth, _)) => *depth += 1,
            None => *record = Some((1, ProvidedHooks::new())),
        });
        Self {
            _thread: PhantomData,
        }
    }

    /// Every name recorded so far, those the enclosing scopes held when this one opened included.
    pub(crate) fn evaluated(&self) -> ProvidedHooks {
        RECORD.with_borrow(|record| {
            record
                .as_ref()
                .map(|(_, hooks)| hooks.clone())
                .unwrap_or_default()
        })
    }
}

impl Drop for Scope {
    fn drop(&mut self) {
        RECORD.with_borrow_mut(|record| {
            if let Some((depth, _)) = record {
                *depth -= 1;
                if *depth == 0 {
                    *record = None;
                }
            }
        });
    }
}

/// Whether a record is open on this thread.
pub(crate) fn is_open() -> bool {
    RECORD.with_borrow(Option::is_some)
}

/// Add `name`, a served entry's name, to the open record; nothing when none is open.
pub(crate) fn record(name: &str) {
    RECORD.with_borrow_mut(|record| {
        if let Some((_, hooks)) = record
            && !hooks.contains(name)
        {
            hooks.insert(name.to_owned());
        }
    });
}

/// Run `work` with a record of its own, and return what it returns with the names its
/// evaluations recorded: exactly those, whatever record is open around it. A result kept beyond
/// the open scopes (a definition's load, an answer cache) states with that set what it read.
///
/// The set is the work's own, not the difference of the enclosing record after and before it:
/// the record holds a name once, so a name the enclosing record already held when `work`
/// evaluated it again would be missing from such a difference, and the kept result would
/// under-report it. Every name the work recorded is added to the enclosing record when it ends
/// (on an unwinding exit too), so that record still holds every name evaluated while it was open.
///
/// A scope opened inside `work` shares the work's record, which starts empty: it does not see the
/// names the record around `work` held. A result served inside `work` from a memo filled outside
/// it is not in the set; the caller keeps the work clear of such memos (the backend's memos are
/// keyed by the definition's address, and a load builds a definition of its own).
pub(crate) fn capture<T>(work: impl FnOnce() -> T) -> (T, ProvidedHooks) {
    /// The enclosing record, restored with the work's names added when dropped.
    struct Restore(Option<Option<(usize, ProvidedHooks)>>);
    impl Drop for Restore {
        fn drop(&mut self) {
            if let Some(mut enclosing) = self.0.take() {
                RECORD.with_borrow_mut(|record| {
                    if let (Some((_, own)), Some((_, hooks))) = (record.take(), enclosing.as_mut())
                    {
                        hooks.extend(own);
                    }
                    *record = enclosing;
                });
            }
        }
    }
    let restore =
        Restore(Some(RECORD.with_borrow_mut(|record| {
            record.replace((1, ProvidedHooks::new()))
        })));
    let value = work();
    let own = RECORD.with_borrow(|record| {
        record
            .as_ref()
            .map(|(_, hooks)| hooks.clone())
            .unwrap_or_default()
    });
    drop(restore);
    (value, own)
}

/// The record of one evaluation of an application of `hook` by the composition
/// (`builtin::evaluate_composed`): when dropped, it records the entry of `host`'s table that serves
/// `hook`, if any, into the open record, unless the exit that returned the result found it
/// exempt ([`Evaluation::exit`], [`records`]). An exit that does not pass through
/// [`Evaluation::exit`], such as a failure or a stop propagated with `?`, is recorded.
#[must_use = "the evaluation is recorded when the guard is dropped"]
pub(crate) struct Evaluation<'a> {
    host: &'a HookHost,
    hook: &'a str,
    total: bool,
    recorded: bool,
}

impl<'a> Evaluation<'a> {
    /// The evaluation of an application of `hook`, at a symbol declared `total` or not, by the
    /// host that serves it (`host`).
    pub(crate) fn enter(host: &'a HookHost, hook: &'a str, total: bool) -> Self {
        Self {
            host,
            hook,
            total,
            recorded: true,
        }
    }

    /// `result`, the result the evaluation returns, recorded unless [`records`] exempts it.
    pub(crate) fn exit(mut self, result: HookResult<BuiltinResult>) -> HookResult<BuiltinResult> {
        self.recorded = records(&result, self.total);
        result
    }
}

impl Drop for Evaluation<'_> {
    fn drop(&mut self) {
        if self.recorded
            && is_open()
            && let Some(name) = crate::hook_table::served_entry_name(self.host, self.hook)
        {
            record(name);
        }
    }
}

/// Whether `result`, the composition's result of an application of a served hook at a symbol
/// declared `total` or not (`total`), is recorded: every result but two.
///
/// - `NotApplicable`: the application is left as written, an uninterpreted function of its
///   arguments, which holds of every provider.
/// - An unspecified result whose `defined` is the declaration's `total` (the composition's
///   withheld chosen value, and its undescribed `\bottom` at a `total` symbol): it leaves the
///   application unevaluated too. Its readers take it as defined exactly where `defined` is set
///   (`builtin::evaluated_definedness`, `deferred::defined_without_value`), so with `defined`
///   equal to `total` they read only the symbol's declaration: defined at a `total` symbol, which
///   every admissible provider is, and of unknown definedness at a partial one.
///
/// Recorded, so: a value and a `\bottom`, the provider's or the entry's declared mismatch
/// outcome; a failure or a stop of the evaluation; an unspecified result defined at a partial
/// symbol, a definedness learned from the provider; and every other unsupported result, which a
/// reader may take as defined (`ResultTooLarge`) or which the table does not give today.
pub(crate) fn records(result: &HookResult<BuiltinResult>, total: bool) -> bool {
    match result {
        Ok(BuiltinResult::NotApplicable) => false,
        Ok(BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified { defined, .. })) => {
            *defined != total
        }
        _ => true,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        builtin::{BuiltinError, Undefinedness},
        stop::Unwind,
        term::Term,
    };

    fn names(names: &[&str]) -> ProvidedHooks {
        names.iter().map(|name| (*name).to_owned()).collect()
    }

    #[test]
    fn nothing_is_recorded_without_an_open_scope() {
        record("TOY.a");
        assert!(!is_open());
        let scope = Scope::open();
        assert_eq!(scope.evaluated(), ProvidedHooks::new());
    }

    #[test]
    fn a_scope_is_dropped_when_it_closes_and_the_next_starts_empty() {
        {
            let scope = Scope::open();
            record("TOY.a");
            record("TOY.a");
            assert_eq!(scope.evaluated(), names(&["TOY.a"]));
        }
        assert!(!is_open());
        let scope = Scope::open();
        record("TOY.b");
        assert_eq!(scope.evaluated(), names(&["TOY.b"]));
    }

    #[test]
    fn a_nested_scope_shares_the_enclosing_record() {
        let outer = Scope::open();
        record("TOY.a");
        {
            let inner = Scope::open();
            assert_eq!(inner.evaluated(), names(&["TOY.a"]));
            record("TOY.b");
            assert_eq!(inner.evaluated(), names(&["TOY.a", "TOY.b"]));
        }
        assert!(is_open());
        record("TOY.c");
        assert_eq!(outer.evaluated(), names(&["TOY.a", "TOY.b", "TOY.c"]));
    }

    #[test]
    fn an_unwinding_scope_closes() {
        let unwound = std::panic::catch_unwind(|| {
            let _scope = Scope::open();
            record("TOY.a");
            panic!("an unwinding proof");
        });
        assert!(unwound.is_err());
        assert!(!is_open());
        let outer = Scope::open();
        let unwound = std::panic::catch_unwind(|| {
            let _inner = Scope::open();
            record("TOY.b");
            panic!("an unwinding inner proof");
        });
        assert!(unwound.is_err());
        assert!(is_open());
        assert_eq!(outer.evaluated(), names(&["TOY.b"]));
        drop(outer);
        assert!(!is_open());
    }

    #[test]
    fn a_capture_with_no_record_open_holds_its_names_and_leaves_none_open() {
        let ((), captured) = capture(|| {
            assert!(is_open());
            record("TOY.a");
        });
        assert_eq!(captured, names(&["TOY.a"]));
        assert!(!is_open());
    }

    /// A name the enclosing record already holds is captured when the work evaluates it again,
    /// which the difference of the enclosing record after and before the work would miss; one
    /// it holds that the work does not evaluate is not; and the enclosing record keeps them all.
    #[test]
    fn a_capture_holds_what_its_work_recorded_and_adds_it_to_the_enclosing_record() {
        let outer = Scope::open();
        record("TOY.a");
        record("TOY.b");
        let ((), captured) = capture(|| {
            let inner = Scope::open();
            assert_eq!(inner.evaluated(), ProvidedHooks::new());
            record("TOY.a");
            record("TOY.c");
        });
        assert_eq!(captured, names(&["TOY.a", "TOY.c"]));
        assert_eq!(outer.evaluated(), names(&["TOY.a", "TOY.b", "TOY.c"]));
        let ((), nested) = capture(|| {
            let ((), inner) = capture(|| record("TOY.d"));
            assert_eq!(inner, names(&["TOY.d"]));
            record("TOY.e");
        });
        assert_eq!(nested, names(&["TOY.d", "TOY.e"]));
        assert_eq!(
            outer.evaluated(),
            names(&["TOY.a", "TOY.b", "TOY.c", "TOY.d", "TOY.e"])
        );
        drop(outer);
        assert!(!is_open());
    }

    #[test]
    fn an_unwinding_capture_restores_the_enclosing_record() {
        let outer = Scope::open();
        record("TOY.a");
        let unwound = std::panic::catch_unwind(|| {
            capture(|| {
                let _inner = Scope::open();
                record("TOY.b");
                panic!("an unwinding load");
            })
        });
        assert!(unwound.is_err());
        assert_eq!(outer.evaluated(), names(&["TOY.a", "TOY.b"]));
        drop(outer);
        assert!(!is_open());
        let unwound = std::panic::catch_unwind(|| capture::<()>(|| panic!("an unwinding load")));
        assert!(unwound.is_err());
        assert!(!is_open());
    }

    #[test]
    fn every_result_but_an_unevaluated_one_the_declaration_explains_is_recorded() {
        let unspecified = |defined| {
            Ok(BuiltinResult::Unsupported(
                UnsupportedHookReason::Unspecified {
                    detail: String::new(),
                    defined,
                },
            ))
        };
        for total in [false, true] {
            assert!(!records(&Ok(BuiltinResult::NotApplicable), total));
            assert!(!records(&unspecified(total), total), "{total}");
            assert!(records(&unspecified(!total), total), "{total}");
            assert!(records(&Ok(BuiltinResult::Value(Term::int(1))), total));
            for undefinedness in [Undefinedness::Stated, Undefinedness::Undescribed] {
                assert!(records(&Ok(BuiltinResult::Bottom(undefinedness)), total));
            }
            for reason in [
                UnsupportedHookReason::NotImplemented,
                UnsupportedHookReason::ResultTooLarge {
                    detail: String::new(),
                },
                UnsupportedHookReason::ArgumentOutOfRange {
                    detail: String::new(),
                },
            ] {
                assert!(records(&Ok(BuiltinResult::Unsupported(reason)), total));
            }
            let failed: HookResult<BuiltinResult> =
                Err(Unwind::Fail(Box::new(BuiltinError::HookFailed {
                    hook: "TOY.a".into(),
                    provider: "toy".into(),
                    message: String::new(),
                })));
            assert!(records(&failed, total));
        }
    }
}
