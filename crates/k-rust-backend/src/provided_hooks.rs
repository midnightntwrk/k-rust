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
//! # Captures
//!
//! A result kept beyond the work that computed it (the solver's typed answers, the memo of pure
//! hooks' results) can be served to a later proof that never reaches the evaluator. Such a
//! result keeps what its own computation read, collected by a `capture`, and every read it
//! serves adds that set again (`replay`). A capture is a set of its own, apart from the record:
//! the record's set cannot say what one computation read, because a name already in it when the
//! computation begins is not added again (the difference of two of its snapshots leaves that name
//! out), and the record may not be open at all (a request outside any proof fills a result a
//! later proof is served).
//!
//! # What is recorded
//!
//! The composition of a hook's evaluation (`builtin::evaluate_composed`) records the served entry
//! at every exit for an application the table serves, except where the exit reads nothing of the
//! provider beyond its entry's declaration (`records`). A name recorded goes to the open record
//! and to every open capture.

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
    /// The open captures, outermost first ([`capture`]).
    static CAPTURES: RefCell<Vec<ProvidedHooks>> = const { RefCell::new(Vec::new()) };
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

/// Whether a name recorded now goes anywhere: a record or a capture is open on this thread.
fn recording() -> bool {
    is_open() || CAPTURES.with_borrow(|captures| !captures.is_empty())
}

/// Add `name`, a served entry's name, to the open record and to every open capture; nothing
/// when none is open.
pub(crate) fn record(name: &str) {
    RECORD.with_borrow_mut(|record| {
        if let Some((_, hooks)) = record
            && !hooks.contains(name)
        {
            hooks.insert(name.to_owned());
        }
    });
    // Each capture is told even of a name the record already holds: it says what its own
    // computation read.
    CAPTURES.with_borrow_mut(|captures| {
        for hooks in captures.iter_mut() {
            if !hooks.contains(name) {
                hooks.insert(name.to_owned());
            }
        }
    });
}

/// Add every name of `hooks`, the set a [`capture`] collected for a result now served without
/// its computation, as [`record`] adds one; nothing when no record or capture is open.
pub(crate) fn replay(hooks: &ProvidedHooks) {
    if hooks.is_empty() || !recording() {
        return;
    }
    for name in hooks {
        record(name);
    }
}

/// Run `action`, and return with its result every provided hook it read: each name recorded
/// while it runs ([`record`], [`replay`]), whether or not a record is open and whatever the record
/// already held. The names also go to the open record and to the enclosing captures, as every
/// recorded name does, so a capture inside a capture is part of it. The capture closes when
/// `action` returns or unwinds.
pub(crate) fn capture<T>(action: impl FnOnce() -> T) -> (T, ProvidedHooks) {
    /// Closes the capture it opened, on every exit.
    struct Open {
        /// The capture's index in the stack.
        index: usize,
    }
    impl Drop for Open {
        fn drop(&mut self) {
            CAPTURES.with_borrow_mut(|captures| captures.truncate(self.index));
        }
    }
    impl Open {
        fn close(self) -> ProvidedHooks {
            let hooks = CAPTURES
                .with_borrow_mut(|captures| captures.get_mut(self.index).map(std::mem::take));
            hooks.unwrap_or_default()
        }
    }
    let open = Open {
        index: CAPTURES.with_borrow_mut(|captures| {
            captures.push(ProvidedHooks::new());
            captures.len() - 1
        }),
    };
    let result = action();
    (result, open.close())
}

/// Run `action` with a fresh capture detached from the open record and any enclosing captures,
/// returning its result and every provided hook it read without writing to the enclosing scope
/// unless the caller explicitly calls [`replay`]. Restores the enclosing record and captures on
/// normal return or unwind.
pub(crate) fn capture_detached<T>(action: impl FnOnce() -> T) -> (T, ProvidedHooks) {
    struct Restore {
        record: Option<(usize, ProvidedHooks)>,
        captures: Vec<ProvidedHooks>,
    }
    impl Drop for Restore {
        fn drop(&mut self) {
            RECORD.with_borrow_mut(|record| *record = self.record.take());
            CAPTURES.with_borrow_mut(|captures| *captures = std::mem::take(&mut self.captures));
        }
    }
    impl Restore {
        fn close(self) -> ProvidedHooks {
            let captured = CAPTURES.with_borrow_mut(|captures| {
                captures.first_mut().map(std::mem::take).unwrap_or_default()
            });
            drop(self);
            captured
        }
    }
    let saved_record = RECORD.with_borrow_mut(Option::take);
    let saved_captures = CAPTURES
        .with_borrow_mut(|captures| std::mem::replace(captures, vec![ProvidedHooks::new()]));
    let restore = Restore {
        record: saved_record,
        captures: saved_captures,
    };
    let result = action();
    (result, restore.close())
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
    declared_defined: crate::builtin::Totality,
    recorded: bool,
}

impl<'a> Evaluation<'a> {
    /// The evaluation of an application of `hook` by the host that serves it (`host`), which
    /// its declaration alone states defined exactly when `declared_defined` holds: its symbol is
    /// declared `total` and every argument is defined by its own construction ([`records`]).
    pub(crate) fn enter(
        host: &'a HookHost,
        hook: &'a str,
        declared_defined: impl Into<crate::builtin::Totality>,
    ) -> Self {
        Self {
            host,
            hook,
            declared_defined: declared_defined.into(),
            recorded: true,
        }
    }

    /// `result`, the result the evaluation returns, recorded unless [`records`] exempts it.
    ///
    /// The record asks nothing: a totality that rests on `functional{}()` alone
    /// (kk:t397-functional-attribute-alone) is asked where the result's definedness is used,
    /// if anywhere ([`crate::builtin::Totality::read`]), not to decide whether a provider is
    /// recorded. Where a site of this application asked it already, its answer is the
    /// declaration ([`crate::builtin::declared_total_as_asked`]); where none did, the result
    /// is recorded unless every reading's declaration exempts it, which over-reports the
    /// provider in the one reading under which it would be exempt (sound, as [`records`] says
    /// of a record beyond the declaration's statement).
    pub(crate) fn exit(mut self, result: HookResult<BuiltinResult>) -> HookResult<BuiltinResult> {
        let declared_defined = match self.declared_defined {
            crate::builtin::Totality::Stated(declared) => Some(declared),
            crate::builtin::Totality::RestsOnFunctionalAttribute => {
                crate::builtin::declared_total_as_asked()
            }
        };
        self.recorded = match declared_defined {
            Some(declared) => records(&result, declared),
            None => records(&result, true) || records(&result, false),
        };
        result
    }
}

impl Drop for Evaluation<'_> {
    fn drop(&mut self) {
        if self.recorded
            && recording()
            && let Some(name) = crate::hook_table::served_entry_name(self.host, self.hook)
        {
            record(name);
        }
    }
}

/// Whether `result`, the composition's result of an application of a served hook, is recorded:
/// every result but two. `declared_defined` is the definedness the application's declaration
/// alone states: its symbol is declared `total`, which gives a value at arguments that have
/// values, and every argument is defined by its own construction (`builtin::arguments_defined`).
/// Application is pointwise, so a `total` declaration states nothing of an application over an
/// argument of unknown definedness: `declared_defined` is `false` there.
///
/// - `NotApplicable`: the application is left as written, an uninterpreted function of its
///   arguments, which holds of every provider.
/// - An unspecified result whose `defined` is `declared_defined` (the composition's withheld
///   chosen value, and its undescribed `\bottom` at a `total` symbol): it leaves the
///   application unevaluated too. Its readers take it as defined exactly where `defined` is set
///   (`builtin::evaluated_definedness`, `deferred::defined_without_value`), so with `defined`
///   equal to `declared_defined` they read only the symbol's declaration and the arguments'
///   construction: defined at a `total` symbol over defined arguments, which every admissible
///   provider is, and of unknown definedness elsewhere.
///
/// Recorded, so: a value and a `\bottom`, the provider's or the entry's declared mismatch
/// outcome; a failure or a stop of the evaluation; an unspecified result defined where the
/// declaration does not state it (at a partial symbol), a definedness learned from the provider;
/// an unspecified result of unknown definedness where the declaration states it defined, which
/// is not the declaration's statement either (recording it over-reports, which is sound); and
/// every other
/// unsupported result, which a reader may take as defined (`ResultTooLarge`) or which the table
/// does not give today. An argument of an unhooked sort (`ArgumentSortUnhooked`) is refused from
/// the declarations before any provider is consulted, so it reads nothing of one and is not
/// recorded.
pub(crate) fn records(result: &HookResult<BuiltinResult>, declared_defined: bool) -> bool {
    match result {
        Ok(
            BuiltinResult::NotApplicable
            | BuiltinResult::Unsupported(UnsupportedHookReason::ArgumentSortUnhooked { .. }),
        ) => false,
        Ok(BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified { defined, .. })) => {
            *defined != declared_defined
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
    fn a_capture_collects_without_an_open_record_and_closes() {
        assert!(!is_open());
        let ((), captured) = capture(|| {
            record("TOY.a");
            replay(&names(&["TOY.b"]));
        });
        assert_eq!(captured, names(&["TOY.a", "TOY.b"]));
        assert!(!is_open());
        assert!(!recording());
        // Nothing open: a replay adds nothing, and no later capture or record sees it.
        replay(&names(&["TOY.c"]));
        let ((), captured) = capture(|| ());
        assert_eq!(captured, ProvidedHooks::new());
    }

    /// A capture says what its own work read, also a name the record held before it began, which
    /// the difference of two snapshots of the record would leave out.
    #[test]
    fn a_capture_holds_a_name_the_record_already_held() {
        let scope = Scope::open();
        record("TOY.a");
        let ((), captured) = capture(|| record("TOY.a"));
        assert_eq!(captured, names(&["TOY.a"]));
        let ((), captured) = capture(|| record("TOY.b"));
        assert_eq!(captured, names(&["TOY.b"]));
        assert_eq!(scope.evaluated(), names(&["TOY.a", "TOY.b"]));
    }

    #[test]
    fn an_inner_capture_is_part_of_the_enclosing_one() {
        let (inner, outer) = capture(|| {
            record("TOY.a");
            let ((), inner) = capture(|| replay(&names(&["TOY.b"])));
            record("TOY.c");
            inner
        });
        assert_eq!(inner, names(&["TOY.b"]));
        assert_eq!(outer, names(&["TOY.a", "TOY.b", "TOY.c"]));
    }

    #[test]
    fn an_unwinding_capture_closes_and_its_names_stay_with_the_enclosing_one() {
        let ((), outer) = capture(|| {
            let unwound = std::panic::catch_unwind(|| {
                capture(|| {
                    record("TOY.a");
                    panic!("an unwinding preparation");
                })
            });
            assert!(unwound.is_err());
        });
        assert_eq!(outer, names(&["TOY.a"]));
        assert!(!recording());
    }

    #[test]
    fn every_result_but_an_unevaluated_one_the_declaration_explains_is_recorded() {
        let unspecified = |defined| {
            Ok(BuiltinResult::Unsupported(
                UnsupportedHookReason::Unspecified {
                    detail: String::new(),
                    defined,
                    defined_at_defined_arguments: defined,
                    at_a_silence: false,
                    point: None,
                },
            ))
        };
        // `total`: the definedness the declaration states (`declared_defined`), at a `total`
        // symbol over defined arguments or elsewhere.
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

    /// The exit of an evaluation whose totality rests on `functional{}()` alone asks nothing
    /// (the a8 ruling of 2026-12-01 (2)): at an unspecified result outside any application
    /// that asked, a default-mode scope records no reading and a strict one opens no point,
    /// and the provider is recorded, as under one of the two readings. The contrast asks the
    /// same totality ([`crate::builtin::Totality::read`]) in the same scopes and records and
    /// opens it, so the exit's not asking is the cause.
    #[test]
    fn the_exit_asks_no_totality_that_rests_on_the_functional_attribute() {
        use crate::builtin::Totality;
        use crate::open_point::{OpenPoint, ReadingMode, ReadingScope};
        let unspecified = || {
            Ok(BuiltinResult::Unsupported(
                UnsupportedHookReason::Unspecified {
                    detail: String::new(),
                    defined: true,
                    defined_at_defined_arguments: true,
                    at_a_silence: false,
                    point: None,
                },
            ))
        };
        let host = crate::hook_table::context_free();
        {
            let scope = ReadingScope::enter(ReadingMode::Default);
            let evaluation = Evaluation::enter(host, "TOY.a", Totality::RestsOnFunctionalAttribute);
            let _ = evaluation.exit(unspecified());
            assert!(scope.readings().is_empty());
            assert!(Totality::RestsOnFunctionalAttribute.read());
            assert_eq!(scope.readings().len(), 1);
        }
        {
            let scope = ReadingScope::enter(ReadingMode::Strict);
            let evaluation = Evaluation::enter(host, "TOY.a", Totality::RestsOnFunctionalAttribute);
            let _ = evaluation.exit(unspecified());
            assert_eq!(scope.opened(), None);
            let _ = Totality::RestsOnFunctionalAttribute.read();
            assert_eq!(
                scope.opened(),
                Some(OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING.into())
            );
        }
        // Unasked, the defined unspecified result is recorded: exempt only under the reading
        // that declares the symbol total.
        assert!(!records(&unspecified(), true) && records(&unspecified(), false));
    }

    #[test]
    fn capture_detached_does_not_leak_unless_replayed() {
        let scope = Scope::open();
        let ((), outer_captured) = capture(|| {
            record("OUTER.before");
            let ((), detached) = capture_detached(|| {
                record("DETACHED.only");
            });
            assert_eq!(detached, ProvidedHooks::from(["DETACHED.only".to_owned()]));
            assert!(!scope.evaluated().contains("DETACHED.only"));
            let _ = std::panic::catch_unwind(|| {
                let _ = capture_detached(|| {
                    record("DETACHED.panic");
                    panic!("simulated unwind");
                });
            });
            assert!(!scope.evaluated().contains("DETACHED.panic"));
            record("OUTER.after");
            replay(&detached);
        });
        assert_eq!(
            outer_captured,
            ProvidedHooks::from([
                "DETACHED.only".to_owned(),
                "OUTER.after".to_owned(),
                "OUTER.before".to_owned(),
            ])
        );
        assert_eq!(scope.evaluated(), outer_captured);
    }
}
