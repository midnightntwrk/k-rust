//! A watch an in-process caller sets over every state a run visits ([`watching`]).
//!
//! The caller knows something of its text that the run does not read: that a state holding a
//! certain term rests on a sentence the run does not take, so a step from it may take a branch
//! no model of the text takes (k-rust's no-junk coverage, NJCOV-3: a junk-suspect application
//! at a position the rules' patterns cover by generator forms neither matches nor refutes those
//! forms, while every model makes it one of them). The run cannot answer such a state, and
//! nothing reached past it is an answer either, since the path to it already left the models.
//!
//! So every engine that visits states (the execution of `rewrite::execute`, and the state-set
//! and path searches of `search`) asks the watch at each state once the state's own
//! normalization settled it, before its step and before it is reported: where the watch holds
//! of the state, the path ends there, with no successor, no leaf and no result. The caller that
//! set the watch learns of it through its own record, and refuses the whole run; the run's
//! result is then partial and no answer of its own. Without a watch set nothing is asked, so a
//! run is as it was.
//!
//! The watch is the thread's, as a request's cancellation token is (`stop::CancellationToken`),
//! and set for the extent of one call: the engines run on the thread that calls them.

use std::{cell::RefCell, rc::Rc};

use super::Pattern;

/// What a caller asks of each state a run visits ([`watching`]): whether the state's path ends
/// there.
pub type StateWatch = Rc<dyn Fn(&Pattern) -> bool>;

thread_local! {
    /// The watch set by the innermost [`watching`] on this thread.
    static WATCH: RefCell<Option<StateWatch>> = const { RefCell::new(None) };
}

/// Restores the watch in force before a [`watching`] call, on exit or unwind.
struct Restore(Option<StateWatch>);

impl Drop for Restore {
    fn drop(&mut self) {
        let previous = self.0.take();
        WATCH.with(|watch| *watch.borrow_mut() = previous);
    }
}

/// Run `action` with `watch` asked at every state a run on this thread visits: where it holds of
/// a state, that state's path ends there (module documentation). The caller must refuse the
/// run's answer wherever its watch held of some state, since the result then lacks those paths.
pub fn watching<T>(watch: StateWatch, action: impl FnOnce() -> T) -> T {
    let previous = WATCH.with(|slot| slot.borrow_mut().replace(watch));
    let _restore = Restore(previous);
    action()
}

/// Run `action` with no watch set, the one in force restored after: an in-process caller's work
/// a run asks isolated from it (`probe::isolated`), which may run another backend's operations
/// over another definition, whose states are no states of the watched run.
pub(crate) fn unwatched<T>(action: impl FnOnce() -> T) -> T {
    let previous = WATCH.with(|slot| slot.borrow_mut().take());
    let _restore = Restore(previous);
    action()
}

/// Whether a caller set a watch on this thread ([`watching`]). A caller that would set its own
/// leaves the one in force where there is one, so that the caller who set it learns of what it
/// finds (a nested [`watching`] would hide the outer watch for its extent).
#[must_use]
pub fn is_set() -> bool {
    WATCH.with(|slot| slot.borrow().is_some())
}

/// Whether the watch set on this thread holds of `state`; `false` where none is set. The watch
/// is cloned out of the slot before it is asked, so it may itself run what asks again.
pub(crate) fn holds(state: &Pattern) -> bool {
    let Some(watch) = WATCH.with(|slot| slot.borrow().clone()) else {
        return false;
    };
    watch(state)
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;

    use super::*;

    #[test]
    fn a_watch_is_asked_only_within_its_call_and_the_previous_one_comes_back() {
        let state = Pattern {
            term: crate::term::Term::bool(true),
            constraints: Vec::new(),
        };
        assert!(!holds(&state) && !is_set());
        let inner_asked = Rc::new(Cell::new(0));
        let counted = Rc::clone(&inner_asked);
        watching(Rc::new(|_| true), || {
            assert!(holds(&state) && is_set());
            watching(
                Rc::new(move |_| {
                    counted.set(counted.get() + 1);
                    false
                }),
                || assert!(!holds(&state)),
            );
            assert!(holds(&state));
        });
        assert_eq!(inner_asked.get(), 1);
        assert!(!holds(&state) && !is_set());
    }
}
