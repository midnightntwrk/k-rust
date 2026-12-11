//! Equation scans: the outcome of one equation attempt, the scan of one priority group, and the
//! priority loop over the groups a term theory offers a term.
//!
//! The loop is the only place that states "no equation offered this term matched it"
//! ([`NoOfferedEquationMatched`]), the premise of the simplifier's normal-form certificate
//! (`term::head::NormalFormCertificate`). It selects the groups itself, so the statement covers
//! every group equation selection offers the term, and it states it only when every attempt of
//! every group ended in a failed match of the equation's left-hand side
//! ([`EquationAttempt::NotApplicable`] carrying a [`MatchFailed`]).

use std::{cell::Cell, marker::PhantomData, sync::Arc};

use k_rust_kore::measure::{self, Counter};

use crate::{
    coverage::{Selection, every},
    definition::BackendDefinition,
    diagnostic::{self, Buffered, Subject},
    matching::MatchFailed,
    rule::{Predicate, RewriteRule, Theory, applicable_groups, term_index},
    substitution::Substitution,
    term::Term,
};

use super::{
    ConditionIndeterminacy, EquationInstances, EquationRule, Instance, Simplification,
    SimplificationOptions, SimplifyResult, equation_instances, subject_equalities,
};

#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) enum IndeterminateEquation {
    Block,
    Continue,
}

/// Whether an equation attempt decides the condition of an instance the evaluator does not use,
/// or reads the instance as [`EquationAttempt::Unused`] without deciding it: the `requires` of an
/// instance a `concrete` or `symbolic` attribute set aside, and the subject equalities, with the
/// `requires`, of an instance that matches only where variables of the subject equal the terms
/// the match bound them to (`simplify::Instance::Conditional`).
///
/// Decided, such a condition gives `ContextDependent` when refuted and `Unused` otherwise, and
/// the two differ in one place only: in the function theory, whether the groups after the
/// equation's group are tried ([`scan_term_theory`]). Everywhere else they lead to the same
/// outcome, so [`scan_term_theory`] asks for the decision only there:
/// - in the simplification theory both make the group, and the scan, `NotCacheable`: a lemma
///   states nothing about the lemmas after it, which are tried either way;
/// - in the function theory's last offered group, `Unused` makes the scan `Blocked` and
///   `ContextDependent` makes it `NotCacheable`, and no group follows that either would let
///   apply. The two are read alike after the scan: neither gives a result, neither records the
///   term as evaluated or certifies it (only `NotApplicable` does), and neither commits the
///   attempt's diagnostics, which an attempt that does not apply drops ([`scan_alternatives`]);
/// - within one group or one equation's instances, the precedence of [`Combined`] makes the
///   whole `Unused` when an undecided set-aside instance is read as `Unused`, which the two
///   points above make equivalent to what the decision would give.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum SetAsideRequires {
    /// Decide the condition: a lower function group follows, which applies only if every
    /// equation of this group is refuted.
    Decide,
    /// Read the instance as `Unused` without deciding the condition.
    Unused,
}

/// One of the two term theories whose scans the evaluated mark rests on, as a type, so that a
/// statement about one theory's scan cannot stand in for the other's.
pub(super) trait TermTheory {
    /// What an equation that is not refuted and not applied does to the lower-priority groups of
    /// the scan: one whose `requires` (or matching) is undecided, and one that matched and was
    /// set aside ([`EquationAttempt::Unused`]).
    const INDETERMINATE_EQUATION: IndeterminateEquation;

    /// The equations of the theory.
    fn theory(definition: &BackendDefinition) -> &Theory;
}

/// The function equations: an undecided equation, and one that matched and was set aside, block
/// the lower-priority groups. Each holds, or may hold, of the application, while an `owise` or
/// otherwise lower-priority equation states its value only where no higher equation applies, so
/// function evaluation must keep the application rather than fall through to it.
pub(crate) struct FunctionTheory;

impl TermTheory for FunctionTheory {
    const INDETERMINATE_EQUATION: IndeterminateEquation = IndeterminateEquation::Block;

    fn theory(definition: &BackendDefinition) -> &Theory {
        definition.function_theory()
    }
}

/// The simplification equations: an undecided or set-aside equation does not keep the
/// lower-priority groups from applying, since a lemma states nothing about the lemmas after it.
pub(crate) struct SimplificationTheory;

impl TermTheory for SimplificationTheory {
    const INDETERMINATE_EQUATION: IndeterminateEquation = IndeterminateEquation::Continue;

    fn theory(definition: &BackendDefinition) -> &Theory {
        definition.simplification_theory()
    }
}

/// Every equation that selection offers a term in theory `K`, under the term's index and under
/// a bare variable, failed to match it: its left-hand side has no instance in common with the
/// term. Minted only by [`scan_term_theory`]; neither `Clone` nor `Copy`, so one scan yields
/// one statement.
pub(crate) struct NoOfferedEquationMatched<K>(PhantomData<K>);

pub(super) enum TheoryScan<K> {
    /// The result of the equation that applied, boxed (it is carried up every frame of a
    /// recursion through an equation's `requires`), and that equation.
    Applied(Box<Simplification>, Arc<RewriteRule>),
    Blocked,
    /// No equation applied, but some equation was passed over for a reason other than a failed
    /// match (see [`GroupScan::NotCacheable`] and [`GroupScan::Unused`]); the term is not a
    /// fixed point to record.
    NotCacheable,
    /// Every equation offered the term failed to match it.
    NotApplicable(NoOfferedEquationMatched<K>),
}

/// The readings of equation-owise-beside-priority and priority-not-a-numeral that the function
/// scan's result at `term` rests on, where `applied` applied in the first of `groups` (`rule_order`): for each equation
/// of those groups whose order against `applied` the parameter decides
/// (`rule_order::equation_pair_readings`), whose left-hand side's key does not refute `term`,
/// and which `may_apply` (its attempt there is neither refuted nor context dependent), the
/// readings of the pair. An equation of an earlier group was decided not to apply, so its order
/// against `applied` gives the one value under every reading.
#[inline(never)]
fn owise_beside_readings(
    definition: &BackendDefinition,
    term: &Term,
    groups: &[(u64, &[Arc<RewriteRule>])],
    applied: &RewriteRule,
    may_apply: &mut dyn FnMut(&Arc<RewriteRule>) -> SimplifyResult<bool>,
) -> SimplifyResult<Vec<crate::open_point::ParameterReading>> {
    let mut readings = Vec::new();
    for other in groups.iter().flat_map(|(_, rules)| rules.iter()) {
        if std::ptr::eq(applied, other.as_ref()) {
            continue;
        }
        let pair = crate::rule_order::equation_pair_readings(applied, other);
        if pair.iter().all(|reading| readings.contains(reading))
            || other
                .computed_attributes
                .left_side_key
                .refutes(definition, term)
                .is_some()
        {
            continue;
        }
        if may_apply(other)? {
            readings.extend(pair);
        }
    }
    readings.sort();
    readings.dedup();
    Ok(readings)
}

/// An attempt of one equation at the application [`note_tie`] decides a tie of.
type SiblingAttempt<'a> = dyn FnMut(&Arc<RewriteRule>) -> SimplifyResult<EquationAttempt<Box<Simplification>, MatchFailed>>
    + 'a;

/// Where `applied`, an equation of the function group `group`, applied at `term` with `result`,
/// try the siblings after it in `group` with `attempt`, and record a tie when one applies with
/// a value that shares no element with `result`, one of the two having an element
/// (`path_facts::ContradictedTie`). Each equation that applies at an argument states the
/// application's set there (kk:t11-eq-applies), so two such statements of disjoint sets, one
/// non-empty, have no model (kk:t836-written-facts-no-denotation [ruling], clause (a); a tie of
/// `owise` equations alone is kk:t210-eq-several-owise's). The siblings before `applied` were
/// tried by the scan and did not apply; no other group is tried, so the work is bounded by the
/// group's size.
///
/// Only a decided tie is recorded. A sibling that does not apply, or whose matching or
/// `requires` is undecided, states nothing here that this check reads; and a pair of values
/// that are equal, that the apartness search does not separate, or neither of which is shown
/// to have an element (two empty sets are one set) is no contradiction it can show. In each such
/// case the scan keeps `result`, the first equation's value, which every model of the text gives
/// the application wherever the two values are one set. The narrowings kk:t836 (4a') names keep
/// the first value too: a sibling whose order against `applied` rests on a reading of a mark
/// (`rule_order::equation_pair_readings`, kk:t409, kk:t410, kk:t425), a non-executable one
/// (kk:t214), and one holding a literal whose element the definition leaves open
/// (`crate::literal`). The values are read as the attempts give them, with no further
/// evaluation, so only ground, unconditional ones are compared.
///
/// Values apart only by the no confusion of free constructors, constructors no equation heads,
/// that `constructor{}()` alone states (`head::ConstructorGround::AttributeOnly`) are apart under
/// every reading of kk:t396-ctor-attribute-alone: its (4) leaves open only no junk and the pairs
/// of constructors whose terms a sentence equates, so the tie is recorded in either mode and no
/// reading is taken (a8's correction of 2026-12-01). Where the readings do differ, two values
/// rooted at constructors of different names one of which heads an equation, with no sentence
/// stating them apart ([`equated_constructor_clash`]), the default
/// `constructors-unless-equated` states nothing of the pair and the first value stands, while
/// the other readings state the pair apart and the text no model: a default-mode run takes the
/// default and records it, a strict run stops there (the `open(constructor-attribute-meaning)`
/// halt), and work no run answers with keeps the first value. A record's groundness is read from
/// the work since `from` (the scan's start), before the apartness and the element are decided,
/// and from the scan's assumptions (`untried`).
///
/// The siblings' attempts are speculative: their diagnostics are dropped (committed only where
/// an attempt fails), and they report nothing to a coverage collection, so the scan's untried
/// entries are made as if they were not tried. Out of line, so that its work is no part of the
/// frame of a scan, which a recursion through an equation's `requires` passes through once per
/// level (`tests::recursion_stack`).
#[allow(clippy::too_many_arguments)]
#[inline(never)]
fn note_tie(
    definition: &BackendDefinition,
    term: &Term,
    group: &[Arc<RewriteRule>],
    applied: &Arc<RewriteRule>,
    result: &Simplification,
    untried: &UntriedGuards<'_>,
    set_aside: SetAsideRequires,
    from: crate::path_facts::Marker,
    attempt: &mut SiblingAttempt<'_>,
) -> SimplifyResult<()> {
    let ground = |value: &Simplification| {
        value.is_unconditional() && value.term.attributes().variables.is_empty()
    };
    if !term.attributes().variables.is_empty() || !ground(result) {
        return Ok(());
    }
    let Some(position) = group.iter().position(|rule| Arc::ptr_eq(rule, applied)) else {
        return Ok(());
    };
    // The conjuncts the applied equation's instance held, which a sibling's own `requires` is
    // compared with (`super::refuted_by_a_conjunct`).
    let applied_held = super::AppliedHeld::applied(term, applied);
    for other in &group[position + 1..] {
        if !other.attributes.executable
            || !other.computed_attributes.open_literals.is_empty()
            || !crate::rule_order::equation_pair_readings(applied, other).is_empty()
            || other
                .computed_attributes
                .left_side_key
                .refutes(definition, term)
                .is_some()
        {
            continue;
        }
        // A sibling's attempt that did not apply here before, under the same inputs, is not made
        // again ([`SiblingMemo`]).
        let replay = sibling_replay();
        let key = SiblingKey::new(definition, term, other, &applied_held, untried, set_aside);
        let kept = key.as_ref().and_then(SiblingMemo::kept);
        let checked = match kept {
            Some(kept) if replay != SiblingReplay::Verify => {
                kept.replay();
                continue;
            }
            kept => kept,
        };
        #[cfg(test)]
        SIBLING_ATTEMPTS.set(SIBLING_ATTEMPTS.get() + 1);
        let trace = key.is_some().then(|| SiblingTrace::start(replay));
        let buffering = diagnostic::Buffering::start();
        let ((outcome, tie_matched, definedness_trusted), record) =
            crate::stop::with_operation_record(|| {
                crate::coverage::collect_tie(|| {
                    let other_facts_before = crate::path_facts::marker();
                    let other_answered_before = crate::open_point::answered();
                    // The sibling's own `requires` may be refuted by one of its conjuncts alone
                    // (`super::refuted_by_a_conjunct`): this check reads only whether it applies.
                    let outcome = {
                        let _sibling = super::TieSibling::enter(
                            &other.attributes.unique_id,
                            term,
                            applied_held.clone(),
                        );
                        attempt(other)
                    };
                    let non_refuted = !matches!(
                        outcome,
                        Ok(EquationAttempt::NotApplicable(_) | EquationAttempt::ContextDependent)
                    );
                    if non_refuted
                        || crate::path_facts::noted_since(other_facts_before)
                        || crate::open_point::answered() != other_answered_before
                    {
                        crate::coverage::note_tie_matched(&other.attributes.unique_id);
                    }
                    outcome
                })
            });
        // How the attempt ended, where otherwise than without applying, which no kept attempt did.
        let end = match &outcome {
            Ok(EquationAttempt::ContextDependent | EquationAttempt::Unused) => None,
            Ok(EquationAttempt::Applied(_)) => Some("applied"),
            Ok(EquationAttempt::NotApplicable(_)) => Some("was not applicable"),
            Ok(EquationAttempt::Indeterminate(_)) => Some("was indeterminate"),
            Ok(EquationAttempt::Recurred) => Some("recurred"),
            Err(_) => Some("stopped"),
        };
        let trace = trace.map(|trace| trace.finish(&record, tie_matched, definedness_trusted));
        if let Some(kept) = checked {
            let made = trace.expect("a kept attempt has a key, and so a trace");
            verify_replay(
                &other.attributes.unique_id,
                &kept,
                made.as_ref().map_err(|reason| *reason),
                end,
            );
        } else if let Some(key) = key
            && let Some(Ok(trace)) = trace
            && end.is_none()
        {
            SiblingMemo::keep(key, trace);
        }
        let diagnostics = buffering.finish();
        let outcome = match outcome {
            Ok(outcome) => outcome,
            Err(unwind) => {
                diagnostics.commit();
                return Err(unwind);
            }
        };
        if crate::stop::check_cancelled() {
            diagnostics.commit();
            return Err(cancelled());
        }
        let EquationAttempt::Applied(value) = outcome else {
            continue;
        };
        if !ground(&value) {
            continue;
        }
        // What the work depended on before the tie's own decision: a reading the apartness or
        // the element rests on is recorded on the path, and the record holds under it.
        let depends = crate::path_facts::depends_since(from);
        let apart = crate::definedness::terms_apart(
            Some(definition.sort_graph()),
            &result.term,
            &value.term,
        );
        let readings_differ =
            apart.is_none() && equated_constructor_clash(&result.term, &value.term);
        if apart.is_none() && !readings_differ {
            continue;
        }
        if !definition.ground_defined_in_scope(&result.term)
            && !definition.ground_defined_in_scope(&value.term)
        {
            continue;
        }
        if readings_differ {
            // Two constructors of different names, one heading an equation, that no sentence
            // states apart: kk:t396's default `constructors-unless-equated` states nothing of
            // the pair, so the first value stands under it, while its other readings state the
            // pair apart and the tie no model. The end rests on the row: a default-mode run
            // takes the default and records it, a strict run stops there.
            let point = crate::open_point::OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING;
            if crate::open_point::answer(point, &[crate::open_point::CONSTRUCTORS_UNLESS_EQUATED])
                == crate::open_point::Answer::Open
            {
                return Err(super::SimplificationError::OpenPoint {
                    points: point.into(),
                    term: term.clone(),
                }
                .into());
            }
            continue;
        }
        let owise = group.iter().all(|rule| {
            let numbers = &rule.attributes.numbers;
            numbers.owise && numbers.stated.is_empty()
        });
        let unconditional = untried.path_condition_empty
            && untried
                .known_predicates
                .iter()
                .all(|predicate| *predicate == Predicate::True);
        crate::path_facts::note_equation_tie(
            crate::path_facts::ContradictedTie::new(
                applied,
                other,
                term.clone(),
                [result.term.clone(), value.term.clone()],
                owise,
            ),
            unconditional,
            depends,
        );
        // One tie shows the application no denotation; the record names it.
        return Ok(());
    }
    Ok(())
}

/// The siblings' attempts of [`note_tie`] that did not apply, with what each left on the run,
/// kept on this thread for the run, so that a tie check met again under the same inputs does not
/// try them again.
///
/// The scan of an application runs again at each evaluation of it (each step's configuration,
/// each condition that reaches it), and each time an equation applies there the check tries the
/// group's later siblings, whose matching and `requires` it decides again each time. Of an
/// attempt the check reads only whether it applied, with which value. Everything else the attempt
/// does is a trace left on the run: the path facts it noted (readings among them), the undecided
/// verdicts it counted (`UNDECIDED`, which `simplify_ground_subterm` compares), the least lineage
/// budget it read (`BUDGET_LOW`), the open points it answered (`open_point::answered`), the
/// solver's `Unknown` answers and the stops for lack of native stack it met
/// (`stop::OperationRecord`), and its diagnostics, which the check drops where the attempt does
/// not fail.
///
/// An attempt is a function of its inputs, which [`SiblingKey`] holds: the definition, the
/// application, the equation, the known predicates, the options (every lineage inside it starts
/// from their budget, `apply_equation` being handed no other), the rule conditions active against
/// re-entry, how set-aside instances are decided, and the modes of this thread a decision reads
/// (the evaluation mode and whether the run has a console, `evaluation::current`, which a run
/// changes inside its own work, as the `Proof` scope of a ground definedness check; the general
/// condition path, stated ceil conditions, suspended notes of chosen values, and everything an
/// answer at an open point reads besides the point, `open_point::AnswerScope`);
/// and the solver's answers, of which a decided one is a
/// function of the query. A sibling's `requires` is decided without the console, as every
/// attempt's is, and a probe has no lineage (`simplify::unspecified_function_scan`), so no console
/// position is among its inputs. So an attempt that ended without applying
/// (`EquationAttempt::ContextDependent` or `EquationAttempt::Unused`), met again under an equal
/// key, would end the same way and leave the same facts, count and budget reading: serving it
/// notes those again ([`SiblingTrace`]) and drops what the check drops, and changes no value, no
/// record and no reading.
///
/// By default ([`SiblingReplay::Exact`]) an attempt whose answers at open points wrote into the
/// record of the scope it ran in, and recorded no stop, is kept with the readings it inserted
/// there and the asks of provisional work it pushed there (`open_point::RecordCapture`), which
/// serving it writes again. That is sound because no answer reads that record's readings or
/// asks: the record's readings are read only by the scope's owner, which is outside the attempt,
/// and by scopes that read apart or for a prelude for themselves, and every writer of them only
/// inserts; its asks are read only by the "push if absent" dedupe of each push. So at an equal
/// key the attempt inserts and pushes the same ones whatever the record already holds, the
/// capture (set the record's content aside, collect what is written, put it back with the
/// union) collects exactly that set, and writing it again leaves the record the attempt would
/// leave (POLLPERF-4/5's key argument, reviewed 2026-12-03). Writes into scopes the attempt
/// opened itself reach that record only through it (a scope's readings handed to its parent,
/// the asks of provisional work put to the enclosing scope), and are captured there. An attempt
/// that recorded any stop, even one withdrawn after, or that left the record's stop other than
/// it found it, is not kept (`RecordCapture::finish`). Under [`SiblingReplay::Counters`], an
/// explicit opt-out, an attempt whose answers wrote a scope's record at all (took a reading,
/// stopped, or noted an ask; `open_point::AnswerMark`) is not kept. One whose
/// answers moved only counters of the thread (the count of answered points, the counts of
/// answers resting on a reading of the definition's load, the unread value-count answers) is
/// kept with what they added, which serving it adds again (`open_point::AnswerCounts`): at an
/// equal answer scope the same points get the same answers, no answer reads those counters, and
/// each of their readers compares them across a piece of work (a cache keeps nothing whose work
/// answered a point, the load's discharge marks a rule that rested on a reading, a hook's
/// evaluation names a value count it left unread), so each sees the moves it would have seen.
/// Nor one that
/// met an `Unknown` answer, which may be a timeout another attempt need not meet, or a stop for
/// lack of native stack, which depends on the depth it ran at; nor one during which any stop was
/// minted, even one a site dismissed and refined nothing by (`stop::stops_minted`): a poll
/// budget, a run's bound of polls, a deadline or a cancellation raises it by what was spent
/// outside the attempt, so the outcome it was dismissed into is no function of the key; nor one
/// that applied, failed or stopped.
///
/// Nothing is kept or served while an attempt on an `Unspecified` application is open or a
/// lineage on one records what its evaluation reads (`UnspecifiedEvaluation`, `UnspecifiedValues`):
/// what such a decision reads of the open attempts is not in the key. Nor outside a run record
/// (`path_facts::run_segment`): the memo holds the attempts of one run, and is emptied when
/// another begins, as at its bound ([`SIBLING_MEMO_CAPACITY`]), so a run's polls are a function of
/// the run alone.
struct SiblingMemo {
    segment: u64,
    attempts: rustc_hash::FxHashMap<SiblingKey, SiblingTraceKept>,
}

thread_local! {
    static SIBLING_MEMO: std::cell::RefCell<SiblingMemo> = std::cell::RefCell::new(SiblingMemo {
        segment: 0,
        attempts: rustc_hash::FxHashMap::default(),
    });
}

/// The most attempts [`SiblingMemo`] holds at once; reaching it empties the memo.
const SIBLING_MEMO_CAPACITY: usize = 1 << 14;

/// Which of its siblings' attempts the tie check's memo serves ([`SiblingMemo`]), read once per
/// process from the environment variable [`SIBLING_REPLAY_VARIABLE`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum SiblingReplay {
    /// `counters`, an explicit opt-out: those whose answers wrote no scope's record.
    Counters,
    /// Unset, empty or `exact` (the default): also those whose answers took readings into the
    /// record of the scope the attempt ran in, or noted asks there, and recorded no stop;
    /// serving one writes them again (`open_point::RecordCapture`; why that is sound:
    /// [`SiblingMemo`]).
    Exact,
    /// `verify`: keeps as `exact` does, but serves nothing: each attempt the memo would serve is
    /// made again, its effects stand, and its trace is compared to the kept one
    /// ([`verify_replay`]).
    Verify,
}

/// The environment variable that selects [`SiblingReplay`].
const SIBLING_REPLAY_VARIABLE: &str = "KRUST_SIBLING_REPLAY";

#[cfg(test)]
thread_local! {
    /// The [`SiblingReplay`] of this thread in place of the environment's, where set.
    static SIBLING_REPLAY_TEST: Cell<Option<SiblingReplay>> = const { Cell::new(None) };
}

/// The memo's [`SiblingReplay`]. A value of [`SIBLING_REPLAY_VARIABLE`] it does not name stops
/// the process, so that a run asked to verify never runs unverified.
fn sibling_replay() -> SiblingReplay {
    #[cfg(test)]
    if let Some(replay) = SIBLING_REPLAY_TEST.get() {
        return replay;
    }
    static REPLAY: std::sync::OnceLock<SiblingReplay> = std::sync::OnceLock::new();
    *REPLAY.get_or_init(|| match std::env::var(SIBLING_REPLAY_VARIABLE) {
        Err(std::env::VarError::NotPresent) => sibling_replay_named(None),
        Ok(value) => sibling_replay_named(Some(&value)),
        Err(error) => panic!("{SIBLING_REPLAY_VARIABLE}: {error}"),
    })
}

/// The [`SiblingReplay`] that `value` of [`SIBLING_REPLAY_VARIABLE`] names (`None` where it is
/// unset). A value it does not name stops the process.
fn sibling_replay_named(value: Option<&str>) -> SiblingReplay {
    match value.unwrap_or("") {
        "counters" => SiblingReplay::Counters,
        "" | "exact" => SiblingReplay::Exact,
        "verify" => SiblingReplay::Verify,
        other => panic!("{SIBLING_REPLAY_VARIABLE}={other:?}: expected counters, exact or verify"),
    }
}

/// The counts of the attempts [`verify_replay`] checked on one thread.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
struct ReplaysVerified {
    checked: u64,
    /// Those that ended otherwise than without applying: a real difference, the memo would have
    /// skipped an attempt that applies, fails or stops.
    ended: u64,
    /// Those kept again whose trace differs from the kept one: a real difference.
    traced: u64,
    /// Those not keepable, by [`SiblingNotKeepable`] in the order of `SiblingNotKeepable::ALL`:
    /// not a difference, the attempt's end rests on something the key does not hold.
    not_keepable: [u64; 5],
}

impl ReplaysVerified {
    /// The attempts that differ: those that ended otherwise, and those whose trace differs.
    fn differed(&self) -> u64 {
        self.ended + self.traced
    }
}

thread_local! {
    static REPLAYS_VERIFIED: Cell<ReplaysVerified> = const {
        Cell::new(ReplaysVerified {
            checked: 0,
            ended: 0,
            traced: 0,
            not_keepable: [0; 5],
        })
    };
}

/// What an attempt made again under [`SiblingReplay::Verify`] shows against the trace the memo
/// would have served ([`verify_replay`]).
#[derive(Debug, Eq, PartialEq)]
enum ReplayCheck {
    /// It ended without applying and left the kept trace.
    Equal,
    /// It ended as named (applied, not applicable, indeterminate, recurred, stopped) where the
    /// memo would have skipped it: the key does not determine the end.
    Ended(&'static str),
    /// It ended without applying and left a trace that differs in the parts named.
    Traced(Vec<&'static str>),
    /// It is not one the memo keeps, for the reason named; its end, where it applied, failed or
    /// stopped, is named too. Not a difference: the reason is something outside the key the
    /// end rested on, so making it again under the same key need not end the same way.
    NotKeepable(SiblingNotKeepable, Option<&'static str>),
}

/// What `made`, the trace the attempt made again left or why it is not kept, and `end`, how it
/// ended where that is otherwise than without applying, show against `kept`, the trace the memo
/// would have served. A reason the attempt is not keepable comes first: an end it rested on is
/// no function of the key.
fn check_replay(
    kept: &SiblingTraceKept,
    made: Result<&SiblingTraceKept, SiblingNotKeepable>,
    end: Option<&'static str>,
) -> ReplayCheck {
    match (made, end) {
        (Err(reason), end) => ReplayCheck::NotKeepable(reason, end),
        (Ok(_), Some(end)) => ReplayCheck::Ended(end),
        (Ok(made), None) => {
            let differs = sibling_trace_differences(kept, made);
            if differs.is_empty() {
                ReplayCheck::Equal
            } else {
                ReplayCheck::Traced(differs)
            }
        }
    }
}

/// Check the attempt of the equation `rule` made again under [`SiblingReplay::Verify`]
/// ([`check_replay`]). Each difference, and each attempt not keepable, is written to the standard
/// error with the equation's id, and so are the counts at each power of two of checks, so that a
/// run reports how many replays it verified and why those it could not are not keepable.
fn verify_replay(
    rule: &str,
    kept: &SiblingTraceKept,
    made: Result<&SiblingTraceKept, SiblingNotKeepable>,
    end: Option<&'static str>,
) {
    let check = check_replay(kept, made, end);
    let mut counts = REPLAYS_VERIFIED.get();
    counts.checked += 1;
    let checked = counts.checked;
    let line = match &check {
        ReplayCheck::Equal => None,
        ReplayCheck::Ended(end) => {
            counts.ended += 1;
            Some(format!(
                "differs in outcome: it {end} where the memo skips it"
            ))
        }
        ReplayCheck::Traced(differs) => {
            counts.traced += 1;
            Some(format!("differs in {}", differs.join(", ")))
        }
        ReplayCheck::NotKeepable(reason, end) => {
            let index = SiblingNotKeepable::ALL
                .iter()
                .position(|each| each == reason)
                .expect("each reason is listed");
            counts.not_keepable[index] += 1;
            let ended = end.map_or(String::new(), |end| format!(", and it {end}"));
            Some(format!(
                "is not keepable ({}{ended}), not a difference",
                reason.describe()
            ))
        }
    };
    REPLAYS_VERIFIED.set(counts);
    if let Some(line) = line {
        eprintln!(
            "{SIBLING_REPLAY_VARIABLE}=verify: replay {checked} of rule {rule} {line}; {}",
            replay_summary(&counts)
        );
    } else if checked.is_power_of_two() {
        eprintln!(
            "{SIBLING_REPLAY_VARIABLE}=verify: {}",
            replay_summary(&counts)
        );
    }
}

/// The counts of [`ReplaysVerified`], in words.
fn replay_summary(counts: &ReplaysVerified) -> String {
    let not_keepable = SiblingNotKeepable::ALL
        .iter()
        .zip(counts.not_keepable)
        .map(|(reason, count)| format!("{count} where {}", reason.describe()))
        .collect::<Vec<_>>()
        .join(", ");
    format!(
        "{} replays checked, {} differ ({} in outcome, {} in trace); not keepable: {not_keepable}",
        counts.checked,
        counts.differed(),
        counts.ended,
        counts.traced
    )
}

/// The parts of the trace `made` in which it differs from `kept` ([`verify_replay`]).
fn sibling_trace_differences(
    kept: &SiblingTraceKept,
    made: &SiblingTraceKept,
) -> Vec<&'static str> {
    let mut differs = Vec::new();
    if kept.answers != made.answers {
        differs.push("answer counters");
    }
    if kept.writes != made.writes {
        differs.push("record writes");
    }
    if kept.unread != made.unread {
        differs.push("unread answers");
    }
    if kept.facts != made.facts {
        differs.push("path facts");
    }
    if kept.undecided != made.undecided {
        differs.push("undecided verdicts");
    }
    if kept.budget != made.budget {
        differs.push("budget reading");
    }
    if kept.tie_matched != made.tie_matched {
        differs.push("tie matched");
    }
    if kept.definedness_trusted != made.definedness_trusted {
        differs.push("definedness trusted");
    }
    differs
}

#[cfg(test)]
thread_local! {
    /// Whether [`SiblingMemo`] keeps and serves nothing on this thread.
    static SIBLING_MEMO_OFF: Cell<bool> = const { Cell::new(false) };
    /// The siblings' attempts [`note_tie`] made on this thread so far, those the memo served not
    /// included.
    static SIBLING_ATTEMPTS: Cell<usize> = const { Cell::new(0) };
}

impl SiblingMemo {
    /// The trace of the attempt `key` names, where it is kept (it did not apply).
    fn kept(key: &SiblingKey) -> Option<SiblingTraceKept> {
        SIBLING_MEMO.with_borrow(|memo| {
            if memo.segment != key.segment {
                return None;
            }
            memo.attempts.get(key).cloned()
        })
    }

    fn keep(key: SiblingKey, kept: SiblingTraceKept) {
        SIBLING_MEMO.with_borrow_mut(|memo| {
            if memo.segment != key.segment || memo.attempts.len() >= SIBLING_MEMO_CAPACITY {
                memo.attempts.clear();
                memo.segment = key.segment;
            }
            memo.attempts.insert(key, kept);
        });
    }
}

/// The inputs of a sibling's attempt in [`note_tie`] ([`SiblingMemo`]).
#[derive(Eq, Hash, PartialEq)]
struct SiblingKey {
    segment: u64,
    definition: usize,
    application: Term,
    /// The equation, by its allocation, which the key holds, so that no other equation takes it.
    sibling: RuleAt,
    /// The held conjuncts of the equation that applied, which the sibling's own `requires` is
    /// compared with (`super::refuted_by_a_conjunct`).
    applied_held: super::HeldConjuncts,
    known: Box<[Predicate]>,
    max_iterations: usize,
    keep_partial: bool,
    active: super::ActiveConditions,
    set_aside: SetAsideRequires,
    /// The evaluation mode and whether the run has a console (`evaluation::current`,
    /// `evaluation::console_attached`).
    evaluation: (crate::evaluation::EvaluationMode, bool),
    general_path: bool,
    stated_ceil_conditions: bool,
    suspended: bool,
    answers: crate::open_point::AnswerScope,
    collecting_coverage: bool,
}

impl SiblingKey {
    /// The key of the attempt of `sibling` at `application` now, or `None` where nothing is kept
    /// ([`SiblingMemo`]).
    fn new(
        definition: &BackendDefinition,
        application: &Term,
        sibling: &Arc<RewriteRule>,
        applied_held: &super::HeldConjuncts,
        untried: &UntriedGuards<'_>,
        set_aside: SetAsideRequires,
    ) -> Option<Self> {
        #[cfg(test)]
        if SIBLING_MEMO_OFF.get() {
            return None;
        }
        let segment = crate::path_facts::run_segment()?;
        if super::UnspecifiedEvaluation::any_open()
            || super::UNSPECIFIED_VALUES.with_borrow(|table| table.scopes > 0)
        {
            return None;
        }
        Some(Self {
            segment,
            definition: std::ptr::from_ref(definition).addr(),
            application: application.clone(),
            sibling: RuleAt(Arc::clone(sibling)),
            applied_held: applied_held.clone(),
            known: untried.known_predicates.into(),
            max_iterations: untried.options.max_iterations,
            keep_partial: untried.options.budget == super::BudgetPolicy::KeepPartial,
            active: untried.active_conditions.clone(),
            set_aside,
            evaluation: (
                crate::evaluation::current(),
                crate::evaluation::console_attached(),
            ),
            general_path: crate::condition::on_general_condition_path(),
            stated_ceil_conditions: crate::definedness::ceil_conditions_stated(),
            suspended: crate::path_facts::suspended(),
            answers: crate::open_point::answer_scope(),
            collecting_coverage: crate::coverage::collecting_telemetry(),
        })
    }
}

/// An equation compared and hashed by its allocation ([`SiblingKey`]).
struct RuleAt(Arc<RewriteRule>);

impl PartialEq for RuleAt {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for RuleAt {}

impl std::hash::Hash for RuleAt {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        Arc::as_ptr(&self.0).hash(state);
    }
}

/// What the run looked like before a sibling's attempt, to read the trace the attempt left on it
/// ([`SiblingMemo`]).
struct SiblingTrace {
    facts: crate::path_facts::Marker,
    answers: crate::open_point::AnswerMark,
    /// What the attempt writes into the record of the scope it runs in, where the memo replays
    /// such writes ([`SiblingReplay::Exact`]).
    record: Option<crate::open_point::RecordCapture>,
    /// The unread answers at hookless literals and at reading pairs so far
    /// (`hookless::unread_mark`, `term::head::unread_pair_mark`).
    unread: (u64, u64),
    undecided: u64,
    /// The lineage budget readings before the attempt, set aside while it runs so that its own
    /// are read alone.
    budget: Option<usize>,
    /// The stops minted on this thread so far (`stop::stops_minted`).
    stops: u64,
}

impl SiblingTrace {
    fn start(replay: SiblingReplay) -> Self {
        Self {
            stops: crate::stop::stops_minted(),
            facts: crate::path_facts::marker(),
            answers: crate::open_point::answer_mark(),
            record: (replay != SiblingReplay::Counters).then(crate::open_point::capture_record),
            unread: (
                crate::hookless::unread_mark(),
                crate::term::head::unread_pair_mark(),
            ),
            undecided: super::undecided_so_far(),
            budget: super::budget_readings_start(),
        }
    }

    /// The trace the attempt, which met what `record` says, left, or why the memo does not keep
    /// it ([`SiblingMemo`]); the budget readings before it are restored, with its own added, and
    /// so is the scope's record, with its own writes added. Whether the attempt applied is not
    /// read here: the caller reads its end.
    fn finish(
        self,
        record: &crate::stop::OperationRecord,
        tie_matched: Vec<String>,
        definedness_trusted: Vec<String>,
    ) -> Result<SiblingTraceKept, SiblingNotKeepable> {
        let budget = super::budget_readings_finish(self.budget);
        // Under `Counters` an attempt is kept only where its answers wrote no record; otherwise
        // where they recorded no stop, with the readings and asks they wrote.
        let (answers, writes) = match self.record {
            None => (
                self.answers
                    .counts_since()
                    .ok_or(SiblingNotKeepable::RecordWritten),
                Ok(Default::default()),
            ),
            Some(capture) => (
                Ok(self.answers.counts()),
                capture.finish().ok_or(SiblingNotKeepable::RecordStop),
            ),
        };
        if crate::stop::stops_minted() != self.stops {
            return Err(SiblingNotKeepable::StopMinted);
        }
        if record.unknown_answers != 0 {
            return Err(SiblingNotKeepable::UnknownAnswer);
        }
        if record.stack_stops != 0 {
            return Err(SiblingNotKeepable::StackStop);
        }
        Ok(SiblingTraceKept {
            answers: answers?,
            writes: writes?,
            unread: (
                crate::hookless::unread_mark().wrapping_sub(self.unread.0),
                crate::term::head::unread_pairs_since(self.unread.1),
            ),
            facts: Arc::new(if crate::path_facts::noted_since(self.facts) {
                crate::path_facts::since(self.facts)
            } else {
                crate::path_facts::FactSet::new()
            }),
            undecided: super::undecided_so_far().wrapping_sub(self.undecided),
            budget,
            tie_matched: Arc::from(tie_matched),
            definedness_trusted: Arc::from(definedness_trusted),
        })
    }
}

/// Why the memo does not keep a sibling's attempt that ended without applying, read from what
/// the attempt left on the run ([`SiblingMemo`] gives the reason for each). Checked in this
/// order, so one attempt names one reason.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum SiblingNotKeepable {
    /// A stop was minted during it (`stop::stops_minted`), even one a site dismissed: a poll
    /// budget, a run's bound of polls, a deadline or a cancellation spent outside it.
    StopMinted,
    /// It met an `Unknown` answer of the solver.
    UnknownAnswer,
    /// It met a stop for lack of native stack.
    StackStop,
    /// Under `exact`, its answers recorded a stop in a scope's record, or left the record's stop
    /// other than they found it (`open_point::RecordCapture::finish`).
    RecordStop,
    /// Under `counters`, its answers wrote a scope's record (`open_point::AnswerMark`).
    RecordWritten,
}

impl SiblingNotKeepable {
    const ALL: [Self; 5] = [
        Self::StopMinted,
        Self::UnknownAnswer,
        Self::StackStop,
        Self::RecordStop,
        Self::RecordWritten,
    ];

    fn describe(self) -> &'static str {
        match self {
            Self::StopMinted => "a stop was minted during it",
            Self::UnknownAnswer => "it met an Unknown answer",
            Self::StackStop => "it met a stop for lack of native stack",
            Self::RecordStop => "its answers recorded a stop",
            Self::RecordWritten => "its answers wrote a record",
        }
    }
}

/// The trace a sibling's attempt that is kept left on the run ([`SiblingMemo`]): what its
/// answers added to the thread's counters and wrote into the scope's record, the distinct path
/// facts it noted, the undecided verdicts it counted, and the least lineage budget it read.
#[derive(Clone, Debug, PartialEq)]
struct SiblingTraceKept {
    answers: crate::open_point::AnswerCounts,
    writes: crate::open_point::RecordWrites,
    /// The unread answers it left at hookless literals, and at reading pairs with the last one's
    /// point, which their readers compare across work as they do the answer counters.
    unread: (u64, Option<(u64, Option<crate::open_point::OpenPoint>)>),
    facts: Arc<crate::path_facts::FactSet>,
    undecided: u64,
    budget: Option<usize>,
    tie_matched: Arc<[String]>,
    definedness_trusted: Arc<[String]>,
}

impl SiblingTraceKept {
    /// Leave the trace again: count the answers, write the record, note the facts, count the
    /// verdicts, and read the budget.
    fn replay(&self) {
        self.answers.replay();
        self.writes.replay();
        crate::hookless::note_unread_times(self.unread.0);
        if let Some(pairs) = self.unread.1 {
            crate::term::head::note_unread_pairs(pairs);
        }
        crate::path_facts::replay(self.facts.iter());
        super::note_undecided_times(self.undecided);
        if let Some(budget) = self.budget {
            super::note_budget_reading(budget);
        }
        crate::coverage::note_tie_matched_many(&self.tie_matched);
        crate::coverage::note_definedness_trusted_many(&self.definedness_trusted);
    }
}

/// Whether `left` and `right` are applications of two constructors of different names, one of
/// which heads the left side of an equation of the theory (`SymbolAttributes::constructor_equated`),
/// that the apartness search did not separate: no written sentence states them apart, and only
/// a reading of kk:t396-ctor-attribute-alone other than its default states them apart. Only the
/// roots are compared.
fn equated_constructor_clash(left: &Term, right: &Term) -> bool {
    let (
        crate::term::TermKind::Application { symbol: left, .. },
        crate::term::TermKind::Application { symbol: right, .. },
    ) = (left.kind(), right.kind())
    else {
        return false;
    };
    let constructor = |symbol: &crate::term::Symbol| symbol.attributes.declares_constructor();
    left.name != right.name
        && constructor(left)
        && constructor(right)
        && (left.attributes.constructor_equated() || right.attributes.constructor_equated())
}

/// The priority loop of term theory `K`: scan the groups equation selection offers `term` in
/// priority order, trying each equation with `attempt`, until one applies or a group blocks the
/// scan. `attempt` is told whether to decide the `requires` of a set-aside instance
/// ([`SetAsideRequires`]): only in the function theory, and only in a group another group follows. The diagnostics of each indeterminate attempt are held in `indeterminate` (see
/// [`scan_group`]). The only mint of [`NoOfferedEquationMatched`]: it is
/// returned when every attempt of every offered group ended `NotApplicable`, which for a term
/// theory carries a [`MatchFailed`].
///
/// An equation whose left-hand side's key refutes `term` (`matching::LeftSideKey`) is not handed
/// to `attempt`: the roots of the term's arguments decide that the left-hand side does not match
/// it, so the equation ends `NotApplicable` with the key's [`MatchFailed`], the outcome a
/// matching of the two would give (`Counter::SimplifyEquationsRefutedByKey`). An equation
/// holding an open literal is read as before, whatever its key.
///
/// ```toml algorithm-site
/// id = "backend.simplify.term"
/// role = "part"
/// sites = ["scan_term_theory", "scan_alternatives", "scan_group", "scan_instances"]
/// ```
/// Inlined: each instance has one caller (its `attempt` is a closure of that caller), and the
/// scan is a frame of a recursion through an equation's `requires` (`tests::recursion_stack`).
///
/// In the function theory, when the run collects guards, the instances of the group that applied
/// whose guard the scan did not enter get untried entries ([`enter_untried_guards`]), with what
/// `untried` gives. `attempt` sets the cell it is given to the position, in matcher order, of
/// the instance that applied when it applies; the scan resets it to 0 before each attempt.
#[deny(clippy::wildcard_enum_match_arm)]
#[inline]
pub(super) fn scan_term_theory<K: TermTheory>(
    definition: &BackendDefinition,
    term: &Term,
    indeterminate: &mut IndeterminateAttempts,
    untried: &UntriedGuards<'_>,
    mut attempt: impl FnMut(
        &Arc<RewriteRule>,
        SetAsideRequires,
        &Cell<usize>,
    ) -> SimplifyResult<EquationAttempt<Box<Simplification>, MatchFailed>>,
) -> SimplifyResult<TheoryScan<K>> {
    let groups = applicable_groups(K::theory(definition), &term_index(term));
    // The groups in priority order, as a slice: a selection over the map's own iterator would
    // hold that iterator twice in this frame, which is part of every frame of a recursion through
    // an equation's `requires` (`tests::recursion_stack`).
    let groups = groups
        .iter()
        .map(|(priority, rules)| (*priority, rules.as_slice()))
        .collect::<Vec<_>>();
    // The scan stops at the group that applies or blocks: the equations it never tries are
    // offered (`crate::coverage::Selection`).
    let selection = Selection::new(
        groups.iter().copied(),
        every,
        equation_probe(definition, term),
    );
    // Where the scan's work begins: a tie's record asks what the work from here on depended on
    // ([`note_tie`]).
    let from = if K::INDETERMINATE_EQUATION == IndeterminateEquation::Block
        && crate::path_facts::checking_claims()
    {
        crate::path_facts::marker()
    } else {
        crate::path_facts::Marker::default()
    };
    let mut blocked = false;
    let mut not_cacheable = false;
    let last = groups.len().saturating_sub(1);
    let applied_instance = Cell::new(0);
    for (position, (_, rules)) in selection.groups().enumerate() {
        if crate::stop::check_cancelled() {
            return Err(cancelled());
        }
        let set_aside =
            if K::INDETERMINATE_EQUATION == IndeterminateEquation::Block && position < last {
                SetAsideRequires::Decide
            } else {
                SetAsideRequires::Unused
            };
        match scan_group(rules, indeterminate, |rule| {
            // An equation holding a machine-integer literal its width cannot hold
            // (`crate::literal`): where its left-hand side may match the term under some reading
            // of the literal, a default-mode run takes the reading `residue` and goes on, a
            // strict run stops there, taking no reading of it (the `open(...)` halt), and work no run answers with
            // leaves the equation undecided, so that no lower group fires in its place. Where its
            // left-hand side matches the term under no reading, the equation does not apply and
            // takes no reading: a left-hand side that holds no such literal is refuted as
            // written, by its key, and one that holds one with each value an open literal may
            // have written replaced by a variable (`literal::generalized`).
            let facts_before = crate::path_facts::marker();
            let answered_before = crate::open_point::answered();
            if let Some(answer) = crate::literal::answer_where(definition, rule, term, || {
                rule.computed_attributes
                    .left_side_key
                    .refutes(definition, term)
            }) {
                match answer {
                    crate::literal::Attempt::Refuted(failed) => {
                        if crate::path_facts::noted_since(facts_before)
                            || crate::open_point::answered() != answered_before
                        {
                            crate::coverage::note_tie_matched(&rule.attributes.unique_id);
                        }
                        return Ok(EquationAttempt::NotApplicable(failed));
                    }
                    crate::literal::Attempt::Read => {}
                    crate::literal::Attempt::Withheld => {
                        crate::coverage::note_tie_matched(&rule.attributes.unique_id);
                        return Ok(EquationAttempt::Indeterminate(
                            ConditionIndeterminacy::ImplicationIndeterminate,
                        ));
                    }
                    crate::literal::Attempt::Open => {
                        crate::coverage::note_tie_matched(&rule.attributes.unique_id);
                        return Err(crate::literal::open_point_failure(term).into());
                    }
                }
            }
            // The roots of the term's arguments decide that the left-hand side does not match
            // it (`LeftSideKey`): the outcome a matching of the two would give, without one.
            if let Some(failed) = rule
                .computed_attributes
                .left_side_key
                .refutes(definition, term)
            {
                if crate::path_facts::noted_since(facts_before)
                    || crate::open_point::answered() != answered_before
                {
                    crate::coverage::note_tie_matched(&rule.attributes.unique_id);
                }
                measure::bump(Counter::SimplifyEquationsRefutedByKey);
                return Ok(EquationAttempt::NotApplicable(failed));
            }
            applied_instance.set(0);
            // Where the tie check may follow the application ([`note_tie`]), the conjuncts its
            // instance held are collected ([`super::AppliedHeld`]).
            let held = if K::INDETERMINATE_EQUATION == IndeterminateEquation::Block
                && crate::path_facts::checking_claims()
            {
                super::AppliedHeld::enter_before_tie(term, groups[position].1, rule)
            } else {
                None
            };
            match attempt(rule, set_aside, &applied_instance) {
                Ok(EquationAttempt::Applied(result)) => {
                    if let Some(held) = held {
                        held.finish_applied(term, rule);
                    }
                    Ok(EquationAttempt::Applied((result, Arc::clone(rule))))
                }
                Ok(EquationAttempt::NotApplicable(failed)) => {
                    if crate::path_facts::noted_since(facts_before)
                        || crate::open_point::answered() != answered_before
                    {
                        crate::coverage::note_tie_matched(&rule.attributes.unique_id);
                    }
                    Ok(EquationAttempt::NotApplicable(failed))
                }
                Ok(EquationAttempt::ContextDependent) => {
                    if crate::path_facts::noted_since(facts_before)
                        || crate::open_point::answered() != answered_before
                    {
                        crate::coverage::note_tie_matched(&rule.attributes.unique_id);
                    }
                    Ok(EquationAttempt::ContextDependent)
                }
                Ok(EquationAttempt::Unused) => {
                    crate::coverage::note_tie_matched(&rule.attributes.unique_id);
                    Ok(EquationAttempt::Unused)
                }
                Ok(EquationAttempt::Indeterminate(reason)) => {
                    crate::coverage::note_tie_matched(&rule.attributes.unique_id);
                    Ok(EquationAttempt::Indeterminate(reason))
                }
                Ok(EquationAttempt::Recurred) => {
                    crate::coverage::note_tie_matched(&rule.attributes.unique_id);
                    Ok(EquationAttempt::Recurred)
                }
                Err(err) => {
                    crate::coverage::note_tie_matched(&rule.attributes.unique_id);
                    Err(err)
                }
            }
        })? {
            GroupScan::Applied((result, rule)) => {
                // An `owise` equation beside a non-executable sibling its premise does not
                // exclude (kk:t214-eq-nonexec-owise): where that sibling may apply to the
                // application (its matching and its `requires` are not refuted, decided as the
                // scan decides an equation it tries), whether the `owise` equation states its
                // value there rests on equation-nonexecutable-beside-owise. Under its default
                // `in-order` the sibling counts among the equations the `owise` one waits on, so
                // the `owise` equation's premise is false (the sibling applies) or undecided (it
                // may), and the equation states nothing there: a default-mode run takes
                // `in-order` and records it. The sibling is then an equation of the theory like
                // any other: `non-executable{}()` is an attribute about a backend's use, and no
                // sentence gives it a meaning in the theory, so where its premise holds it states
                // the application's value. So where exactly one sibling may apply and it applies
                // (its matching and its `requires` decided true), the application is that
                // sibling's value; where one only may apply, or two may (whose priorities would
                // then order them), the application is blocked, kept unevaluated. A strict run
                // stops there; work no run answers with leaves the application undecided. Where
                // no such sibling may apply, every reading agrees and the equation applies.
                let mut sibling_value = None;
                let may_apply = match &rule.computed_attributes.nonexecutable_siblings {
                    None => false,
                    Some(siblings) if siblings.unread => true,
                    Some(siblings) => {
                        let applied_at = applied_instance.get();
                        let mut may_apply = 0_usize;
                        for sibling in &siblings.rules {
                            if sibling
                                .computed_attributes
                                .left_side_key
                                .refutes(definition, term)
                                .is_some()
                            {
                                continue;
                            }
                            applied_instance.set(0);
                            let sib_facts_before = crate::path_facts::marker();
                            let sib_answered_before = crate::open_point::answered();
                            let sib_outcome = match attempt(
                                sibling,
                                SetAsideRequires::Decide,
                                &applied_instance,
                            ) {
                                Ok(outcome) => outcome,
                                Err(err) => {
                                    crate::coverage::note_tie_matched(&rule.attributes.unique_id);
                                    crate::coverage::note_tie_matched(
                                        &sibling.attributes.unique_id,
                                    );
                                    return Err(err);
                                }
                            };
                            if crate::path_facts::noted_since(sib_facts_before)
                                || crate::open_point::answered() != sib_answered_before
                            {
                                crate::coverage::note_tie_matched(&sibling.attributes.unique_id);
                            }
                            match sib_outcome {
                                EquationAttempt::NotApplicable(_)
                                | EquationAttempt::ContextDependent => {}
                                EquationAttempt::Applied(value) => {
                                    may_apply += 1;
                                    sibling_value =
                                        Some((value, Arc::clone(sibling), applied_instance.get()));
                                }
                                EquationAttempt::Unused
                                | EquationAttempt::Indeterminate(_)
                                | EquationAttempt::Recurred => {
                                    may_apply += 1;
                                    sibling_value = None;
                                    break;
                                }
                            }
                            if may_apply > 1 {
                                sibling_value = None;
                                break;
                            }
                        }
                        applied_instance.set(applied_at);
                        may_apply > 0
                    }
                };
                if may_apply {
                    crate::coverage::note_tie_matched(&rule.attributes.unique_id);
                    if let Some(siblings) = &rule.computed_attributes.nonexecutable_siblings {
                        for sibling in &siblings.rules {
                            crate::coverage::note_tie_matched(&sibling.attributes.unique_id);
                        }
                    }
                    let point = crate::open_point::OpenPoint::EQUATION_NONEXECUTABLE_BESIDE_OWISE;
                    let reading = crate::open_point::parameter_reading!(
                        crate::open_point::OpenPoint::EQUATION_NONEXECUTABLE_BESIDE_OWISE,
                        crate::open_point::IN_ORDER,
                    );
                    match crate::open_point::answer(point, &[reading]) {
                        crate::open_point::Answer::Open => {
                            return Err(super::SimplificationError::OpenPoint {
                                points: point.into(),
                                term: term.clone(),
                            }
                            .into());
                        }
                        crate::open_point::Answer::Read => {
                            if let Some((value, sibling, instance)) = sibling_value {
                                applied_instance.set(instance);
                                return Ok(TheoryScan::Applied(value, sibling));
                            }
                            return Ok(TheoryScan::Blocked);
                        }
                        crate::open_point::Answer::Withhold => {
                            return Ok(TheoryScan::Blocked);
                        }
                    }
                }
                // A function equation marked owise beside one other number ranks at the less of
                // the two (`rule_order`, equation-owise-beside-priority): where the equation that
                // applied and an equation of this group or a later one whose number lies between
                // the two may both apply, the application's value rests on that order. So it
                // does where either of two that may both apply has a number
                // priority-not-a-numeral's as-integer read; a step names equation-owise-beside-
                // priority's point first where both rest.
                if K::INDETERMINATE_EQUATION == IndeterminateEquation::Block
                    && let crate::term::TermKind::Application { symbol, .. } = term.kind()
                    && definition.has_equation_order_point(&symbol.name)
                {
                    let applied_at = applied_instance.get();
                    let readings = owise_beside_readings(
                        definition,
                        term,
                        &groups[position..],
                        &rule,
                        &mut |other| {
                            applied_instance.set(0);
                            let other_facts_before = crate::path_facts::marker();
                            let other_answered_before = crate::open_point::answered();
                            let outcome = attempt(other, SetAsideRequires::Decide, &applied_instance);
                            let blocking = !matches!(
                                outcome,
                                Ok(EquationAttempt::NotApplicable(_)
                                    | EquationAttempt::ContextDependent)
                            );
                            if blocking
                                || crate::path_facts::noted_since(other_facts_before)
                                || crate::open_point::answered() != other_answered_before
                            {
                                crate::coverage::note_tie_matched(&other.attributes.unique_id);
                            }
                            outcome.map(|_| blocking)
                        },
                    )?;
                    applied_instance.set(applied_at);
                    if !readings.is_empty() {
                        let owise_beside =
                            crate::open_point::OpenPoint::EQUATION_OWISE_BESIDE_PRIORITY;
                        let point = if readings.iter().any(|reading| {
                            reading.parameter
                                == crate::registry_rows::EQUATION_OWISE_BESIDE_PRIORITY
                        }) {
                            owise_beside
                        } else {
                            crate::open_point::OpenPoint::PRIORITY_NOT_A_NUMERAL
                        };
                        match crate::open_point::answer(point, &readings) {
                            crate::open_point::Answer::Open => {
                                return Err(super::SimplificationError::OpenPoint {
                                    points: point.into(),
                                    term: term.clone(),
                                }
                                .into());
                            }
                            crate::open_point::Answer::Withhold => {
                                return Ok(TheoryScan::Blocked);
                            }
                            crate::open_point::Answer::Read => {}
                        }
                    }
                }
                // Two equations of the group that apply here with values that share no element
                // leave the application no denotation: the text has no model, which a record
                // names ([`note_tie`]). Only the group's siblings are tried, so the cost is the
                // group's size.
                if K::INDETERMINATE_EQUATION == IndeterminateEquation::Block
                    && crate::path_facts::checking_claims()
                {
                    let applied_at = applied_instance.get();
                    note_tie(
                        definition,
                        term,
                        groups[position].1,
                        &rule,
                        &result,
                        untried,
                        set_aside,
                        from,
                        &mut |other| {
                            applied_instance.set(0);
                            attempt(other, set_aside, &applied_instance)
                        },
                    )?;
                    applied_instance.set(applied_at);
                }
                // A function application is decided by the first group that applies or blocks;
                // a lemma states nothing about the lemmas after it.
                if K::INDETERMINATE_EQUATION == IndeterminateEquation::Block
                    && crate::coverage::records_guards()
                {
                    enter_untried_guards(
                        definition,
                        term,
                        groups[position].1,
                        &rule,
                        applied_instance.get(),
                        set_aside,
                        untried,
                    );
                }
                return Ok(TheoryScan::Applied(result, rule));
            }
            GroupScan::Blocked { undecided }
                if K::INDETERMINATE_EQUATION == IndeterminateEquation::Block =>
            {
                // A rule at this priority may apply after the symbolic subject becomes more
                // concrete. Function evaluation must preserve the application and must not fall
                // through to an owise or otherwise lower-priority equation.
                //
                // On an application whose arguments are ground constructor terms (values: no
                // instantiation and no evaluation of an argument is to come) an equation of this
                // group whose matching or condition is undecided there stays undecided. Where an
                // `owise` equation with a written premise of this group or a later one may match
                // the application, that premise (no earlier equation applies, or its own
                // condition) is undecided, so whether the `owise` equation states the
                // application's value is not decided: a run stops there, taking no reading of
                // it, rather than read the unevaluated application as the function's value. An
                // equation whose condition holds there and whose instance is only not used
                // (`undecided` false) applies, so the premise is false, not undecided, and the
                // application is kept. Work no run answers with keeps the application, undecided.
                if undecided
                    && term.attributes().variables.is_empty()
                    && matches!(term.kind(), crate::term::TermKind::Application { arguments, .. }
                        if arguments.iter().all(applies_no_function))
                    && matches!(crate::open_point::scope_key(), Some((_, true, _)))
                {
                    let mut triggered_owise = false;
                    for (_, rules) in &groups[position..] {
                        for rule in rules.iter() {
                            if rule.computed_attributes.owise_premise
                                && rule
                                    .computed_attributes
                                    .left_side_key
                                    .refutes(definition, term)
                                    .is_none()
                            {
                                crate::coverage::note_tie_matched(&rule.attributes.unique_id);
                                triggered_owise = true;
                            }
                        }
                    }
                    if triggered_owise {
                        return Err(super::SimplificationError::UndecidedPremise {
                            term: term.clone(),
                        }
                        .into());
                    }
                }
                return Ok(TheoryScan::Blocked);
            }
            GroupScan::Blocked { .. } => blocked = true,
            // An equation of the group matched and holds (or may hold) of the term but was not
            // used: the lower-priority function equations' premises exclude the term, so they
            // must not apply in its place.
            GroupScan::Unused if K::INDETERMINATE_EQUATION == IndeterminateEquation::Block => {
                return Ok(TheoryScan::Blocked);
            }
            GroupScan::NotCacheable | GroupScan::Unused => not_cacheable = true,
            GroupScan::NotApplicable => {}
        }
    }
    Ok(if blocked {
        TheoryScan::Blocked
    } else if not_cacheable {
        TheoryScan::NotCacheable
    } else {
        // Every group of `groups`, the whole of what selection offers `term` in `K`, ended
        // `GroupScan::NotApplicable`: each of its attempts was `NotApplicable(MatchFailed)`.
        TheoryScan::NotApplicable(NoOfferedEquationMatched(PhantomData))
    })
}

/// Whether `term` applies no function symbol: it is built from constructors (algebraic ones
/// included), domain values, injections and collections of such terms, so no evaluation of it is
/// to come, and an equation undecided over it stays undecided.
fn applies_no_function(term: &Term) -> bool {
    let mut function = false;
    term.visit_symbols(&mut |symbol| {
        function |= symbol.attributes.is_computed();
    });
    !function
}

/// What a term scan's untried entries are made under ([`enter_untried_guards`]): the path
/// conditions and options its attempts decide under, and the equations the scan does not try
/// at this application (those whose attempt failed in an earlier evaluation of it,
/// `simplify::UnspecifiedRetry`).
pub(super) struct UntriedGuards<'a> {
    pub(super) known_predicates: &'a [Predicate],
    pub(super) options: SimplificationOptions,
    pub(super) excluded: &'a [Arc<RewriteRule>],
    /// Whether the path condition the scan's attempts decide under replaces nothing: with every
    /// known predicate `\top`, the scan assumes nothing but `\top`, which the groundness of a
    /// tie's record reads ([`note_tie`]).
    pub(super) path_condition_empty: bool,
    /// The rule conditions active against re-entry that the scan's attempts decide under, which a
    /// tie check's memo of its siblings' attempts keys ([`SiblingKey`]).
    pub(super) active_conditions: &'a super::ActiveConditions,
}

/// The untried entries of the function application `term`, which the instance at position
/// `instance` of the equation `applied` of `group` applied to, the scan of the group deciding
/// set-aside instances as `set_aside` says (`coverage::guards`).
///
/// An equation states its value at the arguments its left-hand side matches where its
/// `requires` holds and no equation of a higher group applies, so its guard decides something
/// at every application its left-hand side matches whose deciding group is its own, under each
/// instance whose matching is decided: a usable instance, one a `concrete` or `symbolic`
/// attribute set aside, and one that matches under equalities of the subject's variables. The
/// scan enters the guard of some of those instances and not of others, by an order the
/// definition does not state and by what deciding a set-aside instance can change:
/// - the equations of the group after `applied`, and the instances of `applied` after the one
///   that applied, are not tried (the group and the equation's instances stop at the first
///   that applies, in declaration and matcher order);
/// - a set-aside or conditional instance of an equation the scan tried is not decided where no
///   lower function group follows or the equation has an undecided instance
///   ([`SetAsideRequires::Unused`]), whatever its place in the group.
///
/// Each of those instances of an equation the run collects the guard of gets an untried entry,
/// under the path conditions and the conditions its match holds under, with the outcome its
/// evaluation gives (`coverage::enter_untried`); every other one has the entry its attempt
/// made. So every instance of the group's equations has one entry, and the guard outcomes of a
/// group's equations do not depend on the order in which the scan or the matcher reaches them.
/// Lower groups, `owise` included, state nothing where this group applies, and get none.
///
/// None is made for an equation the scan does not try at this application
/// ([`UntriedGuards::excluded`]), nor for one holding a literal whose element the definition
/// leaves open (`crate::literal`): an attempt of it would rest on k-rust's element, which an
/// untried entry cannot mark. Nor is one made for an equation resting on a reading of its K text
/// (`RuleAttributes::rests_on_readings`): an outcome of its guard is what the equation states only
/// under that reading, which an untried entry takes none of and cannot mark either; an attempt of
/// it asks the reading where it applies. An undecided matching makes none. The matching is work off the
/// run's clock (`stop::off_the_clock`), as the entries' evaluations are, so that it does not
/// move the point at which the run meets its step deadline. Out of line, so that its work is no
/// part of the frame of a scan, which a recursion through an equation's `requires` passes
/// through once per level (`tests::recursion_stack`).
#[inline(never)]
fn enter_untried_guards(
    definition: &BackendDefinition,
    term: &Term,
    group: &[Arc<RewriteRule>],
    applied: &Arc<RewriteRule>,
    instance: usize,
    set_aside: SetAsideRequires,
    untried: &UntriedGuards<'_>,
) {
    let Some(position) = group.iter().position(|rule| Arc::ptr_eq(rule, applied)) else {
        return;
    };
    // Each candidate equation with the number of its instances, in matcher order, the scan
    // tried: every one before `applied`, those of `applied` up to the one that applied, none
    // after it.
    let candidates = group
        .iter()
        .enumerate()
        .filter(|(_, rule)| {
            !rule.requires.is_empty()
                && rule.computed_attributes.open_literals.is_empty()
                && !rule.attributes.rests_on_readings()
                && !untried
                    .excluded
                    .iter()
                    .any(|excluded| Arc::ptr_eq(excluded, rule))
                && crate::coverage::collects_guard_of(&rule.attributes)
        })
        .map(|(at, rule)| {
            let tried = match at.cmp(&position) {
                std::cmp::Ordering::Less => usize::MAX,
                std::cmp::Ordering::Equal => instance + 1,
                std::cmp::Ordering::Greater => 0,
            };
            (rule, tried)
        })
        .collect::<Vec<_>>();
    if candidates.is_empty() {
        return;
    }
    let known_predicates = untried.known_predicates;
    crate::coverage::untried_application(
        term,
        known_predicates,
        (position, instance),
        untried.excluded.is_empty(),
        || {
            let (entries, _) = crate::stop::off_the_clock(u64::MAX, || {
                candidates
                    .into_iter()
                    .filter_map(|(rule, tried)| {
                        untried_instances(
                            definition,
                            rule,
                            term,
                            known_predicates,
                            tried,
                            set_aside,
                        )
                    })
                    .collect::<Vec<_>>()
            });
            for (rule, instances) in entries {
                for (substitution, match_conditions) in instances {
                    let mut knowledge = known_predicates.to_vec();
                    knowledge.extend(match_conditions);
                    crate::coverage::enter_untried(
                        definition,
                        &rule.attributes,
                        rule.requires.conjuncts(),
                        &substitution,
                        &knowledge,
                        untried.options,
                    );
                }
            }
        },
    );
}

/// An instance whose guard the scan did not enter: its substitution and the conditions its
/// match holds under ([`untried_instances`]).
type UntriedInstance = (Substitution, Vec<Predicate>);

/// The instances of `rule` at `term` whose guard the scan did not enter ([`enter_untried_guards`]),
/// each with the conditions its match holds under, and the equation they instantiate; `None`
/// when there is none. `tried` is the number of instances, in matcher order, the scan tried,
/// deciding set-aside instances as `set_aside` says.
fn untried_instances<'r>(
    definition: &BackendDefinition,
    rule: &'r RewriteRule,
    term: &Term,
    known_predicates: &[Predicate],
    tried: usize,
    set_aside: SetAsideRequires,
) -> Option<(EquationRule<'r>, Vec<UntriedInstance>)> {
    let (rule, instances) = equation_instances(definition, rule, term, known_predicates);
    let EquationInstances::Matched(instances) = instances else {
        return None;
    };
    // The scan decides a tried set-aside instance only where a lower group follows and no
    // instance of the equation is undecided (`simplify::instances_to_scan`).
    let decided = set_aside == SetAsideRequires::Decide
        && !instances
            .iter()
            .any(|instance| matches!(instance, Instance::Undecided));
    let untried = instances
        .into_iter()
        .enumerate()
        .filter_map(|(at, instance)| match instance {
            Instance::Usable(substitution) => (at >= tried).then(|| (substitution, Vec::new())),
            Instance::SetAside(substitution) => {
                (at >= tried || !decided).then(|| (substitution, Vec::new()))
            }
            Instance::Conditional(substitution) => {
                (at >= tried || !decided).then(|| subject_equalities(&rule, substitution))
            }
            Instance::Unused
            | Instance::NonFunctionalBinding
            | Instance::Open { .. }
            | Instance::Undecided => None,
        })
        .collect::<Vec<_>>();
    (!untried.is_empty()).then_some((rule, untried))
}

/// The probe of an equation a selection site selected for `term` and never tried
/// (`crate::coverage::Selection`): whether it has an instance at `term`, one whose left-hand
/// side matches it or whose matching is undecided, by the enumeration every use of an equation
/// shares (`simplify::equation_instances`), without deciding any `requires`. The known
/// predicates only widen the renaming to the variables they mention, which does not change
/// whether the left-hand side matches the term, so none are passed.
pub(crate) fn equation_probe(
    definition: &BackendDefinition,
    term: &Term,
) -> impl FnMut(&RewriteRule) -> bool {
    move |rule| has_instance(definition, rule, term)
}

/// Whether `rule` has an instance at `term` ([`equation_probe`]). Out of line, so that the
/// enumeration's rule and instances are no part of the frame of a scan that ends by offering
/// what it did not try (`tests::recursion_stack`).
#[inline(never)]
fn has_instance(definition: &BackendDefinition, rule: &RewriteRule, term: &Term) -> bool {
    !matches!(
        equation_instances(definition, rule, term, &[]).1,
        EquationInstances::NotMatched(_)
    )
}

/// The outcome of one equation attempt. `N` is the evidence a `NotApplicable` attempt carries:
/// [`MatchFailed`] for the term theories, whose scans the evaluated mark rests on, so that only
/// a failed match of the left-hand side can be `NotApplicable` there; `()` for the ceil and
/// predicate scans, which never feed the mark.
pub(super) enum EquationAttempt<T, N> {
    NotApplicable(N),
    /// The equation is inapplicable under the current path condition, but may apply if the same
    /// term is simplified under different assumptions. Unlike `Indeterminate`, this does not
    /// block lower-priority equations in the current scan.
    ContextDependent,
    /// The equation's left-hand side matched, or its shape keeps the evaluator from using it as
    /// a term rewrite, and the evaluator does not use it on this term: a `concrete` or
    /// `symbolic` attribute rejected the binding and its `requires` is not refuted, the match
    /// bound a variable of the subject and the equality that binding states (or the
    /// `requires`) is not refuted, or the right-hand side is a predicate or `\top` (a `\top`
    /// lemma is used only on an operand of a term-level conjunction). These
    /// are choices of when the evaluator uses an equation, not of what the definition means:
    /// the equation still holds, or may hold, so the term may equal its right-hand side. This
    /// keeps the term out of the evaluated cache and lets lower-priority simplification lemmas
    /// fire, and, as `Indeterminate` does, it keeps lower-priority function equations from
    /// firing, since their premises exclude the term ([`FunctionTheory`]).
    Unused,
    Indeterminate(ConditionIndeterminacy),
    /// The equation applied to the subject, an `Unspecified` application, in an attempt that
    /// failed: its outcome still needed a value being computed, so the attempt was undone and
    /// the subject is tried again without it (`simplify::UnspecifiedFrame`). The equation is not
    /// refuted: like `Indeterminate`, this keeps lower-priority groups from firing, while the
    /// other equations of its group are still tried.
    Recurred,
    Applied(T),
}

/// The diagnostics of the indeterminate equation attempts of the scans on one subject, held
/// until the caller knows whether the subject is kept.
///
/// A diagnostic emitted during an attempt (an undecided `requires` or obligation, an equation
/// passed over for its unbound result variables, or whatever simplifying its conditions
/// reported) is a claim about the subject's result. An indeterminate attempt does not use the
/// equation, so the subject is kept only if no other equation of the scan, or of a scan of
/// another theory on the same subject, rewrites it. The caller that sees the subject kept
/// commits the held diagnostics ([`IndeterminateAttempts::commit`]); a caller whose subject was
/// rewritten drops them, since the result they describe is not the one returned. Once committed,
/// they explain that subject, and the simplifier entry that returns the result keeps them only if
/// the result still holds it ([`diagnostic::retract_dropped`]).
#[derive(Default)]
pub(super) struct IndeterminateAttempts(Vec<Buffered>);

impl IndeterminateAttempts {
    /// The subject is kept at its node: record the held diagnostics, attempt by attempt in scan
    /// order, each explaining the subject, which is built only when there is one to record.
    pub(super) fn commit(self, subject: impl FnOnce() -> Subject) {
        if self.0.iter().all(Buffered::is_empty) {
            return;
        }
        let subject = subject();
        for attempt in self.0 {
            attempt.commit_kept(&subject);
        }
    }
}

pub(super) enum GroupScan<T> {
    Applied(T),
    /// An equation of the group may apply and was not applied (indeterminate or recurred).
    /// `undecided` when the first such outcome leaves its matching or its condition undecided;
    /// not when its condition was decided and the instance is only not used (a right-hand side
    /// with variables the left-hand side does not bind).
    Blocked {
        undecided: bool,
    },
    /// No equation applied, and some equation was `ContextDependent` and none `Unused`: the
    /// scan's answer may differ under another path condition, so the term must not be recorded
    /// as a fixed point.
    NotCacheable,
    /// No equation applied, none was undecided, and some equation matched but was not used
    /// ([`EquationAttempt::Unused`]): it holds or may hold of the term, so the term is not a
    /// fixed point to record, and in the function theory no lower-priority group applies.
    Unused,
    /// Every attempt of the group was `NotApplicable`.
    NotApplicable,
}

/// How alternatives tried in order combine when each is by itself enough to rewrite the subject:
/// the equations of one priority group ([`scan_group`]) and the instances of one equation
/// ([`scan_instances`]). The first alternative that applies gives the result. Otherwise an
/// undecided alternative (indeterminate or recurred) leaves the whole undecided, since it may
/// still apply, and the first such outcome is the whole's. Otherwise the whole is unused if one
/// alternative is, since that alternative holds or may hold of the subject whatever the others
/// say, else context dependent if one is, and not applicable only when every alternative is.
pub(super) enum Combined<T, N> {
    Applied(T),
    Indeterminate(ConditionIndeterminacy),
    Recurred,
    ContextDependent,
    Unused,
    /// Every alternative was `NotApplicable`: the evidence of the last one, none when there was
    /// no alternative.
    NotApplicable(Option<N>),
}

/// The stop a cancelled request raises ([`crate::stop::check`]).
///
/// Cold and out of line, and one word wide: the scans that poll for cancellation are inlined into
/// the frames of a recursion through an equation's `requires`, whose stack per level is bounded
/// (`tests::recursion_stack`), and a stop built in place would take its slots in every such
/// frame.
#[cold]
#[inline(never)]
fn cancelled() -> crate::stop::Unwind<super::SimplificationError> {
    match crate::stop::check() {
        Err(stop) => stop.into(),
        Ok(()) => unreachable!("a cancelled request raises at every poll"),
    }
}

/// Try `alternatives` in order with `attempt` until one applies, and combine their outcomes
/// ([`Combined`]); also returns the diagnostics of the undecided attempts, in order.
///
/// Each attempt is speculative, so its diagnostics are buffered ([`diagnostic::buffer`]) and
/// follow its outcome. An applied attempt's are committed: its result is the subject's. An
/// undecided attempt's are returned, for the caller to commit where an undecided outcome is what
/// explains the subject. The diagnostics of an attempt that does not apply, its `requires`
/// refuted or the equation not used, are dropped: they explain no result. A failed attempt's
/// are committed, as the failure is what the scan returns.
#[deny(clippy::wildcard_enum_match_arm)]
#[inline]
fn scan_alternatives<A, T, N>(
    alternatives: impl IntoIterator<Item = A>,
    mut attempt: impl FnMut(A) -> SimplifyResult<EquationAttempt<T, N>>,
) -> SimplifyResult<(Combined<T, N>, Vec<Buffered>)> {
    let mut undecided: Option<Combined<T, N>> = None;
    let mut held = Vec::new();
    let mut context_dependent = false;
    let mut unused = false;
    let mut not_applicable = None;
    for alternative in alternatives {
        // A cancellation may cut an attempt short without raising, its outcome undecided (a
        // collection match gives up when the request is cancelled): such an outcome is not one to
        // combine, so a cancelled scan returns the stop, polled here before each attempt and once
        // after the last. The polls are not right after each attempt, where its outcome would be
        // live across them in every frame of a recursion through an equation's `requires`
        // (`tests::recursion_stack`). An applied outcome is polled where it is returned: a
        // cancelled collection match keeps the matches it found, which an equation may apply
        // with where the whole set of matches would not let it.
        if crate::stop::check_cancelled() {
            return Err(cancelled());
        }
        // A guard, not `diagnostic::buffer`, whose closure would take a frame of its own on every
        // level of a recursion through an equation's `requires`.
        let buffering = diagnostic::Buffering::start();
        let outcome = attempt(alternative);
        let diagnostics = buffering.finish();
        let outcome = match outcome {
            Ok(outcome) => outcome,
            Err(unwind) => {
                diagnostics.commit();
                return Err(unwind);
            }
        };
        match outcome {
            EquationAttempt::Applied(result) => {
                diagnostics.commit();
                if crate::stop::check_cancelled() {
                    return Err(cancelled());
                }
                return Ok((Combined::Applied(result), held));
            }
            EquationAttempt::Indeterminate(reason) => {
                super::note_undecided();
                held.push(diagnostics);
                undecided.get_or_insert(Combined::Indeterminate(reason));
            }
            EquationAttempt::Recurred => {
                super::note_undecided();
                held.push(diagnostics);
                undecided.get_or_insert(Combined::Recurred);
            }
            EquationAttempt::ContextDependent => context_dependent = true,
            EquationAttempt::Unused => unused = true,
            EquationAttempt::NotApplicable(evidence) => not_applicable = Some(evidence),
        }
    }
    if crate::stop::check_cancelled() {
        return Err(cancelled());
    }
    let combined = if let Some(undecided) = undecided {
        undecided
    } else if unused {
        Combined::Unused
    } else if context_dependent {
        Combined::ContextDependent
    } else {
        Combined::NotApplicable(not_applicable)
    };
    Ok((combined, held))
}

/// Try the equations of one priority group in order until one applies ([`scan_alternatives`]).
/// An undecided group blocks; one with an unused equation is `Unused`, and one whose equations
/// were otherwise context dependent is not cacheable. The diagnostics of the undecided attempts are held in `indeterminate_attempts`,
/// for the caller to commit if the subject is kept.
#[deny(clippy::wildcard_enum_match_arm)]
#[inline]
pub(super) fn scan_group<'r, R: 'r, T, N>(
    rules: impl IntoIterator<Item = &'r Arc<R>>,
    indeterminate_attempts: &mut IndeterminateAttempts,
    attempt: impl FnMut(&'r Arc<R>) -> SimplifyResult<EquationAttempt<T, N>>,
) -> SimplifyResult<GroupScan<T>> {
    let (combined, undecided) = scan_alternatives(rules, attempt)?;
    indeterminate_attempts.0.extend(undecided);
    Ok(match combined {
        Combined::Applied(result) => GroupScan::Applied(result),
        Combined::Indeterminate(reason) => GroupScan::Blocked {
            undecided: !matches!(reason, ConditionIndeterminacy::UnboundResultVariables(_)),
        },
        Combined::Recurred => GroupScan::Blocked { undecided: true },
        Combined::ContextDependent => GroupScan::NotCacheable,
        Combined::Unused => GroupScan::Unused,
        Combined::NotApplicable(_evidence) => GroupScan::NotApplicable,
    })
}

/// Try the instances of one equation, one per matching of its left-hand side against the
/// subject, in the matcher's order, until one applies.
///
/// A left-hand side with a map or set pattern can match one subject in several ways, binding
/// `σ1, ..., σn`. Each instance `f(t) = rhs σi requires R σi` is by itself a consequence of the
/// equation, so the equation applies to `t` as soon as one instance does, and is passed over
/// only when every instance is. The instances therefore combine exactly as the equations of one
/// priority group do ([`scan_alternatives`]): the first instance that applies gives the result
/// (when several would apply with different results, the definition equates those results, and
/// the load-time check pairs the equation with itself unless its right-hand side and `ensures`
/// read only variables every matching binds alike); otherwise an undecided instance leaves the
/// equation undecided, and a set-aside instance that is not refuted leaves it unused, so that a
/// lower-priority group does not fire where this equation holds or may hold.
///
/// The undecided instances' diagnostics are committed to the enclosing collector only if the
/// equation ends undecided, as they explain that outcome. A single instance is attempted
/// directly.
#[deny(clippy::wildcard_enum_match_arm)]
pub(super) fn scan_instances<S, T, N>(
    mut instances: Vec<S>,
    mut attempt: impl FnMut(S) -> SimplifyResult<EquationAttempt<T, N>>,
) -> SimplifyResult<EquationAttempt<T, N>> {
    if instances.len() == 1 {
        return attempt(instances.pop().expect("one instance"));
    }
    scan_several_instances(instances, attempt)
}

/// [`scan_instances`] of more than one instance. Out of line: a recursion through an equation's
/// `requires` passes through the scan of its single instance once per level, so the combination
/// of several is no part of every frame of it (`tests::recursion_stack`).
#[deny(clippy::wildcard_enum_match_arm)]
#[inline(never)]
fn scan_several_instances<S, T, N>(
    instances: Vec<S>,
    attempt: impl FnMut(S) -> SimplifyResult<EquationAttempt<T, N>>,
) -> SimplifyResult<EquationAttempt<T, N>> {
    let (combined, undecided) = scan_alternatives(instances, attempt)?;
    let commit_undecided = |outcome| {
        for diagnostics in undecided {
            diagnostics.commit();
        }
        outcome
    };
    Ok(match combined {
        Combined::Applied(result) => EquationAttempt::Applied(result),
        Combined::Indeterminate(reason) => commit_undecided(EquationAttempt::Indeterminate(reason)),
        Combined::Recurred => commit_undecided(EquationAttempt::Recurred),
        Combined::ContextDependent => EquationAttempt::ContextDependent,
        Combined::Unused => EquationAttempt::Unused,
        Combined::NotApplicable(evidence) => {
            EquationAttempt::NotApplicable(evidence.expect("an equation has at least one instance"))
        }
    })
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use super::{EquationAttempt, GroupScan, IndeterminateAttempts, scan_group, scan_instances};
    use crate::{diagnostic, simplify::ConditionIndeterminacy};

    type Outcome = EquationAttempt<&'static str, ()>;

    /// Attempt alternative `index` of `outcomes`: emit a diagnostic naming it and end as given.
    fn replay(outcomes: &[Outcome], index: usize) -> Outcome {
        diagnostic::emit_rule_condition_budget_exhausted(&format!("alternative-{index}"), None, 1);
        match &outcomes[index] {
            EquationAttempt::Applied(result) => EquationAttempt::Applied(*result),
            EquationAttempt::NotApplicable(()) => EquationAttempt::NotApplicable(()),
            EquationAttempt::Indeterminate(_) => {
                EquationAttempt::Indeterminate(ConditionIndeterminacy::NoSolver)
            }
            EquationAttempt::ContextDependent => EquationAttempt::ContextDependent,
            EquationAttempt::Unused => EquationAttempt::Unused,
            EquationAttempt::Recurred => EquationAttempt::Recurred,
        }
    }

    /// The alternatives whose diagnostics reached the collector shown as `shown`.
    fn reached(outcomes: &[Outcome], shown: &str) -> Vec<usize> {
        (0..outcomes.len())
            .filter(|index| shown.contains(&format!("\"alternative-{index}\"")))
            .collect()
    }

    /// The instances of one equation, ending as `outcomes` in order; returns the scan's outcome
    /// and the instances whose diagnostics reached the collector.
    fn scan(outcomes: &[Outcome]) -> (String, Vec<usize>) {
        let (outcome, diagnostics) = diagnostic::collect(|| {
            scan_instances((0..outcomes.len()).collect(), |instance| {
                Ok(replay(outcomes, instance))
            })
        });
        let outcome = match outcome.expect("no attempt stops") {
            EquationAttempt::Applied(result) => format!("applied {result}"),
            EquationAttempt::NotApplicable(()) => "not applicable".to_owned(),
            EquationAttempt::Indeterminate(_) => "indeterminate".to_owned(),
            EquationAttempt::ContextDependent => "context dependent".to_owned(),
            EquationAttempt::Unused => "unused".to_owned(),
            EquationAttempt::Recurred => "recurred".to_owned(),
        };
        (outcome, reached(outcomes, &format!("{diagnostics:?}")))
    }

    /// The equations of one priority group, ending as `outcomes` in order; returns the scan's
    /// outcome, the equations whose diagnostics reached the collector, and how many attempts it
    /// held for the caller.
    fn scan_equations(outcomes: &[Outcome]) -> (String, Vec<usize>, usize) {
        let rules = (0..outcomes.len()).map(Arc::new).collect::<Vec<_>>();
        let mut held = IndeterminateAttempts::default();
        let (outcome, diagnostics) = diagnostic::collect(|| {
            scan_group(&rules, &mut held, |rule| Ok(replay(outcomes, **rule)))
        });
        let outcome = match outcome.expect("no attempt stops") {
            GroupScan::Applied(result) => format!("applied {result}"),
            GroupScan::Blocked { .. } => "blocked".to_owned(),
            GroupScan::NotCacheable => "not cacheable".to_owned(),
            GroupScan::Unused => "unused".to_owned(),
            GroupScan::NotApplicable => "not applicable".to_owned(),
        };
        (
            outcome,
            reached(outcomes, &format!("{diagnostics:?}")),
            held.0.len(),
        )
    }

    /// Diagnostics follow the outcome they explain: an instance passed over (refuted, unused)
    /// explains nothing, an applied instance explains the result, and undecided instances explain
    /// an undecided equation, but not one that a later instance applies.
    #[test]
    fn only_the_instances_that_explain_the_outcome_report_their_diagnostics() {
        use EquationAttempt::{Applied, Indeterminate, NotApplicable, Unused};
        let undecided = || Indeterminate(ConditionIndeterminacy::NoSolver);

        assert_eq!(
            scan(&[NotApplicable(()), Unused, Applied("r")]),
            ("applied r".to_owned(), vec![2])
        );
        assert_eq!(
            scan(&[undecided(), NotApplicable(()), Applied("r")]),
            ("applied r".to_owned(), vec![2])
        );
        assert_eq!(
            scan(&[NotApplicable(()), undecided(), Unused, undecided()]),
            ("indeterminate".to_owned(), vec![1, 3])
        );
        assert_eq!(
            scan(&[NotApplicable(()), Unused]),
            ("unused".to_owned(), vec![])
        );
        assert_eq!(
            scan(&[
                NotApplicable(()),
                EquationAttempt::Recurred,
                Unused,
                undecided()
            ]),
            ("recurred".to_owned(), vec![1, 3])
        );
    }

    /// Diagnostics follow the outcome they explain, as for the instances of one equation: an
    /// equation passed over (refuted, unused) explains nothing, an applied one explains the
    /// result, and undecided ones are held for the caller, which commits them only if the
    /// subject is kept.
    #[test]
    fn only_the_equations_that_explain_the_outcome_report_their_diagnostics() {
        use EquationAttempt::{Applied, Indeterminate, NotApplicable, Unused};
        let undecided = || Indeterminate(ConditionIndeterminacy::NoSolver);

        assert_eq!(
            scan_equations(&[NotApplicable(()), Unused, Applied("r")]),
            ("applied r".to_owned(), vec![2], 0)
        );
        assert_eq!(
            scan_equations(&[undecided(), NotApplicable(()), Applied("r")]),
            ("applied r".to_owned(), vec![2], 1)
        );
        assert_eq!(
            scan_equations(&[NotApplicable(()), undecided(), Unused, undecided()]),
            ("blocked".to_owned(), vec![], 2)
        );
        assert_eq!(
            scan_equations(&[NotApplicable(()), Unused]),
            ("unused".to_owned(), vec![], 0)
        );
        assert_eq!(
            scan_equations(&[NotApplicable(()), NotApplicable(())]),
            ("not applicable".to_owned(), vec![], 0)
        );
        assert_eq!(
            scan_equations(&[EquationAttempt::Recurred, Unused, undecided()]),
            ("blocked".to_owned(), vec![], 2)
        );
    }

    /// An equation the scan does not try at an application, one whose attempt failed in an
    /// earlier evaluation of it (`UntriedGuards::excluded`), gets no untried entry; beside the
    /// same application without it, it gets its entry.
    #[test]
    fn an_excluded_equation_gets_no_untried_entry() {
        use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

        use super::{SetAsideRequires, UntriedGuards, enter_untried_guards};
        use crate::{
            coverage::{GuardCollection, GuardOutcome},
            definition::BackendDefinition,
            rule::{applicable_groups, term_index},
            simplify::SimplificationOptions,
        };

        let equation = |label: &str, rhs: &str, hook: &str| {
            format!(
                r#"axiom{{R}} \implies{{R}}(
                    \and{{R}}(
                        \equals{{SortBool{{}}, R}}({hook}{{}}(X:SortInt{{}}, \dv{{SortInt{{}}}}("0")), \dv{{SortBool{{}}}}("true")),
                        \and{{R}}(\in{{SortInt{{}}, R}}(X0:SortInt{{}}, X:SortInt{{}}), \top{{R}}())
                    ),
                    \equals{{SortInt{{}}, R}}(f{{}}(X0:SortInt{{}}), \and{{SortInt{{}}}}(\dv{{SortInt{{}}}}("{rhs}"), \top{{SortInt{{}}}}()))
                ) [label{{}}("{label}")]"#
            )
        };
        let source = format!(
            r#"[] module MAIN
                hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
                hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
                hooked-symbol eqInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
                    [function{{}}(), total{{}}(), hook{{}}("INT.eq"), smt-hook{{}}("=")]
                hooked-symbol geInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
                    [function{{}}(), total{{}}(), hook{{}}("INT.ge"), smt-hook{{}}(">=")]
                symbol f{{}}(SortInt{{}}) : SortInt{{}} [function{{}}(), total{{}}()]
                {}
                {}
            endmodule []"#,
            equation("a", "1", "eqInt"),
            equation("b", "2", "geInt"),
        );
        let definition =
            BackendDefinition::internalize(&parse_definition(&source).unwrap(), "MAIN").unwrap();
        let term = definition
            .internalize_term(&parse_pattern(r#"f{}(\dv{SortInt{}}("0"))"#).unwrap(), &[])
            .unwrap();
        let groups = applicable_groups(definition.function_theory(), &term_index(&term));
        let group = groups.values().next().expect("one group");
        let labelled = |label: &str| {
            group
                .iter()
                .find(|rule| rule.attributes.label.as_deref() == Some(label))
                .expect("the equation is in the group")
        };
        let (a, b) = (labelled("a"), labelled("b"));
        let entered = |excluded: &[Arc<crate::rule::RewriteRule>]| {
            let ((), coverage) = crate::coverage::collect_recording(
                false,
                false,
                false,
                None,
                Some(GuardCollection::new(["b"])),
                || {
                    enter_untried_guards(
                        &definition,
                        &term,
                        group,
                        a,
                        0,
                        SetAsideRequires::Unused,
                        &UntriedGuards {
                            known_predicates: &[],
                            options: SimplificationOptions::default(),
                            excluded,
                            path_condition_empty: true,
                            active_conditions: &super::super::ActiveConditions::new(),
                        },
                    );
                },
            );
            coverage
                .guards
                .expect("the collection collected guards")
                .into_iter()
                .map(|guard| (guard.axiom, guard.outcomes))
                .collect::<Vec<_>>()
        };
        assert_eq!(
            entered(&[]),
            [("b".to_owned(), [GuardOutcome::Held].into_iter().collect())]
        );
        assert_eq!(entered(std::slice::from_ref(b)), []);
    }

    /// An alternative that matched and was set aside holds, or may hold, of the subject; one
    /// whose `requires` is refuted says nothing about it. The set-aside one decides the whole,
    /// whichever comes first, among the instances of one equation and among the equations of
    /// one group, so that a lower-priority function equation does not apply in its place.
    #[test]
    fn a_set_aside_alternative_outranks_a_refuted_one() {
        use EquationAttempt::{ContextDependent, Unused};

        assert_eq!(
            scan(&[ContextDependent, Unused]),
            ("unused".to_owned(), vec![])
        );
        assert_eq!(
            scan(&[Unused, ContextDependent]),
            ("unused".to_owned(), vec![])
        );
        assert_eq!(
            scan_equations(&[ContextDependent, Unused]),
            ("unused".to_owned(), vec![], 0)
        );
        assert_eq!(
            scan_equations(&[Unused, ContextDependent]),
            ("unused".to_owned(), vec![], 0)
        );
        assert_eq!(
            scan_equations(&[ContextDependent, ContextDependent]),
            ("not cacheable".to_owned(), vec![], 0)
        );
    }

    /// The run `d => e1(g(0)) => e2(g(0)) => e3(g(0))`, where g, a function of one integer, has
    /// the equation g(X) = 0 requires X ==Int 0 and the sibling g(X) = 1 requires `sibling`, of
    /// one priority group: each step evaluates g(0) anew, and the first equation applies there.
    /// The run in default mode, with the tie check's siblings' attempts it made, and with the
    /// memo of them off or on (`super::SiblingMemo`).
    fn three_meetings(sibling: &str, memo: bool) -> (crate::rewrite::ExecutionResult, usize) {
        use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

        use crate::definition::BackendDefinition;

        let condition = |requires: &str, rhs: i64| {
            format!(
                "  axiom{{R}} \\implies{{R}} (\\and{{R}} (\\equals{{SortBool{{}}, R}} ({requires}, \
                 \\dv{{SortBool{{}}}}(\"true\")), \\and{{R}} (\\in{{SortInt{{}}, R}} \
                 (X0:SortInt{{}}, X:SortInt{{}}), \\top{{R}} ())), \\equals{{SortInt{{}}, R}} \
                 (Lblg{{}}(X0:SortInt{{}}), \\and{{SortInt{{}}}} (\\dv{{SortInt{{}}}}(\"{rhs}\"), \
                 \\top{{SortInt{{}}}} ()))) []\n"
            )
        };
        let g0 = r#"Lblg{}(\dv{SortInt{}}("0"))"#;
        let source = format!(
            r#"[]
module MAIN
  hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
  hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
  sort SortS{{}} []
  symbol Lbld{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lble1{{}}(SortInt{{}}) : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lble2{{}}(SortInt{{}}) : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lble3{{}}(SortInt{{}}) : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblg{{}}(SortInt{{}}) : SortInt{{}} [function{{}}()]
  hooked-symbol eqInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
    [function{{}}(), total{{}}(), hook{{}}("INT.eq"), smt-hook{{}}("=")]
  hooked-symbol neInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
    [function{{}}(), total{{}}(), hook{{}}("INT.ne"), smt-hook{{}}("distinct")]
  hooked-symbol gtInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
    [function{{}}(), total{{}}(), hook{{}}("INT.gt"), smt-hook{{}}(">")]
  hooked-symbol divInt{{}}(SortInt{{}}, SortInt{{}}) : SortInt{{}}
    [function{{}}(), hook{{}}("INT.tdiv"), smt-hook{{}}("div")]
  hooked-symbol orBool{{}}(SortBool{{}}, SortBool{{}}) : SortBool{{}}
    [function{{}}(), total{{}}(), hook{{}}("BOOL.or"), smt-hook{{}}("or")]
  hooked-symbol andBool{{}}(SortBool{{}}, SortBool{{}}) : SortBool{{}}
    [function{{}}(), total{{}}(), hook{{}}("BOOL.and"), smt-hook{{}}("and")]
{first}{second}  axiom{{}} \rewrites{{SortS{{}}}} (Lbld{{}}(), Lble1{{}}({g0})) []
  axiom{{}} \rewrites{{SortS{{}}}} (Lble1{{}}(Y:SortInt{{}}), Lble2{{}}({g0})) []
  axiom{{}} \rewrites{{SortS{{}}}} (Lble2{{}}(Y:SortInt{{}}), Lble3{{}}({g0})) []
endmodule []
"#,
            first = condition(r#"eqInt{}(X:SortInt{}, \dv{SortInt{}}("0"))"#, 0),
            second = condition(sibling, 1),
        );
        let definition =
            BackendDefinition::internalize(&parse_definition(&source).unwrap(), "MAIN").unwrap();
        let start = definition
            .internalize_term(&parse_pattern("Lbld{}()").unwrap(), &[])
            .unwrap();
        let off = super::SIBLING_MEMO_OFF.replace(!memo);
        let before = super::SIBLING_ATTEMPTS.get();
        let result = crate::rewrite::execute_with_solver(
            &definition,
            crate::rewrite::Pattern {
                term: start,
                constraints: Vec::new(),
            },
            crate::rewrite::ExecutionOptions {
                reading_mode: crate::open_point::ReadingMode::Default,
                ..crate::rewrite::ExecutionOptions::default()
            },
            &crate::smt::NoSolver,
        );
        let attempts = super::SIBLING_ATTEMPTS.get() - before;
        super::SIBLING_MEMO_OFF.set(off);
        (result, attempts)
    }

    /// A tie check met again at an application where its sibling did not apply does not try the
    /// sibling again: at g(0) the sibling's `requires` X =/=Int 0 is refuted, so of the three
    /// meetings the first tries it and the memo serves the other two, while with the memo off
    /// each meeting tries it. The run is the same either way, with no tie and no reading. A
    /// sibling whose refutation rests on a reading (`requires` X ==Int 0 orBool 1 /Int X >Int 0,
    /// true where the right operand is skipped and `\bottom` strictly) is served too, and the
    /// memo notes its reading again: the run lists it as with the memo off. Contrast, differing in
    /// the cause the memo keeps nothing for: a sibling that applies (`requires` X ==Int 0, value
    /// 1 apart from 0) is tried at every meeting, each recording the tie under its step's rule.
    #[test]
    fn a_sibling_that_did_not_apply_is_not_tried_again() {
        let x = "X:SortInt{}";
        let zero = r#"\dv{SortInt{}}("0")"#;
        let leaves = |result: &crate::rewrite::ExecutionResult| {
            result
                .leaves
                .iter()
                .map(|leaf| leaf.pattern.term.clone())
                .collect::<Vec<_>>()
        };

        let refuted = format!("neInt{{}}({x}, {zero})");
        let (kept, served) = three_meetings(&refuted, true);
        let (unkept, made) = three_meetings(&refuted, false);
        assert_eq!(served, 1);
        assert!(made > 1, "each meeting tries the sibling: {made}");
        assert_eq!(leaves(&kept), leaves(&unkept));
        for result in [&kept, &unkept] {
            assert!(result.contradicted_claims.is_empty());
            assert!(result.short_circuit_readings.is_empty());
        }

        let applies = format!("eqInt{{}}({x}, {zero})");
        let (tie, tried) = three_meetings(&applies, true);
        assert_eq!(tried, made);
        // One record per meeting, each observed by the rule whose step met g(0).
        assert_eq!(tie.contradicted_claims.len(), 3);
        assert!(
            tie.contradicted_claims
                .iter()
                .all(|claim| claim.equation_tie().is_some())
        );

        let undefined = format!(r#"gtInt{{}}(divInt{{}}(\dv{{SortInt{{}}}}("1"), {x}), {zero})"#);
        let read = format!("orBool{{}}(eqInt{{}}({x}, {zero}), {undefined})");
        let (reading, served) = three_meetings(&read, true);
        let (unkept, tried) = three_meetings(&read, false);
        assert_eq!(served, 1);
        assert_eq!(tried, made);
        // Listed under each step's rule, as the run with the memo off lists it.
        assert_eq!(reading.short_circuit_readings.len(), 3);
        assert_eq!(
            reading.short_circuit_readings,
            unkept.short_circuit_readings
        );
        assert_eq!(leaves(&reading), leaves(&unkept));
        assert!(reading.contradicted_claims.is_empty());
    }

    /// The run `d => e1(g(0))` of a definition whose function `g` has two equations of one
    /// priority group: `first`, which applies at g(0), and `sibling`, which the tie check then
    /// tries (`note_tie`). Each is `(argument, requires, value)`: g's argument in the left-hand
    /// side (a variable `X` or a literal), the `requires` as a KORE Bool term, and the value.
    /// With the number of sibling attempts made.
    fn one_tie(
        first: (&str, &str, i64),
        sibling: (&str, &str, i64),
    ) -> (crate::rewrite::ExecutionResult, usize) {
        use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

        use crate::definition::BackendDefinition;

        let equation = |(argument, requires, value): (&str, &str, i64)| {
            format!(
                "  axiom{{R}} \\implies{{R}} (\\and{{R}} (\\equals{{SortBool{{}}, R}} ({requires}, \
                 \\dv{{SortBool{{}}}}(\"true\")), \\and{{R}} (\\in{{SortInt{{}}, R}} \
                 (X0:SortInt{{}}, {argument}), \\top{{R}} ())), \\equals{{SortInt{{}}, R}} \
                 (Lblg{{}}(X0:SortInt{{}}), \\and{{SortInt{{}}}} (\\dv{{SortInt{{}}}}(\"{value}\"), \
                 \\top{{SortInt{{}}}} ()))) []\n"
            )
        };
        let g0 = r#"Lblg{}(\dv{SortInt{}}("0"))"#;
        let source = format!(
            r#"[]
module MAIN
  hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
  hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
  sort SortS{{}} []
  symbol Lbld{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lble1{{}}(SortInt{{}}) : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblg{{}}(SortInt{{}}) : SortInt{{}} [function{{}}()]
  hooked-symbol eqInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
    [function{{}}(), total{{}}(), hook{{}}("INT.eq"), smt-hook{{}}("=")]
  hooked-symbol neInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
    [function{{}}(), total{{}}(), hook{{}}("INT.ne"), smt-hook{{}}("distinct")]
  hooked-symbol gtInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
    [function{{}}(), total{{}}(), hook{{}}("INT.gt"), smt-hook{{}}(">")]
  hooked-symbol divInt{{}}(SortInt{{}}, SortInt{{}}) : SortInt{{}}
    [function{{}}(), hook{{}}("INT.tdiv"), smt-hook{{}}("div")]
  hooked-symbol orBool{{}}(SortBool{{}}, SortBool{{}}) : SortBool{{}}
    [function{{}}(), total{{}}(), hook{{}}("BOOL.or"), smt-hook{{}}("or")]
  hooked-symbol andBool{{}}(SortBool{{}}, SortBool{{}}) : SortBool{{}}
    [function{{}}(), total{{}}(), hook{{}}("BOOL.and"), smt-hook{{}}("and")]
  hooked-symbol notBool{{}}(SortBool{{}}) : SortBool{{}}
    [function{{}}(), total{{}}(), hook{{}}("BOOL.not"), smt-hook{{}}("not")]
{first}{second}  axiom{{}} \rewrites{{SortS{{}}}} (Lbld{{}}(), Lble1{{}}({g0})) []
endmodule []
"#,
            first = equation(first),
            second = equation(sibling),
        );
        let definition =
            BackendDefinition::internalize(&parse_definition(&source).unwrap(), "MAIN").unwrap();
        let start = definition
            .internalize_term(&parse_pattern("Lbld{}()").unwrap(), &[])
            .unwrap();
        let before = super::SIBLING_ATTEMPTS.get();
        let result = crate::rewrite::execute_with_solver(
            &definition,
            crate::rewrite::Pattern {
                term: start,
                constraints: Vec::new(),
            },
            crate::rewrite::ExecutionOptions {
                reading_mode: crate::open_point::ReadingMode::Default,
                ..crate::rewrite::ExecutionOptions::default()
            },
            &crate::smt::NoSolver,
        );
        (result, super::SIBLING_ATTEMPTS.get() - before)
    }

    /// [`one_tie`] with the work of `super::refuted_by_a_conjunct` in it: the conjuncts decided
    /// alone, and the `requires` the applied equation's held conjuncts refuted.
    fn one_tie_prechecks(
        first: (&str, &str, i64),
        sibling: (&str, &str, i64),
    ) -> (crate::rewrite::ExecutionResult, (usize, usize)) {
        let before = super::super::TIE_PRECHECKS.get();
        let (result, attempts) = one_tie(first, sibling);
        assert_eq!(attempts, 1, "the tie check tries the sibling once");
        let after = super::super::TIE_PRECHECKS.get();
        (result, (after.0 - before.0, after.1 - before.1))
    }

    /// `orBool(X ==Int 0, 1 /Int X >Int 0)` at X = 0: `true`, where the skipped right operand is
    /// `\bottom` strictly, so deciding it takes a short-circuit reading (as in
    /// [`a_sibling_that_did_not_apply_is_not_tried_again`]): a conjunct whose evaluation shows.
    const READS_AT_ZERO: &str = r#"orBool{}(eqInt{}(X:SortInt{}, \dv{SortInt{}}("0")), gtInt{}(divInt{}(\dv{SortInt{}}("1"), X:SortInt{}), \dv{SortInt{}}("0")))"#;

    /// The value of the run's one leaf, `e1(v)`.
    fn leaf_value(result: &crate::rewrite::ExecutionResult) -> String {
        assert_eq!(result.leaves.len(), 1);
        format!("{:?}", result.leaves[0].pattern.term)
    }

    /// KPERF option 1, the shape of kore.k's `headGuard`: the equation that applied at g(0) has
    /// the literal 0 in its left-hand side, and its sibling `g(X) => 1 requires X =/=Int 0
    /// andBool C` is refuted at X = 0 by its first conjunct. `false andBool C` is never `true`,
    /// so the sibling applies nowhere here whatever C is, and its second conjunct is not decided:
    /// the run takes none of the reading C would take, and records no tie, the value of g(0)
    /// being the first equation's.
    #[test]
    fn a_tie_sibling_refuted_by_its_first_conjunct_decides_no_other() {
        let first_false = format!(
            r#"andBool{{}}(neInt{{}}(X:SortInt{{}}, \dv{{SortInt{{}}}}("0")), {READS_AT_ZERO})"#
        );
        let (result, work) = one_tie_prechecks(
            (r#"\dv{SortInt{}}("0")"#, r#"\dv{SortBool{}}("true")"#, 0),
            ("X:SortInt{}", &first_false, 1),
        );
        assert_eq!(
            work,
            (1, 0),
            "one conjunct decided alone refutes the sibling"
        );
        assert!(result.contradicted_claims.is_empty());
        assert!(
            result.short_circuit_readings.is_empty(),
            "the conjunct after the refuting one is not decided: {:?}",
            result.short_circuit_readings
        );
        // The same sibling with its conjuncts the other way round: the reading's conjunct comes
        // first and is decided (it is `true`), so its reading is taken, the interim's prefix.
        let reading_first = format!(
            r#"andBool{{}}({READS_AT_ZERO}, neInt{{}}(X:SortInt{{}}, \dv{{SortInt{{}}}}("0")))"#
        );
        let (prefix, _) = one_tie(
            (r#"\dv{SortInt{}}("0")"#, r#"\dv{SortBool{}}("true")"#, 0),
            ("X:SortInt{}", &reading_first, 1),
        );
        assert!(prefix.contradicted_claims.is_empty());
        assert!(
            !prefix.short_circuit_readings.is_empty(),
            "a conjunct decided before the refuting one keeps its reading"
        );
        assert_eq!(leaf_value(&result), leaf_value(&prefix));
        // Met three times, the attempt refuted by a conjunct is kept by the sibling memo
        // (`SiblingMemo`) and served at the other two meetings as made: the run is that of the
        // memo off, where each meeting decides the conjunct again.
        for shape in [&first_false, &reading_first] {
            let (kept, served) = three_meetings(shape, true);
            let (unkept, made) = three_meetings(shape, false);
            assert_eq!(served, 1);
            assert_eq!(made, 3);
            assert_eq!(kept.short_circuit_readings, unkept.short_circuit_readings);
            assert!(kept.contradicted_claims.is_empty());
            assert!(unkept.contradicted_claims.is_empty());
        }
    }

    /// A sibling whose `requires` is one top-level conjunct is decided whole, as before KPERF:
    /// an `andBool` under an `orBool` is not split, so the refuted shape of
    /// [`a_tie_sibling_refuted_by_its_first_conjunct_decides_no_other`] written as `C orBool C`
    /// takes the reading its second operand's evaluation takes.
    #[test]
    fn a_tie_sibling_with_one_conjunct_is_decided_whole() {
        let single = format!(
            r#"andBool{{}}(neInt{{}}(X:SortInt{{}}, \dv{{SortInt{{}}}}("0")), {READS_AT_ZERO})"#
        );
        let whole = format!(r#"orBool{{}}({single}, {single})"#);
        let (result, attempts) = one_tie(
            (r#"\dv{SortInt{}}("0")"#, r#"\dv{SortBool{}}("true")"#, 0),
            ("X:SortInt{}", &whole, 1),
        );
        assert_eq!(attempts, 1);
        assert!(result.contradicted_claims.is_empty());
        assert!(
            !result.short_circuit_readings.is_empty(),
            "a one-conjunct requires is decided as written"
        );
    }

    /// Where the sibling applies, deciding its conjuncts alone first changes nothing: none is
    /// refuted, the whole `requires` is decided, and the tie it makes with the first equation
    /// (values 0 and 1, apart) is recorded as before.
    #[test]
    fn a_tie_sibling_none_of_whose_conjuncts_is_refuted_still_ties() {
        let holds = r#"andBool{}(eqInt{}(X:SortInt{}, \dv{SortInt{}}("0")), neInt{}(X:SortInt{}, \dv{SortInt{}}("1")))"#;
        let (result, attempts) = one_tie(
            (r#"\dv{SortInt{}}("0")"#, r#"\dv{SortBool{}}("true")"#, 0),
            ("X:SortInt{}", holds, 1),
        );
        assert_eq!(attempts, 1);
        assert_eq!(result.contradicted_claims.len(), 1);
        assert!(result.contradicted_claims[0].equation_tie().is_some());
    }

    /// KPERF option 1', the shape of kore.k's `prepareAt`: the equation that applied at g(0)
    /// requires `A andBool notBool B` and its sibling `A andBool B`, A = X =/=Int 5 and
    /// B = X ==Int 1. The applied instance held `notBool B`, so the sibling's conjunct B is
    /// `false` there, and the sibling is refuted with no conjunct of it decided, A's work not
    /// done again. So the other way round: the applied equation held B, and the sibling's
    /// `notBool B` is `false`. Either way no tie is recorded, nor any reading taken.
    #[test]
    fn a_tie_sibling_whose_conjunct_the_applied_equation_negated_is_refuted_undecided() {
        let a = r#"neInt{}(X:SortInt{}, \dv{SortInt{}}("5"))"#;
        let and = |left: &str, right: &str| format!("andBool{{}}({left}, {right})");
        let not = |operand: &str| format!("notBool{{}}({operand})");
        for b in [
            r#"eqInt{}(X:SortInt{}, \dv{SortInt{}}("1"))"#,
            r#"eqInt{}(X:SortInt{}, \dv{SortInt{}}("0"))"#,
        ] {
            // `notBool B` held where B is X ==Int 1, B where it is X ==Int 0.
            let (applied, sibling) = if b.contains(r#"("1")"#) {
                (and(a, &not(b)), and(a, b))
            } else {
                (and(a, b), and(a, &not(b)))
            };
            let (result, work) =
                one_tie_prechecks(("X:SortInt{}", &applied, 0), ("X:SortInt{}", &sibling, 1));
            assert_eq!(
                work,
                (0, 1),
                "{sibling}: refuted by the applied equation alone"
            );
            assert!(result.contradicted_claims.is_empty());
            assert!(result.short_circuit_readings.is_empty());
        }
        // Control: a sibling `A andBool X =/=Int 0`, whose `false` conjunct the applied equation
        // did not hold negated, is decided conjunct by conjunct, A then the refuting one.
        let (result, work) = one_tie_prechecks(
            (
                "X:SortInt{}",
                &and(a, &not(r#"eqInt{}(X:SortInt{}, \dv{SortInt{}}("1"))"#)),
                0,
            ),
            (
                "X:SortInt{}",
                &and(a, r#"neInt{}(X:SortInt{}, \dv{SortInt{}}("0"))"#),
                1,
            ),
        );
        assert_eq!(work, (2, 0));
        assert!(result.contradicted_claims.is_empty());
    }

    /// The run `d => e1(g(0)) => e2(g(0)) => e3(g(0))` with its coverage collected, where g has
    /// the equation `gFirst`, g(X) = 0 requires X ==Int h(X), and the sibling `gSibling`, g(X) =
    /// 1 requires X =/=Int k(X), of one priority group, and h and k, total, have the equations
    /// `hEq`, h(X) = X, and `kEq`, k(X) = X. Each step evaluates g(0) anew: `gFirst` applies,
    /// its `requires` applying `hEq`, and the tie check attempts `gSibling`, refuted, whose
    /// `requires` would apply `kEq`. The run under the sibling memo's replay `replay`, or with
    /// the memo off (`None`), with the siblings' attempts it made, and the checks of served
    /// attempts made again and the differences they found.
    fn covered_meetings(
        replay: Option<super::SiblingReplay>,
    ) -> (crate::rewrite::ExecutionResult, usize, (u64, u64)) {
        use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

        use crate::definition::BackendDefinition;

        let equation = |label: &str, head: &str, requires: &str, rhs: &str| {
            format!(
                "  axiom{{R}} \\implies{{R}} (\\and{{R}} ({requires}, \\and{{R}} \
                 (\\in{{SortInt{{}}, R}} (X0:SortInt{{}}, X:SortInt{{}}), \\top{{R}} ())), \
                 \\equals{{SortInt{{}}, R}} ({head}{{}}(X0:SortInt{{}}), \\and{{SortInt{{}}}} \
                 ({rhs}, \\top{{SortInt{{}}}} ()))) [label{{}}(\"{label}\")]\n"
            )
        };
        let holds = |condition: &str| {
            format!("\\equals{{SortBool{{}}, R}} ({condition}, \\dv{{SortBool{{}}}}(\"true\"))")
        };
        let g0 = r#"Lblg{}(\dv{SortInt{}}("0"))"#;
        let axioms = [
            equation(
                "gFirst",
                "Lblg",
                &holds("eqInt{}(X:SortInt{}, Lblh{}(X:SortInt{}))"),
                r#"\dv{SortInt{}}("0")"#,
            ),
            equation(
                "gSibling",
                "Lblg",
                &holds("neInt{}(X:SortInt{}, Lblk{}(X:SortInt{}))"),
                r#"\dv{SortInt{}}("1")"#,
            ),
            equation("hEq", "Lblh", "\\top{R} ()", "X:SortInt{}"),
            equation("kEq", "Lblk", "\\top{R} ()", "X:SortInt{}"),
        ];
        let source = format!(
            r#"[]
module MAIN
  hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
  hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
  sort SortS{{}} []
  symbol Lbld{{}}() : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lble1{{}}(SortInt{{}}) : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lble2{{}}(SortInt{{}}) : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lble3{{}}(SortInt{{}}) : SortS{{}} [constructor{{}}(), functional{{}}()]
  symbol Lblg{{}}(SortInt{{}}) : SortInt{{}} [function{{}}()]
  symbol Lblh{{}}(SortInt{{}}) : SortInt{{}} [function{{}}(), total{{}}()]
  symbol Lblk{{}}(SortInt{{}}) : SortInt{{}} [function{{}}(), total{{}}()]
  hooked-symbol eqInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
    [function{{}}(), total{{}}(), hook{{}}("INT.eq"), smt-hook{{}}("=")]
  hooked-symbol neInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
    [function{{}}(), total{{}}(), hook{{}}("INT.ne"), smt-hook{{}}("distinct")]
{axioms}  axiom{{}} \rewrites{{SortS{{}}}} (Lbld{{}}(), Lble1{{}}({g0})) []
  axiom{{}} \rewrites{{SortS{{}}}} (Lble1{{}}(Y:SortInt{{}}), Lble2{{}}({g0})) []
  axiom{{}} \rewrites{{SortS{{}}}} (Lble2{{}}(Y:SortInt{{}}), Lble3{{}}({g0})) []
endmodule []
"#,
            axioms = axioms.concat(),
        );
        let definition =
            BackendDefinition::internalize(&parse_definition(&source).unwrap(), "MAIN").unwrap();
        let start = definition
            .internalize_term(&parse_pattern("Lbld{}()").unwrap(), &[])
            .unwrap();
        let off = super::SIBLING_MEMO_OFF.replace(replay.is_none());
        let previous = super::SIBLING_REPLAY_TEST.replace(replay);
        let attempts_before = super::SIBLING_ATTEMPTS.get();
        let checks_before = super::REPLAYS_VERIFIED.get();
        let result = crate::rewrite::execute_with_solver(
            &definition,
            crate::rewrite::Pattern {
                term: start,
                constraints: Vec::new(),
            },
            crate::rewrite::ExecutionOptions {
                reading_mode: crate::open_point::ReadingMode::Default,
                collect_coverage: true,
                ..crate::rewrite::ExecutionOptions::default()
            },
            &crate::smt::NoSolver,
        );
        let attempts = super::SIBLING_ATTEMPTS.get() - attempts_before;
        let checks = super::REPLAYS_VERIFIED.get();
        super::SIBLING_REPLAY_TEST.set(previous);
        super::SIBLING_MEMO_OFF.set(off);
        (
            result,
            attempts,
            (
                checks.checked - checks_before.checked,
                checks.differed() - checks_before.differed(),
            ),
        )
    }

    /// The equation edges of a run are the same whether the sibling memo is off, serves the
    /// attempts it kept (`exact`), or makes each again and checks it (`verify`): each meeting's
    /// `gFirst` applies `hEq` in its `requires`, and a sibling's attempt, made or served,
    /// reports nothing, so `gSibling`'s `kEq` is in no edge and not applied. The memo does what
    /// it does in each mode: off, it serves nothing; `exact` serves the meetings after the
    /// first; `verify` makes them again and finds each equal to the kept trace.
    #[test]
    fn the_sibling_replay_modes_give_the_same_equation_edges() {
        use super::SiblingReplay::{Exact, Verify};

        let edges = |result: &crate::rewrite::ExecutionResult| {
            let coverage = result
                .coverage
                .as_ref()
                .expect("the run collected coverage");
            (coverage.applied.clone(), coverage.equation_edges.clone())
        };
        let (off, made, _) = covered_meetings(None);
        let (exact, served, unchecked) = covered_meetings(Some(Exact));
        let (verified, remade, checks) = covered_meetings(Some(Verify));
        assert!(made > 1, "each meeting tries the sibling: {made}");
        assert_eq!(served, 1);
        assert_eq!(unchecked, (0, 0));
        assert_eq!(remade, made);
        assert_eq!(checks, ((made - 1) as u64, 0));
        let expected = [("gFirst".to_owned(), "hEq".to_owned())]
            .into_iter()
            .collect::<std::collections::BTreeSet<_>>();
        let (applied, off_edges) = edges(&off);
        assert_eq!(off_edges, expected);
        assert!(applied.contains("gFirst") && applied.contains("hEq"));
        assert!(!applied.contains("gSibling") && !applied.contains("kEq"));
        assert_eq!(edges(&exact), edges(&off));
        assert_eq!(edges(&verified), edges(&off));
    }

    /// A sibling's attempt whose answers at open points changed only counters is kept, and
    /// serving it leaves what making it again leaves. In a default-mode run's scope, work that
    /// rests on kk:t491-anywhere-production-value's `is-value`, a reading of the definition's
    /// load the run took before its first step, answers by it without recording it (it counts
    /// as resting on the reading), and work at a point whose answer holds in every reading
    /// counts an answered point: the trace is kept, the scope records no reading and no stop
    /// either way, and its replay moves the counters as a second making does. Contrast,
    /// differing in the cause the memo keeps nothing for: the same work with one answer that
    /// takes kk:t818-kore-anywhere-apart's `congruence-apart` into the scope's record.
    #[test]
    fn a_sibling_attempt_that_answered_only_counters_is_replayed_exactly() {
        use crate::open_point::{
            ANYWHERE_PRODUCTION_IS_VALUE, CONGRUENCE_APART, ReadingMode, ReadingScope,
        };

        let counting = || {
            assert!(crate::open_point::rests_on_load_reading(
                ANYWHERE_PRODUCTION_IS_VALUE
            ));
            crate::open_point::holds_in_every_reading();
        };
        let made = |work: &dyn Fn()| {
            let trace = super::SiblingTrace::start(super::SiblingReplay::Counters);
            let ((), record) = crate::stop::with_operation_record(work);
            trace.finish(&record, Vec::new(), Vec::new())
        };
        let moved = |work: &dyn Fn()| {
            let mark = crate::open_point::answer_mark();
            work();
            mark.counts_since()
        };

        let scope = ReadingScope::enter(ReadingMode::Default);
        let kept = made(&counting).expect("an attempt that only counted is kept");
        let again = moved(&counting).expect("making it again writes no record");
        let served = moved(&|| kept.replay()).expect("serving it writes no record");
        assert_eq!(kept.answers, again);
        assert_eq!(served, again);
        let rested = crate::open_point::rested_mark();
        kept.replay();
        assert!(
            rested.rested(),
            "the replay rests on the reading as the attempt did"
        );
        assert_eq!((scope.opened(), scope.readings()), (None, vec![]));
        drop(scope);

        let scope = ReadingScope::enter(ReadingMode::Default);
        let reading = || {
            counting();
            assert!(crate::open_point::rests_on_congruence_apart());
        };
        assert_eq!(
            made(&reading),
            Err(super::SiblingNotKeepable::RecordWritten)
        );
        assert_eq!(scope.readings(), [CONGRUENCE_APART]);
    }

    /// The trace of a sibling's attempt under `replay`, made by `work`, where the memo keeps it.
    fn made_under(
        replay: super::SiblingReplay,
        work: &dyn Fn(),
    ) -> Result<super::SiblingTraceKept, super::SiblingNotKeepable> {
        let trace = super::SiblingTrace::start(replay);
        let ((), record) = crate::stop::with_operation_record(work);
        trace.finish(&record, Vec::new(), Vec::new())
    }

    /// Under `exact`, a sibling's attempt whose answer took a reading into the record of the
    /// scope it ran in, and stopped nowhere, is kept with the reading it took, whatever the
    /// record already held, and serving it leaves what making it again leaves. The attempt takes
    /// kk:t818-kore-anywhere-apart's `congruence-apart` in a default-mode run's scope that holds
    /// that reading already, so it adds nothing there; served in a fresh scope of an equal answer
    /// scope, it takes the reading there, with the counters a second making moves, and an
    /// attempt made again there leaves a trace equal to the kept one (verify finds no
    /// difference). Contrasts, differing in the cause: in a strict run's scope, a scope with
    /// another answer scope, the same answer stops, and the attempt is not kept; and a trace that
    /// took no reading differs from the kept one in its record writes, which verify reports.
    #[test]
    fn a_sibling_attempt_that_took_a_reading_is_replayed_with_it() {
        use super::SiblingReplay::Exact;
        use crate::open_point::{CONGRUENCE_APART, ReadingMode, ReadingScope, answer_scope};

        let reading = || assert!(crate::open_point::rests_on_congruence_apart());

        let held = ReadingScope::enter(ReadingMode::Default);
        let key = answer_scope();
        reading();
        let kept = made_under(Exact, &reading).expect("a reading and no stop is kept");
        assert!(kept.writes.read() && !kept.writes.asked());
        assert_eq!(held.readings(), [CONGRUENCE_APART]);
        drop(held);

        let again = ReadingScope::enter(ReadingMode::Default);
        let mark = crate::open_point::answer_mark();
        reading();
        let (counts, readings) = (mark.counts(), again.readings());
        drop(again);
        assert_eq!(readings, [CONGRUENCE_APART]);

        let served = ReadingScope::enter(ReadingMode::Default);
        assert_eq!(answer_scope(), key);
        let mark = crate::open_point::answer_mark();
        kept.replay();
        assert_eq!(mark.counts(), counts);
        assert_eq!((served.readings(), served.opened()), (readings, None));
        drop(served);

        let remade = ReadingScope::enter(ReadingMode::Default);
        let made = made_under(Exact, &reading);
        assert_eq!(
            super::check_replay(&kept, made.as_ref().map_err(|reason| *reason), None),
            super::ReplayCheck::Equal
        );
        drop(remade);

        let strict = ReadingScope::enter(ReadingMode::Strict);
        assert_ne!(answer_scope(), key);
        let stopping = || assert!(!crate::open_point::rests_on_congruence_apart());
        assert_eq!(
            made_under(Exact, &stopping),
            Err(super::SiblingNotKeepable::RecordStop)
        );
        assert!(strict.opened().is_some());
        drop(strict);

        let other = ReadingScope::enter(ReadingMode::Default);
        let counting = made_under(Exact, &|| {
            crate::open_point::holds_in_every_reading();
        })
        .expect("an attempt that only counted is kept");
        assert!(super::sibling_trace_differences(&kept, &counting).contains(&"record writes"));
        assert_eq!(other.readings(), vec![]);
    }

    /// Under `exact`, a sibling's attempt made inside provisional work, whose answer noted an ask
    /// there, is kept with the ask, and serving it in other provisional work notes the same ask:
    /// recorded in a default-mode run's scope, each takes kk:t818's `congruence-apart` there.
    /// Contrast, differing in the cause: under `counters` the same attempt is not kept.
    #[test]
    fn a_sibling_attempt_that_noted_an_ask_is_replayed_with_it() {
        use super::SiblingReplay::{Counters, Exact};
        use crate::open_point::{CONGRUENCE_APART, ReadingMode, ReadingScope, provisionally};

        let reading = || {
            crate::open_point::rests_on_congruence_apart();
        };
        let scope = ReadingScope::enter(ReadingMode::Default);
        let (kept, asked) = provisionally(|| made_under(Exact, &reading));
        let kept = kept.expect("an ask and no stop is kept");
        // Provisional work takes the reading into its own record too, beside the ask.
        assert!(kept.writes.asked());
        assert!(asked.record());
        assert_eq!(scope.readings(), [CONGRUENCE_APART]);
        drop(scope);

        let scope = ReadingScope::enter(ReadingMode::Default);
        let ((), served) = provisionally(|| kept.replay());
        assert!(served.record());
        assert_eq!(scope.readings(), [CONGRUENCE_APART]);

        let (unkept, _) = provisionally(|| made_under(Counters, &reading));
        assert_eq!(unkept, Err(super::SiblingNotKeepable::RecordWritten));
    }

    /// Under `verify` the memo serves nothing: each meeting of the tie check makes the sibling's
    /// attempt again, as with the memo off, and each attempt the memo would have served is
    /// checked against the kept trace, with no difference. Contrast, differing in the cause:
    /// under `exact` the memo serves the meetings after the first.
    #[test]
    fn verify_makes_each_served_attempt_again_and_finds_it_equal() {
        let refuted = r#"neInt{}(X:SortInt{}, \dv{SortInt{}}("0"))"#;
        let under = |replay| {
            let previous = super::SIBLING_REPLAY_TEST.replace(Some(replay));
            let before = super::REPLAYS_VERIFIED.get();
            let (result, attempts) = three_meetings(refuted, true);
            let after = super::REPLAYS_VERIFIED.get();
            super::SIBLING_REPLAY_TEST.set(previous);
            (
                result,
                attempts,
                (
                    after.checked - before.checked,
                    after.differed() - before.differed(),
                ),
            )
        };
        let (_, unserved) = three_meetings(refuted, false);
        let (verified, made, checks) = under(super::SiblingReplay::Verify);
        let (exact, served, unchecked) = under(super::SiblingReplay::Exact);
        assert_eq!(made, unserved);
        assert_eq!(checks, ((made - 1) as u64, 0));
        assert_eq!(served, 1);
        assert_eq!(unchecked, (0, 0));
        let leaves = |result: &crate::rewrite::ExecutionResult| {
            result
                .leaves
                .iter()
                .map(|leaf| (leaf.pattern.term.clone(), leaf.readings()))
                .collect::<Vec<_>>()
        };
        assert_eq!(leaves(&verified), leaves(&exact));
    }

    /// The memo's replay is `exact` where `KRUST_SIBLING_REPLAY` is unset or empty, and each of
    /// `counters`, `exact` and `verify` names its own. Contrast, differing in the cause: a value
    /// none of them names stops the process rather than run under some replay.
    #[test]
    fn the_sibling_replay_is_exact_unless_another_is_named() {
        use super::SiblingReplay::{Counters, Exact, Verify};
        use super::sibling_replay_named as named;

        assert_eq!(named(None), Exact);
        assert_eq!(named(Some("")), Exact);
        assert_eq!(named(Some("exact")), Exact);
        assert_eq!(named(Some("counters")), Counters);
        assert_eq!(named(Some("verify")), Verify);
        let unknown = std::panic::catch_unwind(|| named(Some("Exact")));
        let message = unknown.expect_err("an unknown value stops the process");
        let message = message
            .downcast_ref::<String>()
            .expect("the panic names the value");
        assert!(message.contains("\"Exact\""), "{message}");
    }

    /// A sibling's attempt during which a stop was minted, even one a site dismissed, is not
    /// kept, under either replay: the attempt polls once inside a poll budget that is spent
    /// outside it, and dismisses the stop the poll raises, so what it ended with rests on the
    /// budget, which the key does not hold. Contrast, differing in the cause: the same attempt
    /// inside a budget with polls to spare is kept.
    #[test]
    fn a_sibling_attempt_that_met_a_dismissed_stop_is_not_kept() {
        use super::SiblingReplay::{Counters, Exact};

        let polling = || {
            if let Err(stop) = crate::stop::check() {
                stop.forgo_refinement();
            }
        };
        let manual = crate::timeout::StepTimeoutMode::Manual(std::time::Duration::ZERO);
        for replay in [Counters, Exact] {
            let (spent, budget) =
                crate::stop::with_poll_budget(0, manual, || made_under(replay, &polling));
            assert!(budget.budget_exhausted, "{replay:?}");
            assert_eq!(
                spent,
                Err(super::SiblingNotKeepable::StopMinted),
                "{replay:?}"
            );
            let (spared, budget) =
                crate::stop::with_poll_budget(u64::MAX, manual, || made_under(replay, &polling));
            assert!(!budget.budget_exhausted, "{replay:?}");
            assert!(spared.is_ok(), "{replay:?}");
        }
    }

    /// Under `verify`, an attempt made again during which a stop was minted is counted not
    /// keepable, with that reason, and not as a difference: the kept trace is the attempt's made
    /// inside a poll budget with polls to spare, the attempt made again polls inside a budget
    /// spent outside it, and its end rests on the budget, which the key does not hold. Contrasts,
    /// differing in the cause: the same kept trace against an attempt that applied is a
    /// difference in outcome (the end is handed to the check directly, since an attempt the key
    /// names equally does not apply where it did not: this pins the count, not the key), and
    /// against an attempt that left it again, equal.
    #[test]
    fn verify_counts_an_attempt_that_met_a_stop_not_keepable_and_one_that_applied_as_differing() {
        use super::SiblingNotKeepable::StopMinted;
        use super::SiblingReplay::Exact;

        let polling = || {
            if let Err(stop) = crate::stop::check() {
                stop.forgo_refinement();
            }
        };
        let manual = crate::timeout::StepTimeoutMode::Manual(std::time::Duration::ZERO);
        let (kept, _) =
            crate::stop::with_poll_budget(u64::MAX, manual, || made_under(Exact, &polling));
        let kept = kept.expect("an attempt with polls to spare is kept");
        let (spent, _) = crate::stop::with_poll_budget(0, manual, || made_under(Exact, &polling));
        let verified = |made: Result<&super::SiblingTraceKept, _>, end| {
            let before = super::REPLAYS_VERIFIED.get();
            super::verify_replay("rule", &kept, made, end);
            let after = super::REPLAYS_VERIFIED.get();
            (
                after.checked - before.checked,
                after.ended - before.ended,
                after.traced - before.traced,
                std::array::from_fn::<u64, 5, _>(|at| {
                    after.not_keepable[at] - before.not_keepable[at]
                }),
            )
        };

        assert_eq!(
            super::check_replay(&kept, spent.as_ref().map_err(|reason| *reason), None),
            super::ReplayCheck::NotKeepable(StopMinted, None)
        );
        assert_eq!(
            verified(spent.as_ref().map_err(|reason| *reason), None),
            (1, 0, 0, [1, 0, 0, 0, 0])
        );
        assert_eq!(
            super::check_replay(&kept, Ok(&kept), Some("applied")),
            super::ReplayCheck::Ended("applied")
        );
        assert_eq!(verified(Ok(&kept), Some("applied")), (1, 1, 0, [0; 5]));
        assert_eq!(
            super::check_replay(&kept, Ok(&kept), None),
            super::ReplayCheck::Equal
        );
        assert_eq!(verified(Ok(&kept), None), (1, 0, 0, [0; 5]));
    }

    /// A tie check's key of a sibling's attempt holds the evaluation mode and whether the run
    /// has a console, which a run changes inside its own work (the `Proof` scope of a ground
    /// definedness check) and which an attempt reads (an implementation-chosen hook value is
    /// taken only in `Execution`): within one run segment, the keys of one attempt under
    /// `Proof`, under `Execution`, and under `Execution` with a console differ. Contrast,
    /// differing in the cause: under one mode the key is the same each time.
    #[test]
    fn a_sibling_key_holds_the_evaluation_mode() {
        use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

        use super::{SetAsideRequires, SiblingKey, UntriedGuards};
        use crate::{
            definition::BackendDefinition,
            evaluation::{EvaluationMode, EvaluationScope, with_evaluation},
            rule::{applicable_groups, term_index},
            simplify::SimplificationOptions,
        };

        let source = r#"[] module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                hooked-symbol eqInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.eq"), smt-hook{}("=")]
                symbol f{}(SortInt{}) : SortInt{} [function{}(), total{}()]
                axiom{R} \implies{R}(
                    \and{R}(
                        \equals{SortBool{}, R}(eqInt{}(X:SortInt{}, \dv{SortInt{}}("0")), \dv{SortBool{}}("true")),
                        \and{R}(\in{SortInt{}, R}(X0:SortInt{}, X:SortInt{}), \top{R}())
                    ),
                    \equals{SortInt{}, R}(f{}(X0:SortInt{}), \and{SortInt{}}(\dv{SortInt{}}("1"), \top{SortInt{}}()))
                ) [label{}("a")]
            endmodule []"#;
        let definition =
            BackendDefinition::internalize(&parse_definition(source).unwrap(), "MAIN").unwrap();
        let term = definition
            .internalize_term(&parse_pattern(r#"f{}(\dv{SortInt{}}("0"))"#).unwrap(), &[])
            .unwrap();
        let groups = applicable_groups(definition.function_theory(), &term_index(&term));
        let rule = &groups.values().next().expect("one group")[0];
        let active = super::super::ActiveConditions::new();
        let untried = UntriedGuards {
            known_predicates: &[],
            options: SimplificationOptions::default(),
            excluded: &[],
            path_condition_empty: true,
            active_conditions: &active,
        };
        let key = || {
            SiblingKey::new(
                &definition,
                &term,
                rule,
                &None,
                &untried,
                SetAsideRequires::Decide,
            )
            .expect("a run record is open")
        };
        let (keys, _) = crate::path_facts::run(|| {
            let proof = with_evaluation(EvaluationMode::Proof, key);
            let again = with_evaluation(EvaluationMode::Proof, key);
            let execution = with_evaluation(EvaluationMode::Execution, key);
            let console = {
                let _run = EvaluationScope::enter_run(EvaluationMode::Execution, true);
                key()
            };
            (proof, again, execution, console)
        });
        let (proof, again, execution, console) = keys;
        assert!(proof == again);
        assert!(proof != execution);
        assert!(execution != console);
    }
}
