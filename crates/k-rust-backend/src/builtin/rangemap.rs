//! The `RANGEMAP` hooks over ground range maps written with Int bounds; a responsibility, not an
//! algorithm; no counter of its own, no worklist.
//!
//! What a range map is (`domains.md`, "Range Maps"): a map from `Int` keys to `KItem` values
//! whose keys are stored as ranges `[A, B)`, bounded inclusively below and exclusively above, so
//! `[A, B)` holds the keys `K` with `A <= K < B`. `R r|-> V` binds each key of `R` to `V`,
//! `.RangeMap` binds none, and the concatenation of two range maps binds the keys of both, each
//! to its own map's value. The backend has no other term for a range map: a range map is the
//! application of those three symbols, its normal form, and each hook here reads such a
//! term when it is ground, its bounds Int domain values (as `KItem`s) and its value comparisons
//! decided, as the disjoint ranges it binds ([`read`]). Any other argument (a variable, a bound
//! not known to be an Int or no Int, a value whose equality with a neighbour's is not decided
//! where it matters) leaves the application unevaluated (`NotApplicable`), as a symbolic argument
//! does. A bound or a key known to be no Int ([`no_int`]) is answered by
//! kk:t806-rangemap-non-int-arguments (settled): `elementRng`, `updateRng`, `removeRng` at a pair
//! with such a bound, and `lookup` at such a key, have no value; at such a key `lookupOrDefault`
//! gives its default and `in_keys` is false.
//!
//! The hooks a run may read a value from here are the observers whose result is no range map:
//! `lookup`, `lookupOrDefault`, `in_keys`, `find_range`, `size`, `inclusion`, `choice`, `keys`,
//! `keys_list` and `values`. The
//! range map's own constructors are evaluated only where the text's decided readings give them
//! no value: `elementRng` at a range that holds no key, and the concatenation of two maps whose
//! ranges overlap. At their other ground arguments, and `.RangeMap` (`total`) everywhere, the
//! application is the range map, defined, and stands as written as the normal form that denotes
//! it ([`defined_range_map`], `BuiltinResult::Stands`): an application of a function denotes the
//! function's value at its arguments' values, so the writing denotes the map wherever its parts
//! do. A run may end on such a writing, carry it, or hand it to an observer, which reads it; it
//! is never constructor-like, since two writings may denote one map (the concatenation is
//! associative and commutative, and contiguous ranges of one value are one range), so no
//! equality is decided by comparing writings.
//!
//! The hooks that build a range map from range maps (`updateRng`, `removeRng`, `difference`,
//! `updateAll`, `removeAll`) compute the bindings their descriptions state, key by key, and
//! write the result in the symbols of the declared result sort, the unit, element and
//! concatenation its attributes name ([`write`]): the ranges sorted by their lower bounds, each
//! `R r|-> V`, concatenated from the lowest up, `.RangeMap` for none. A bound of a result range
//! is a bound written in an argument, so nothing is spelled that the arguments do not spell.
//! Without such a sort (no definition, or a result sort hooked otherwise) they are left
//! unevaluated.
//!
//! `keys`, `keys_list` and `values` read the range/value pairs `size` counts ([`pairs`]) and
//! build their `Set` or `List` in the declared result sort (`super::ResultCollection`). `keys` is
//! determined. `keys_list` and `values` are determined at zero or one pair, and at two or more
//! list the pairs in an order K's text does not state (kk:t566-rangemap-keys-list-values (3)),
//! which is no registry point: krust lists them by ascending lower bound, the class
//! `rangemap-order` of `super::chosen_value`, marked in a default-mode execution and withheld
//! everywhere else ([`listed`]).
//!
//! The decided readings each answer rests on (kcore/open-points.toml):
//!
//! - rangemap-off-domain (kk:t355-rangemap-off-domain): `M [ K ]` and `find_range(M, K)` at a key
//!   `M` does not bind, and the concatenation of two maps whose ranges overlap, whatever their
//!   values (t355 (5)): `no-value` gives none.
//! - rangemap-empty-range-element: `R r|-> V` at an empty or reversed range: `empty-range-no-value`
//!   gives none. A range map holding such an element has no value, so a hook reading it leaves
//!   the application to that element's own evaluation, which records the reading once.
//! - rangemap-contiguous-split-writing: `merged`, read where an answer observes the ranges
//!   (`size`, `find_range`) and two contiguous written ranges of one value are fused. Lookup,
//!   membership and inclusion read keys and values only and take no reading.
//! - rangemap-choice-empty: `empty-no-value` at `choice(.RangeMap)`; rangemap-choice-key-or-range:
//!   `choice-key` at a map that binds exactly one key, whose key it gives. At two or more keys
//!   `choice-key` states a bound key and leaves which: rangemap-choice-which-key, decided `rest`,
//!   which an execution takes as its default, the application left unevaluated, defined, its
//!   value one key the map binds that no sentence names ([`choice`]).
//!
//! - rangemap-update-improper-range (kk:t717-rangemap-update-improper-range): `M [ R <- V ]` at a
//!   range that holds no key: `update-no-value` gives none, `update-unchanged` gives `M`.
//! - rangemap-adjacent-keys-and-size (kk:t736-rangemap-keys-size): where an update writes a
//!   range it inserts contiguous to a range of the map it updates, of one value, `merged` gives
//!   the one range they make. A result whose inserted ranges fuse with none takes no reading.
//!
//! kk:t467-rangemap-inclusion (settled) gives `<=RangeMap`: every key of the first map is a key
//! of the second bound to the same value. `difference` (domains.md:584-588) unbinds the keys the
//! second map binds to the value the first binds them to; `updateAll` (596-602) binds the second
//! map's keys to its values and every other key as the first map does; `removeRng` and
//! `removeAll` (574-577, 610-613) unbind the keys of the range, of each range of the set. A
//! range that holds no key, empty or reversed, unbinds none, so `removeRng` there gives `M` and
//! `removeAll` the removal of the set's other ranges, with no reading (t717 (2); KCore's rel51
//! settles the point there and drops its row, rangemap-remove-improper-range).

use num_bigint::BigInt;

use super::{
    BuiltinResult, HookResult, ResultCollection, Stated, Undefinedness, UnsupportedHookReason,
    absent_at_open_point, at_open_point, at_open_points, bool_term, evaluate_equality,
    expect_arity, int_term, read_int,
};
use crate::{
    definition::RangeMapSymbols,
    matching::SortGraph,
    open_point::{Answer, OpenPoint, REST, answer_readings, chosen_reading},
    term::{Sorts, Symbol, Term, TermKind},
};
use std::sync::Arc;

/// The registry's reading names this module reads.
const UPDATE_NO_VALUE: &str = "update-no-value";
const UPDATE_UNCHANGED: &str = "update-unchanged";
const NO_VALUE: &str = "no-value";
const EMPTY_RANGE_NO_VALUE: &str = "empty-range-no-value";
const MERGED: &str = "merged";
const AS_WRITTEN: &str = "as-written";
const CHOICE_KEY: &str = "choice-key";
const CHOICE_RANGE: &str = "choice-range";
const EMPTY_NO_VALUE: &str = "empty-no-value";

/// `symbols`: the symbols of the applied symbol's result sort, where it is a range map sort
/// ([`crate::definition::BackendDefinition::range_map_symbols`]), which a hook that builds a
/// range map writes its result with.
pub(super) fn evaluate(
    hook: &str,
    arguments: &[Term],
    sorts: Option<&SortGraph>,
    symbols: Option<RangeMapSymbols>,
    result: ResultCollection<'_>,
) -> HookResult<BuiltinResult> {
    type Build = fn(&[Term], Option<&SortGraph>, &RangeMapSymbols) -> HookResult<BuiltinResult>;
    // The arity is the hook's own, checked before the definition's symbols are asked for: an
    // application of the wrong arity is wrong whether or not the definition writes range maps.
    let built = |build: Build, arity: usize| {
        expect_arity(hook, arguments, arity)?;
        match &symbols {
            Some(symbols) => build(arguments, sorts, symbols),
            None => Ok(BuiltinResult::NotApplicable),
        }
    };
    let enclosing = THROUGH_UNSTATED_INJECTION.replace(false);
    let outcome = dispatch(hook, arguments, sorts, built, result);
    let unstated = THROUGH_UNSTATED_INJECTION.replace(enclosing);
    match outcome? {
        BuiltinResult::NotApplicable if unstated => Ok(unstated_injection()),
        outcome => Ok(outcome),
    }
}

thread_local! {
    /// Whether a reading of the innermost [`evaluate`] on this thread declined a bound, a key or
    /// a range written as an injection because the definition declares several symbols with
    /// `sortInjection{}()` (`SortGraph::several_sort_injections`).
    static THROUGH_UNSTATED_INJECTION: std::cell::Cell<bool> =
        const { std::cell::Cell::new(false) };
}

/// Records that a reading declined an injection where which symbol K's account of subsorts is
/// about is unstated ([`THROUGH_UNSTATED_INJECTION`]).
fn declined_unstated_injection() {
    THROUGH_UNSTATED_INJECTION.set(true);
}

/// The outcome of a hook whose answer rests on what an injection of a definition with several
/// `sortInjection{}()` symbols carries to `KItem` (kk:t841-several-sort-injections [ruling] (4)):
/// whether the written `inj{SortN{}, SortKItem{}}(n)` is the hook's Int `n`, another Int, or no
/// Int is unstated, and each gives the application another value or none (no value at a bound
/// that is no Int, kk:t806-rangemap-non-int-arguments). The point has no reading
/// ([ruling.kore] (2)), so it is in no open set and no registry row: the application is left
/// unevaluated, held as the term that denotes whatever it denotes in each model, its definedness
/// unknown, and no reading is recorded. It is no unsupported hook either: there is no value for
/// an evaluator to compute.
fn unstated_injection() -> BuiltinResult {
    BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
        detail: "the hook reads its argument through an injection, and the definition declares \
                 several sortInjection symbols: which of them K's account of subsorts is about \
                 is unstated"
            .into(),
        defined: false,
        defined_at_defined_arguments: false,
        point: None,
        at_a_silence: true,
    })
}

/// [`evaluate`]'s dispatch on the hook's name.
fn dispatch(
    hook: &str,
    arguments: &[Term],
    sorts: Option<&SortGraph>,
    built: impl Fn(
        fn(&[Term], Option<&SortGraph>, &RangeMapSymbols) -> HookResult<BuiltinResult>,
        usize,
    ) -> HookResult<BuiltinResult>,
    result: ResultCollection<'_>,
) -> HookResult<BuiltinResult> {
    match hook {
        "RANGEMAP.updateRng" => built(update, 3),
        "RANGEMAP.removeRng" => built(remove, 2),
        "RANGEMAP.removeAll" => built(remove_all, 2),
        "RANGEMAP.difference" => built(difference, 2),
        "RANGEMAP.updateAll" => built(update_all, 2),
        "RANGEMAP.unit" => unit(arguments),
        "RANGEMAP.elementRng" => element(arguments, sorts),
        "RANGEMAP.concat" => concat(arguments, sorts),
        "RANGEMAP.lookup" => lookup(arguments, sorts),
        "RANGEMAP.lookupOrDefault" => lookup_or_default(arguments, sorts),
        "RANGEMAP.in_keys" => in_keys(arguments, sorts),
        "RANGEMAP.find_range" => find_range(arguments, sorts),
        "RANGEMAP.size" => size(arguments, sorts),
        "RANGEMAP.inclusion" => inclusion(arguments, sorts),
        "RANGEMAP.choice" => choice(arguments, sorts),
        "RANGEMAP.keys" => keys(arguments, sorts, result),
        "RANGEMAP.keys_list" => listed(hook, arguments, sorts, result, Piece::range_term),
        "RANGEMAP.values" => listed(hook, arguments, sorts, result, |piece| piece.value.clone()),
        _ => Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::NotImplemented,
        )),
    }
}

/// A written range `[low, high)` and its value: the bounds as written and as integers, and the
/// `Range` constructor that wrote them, to build a range from written bounds.
#[derive(Clone, Debug)]
struct Piece {
    low: BigInt,
    high: BigInt,
    low_term: Term,
    high_term: Term,
    value: Term,
    range: (Arc<Symbol>, Sorts),
}

impl Piece {
    fn holds(&self, key: &BigInt) -> bool {
        &self.low <= key && key < &self.high
    }

    fn range_term(&self) -> Term {
        Term::application(
            self.range.0.clone(),
            self.range.1,
            vec![self.low_term.clone(), self.high_term.clone()],
        )
    }
}

/// The hook of `term`'s root symbol, if it is an application of a hooked symbol.
fn hook_of(term: &Term) -> Option<(&str, &[Term])> {
    let TermKind::Application {
        symbol, arguments, ..
    } = term.kind()
    else {
        return None;
    };
    Some((symbol.attributes.hook.as_deref()?, arguments.as_slice()))
}

/// An Int key or bound written as a `KItem`: the injection of an `Int` domain value, or the
/// domain value itself, at `SortInt` or at any sort the definition hooks `INT.Int`
/// ([`read_int`]). A literal of an `Int`-named sort that carries no hook (a hookless
/// literal, kk:t440-hookless-token-dv) is no `Int` value, and is not read. Nor is an injection
/// where the definition declares several symbols with `sortInjection{}()`: which of them carries
/// an Int to the `KItem` the hook reads as that Int is unstated
/// (`SortGraph::several_sort_injections`), so the hook's keys and bounds are no stated reading of
/// any written injection there, and the application is left unevaluated.
fn int_key(term: &Term, sorts: Option<&SortGraph>) -> Option<BigInt> {
    if term.attributes().holds_hookless_literal() {
        return None;
    }
    match term.kind() {
        TermKind::Injection { .. } if several_sort_injections(sorts) => {
            declined_unstated_injection();
            None
        }
        TermKind::Injection { term: inner, .. } => read_int(inner),
        _ => read_int(term),
    }
}

/// Whether the definition of `sorts` declares several symbols with `sortInjection{}()`
/// (`SortGraph::several_sort_injections`); `false` without one.
fn several_sort_injections(sorts: Option<&SortGraph>) -> bool {
    sorts.is_some_and(SortGraph::several_sort_injections)
}

/// Whether a key or a bound written as a `KItem` is known to be no Int: a domain value, or its
/// injection, at a sort the definition gives a builtin domain other than `Int` by its hook and
/// that shares no subsort with any sort of `Int`'s kind (`super::domain_apart_from_int`).
/// Injections of two sorts with no common subsort share no element
/// (kk:t401-inj-ctor-distinct (2)), so such a `KItem` is the injection of no Int. A hookless
/// literal, whose element is a reading's (kk:t440-hookless-token-dv), a variable, an application
/// and every term without the sort graph are not known so; nor is an injection where the
/// definition declares several symbols with `sortInjection{}()`, since which of them t401's
/// convention is about is unstated (`SortGraph::several_sort_injections`).
fn no_int(term: &Term, sorts: Option<&SortGraph>) -> bool {
    let Some(sorts) = sorts else {
        return false;
    };
    let value = match term.kind() {
        TermKind::Injection { .. } if sorts.several_sort_injections() => return false,
        TermKind::Injection { term: inner, .. } => inner,
        _ => term,
    };
    if value.attributes().holds_hookless_literal() {
        return false;
    }
    let TermKind::DomainValue { sort, .. } = value.kind() else {
        return false;
    };
    super::domain_apart_from_int(sort, sorts)
}

/// Whether `range` is a written pair `[A, B)`, the constructor application of two values that
/// [`written_range`] reads, one of whose bounds is known to be no Int ([`no_int`]). Such a pair
/// is no range of a range map: it denotes no set of Int keys, empty or not
/// (kk:t806-rangemap-non-int-arguments, settled), and `elementRng`, `updateRng` and `removeRng`
/// have no value at it, whatever the other bound.
fn non_int_range(range: &Term, sorts: Option<&SortGraph>) -> bool {
    let TermKind::Application {
        symbol, arguments, ..
    } = range.kind()
    else {
        return false;
    };
    if symbol.attributes.hook.is_some() || !range.attributes().constructor_like {
        return false;
    }
    let [low, high] = arguments.as_slice() else {
        return false;
    };
    no_int(low, sorts) || no_int(high, sorts)
}

/// A written range: its bounds as integers and as written, and its constructor.
type WrittenRange = (BigInt, BigInt, Term, Term, (Arc<Symbol>, Sorts));

/// A written range `[A, B)` with Int bounds: the constructor application of two arguments.
fn written_range(range: &Term, sorts: Option<&SortGraph>) -> Option<WrittenRange> {
    let TermKind::Application {
        symbol,
        sort_arguments,
        arguments,
    } = range.kind()
    else {
        return None;
    };
    if symbol.attributes.hook.is_some() || !range.attributes().constructor_like {
        return None;
    }
    let [low, high] = arguments.as_slice() else {
        return None;
    };
    Some((
        int_key(low, sorts)?,
        int_key(high, sorts)?,
        low.clone(),
        high.clone(),
        (symbol.clone(), *sort_arguments),
    ))
}

/// The written pieces of a ground range map, in no particular order: `None` where `term` is no
/// range map written with `.RangeMap`, `r|->` at proper Int ranges and constructor-like values,
/// and concatenation. An empty or reversed range, which has no value, is `None` too: its own
/// application answers it ([`element`]).
fn written(term: &Term, sorts: Option<&SortGraph>, pieces: &mut Vec<Piece>) -> Option<()> {
    match hook_of(term)? {
        ("RANGEMAP.unit", []) => Some(()),
        ("RANGEMAP.elementRng", [range, value]) => {
            let (low, high, low_term, high_term, range) = written_range(range, sorts)?;
            if low >= high || !value.attributes().constructor_like {
                return None;
            }
            pieces.push(Piece {
                low,
                high,
                low_term,
                high_term,
                value: value.clone(),
                range,
            });
            Some(())
        }
        ("RANGEMAP.concat", [left, right]) => {
            written(left, sorts, pieces)?;
            written(right, sorts, pieces)
        }
        _ => None,
    }
}

/// The written pieces of `term` sorted by their lower bounds, if they are pairwise disjoint;
/// `Err(())` where two overlap (the concatenation that holds them has no value under
/// rangemap-off-domain's `no-value`, and answers it itself) and `Ok(None)` where `term` is no
/// ground range map.
fn sorted(term: &Term, sorts: Option<&SortGraph>) -> Result<Option<Vec<Piece>>, ()> {
    let mut pieces = Vec::new();
    if written(term, sorts, &mut pieces).is_none() {
        return Ok(None);
    }
    pieces.sort_by(|left, right| left.low.cmp(&right.low));
    if pieces.windows(2).any(|pair| pair[0].high > pair[1].low) {
        return Err(());
    }
    Ok(Some(pieces))
}

/// The disjoint written pieces of a range map argument, or `None` where it is not read here.
fn read(term: &Term, sorts: Option<&SortGraph>) -> Option<Vec<Piece>> {
    sorted(term, sorts).ok().flatten()
}

/// Whether `term` is a ground range map's standing writing: `.RangeMap`, proper elements of
/// constructor-like values and concatenations of disjoint ones, exactly the applications whose
/// evaluation is [`BuiltinResult::Stands`]. It is a value a run reads, as a constructor-like term
/// is, though never constructor-like itself. `sorts` is the graph of the definition the term is
/// read in, as the hooks read it.
pub(crate) fn ground_range_map(term: &Term, sorts: Option<&SortGraph>) -> bool {
    read(term, sorts).is_some()
}

/// Whether `term`'s root is a range map's writing: an application of the symbol hooked
/// `RANGEMAP.unit`, `RANGEMAP.elementRng` or `RANGEMAP.concat`, ground or not. Two different
/// writings may denote one map (the concatenation is associative and commutative, and contiguous
/// ranges of one value are one range), so no comparison of two writings as terms tells their
/// maps apart ([`same_range_map`]).
pub(crate) fn range_map_writing(term: &Term) -> bool {
    matches!(
        hook_of(term),
        Some((
            "RANGEMAP.unit" | "RANGEMAP.elementRng" | "RANGEMAP.concat",
            _
        ))
    )
}

/// How the maps two range map writings denote compare ([`compare_range_maps`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum MapComparison {
    /// One map in every reading.
    Same,
    /// Different maps in every reading.
    Different,
    /// One binding of keys to values, split into ranges differently: one map under
    /// rangemap-contiguous-split-writing's `merged`, two under `as-written`
    /// ([`split_writings_are_one`]).
    SplitApart,
    /// Not decided: either is no ground range map read here ([`read`]), or the answer rests on a
    /// comparison of values that is not decided.
    Undecided,
}

/// How the maps two ground range maps' standing writings denote compare, taking no reading.
///
/// A range map is its binding of keys to values, written as disjoint ranges in any order: the
/// order of a concatenation and its units are no part of it, so two writings with the same
/// pieces, sorted by their lower bounds, denote one map in every reading. Where their pieces
/// differ, it rests on contiguous ranges of one value. With every two such pieces fused
/// ([`merged`], which leaves one writing of each binding), writings whose ranges still differ
/// bind some key differently, and denote different maps in both readings of
/// rangemap-contiguous-split-writing; writings whose fused ranges are the same bind every key
/// alike and differ only in how they split their ranges ([`MapComparison::SplitApart`]).
pub(crate) fn compare_range_maps(
    left: &Term,
    right: &Term,
    sorts: Option<&SortGraph>,
) -> MapComparison {
    let compare = || {
        let (left, right) = (read(left, sorts)?, read(right, sorts)?);
        if same_pieces(left.iter(), right.iter(), sorts)? {
            return Some(MapComparison::Same);
        }
        let (left, right) = (merged(&left, sorts)?, merged(&right, sorts)?);
        Some(
            if same_pieces(
                left.iter().map(|(range, _)| range),
                right.iter().map(|(range, _)| range),
                sorts,
            )? {
                MapComparison::SplitApart
            } else {
                MapComparison::Different
            },
        )
    };
    compare().unwrap_or(MapComparison::Undecided)
}

/// Whether two writings of one binding split into ranges differently
/// ([`MapComparison::SplitApart`]) denote one map: `true` under rangemap-contiguous-split-writing's
/// `merged`, `false` under `as-written`, each recorded where the work takes it; `None` where it
/// takes no reading (a strict run stops there).
pub(crate) fn split_writings_are_one() -> Option<bool> {
    let point = OpenPoint::RANGEMAP_CONTIGUOUS_SPLIT_WRITING;
    let reading = chosen_reading(point, false);
    match answer_readings(point, &[reading]) {
        Answer::Read => match reading? {
            MERGED => Some(true),
            AS_WRITTEN => Some(false),
            _ => None,
        },
        Answer::Withhold | Answer::Open => None,
    }
}

/// Whether two ground range maps' standing writings denote one map ([`compare_range_maps`]),
/// asking rangemap-contiguous-split-writing where they split one binding differently
/// ([`split_writings_are_one`]): `None` where it is not decided.
pub(crate) fn same_range_map(left: &Term, right: &Term, sorts: Option<&SortGraph>) -> Option<bool> {
    match compare_range_maps(left, right, sorts) {
        MapComparison::Same => Some(true),
        MapComparison::Different => Some(false),
        MapComparison::SplitApart => split_writings_are_one(),
        MapComparison::Undecided => None,
    }
}

/// Whether two lists of pieces, each sorted by lower bounds, write the same ranges with the same
/// values: `Some(false)` at a range only one writes or at two values decided different, `None`
/// where they are the same but for values whose comparison is not decided.
fn same_pieces<'p>(
    left: impl ExactSizeIterator<Item = &'p Piece>,
    right: impl ExactSizeIterator<Item = &'p Piece>,
    sorts: Option<&SortGraph>,
) -> Option<bool> {
    if left.len() != right.len() {
        return Some(false);
    }
    let mut undecided = false;
    for (left, right) in left.zip(right) {
        if left.low != right.low || left.high != right.high {
            return Some(false);
        }
        match evaluate_equality(&left.value, &right.value, sorts) {
            Some(true) => {}
            Some(false) => return Some(false),
            None => undecided = true,
        }
    }
    (!undecided).then_some(true)
}

/// The ranges of a range map: its written pieces with every two contiguous ones of one value
/// fused (rangemap-contiguous-split-writing's `merged`), each with whether it fused written
/// pieces. `None` where two contiguous values' equality is not decided. What one equality reads
/// is asked only once every one is decided (`super::asked_once_settled`): a pair left undecided
/// after it leaves the ranges undecided, asking nothing. A pair left undecided only where the
/// reading taken, `constructors-unless-equated`, states nothing of its separation
/// (`super::undecided_by_default_silence`) is kept apart, as `no-confusion` would keep it, to
/// decide the others: where every other is decided, the ranges are open under that reading,
/// which is asked.
fn merged(pieces: &[Piece], sorts: Option<&SortGraph>) -> Option<Vec<(Piece, bool)>> {
    super::asked_once_settled(
        |(ranges, silent): &(Option<Vec<(Piece, bool)>>, bool)| ranges.is_some() || *silent,
        || {
            let mut ranges: Vec<(Piece, bool)> = Vec::new();
            let mut silent = false;
            for piece in pieces {
                if let Some((last, fused)) = ranges.last_mut()
                    && last.high == piece.low
                {
                    match super::undecided_by_default_silence(|| {
                        evaluate_equality(&last.value, &piece.value, sorts)
                    }) {
                        (Some(true), _) => {
                            last.high = piece.high.clone();
                            last.high_term = piece.high_term.clone();
                            *fused = true;
                            continue;
                        }
                        (Some(false), _) => {}
                        (None, true) => silent = true,
                        (None, false) => return (None, false),
                    }
                }
                ranges.push((piece.clone(), false));
            }
            if silent {
                (None, true)
            } else {
                (Some(ranges), false)
            }
        },
    )
    .0
}

/// A constructor's application at arguments its description gives a value: the range map,
/// defined, and the application, as written, is the normal form that denotes it
/// ([`BuiltinResult::Stands`]). The unit, the element and the concatenation are the writing of
/// a range map, as `K |-> V` and its concatenation are of a map: an application of a function
/// denotes the function's value at its arguments' values, so the writing denotes the map its
/// description states wherever its parts denote, and nothing is left to compute. A run may end
/// on it, carry it, and hand it to an observer, which reads it ([`read`]).
fn defined_range_map() -> BuiltinResult {
    BuiltinResult::Stands
}

/// `.RangeMap`, `total`: the range map binding no key, which its application denotes as written.
fn unit(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("RANGEMAP.unit", arguments, 0)?;
    Ok(defined_range_map())
}

/// `R r|-> V`: at a range that holds no key the application has no value under
/// rangemap-empty-range-element's `empty-range-no-value`; at a proper range and a
/// constructor-like `V` it is the range map binding the keys of `R` to `V`, which the
/// application denotes as written. At another `V` (a variable, an application not yet a value)
/// it is the description of a range map whose value rests on `V`'s, left as it is
/// (`NotApplicable`), as a symbolic argument leaves any application. At a pair one of whose
/// bounds is no Int it has no value, in every model ([`non_int_range`]).
fn element(arguments: &[Term], sorts: Option<&SortGraph>) -> HookResult<BuiltinResult> {
    expect_arity("RANGEMAP.elementRng", arguments, 2)?;
    if non_int_range(&arguments[0], sorts) {
        return Ok(BuiltinResult::Bottom(Undefinedness::Stated));
    }
    let Some((low, high, ..)) = written_range(&arguments[0], sorts) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    if low < high {
        if !arguments[1].attributes().constructor_like {
            return Ok(BuiltinResult::NotApplicable);
        }
        return Ok(defined_range_map());
    }
    absent_at_open_point(
        OpenPoint::RANGEMAP_EMPTY_RANGE_ELEMENT,
        EMPTY_RANGE_NO_VALUE,
        &[],
        &arguments[0],
    )
}

/// `M1 M2`: where both are ground range maps whose ranges overlap, the application has no value
/// under rangemap-off-domain's `no-value`, whatever the values at the overlap; elsewhere it is
/// the range map of both maps' bindings, which the application denotes as written.
fn concat(arguments: &[Term], sorts: Option<&SortGraph>) -> HookResult<BuiltinResult> {
    expect_arity("RANGEMAP.concat", arguments, 2)?;
    let (Some(mut pieces), Some(right)) = (read(&arguments[0], sorts), read(&arguments[1], sorts))
    else {
        return Ok(BuiltinResult::NotApplicable);
    };
    pieces.extend(right);
    pieces.sort_by(|left, right| left.low.cmp(&right.low));
    if pieces.windows(2).all(|pair| pair[0].high <= pair[1].low) {
        return Ok(defined_range_map());
    }
    absent_at_open_point(OpenPoint::RANGEMAP_OFF_DOMAIN, NO_VALUE, &[], &arguments[0])
}

/// The written piece of `pieces` that holds `key`.
fn holding<'a>(pieces: &'a [Piece], key: &BigInt) -> Option<&'a Piece> {
    pieces.iter().find(|piece| piece.holds(key))
}

/// A ground range map and an Int key, or `None` where either is not read here.
fn map_and_key(map: &Term, key: &Term, sorts: Option<&SortGraph>) -> Option<(Vec<Piece>, BigInt)> {
    Some((read(map, sorts)?, int_key(key, sorts)?))
}

/// `M [ K ]`: the value `M` binds `K` to; at an Int key `M` does not bind, no value under
/// rangemap-off-domain's `no-value`. A key that is no Int ([`no_int`]) is in no range map, so
/// the application has no value there, in every model and for every `M`
/// (kk:t806-rangemap-non-int-arguments, settled), which is no point of rangemap-off-domain, whose
/// keys are Ints.
fn lookup(arguments: &[Term], sorts: Option<&SortGraph>) -> HookResult<BuiltinResult> {
    expect_arity("RANGEMAP.lookup", arguments, 2)?;
    if no_int(&arguments[1], sorts) {
        return Ok(BuiltinResult::Bottom(Undefinedness::Stated));
    }
    let Some((pieces, key)) = map_and_key(&arguments[0], &arguments[1], sorts) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    match holding(&pieces, &key) {
        Some(piece) => Ok(BuiltinResult::Value(piece.value.clone())),
        None => absent_at_open_point(OpenPoint::RANGEMAP_OFF_DOMAIN, NO_VALUE, &[], &arguments[0]),
    }
}

/// `M [ K ] orDefault D`: the value `M` binds `K` to, or `D` where it binds none. A key that is
/// no Int ([`no_int`]) is in no range map (kk:t806-rangemap-non-int-arguments, settled), so at a
/// ground `M` the answer there is `D`.
fn lookup_or_default(arguments: &[Term], sorts: Option<&SortGraph>) -> HookResult<BuiltinResult> {
    expect_arity("RANGEMAP.lookupOrDefault", arguments, 3)?;
    if no_int(&arguments[1], sorts) && read(&arguments[0], sorts).is_some() {
        return Ok(BuiltinResult::Value(arguments[2].clone()));
    }
    let Some((pieces, key)) = map_and_key(&arguments[0], &arguments[1], sorts) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    Ok(BuiltinResult::Value(holding(&pieces, &key).map_or_else(
        || arguments[2].clone(),
        |piece| piece.value.clone(),
    )))
}

/// `K in_keys(M)`: whether `M` binds `K`. A key that is no Int ([`no_int`]) is in no range map
/// (kk:t806-rangemap-non-int-arguments, settled), so at a ground `M` the answer there is false.
fn in_keys(arguments: &[Term], sorts: Option<&SortGraph>) -> HookResult<BuiltinResult> {
    expect_arity("RANGEMAP.in_keys", arguments, 2)?;
    if no_int(&arguments[0], sorts) && read(&arguments[1], sorts).is_some() {
        return Ok(BuiltinResult::Value(bool_term(false)));
    }
    let Some((pieces, key)) = map_and_key(&arguments[1], &arguments[0], sorts) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    Ok(BuiltinResult::Value(bool_term(
        holding(&pieces, &key).is_some(),
    )))
}

/// `find_range(M, K)`: the range of `M` that holds `K`; at a key `M` does not bind, no value
/// under rangemap-off-domain's `no-value`. Where that range fuses contiguous written ranges of
/// one value, the answer rests on rangemap-contiguous-split-writing: `merged` gives the fused
/// range, `as-written` the written one.
fn find_range(arguments: &[Term], sorts: Option<&SortGraph>) -> HookResult<BuiltinResult> {
    expect_arity("RANGEMAP.find_range", arguments, 2)?;
    let Some((pieces, key)) = map_and_key(&arguments[0], &arguments[1], sorts) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let Some(written) = holding(&pieces, &key) else {
        return absent_at_open_point(OpenPoint::RANGEMAP_OFF_DOMAIN, NO_VALUE, &[], &arguments[0]);
    };
    let Some(ranges) = merged(&pieces, sorts) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let (range, fused) = ranges
        .iter()
        .find(|(range, _)| range.holds(&key))
        .expect("a key a written piece holds is held by its range");
    if !fused {
        return Ok(BuiltinResult::Value(range.range_term()));
    }
    split_writing(
        &arguments[0],
        || range.range_term(),
        || written.range_term(),
    )
}

/// An answer that rests on rangemap-contiguous-split-writing: `merged` and `as-written` give
/// their own; any other reading computes nothing here. Only the answer of the reading taken is
/// built: a value the hook builds is a construction of the evaluation, whose sort's kind the
/// evaluation entry checks against the definition, so the other reading's answer (an Int count
/// at `SortInt` in a definition whose Int sort has another name) is never built.
fn split_writing(
    at: &Term,
    merged: impl FnOnce() -> Term,
    as_written: impl FnOnce() -> Term,
) -> HookResult<BuiltinResult> {
    let point = OpenPoint::RANGEMAP_CONTIGUOUS_SPLIT_WRITING;
    let reading = chosen_reading(point, false);
    at_open_point(point, &[reading], at, || match reading? {
        MERGED => Some(Stated::Answer(BuiltinResult::Value(merged()))),
        AS_WRITTEN => Some(Stated::Answer(BuiltinResult::Value(as_written()))),
        _ => None,
    })
}

/// `size(M)`: the number of range/value pairs of `M`. Where `M` writes contiguous ranges of one
/// value apart, the count rests on rangemap-contiguous-split-writing.
fn size(arguments: &[Term], sorts: Option<&SortGraph>) -> HookResult<BuiltinResult> {
    expect_arity("RANGEMAP.size", arguments, 1)?;
    let Some(pieces) = read(&arguments[0], sorts) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let Some(ranges) = merged(&pieces, sorts) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let count = |count: usize| int_term(BigInt::from(count));
    if ranges.iter().all(|(_, fused)| !fused) {
        return Ok(BuiltinResult::Value(count(ranges.len())));
    }
    split_writing(
        &arguments[0],
        || count(ranges.len()),
        || count(pieces.len()),
    )
}

/// A range map's written pieces, sorted by their lower bounds, and its ranges, each with whether
/// it fuses written pieces ([`pairs`]).
type Pairs = (Vec<Piece>, Vec<(Piece, bool)>);

/// The range/value pairs of a ground range map argument as [`size`] counts them: its written
/// pieces, sorted by their lower bounds, and its ranges ([`merged`]), each with whether it fuses
/// written pieces. `None` where the argument is not read here or two contiguous values' equality
/// is not decided.
fn pairs(map: &Term, sorts: Option<&SortGraph>) -> Option<Pairs> {
    let pieces = read(map, sorts)?;
    let ranges = merged(&pieces, sorts)?;
    Some((pieces, ranges))
}

/// An answer over the pairs of `map`, `of` the pairs it is given: where two written pieces fuse,
/// it rests on rangemap-contiguous-split-writing, whose `merged` gives `of` the fused ranges and
/// `as-written` `of` the written ones, so that the answer describes the partition [`size`]
/// counts. `of` gives `None` where the result sort holds no such value.
fn over_pairs(
    map: &Term,
    sorts: Option<&SortGraph>,
    of: impl Fn(&[&Piece]) -> Option<Term>,
) -> HookResult<BuiltinResult> {
    let Some((pieces, ranges)) = pairs(map, sorts) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let fused: Vec<&Piece> = ranges.iter().map(|(range, _)| range).collect();
    let Some(merged) = of(&fused) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    if ranges.iter().all(|(_, fused)| !fused) {
        return Ok(BuiltinResult::Value(merged));
    }
    let Some(as_written) = of(&pieces.iter().collect::<Vec<_>>()) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    // Both answers are built above through `of`, which declines where the result sort holds no
    // such value, so neither is a term of a sort the definition lacks.
    split_writing(map, move || merged, move || as_written)
}

/// `keys(M)` (domains.md:621-625): the `Set` of the ranges of `M`, one element per range/value
/// pair, each range as its constructor writes it (as an element of the result's element sort,
/// injected where that sort is a strict supersort of the range's). A set has no order, so the
/// value is determined at every map; where `M` writes contiguous ranges of one value apart the
/// ranges rest on rangemap-contiguous-split-writing, as `size`'s count does.
fn keys(
    arguments: &[Term],
    sorts: Option<&SortGraph>,
    result: ResultCollection<'_>,
) -> HookResult<BuiltinResult> {
    expect_arity("RANGEMAP.keys", arguments, 1)?;
    over_pairs(&arguments[0], sorts, |pairs| {
        let into = result.set(None)?;
        let elements = pairs
            .iter()
            .map(|piece| into.element(piece.range_term()))
            .collect::<Option<Vec<_>>>()?;
        into.build(elements, None)
    })
}

/// `keys_list(M)` and `values(M)` (kk:t566-rangemap-keys-list-values): a `List` of one entry per
/// range/value pair of `M`, its range (`of` is [`Piece::range_term`]) or its value. At zero or one
/// pair the list is determined. At two or more K's text states no order (t566 (3)): each order is
/// a value some model gives, and none is a registry reading. krust lists the pairs in ascending
/// order of their lower bounds, the order [`read`] sorts them in; the order is the class
/// `rangemap-order` of `super::chosen_value`, which `super::evaluate_composed` withholds outside a
/// default-mode execution and marks within one. Where `M` writes contiguous ranges of one value
/// apart the pairs rest on rangemap-contiguous-split-writing, as `size`'s count does.
fn listed(
    hook: &str,
    arguments: &[Term],
    sorts: Option<&SortGraph>,
    result: ResultCollection<'_>,
    of: fn(&Piece) -> Term,
) -> HookResult<BuiltinResult> {
    expect_arity(hook, arguments, 1)?;
    over_pairs(&arguments[0], sorts, |pairs| {
        let into = result.list(None)?;
        let elements = pairs
            .iter()
            .map(|piece| into.element(of(piece)))
            .collect::<Option<Vec<_>>>()?;
        into.build(elements, None)
    })
}

/// Whether `keys_list` or `values` of `arguments`, whose evaluator listed `listed` (when it is
/// known), lists two or more entries that are not all one term: the class `rangemap-order` of
/// `super::chosen_value`, whose order the text does not state (kk:t566-rangemap-keys-list-values
/// (3)). A listing whose entries are all one term is the same in every order (t566 (4): two pairs
/// of one value give `ListItem(5) ListItem(5)`). Without the listing it is read on the written
/// pieces of the argument, which count at least the pairs `size` counts. The classification
/// decides no equality of values, so it reads no open point: entries that are distinct terms
/// count as distinct, an over-approximation where two of them denote one value.
pub(super) fn lists_in_an_unstated_order(
    hook: &str,
    arguments: &[Term],
    listed: Option<&Term>,
) -> bool {
    let several =
        |entries: &[&Term]| entries.len() >= 2 && entries.iter().any(|entry| *entry != entries[0]);
    if let Some(listed) = listed {
        return match listed.kind() {
            TermKind::List {
                heads, rest: None, ..
            } => several(&heads.iter().collect::<Vec<_>>()),
            _ => true,
        };
    }
    let [map] = arguments else {
        return false;
    };
    let Some(pieces) = read(map, None) else {
        return false;
    };
    let entries: Vec<Term> = pieces
        .iter()
        .map(|piece| match hook {
            "RANGEMAP.keys_list" => piece.range_term(),
            _ => piece.value.clone(),
        })
        .collect();
    several(&entries.iter().collect::<Vec<_>>())
}

/// `M1 <=RangeMap M2` (kk:t467-rangemap-inclusion): every key of `M1` is a key of `M2` bound to
/// the same value. The written pieces of `M2` that meet a piece of `M1` must cover it without a
/// gap, each binding the piece's value.
fn inclusion(arguments: &[Term], sorts: Option<&SortGraph>) -> HookResult<BuiltinResult> {
    expect_arity("RANGEMAP.inclusion", arguments, 2)?;
    let (Some(left), Some(right)) = (read(&arguments[0], sorts), read(&arguments[1], sorts)) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    for piece in &left {
        let mut covered = piece.low.clone();
        for other in right
            .iter()
            .filter(|other| other.high > piece.low && other.low < piece.high)
        {
            if other.low > covered {
                return Ok(BuiltinResult::Value(bool_term(false)));
            }
            match evaluate_equality(&piece.value, &other.value, sorts) {
                Some(true) => covered = other.high.clone(),
                Some(false) => return Ok(BuiltinResult::Value(bool_term(false))),
                None => return Ok(BuiltinResult::NotApplicable),
            }
        }
        if covered < piece.high {
            return Ok(BuiltinResult::Value(bool_term(false)));
        }
    }
    Ok(BuiltinResult::Value(bool_term(true)))
}

/// `choice(M)`: at `.RangeMap`, no value under rangemap-choice-empty's `empty-no-value`. At a map
/// that binds exactly one key, `choice-key` gives that key and `choice-range` its one range,
/// `[K, K +Int 1)`, under either writing. At two or more keys `choice-key` states a bound key,
/// the same at every writing of the map, and leaves which: rangemap-choice-which-key, decided
/// `rest` ([`chosen_key`]).
fn choice(arguments: &[Term], sorts: Option<&SortGraph>) -> HookResult<BuiltinResult> {
    expect_arity("RANGEMAP.choice", arguments, 1)?;
    let Some(pieces) = read(&arguments[0], sorts) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    if pieces.is_empty() {
        return absent_at_open_point(
            OpenPoint::RANGEMAP_CHOICE_EMPTY,
            EMPTY_NO_VALUE,
            &[],
            &arguments[0],
        );
    }
    let single = match pieces.as_slice() {
        [piece] if &piece.high - &piece.low == BigInt::from(1) => Some(piece),
        _ => None,
    };
    let point = OpenPoint::RANGEMAP_CHOICE_KEY_OR_RANGE;
    let reading = chosen_reading(point, false);
    if single.is_none() && reading == Some(CHOICE_KEY) {
        return chosen_key(reading, &pieces, &arguments[0]);
    }
    at_open_point(point, &[reading], &arguments[0], || {
        match (reading?, single) {
            (CHOICE_KEY, Some(piece)) => {
                Some(Stated::Answer(BuiltinResult::Value(piece.low_term.clone())))
            }
            (CHOICE_RANGE, Some(piece)) => {
                Some(Stated::Answer(BuiltinResult::Value(piece.range_term())))
            }
            _ => None,
        }
    })
}

/// `choice(M)` under rangemap-choice-key-or-range's `choice-key` (`key_or_range`, the reading
/// taken there) at `M`, a map of the disjoint `pieces` sorted by their lower bounds that binds
/// two or more keys: a key `M` binds, the same at every writing of `M`, which the text does not
/// select (rangemap-choice-which-key, decided `rest`).
///
/// In an execution the row's `rest` is taken as any decided default is: in each interpretation
/// `choice(M)` is one key `M` binds, the same at every writing of `M`, and no sentence names
/// which (kk:t716-rangemap-choice-which-key (3)-(4), (7)). What holds in every model is that the
/// application has a value wherever `M` is defined, `choice-key` giving a key at a nonempty map,
/// and that this value is one element no literal names: [`Stated::Unnamed`], the application
/// left unevaluated and defined, recorded with `choice-key`. No key is computed, so no answer
/// rests on which key a model chooses. least-first, the entry's reading (6) that takes the least
/// key, is no reading the row's `rest` admits, and nothing here takes it. A strict run stops at
/// the row, and `value-order` (an order on `KItem` krust does not fix) computes nothing, a gap.
///
/// Outside an execution the least key is the evaluator's own value, which no step takes: it is
/// the class `item` of `super::chosen_value`, withheld as `MAP.choice`'s member is.
fn chosen_key(
    key_or_range: Option<&'static str>,
    pieces: &[Piece],
    at: &Term,
) -> HookResult<BuiltinResult> {
    let least = pieces
        .first()
        .expect("a map of two or more keys has a piece")
        .low_term
        .clone();
    if crate::evaluation::current() != crate::evaluation::EvaluationMode::Execution {
        return Ok(BuiltinResult::Value(least));
    }
    let point = OpenPoint::RANGEMAP_CHOICE_WHICH_KEY;
    let which = chosen_reading(point, false);
    let readings = [
        (OpenPoint::RANGEMAP_CHOICE_KEY_OR_RANGE, key_or_range),
        (point, which),
    ];
    let mut outcome = at_open_points(point, &readings, at, || match which? {
        REST => Some(Stated::Unnamed),
        _ => None,
    })?;
    // `M` is a ground range map's standing writing (`pieces` read it: proper elements of
    // constructor-like values, pairwise disjoint), so it has a value by its own construction,
    // which `Stated::Unnamed` takes as unknown where the concatenation is not `ceil_free`. At
    // such an `M`, binding two or more keys, `choice-key` gives one of them: the application is
    // defined.
    if which == Some(REST)
        && let BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified { defined, .. }) =
            &mut outcome
    {
        *defined = true;
    }
    Ok(outcome)
}

/// Whether `choice` of `arguments` is at a ground range map that binds two or more keys, where
/// `choice-key` gives one of them that the text does not select (rangemap-choice-which-key):
/// the class `item` of `super::chosen_value`, read on the argument as `chosen_key` reads it.
pub(super) fn chooses_among_several_keys(arguments: &[Term]) -> bool {
    let [map] = arguments else {
        return false;
    };
    read(map, None).is_some_and(|pieces| match pieces.as_slice() {
        [] => false,
        [piece] => &piece.high - &piece.low > BigInt::from(1),
        _ => true,
    })
}

/// A range `[low, high)` an argument writes, its bounds as integers and as written: the keys a
/// hook unbinds or overwrites ([`without`]).
struct Cut<'a> {
    low: &'a BigInt,
    high: &'a BigInt,
    low_term: &'a Term,
    high_term: &'a Term,
}

impl Piece {
    fn cut(&self) -> Cut<'_> {
        Cut {
            low: &self.low,
            high: &self.high,
            low_term: &self.low_term,
            high_term: &self.high_term,
        }
    }
}

fn cut_of(range: &WrittenRange) -> Cut<'_> {
    Cut {
        low: &range.0,
        high: &range.1,
        low_term: &range.2,
        high_term: &range.3,
    }
}

/// `pieces`, disjoint and sorted by their lower bounds, with the keys of `cut` unbound: a piece
/// that meets `cut` keeps its part below it, `[low, A)`, and its part above it, `[B, high)`, each
/// bound to the piece's value, written with the piece's range constructor and, where `cut` ends
/// it, `cut`'s own bound. Every other key keeps its binding. The result is disjoint and sorted.
fn without(pieces: Vec<Piece>, cut: &Cut<'_>) -> Vec<Piece> {
    let mut kept = Vec::with_capacity(pieces.len() + 1);
    for piece in pieces {
        if &piece.high <= cut.low || &piece.low >= cut.high {
            kept.push(piece);
            continue;
        }
        if &piece.low < cut.low {
            kept.push(Piece {
                high: cut.low.clone(),
                high_term: cut.low_term.clone(),
                ..piece.clone()
            });
        }
        if &piece.high > cut.high {
            kept.push(Piece {
                low: cut.high.clone(),
                low_term: cut.high_term.clone(),
                ..piece
            });
        }
    }
    kept
}

/// The range map of `pieces`, disjoint and sorted by their lower bounds, as a term of the result
/// sort written in its own `symbols`: `.RangeMap` where there is none, and otherwise each
/// piece's element `R r|-> V`, concatenated from the lowest range up, nested to the left. The
/// writing is one of the result's; a hook reading it reads its bindings, whatever the writing.
fn write(symbols: &RangeMapSymbols, pieces: &[Piece]) -> Term {
    pieces
        .iter()
        .map(|piece| {
            Term::application(
                symbols.element.clone(),
                Sorts::EMPTY,
                vec![piece.range_term(), piece.value.clone()],
            )
        })
        .reduce(|left, right| {
            Term::application(symbols.concat.clone(), Sorts::EMPTY, vec![left, right])
        })
        .unwrap_or_else(|| Term::application(symbols.unit.clone(), Sorts::EMPTY, vec![]))
}

/// The pieces of the map that binds the keys of `inserted` (disjoint, sorted) to its values and
/// every other key as `base` (disjoint, sorted) binds it, and whether a range of `inserted` and
/// a contiguous range of `base`, of one value, were fused into one range there
/// (rangemap-adjacent-keys-and-size's `merged`). Contiguous ranges of one side are kept as that
/// side writes them: their fusion is the concatenation's point,
/// rangemap-contiguous-split-writing, which a hook observing the ranges reads. `None` where the
/// equality of two such values is not decided.
fn overwritten(
    base: Vec<Piece>,
    inserted: Vec<Piece>,
    sorts: Option<&SortGraph>,
) -> Option<(Vec<Piece>, bool)> {
    let mut kept = base;
    for piece in &inserted {
        kept = without(kept, &piece.cut());
    }
    let mut pieces: Vec<(Piece, bool)> = kept
        .into_iter()
        .map(|piece| (piece, false))
        .chain(inserted.into_iter().map(|piece| (piece, true)))
        .collect();
    pieces.sort_by(|(left, _), (right, _)| left.low.cmp(&right.low));
    let mut result: Vec<Piece> = Vec::with_capacity(pieces.len());
    let mut last_inserted = false;
    let mut fused = false;
    for (piece, is_inserted) in pieces {
        if let Some(last) = result.last_mut()
            && is_inserted != last_inserted
            && last.high == piece.low
            && evaluate_equality(&last.value, &piece.value, sorts)?
        {
            last.high = piece.high;
            last.high_term = piece.high_term;
            fused = true;
        } else {
            result.push(piece);
        }
        last_inserted = is_inserted;
    }
    Some((result, fused))
}

/// The map that binds the keys of `inserted` to its values over `base` ([`overwritten`]),
/// written in `symbols`. Where an inserted range fuses with a contiguous range of `base`, the
/// result's ranges rest on rangemap-adjacent-keys-and-size, whose `merged` gives the fused
/// writing; another reading computes nothing here (`as-written`'s two ranges would be read as one
/// by the observers' rangemap-contiguous-split-writing).
fn updated(
    symbols: &RangeMapSymbols,
    base: Vec<Piece>,
    inserted: Vec<Piece>,
    sorts: Option<&SortGraph>,
    at: &Term,
) -> HookResult<BuiltinResult> {
    let Some((pieces, fused)) = overwritten(base, inserted, sorts) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let map = BuiltinResult::Value(write(symbols, &pieces));
    if !fused {
        return Ok(map);
    }
    let point = OpenPoint::RANGEMAP_ADJACENT_KEYS_AND_SIZE;
    let reading = chosen_reading(point, false);
    at_open_point(point, &[reading], at, || match reading? {
        MERGED => Some(Stated::Answer(map)),
        REST => Some(Stated::Nothing),
        _ => None,
    })
}

/// `M [ R <- V ]` (domains.md:564-566): the map that binds the keys of `R` to `V` and every other
/// key as `M` does. At a range that holds no key, empty or reversed, the answer rests on
/// rangemap-update-improper-range: `update-no-value` gives none, `update-unchanged` gives `M`.
/// At a pair one of whose bounds is no Int ([`non_int_range`]) it has no value, for every `M`.
fn update(
    arguments: &[Term],
    sorts: Option<&SortGraph>,
    symbols: &RangeMapSymbols,
) -> HookResult<BuiltinResult> {
    expect_arity("RANGEMAP.updateRng", arguments, 3)?;
    if non_int_range(&arguments[1], sorts) {
        return Ok(BuiltinResult::Bottom(Undefinedness::Stated));
    }
    let (Some(pieces), Some((low, high, low_term, high_term, range))) = (
        read(&arguments[0], sorts),
        written_range(&arguments[1], sorts),
    ) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let value = &arguments[2];
    if !value.attributes().constructor_like {
        return Ok(BuiltinResult::NotApplicable);
    }
    if low >= high {
        let point = OpenPoint::RANGEMAP_UPDATE_IMPROPER_RANGE;
        let reading = chosen_reading(point, false);
        return at_open_point(point, &[reading], &arguments[0], || match reading? {
            UPDATE_NO_VALUE => Some(Stated::Answer(BuiltinResult::Bottom(Undefinedness::Stated))),
            UPDATE_UNCHANGED => Some(Stated::Answer(BuiltinResult::Value(arguments[0].clone()))),
            REST => Some(Stated::Nothing),
            _ => None,
        });
    }
    let inserted = Piece {
        low,
        high,
        low_term,
        high_term,
        value: value.clone(),
        range,
    };
    updated(symbols, pieces, vec![inserted], sorts, &arguments[0])
}

/// `updateRangeMap(M1, M2)` (domains.md:596-602): the map that binds the keys of `M2` to `M2`'s
/// values and every other key as `M1` does.
fn update_all(
    arguments: &[Term],
    sorts: Option<&SortGraph>,
    symbols: &RangeMapSymbols,
) -> HookResult<BuiltinResult> {
    expect_arity("RANGEMAP.updateAll", arguments, 2)?;
    let (Some(base), Some(inserted)) = (read(&arguments[0], sorts), read(&arguments[1], sorts))
    else {
        return Ok(BuiltinResult::NotApplicable);
    };
    updated(symbols, base, inserted, sorts, &arguments[0])
}

/// `M [ R <- undef ]` (domains.md:574-577): `M` with the keys of `R` unbound. A range that holds
/// no key, empty or reversed, unbinds none, so the answer there is `M` itself, in every mode and
/// with no reading (kk:t717-rangemap-update-improper-range (2), the point KCore's rel51 settles
/// at `M`). A pair one of whose bounds is no Int ([`non_int_range`]) is no range, neither empty
/// nor holding keys, and the application has no value there, for every `M`
/// (kk:t806-rangemap-non-int-arguments, settled).
fn remove(
    arguments: &[Term],
    sorts: Option<&SortGraph>,
    symbols: &RangeMapSymbols,
) -> HookResult<BuiltinResult> {
    expect_arity("RANGEMAP.removeRng", arguments, 2)?;
    if non_int_range(&arguments[1], sorts) {
        return Ok(BuiltinResult::Bottom(Undefinedness::Stated));
    }
    let (Some(pieces), Some(range)) = (
        read(&arguments[0], sorts),
        written_range(&arguments[1], sorts),
    ) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    if range.0 >= range.1 {
        return Ok(BuiltinResult::Value(arguments[0].clone()));
    }
    Ok(BuiltinResult::Value(write(
        symbols,
        &without(pieces, &cut_of(&range)),
    )))
}

/// `removeAll(M, S)` (domains.md:610-613): `M` with the keys of every range of `S`, a closed set
/// of ranges (each a `KItem`, the injection of a range or a range), unbound. A range of `S` that
/// holds no key, empty or reversed, unbinds none, so the answer is the removal of `S`'s other
/// ranges, with no reading (as at `removeRng`, [`remove`]). Where the definition declares several
/// symbols with `sortInjection{}()`, an element written as an injection is not read as the range
/// it injects (`SortGraph::several_sort_injections`), and the application is left unevaluated.
fn remove_all(
    arguments: &[Term],
    sorts: Option<&SortGraph>,
    symbols: &RangeMapSymbols,
) -> HookResult<BuiltinResult> {
    expect_arity("RANGEMAP.removeAll", arguments, 2)?;
    let Some(mut pieces) = read(&arguments[0], sorts) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let TermKind::Set {
        elements,
        rest: None,
        ..
    } = arguments[1].kind()
    else {
        return Ok(BuiltinResult::NotApplicable);
    };
    if elements.symbolic_keys() > 0 {
        return Ok(BuiltinResult::NotApplicable);
    }
    for element in elements.iter() {
        let element = match element.kind() {
            TermKind::Injection { .. } if several_sort_injections(sorts) => {
                declined_unstated_injection();
                return Ok(BuiltinResult::NotApplicable);
            }
            TermKind::Injection { term, .. } => term,
            _ => element,
        };
        let Some(range) = written_range(element, sorts) else {
            return Ok(BuiltinResult::NotApplicable);
        };
        if range.0 < range.1 {
            pieces = without(pieces, &cut_of(&range));
        }
    }
    Ok(BuiltinResult::Value(write(symbols, &pieces)))
}

/// `M1 -RangeMap M2` (domains.md:584-588): `M1` with the keys unbound that `M2` binds to the value
/// `M1` binds them to; a key `M2` binds to another value keeps its binding.
fn difference(
    arguments: &[Term],
    sorts: Option<&SortGraph>,
    symbols: &RangeMapSymbols,
) -> HookResult<BuiltinResult> {
    expect_arity("RANGEMAP.difference", arguments, 2)?;
    let (Some(mut pieces), Some(right)) = (read(&arguments[0], sorts), read(&arguments[1], sorts))
    else {
        return Ok(BuiltinResult::NotApplicable);
    };
    for other in &right {
        let mut kept = Vec::with_capacity(pieces.len());
        for piece in pieces {
            if piece.high <= other.low || piece.low >= other.high {
                kept.push(piece);
                continue;
            }
            match evaluate_equality(&piece.value, &other.value, sorts) {
                Some(true) => kept.extend(without(vec![piece], &other.cut())),
                Some(false) => kept.push(piece),
                None => return Ok(BuiltinResult::NotApplicable),
            }
        }
        pieces = kept;
    }
    Ok(BuiltinResult::Value(write(symbols, &pieces)))
}
