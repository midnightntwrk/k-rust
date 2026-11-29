//! The `RANGEMAP` hooks over ground range maps written with Int bounds; a responsibility, not an
//! algorithm; no counter of its own, no worklist.
//!
//! What a range map is (`domains.md`, "Range Maps"): a map from `Int` keys to `KItem` values
//! whose keys are stored as ranges `[A, B)`, bounded inclusively below and exclusively above, so
//! `[A, B)` holds the keys `K` with `A <= K < B`. `R r|-> V` binds each key of `R` to `V`,
//! `.RangeMap` binds none, and the concatenation of two range maps binds the keys of both, each
//! to its own map's value. The backend has no term of its own for a range map: a range map is
//! the application of those three symbols, left unevaluated, and each hook here reads such a
//! term when it is ground, its bounds Int domain values (as `KItem`s) and its value comparisons
//! decided, as the disjoint ranges it binds ([`read`]). Any other argument (a variable, a bound
//! of another sort, a value whose equality with a neighbour's is not decided where it matters)
//! leaves the application unevaluated (`NotApplicable`), as a symbolic argument does.
//!
//! The hooks a run may read a value from here are the observers whose result is no range map:
//! `lookup`, `lookupOrDefault`, `in_keys`, `find_range`, `size`, `inclusion` and `choice`. The
//! range map's own constructors are evaluated only where the text's decided readings give them
//! no value: `elementRng` at a range that holds no key, and the concatenation of two maps whose
//! ranges overlap. At their other ground arguments the application is the range map, defined,
//! and left as the term that denotes it ([`defined_range_map`]); `.RangeMap`, `total`, is left
//! unevaluated everywhere (`NotImplemented`). So a run that ends on, or branches on, a range map
//! is still refused there. The hooks that build a range map, a `Set` or a `List`
//! from one (`updateRng`, `removeRng`, `difference`, `updateAll`, `removeAll`, `keys`,
//! `keys_list`, `values`) have no evaluator yet (`evaluated::NOT_EVALUATED`).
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
//!   where an execution in default mode takes krust's own pick `least-first`, the least key the
//!   map binds, and records it ([`choice`]).
//!
//! kk:t467-rangemap-inclusion (settled) gives `<=RangeMap`: every key of the first map is a key
//! of the second bound to the same value.

use num_bigint::BigInt;

use super::{
    BuiltinResult, HookResult, Stated, UnsupportedHookReason, absent_at_open_point, at_open_point,
    at_open_points, bool_term, evaluate_equality, expect_arity, int_term, read_int,
};
use crate::{
    matching::SortGraph,
    open_point::{OpenPoint, REST, chosen_or_picked, chosen_reading},
    term::{Sorts, Symbol, Term, TermKind},
};
use std::sync::Arc;

/// The registry's reading names this module reads.
const NO_VALUE: &str = "no-value";
const EMPTY_RANGE_NO_VALUE: &str = "empty-range-no-value";
const MERGED: &str = "merged";
const AS_WRITTEN: &str = "as-written";
const CHOICE_KEY: &str = "choice-key";
const CHOICE_RANGE: &str = "choice-range";
const EMPTY_NO_VALUE: &str = "empty-no-value";
/// rangemap-choice-which-key's krust pick, a reading of its entry the row's `rest` does not
/// admit: the least key the map binds by Int's order, the lower bound of its lowest range.
const LEAST_FIRST: &str = "least-first";

pub(super) fn evaluate(
    hook: &str,
    arguments: &[Term],
    sorts: Option<&SortGraph>,
) -> HookResult<BuiltinResult> {
    match hook {
        "RANGEMAP.elementRng" => element(arguments),
        "RANGEMAP.concat" => concat(arguments),
        "RANGEMAP.lookup" => lookup(arguments),
        "RANGEMAP.lookupOrDefault" => lookup_or_default(arguments),
        "RANGEMAP.in_keys" => in_keys(arguments),
        "RANGEMAP.find_range" => find_range(arguments, sorts),
        "RANGEMAP.size" => size(arguments, sorts),
        "RANGEMAP.inclusion" => inclusion(arguments, sorts),
        "RANGEMAP.choice" => choice(arguments),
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
/// literal, kk:t440-hookless-token-dv) is no `Int` value, and is not read.
fn int_key(term: &Term) -> Option<BigInt> {
    if term.attributes().holds_hookless_literal() {
        return None;
    }
    match term.kind() {
        TermKind::Injection { term: inner, .. } => read_int(inner),
        _ => read_int(term),
    }
}

/// A written range: its bounds as integers and as written, and its constructor.
type WrittenRange = (BigInt, BigInt, Term, Term, (Arc<Symbol>, Sorts));

/// A written range `[A, B)` with Int bounds: the constructor application of two arguments.
fn written_range(range: &Term) -> Option<WrittenRange> {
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
        int_key(low)?,
        int_key(high)?,
        low.clone(),
        high.clone(),
        (symbol.clone(), *sort_arguments),
    ))
}

/// The written pieces of a ground range map, in no particular order: `None` where `term` is no
/// range map written with `.RangeMap`, `r|->` at proper Int ranges and constructor-like values,
/// and concatenation. An empty or reversed range, which has no value, is `None` too: its own
/// application answers it ([`element`]).
fn written(term: &Term, pieces: &mut Vec<Piece>) -> Option<()> {
    match hook_of(term)? {
        ("RANGEMAP.unit", []) => Some(()),
        ("RANGEMAP.elementRng", [range, value]) => {
            let (low, high, low_term, high_term, range) = written_range(range)?;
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
            written(left, pieces)?;
            written(right, pieces)
        }
        _ => None,
    }
}

/// The written pieces of `term` sorted by their lower bounds, if they are pairwise disjoint;
/// `Err(())` where two overlap (the concatenation that holds them has no value under
/// rangemap-off-domain's `no-value`, and answers it itself) and `Ok(None)` where `term` is no
/// ground range map.
fn sorted(term: &Term) -> Result<Option<Vec<Piece>>, ()> {
    let mut pieces = Vec::new();
    if written(term, &mut pieces).is_none() {
        return Ok(None);
    }
    pieces.sort_by(|left, right| left.low.cmp(&right.low));
    if pieces
        .windows(2)
        .any(|pair| pair[0].high > pair[1].low)
    {
        return Err(());
    }
    Ok(Some(pieces))
}

/// The disjoint written pieces of a range map argument, or `None` where it is not read here.
fn read(term: &Term) -> Option<Vec<Piece>> {
    sorted(term).ok().flatten()
}

/// The ranges of a range map: its written pieces with every two contiguous ones of one value
/// fused (rangemap-contiguous-split-writing's `merged`), each with whether it fused written
/// pieces. `None` where two contiguous values' equality is not decided.
fn merged(pieces: &[Piece], sorts: Option<&SortGraph>) -> Option<Vec<(Piece, bool)>> {
    let mut ranges: Vec<(Piece, bool)> = Vec::new();
    for piece in pieces {
        if let Some((last, fused)) = ranges.last_mut()
            && last.high == piece.low
            && evaluate_equality(&last.value, &piece.value, sorts)?
        {
            last.high = piece.high.clone();
            last.high_term = piece.high_term.clone();
            *fused = true;
            continue;
        }
        ranges.push((piece.clone(), false));
    }
    Some(ranges)
}

/// A constructor's application at arguments its description gives a value: the range map,
/// defined, left as the term that denotes it, for want of a term of its own. A run that ends on
/// it, or decides a condition over it, is refused there (`ResultTooLarge`'s contract).
fn defined_range_map() -> BuiltinResult {
    BuiltinResult::Unsupported(UnsupportedHookReason::ResultTooLarge {
        detail: "a range map, for which this backend has no term of its own, is left as the \
                 application that denotes it"
            .into(),
    })
}

/// `R r|-> V`: at a range that holds no key the application has no value under
/// rangemap-empty-range-element's `empty-range-no-value`; at a proper range it is the range map
/// binding the keys of `R` to `V`, left unevaluated.
fn element(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("RANGEMAP.elementRng", arguments, 2)?;
    let Some((low, high, ..)) = written_range(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    if low < high {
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
/// the range map of both maps' bindings, left unevaluated.
fn concat(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("RANGEMAP.concat", arguments, 2)?;
    let (Some(mut pieces), Some(right)) = (read(&arguments[0]), read(&arguments[1])) else {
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
fn map_and_key(map: &Term, key: &Term) -> Option<(Vec<Piece>, BigInt)> {
    Some((read(map)?, int_key(key)?))
}

/// `M [ K ]`: the value `M` binds `K` to; at a key `M` does not bind, no value under
/// rangemap-off-domain's `no-value`.
fn lookup(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("RANGEMAP.lookup", arguments, 2)?;
    let Some((pieces, key)) = map_and_key(&arguments[0], &arguments[1]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    match holding(&pieces, &key) {
        Some(piece) => Ok(BuiltinResult::Value(piece.value.clone())),
        None => absent_at_open_point(OpenPoint::RANGEMAP_OFF_DOMAIN, NO_VALUE, &[], &arguments[0]),
    }
}

/// `M [ K ] orDefault D`: the value `M` binds `K` to, or `D` where it binds none.
fn lookup_or_default(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("RANGEMAP.lookupOrDefault", arguments, 3)?;
    let Some((pieces, key)) = map_and_key(&arguments[0], &arguments[1]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    Ok(BuiltinResult::Value(
        holding(&pieces, &key).map_or_else(|| arguments[2].clone(), |piece| piece.value.clone()),
    ))
}

/// `K in_keys(M)`: whether `M` binds `K`.
fn in_keys(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("RANGEMAP.in_keys", arguments, 2)?;
    let Some((pieces, key)) = map_and_key(&arguments[1], &arguments[0]) else {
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
    let Some((pieces, key)) = map_and_key(&arguments[0], &arguments[1]) else {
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
    let Some(pieces) = read(&arguments[0]) else {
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

/// `M1 <=RangeMap M2` (kk:t467-rangemap-inclusion): every key of `M1` is a key of `M2` bound to
/// the same value. The written pieces of `M2` that meet a piece of `M1` must cover it without a
/// gap, each binding the piece's value.
fn inclusion(arguments: &[Term], sorts: Option<&SortGraph>) -> HookResult<BuiltinResult> {
    expect_arity("RANGEMAP.inclusion", arguments, 2)?;
    let (Some(left), Some(right)) = (read(&arguments[0]), read(&arguments[1])) else {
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
fn choice(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("RANGEMAP.choice", arguments, 1)?;
    let Some(pieces) = read(&arguments[0]) else {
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
            (CHOICE_KEY, Some(piece)) => Some(Stated::Answer(BuiltinResult::Value(
                piece.low_term.clone(),
            ))),
            (CHOICE_RANGE, Some(piece)) => Some(Stated::Answer(BuiltinResult::Value(
                piece.range_term(),
            ))),
            _ => None,
        }
    })
}

/// `choice(M)` under rangemap-choice-key-or-range's `choice-key` (`key_or_range`, the reading
/// taken there) at `M`, a map of the disjoint `pieces` sorted by their lower bounds that binds
/// two or more keys: a key `M` binds, the same at every writing of `M`, which the text does not
/// select (rangemap-choice-which-key, decided `rest`).
///
/// In an execution, a default-mode run takes krust's own pick `least-first`, the least key `M`
/// binds by Int's order (the lower bound of its lowest range, the first piece's), records it with
/// `choice-key`, and gives it; that key is the same at every writing of `M`, since it depends on
/// the keys bound and not on how the pieces are written or grouped. A strict run stops at the row,
/// and work that must hold in every reading leaves the application unevaluated, defined. An
/// Explore assignment of `least-first` gives the same key, `rest` states nothing more, and
/// `value-order` (an order on `KItem` krust does not fix) computes nothing, a gap.
///
/// Outside an execution the least key is the evaluator's own value, which no step takes: it is
/// the class `item` of `super::chosen_value`, withheld as `MAP.choice`'s member is, so that only
/// an execution reads it, and then at this row.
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
    let which = chosen_or_picked(point, false, LEAST_FIRST);
    let readings = [
        (OpenPoint::RANGEMAP_CHOICE_KEY_OR_RANGE, key_or_range),
        (point, which),
    ];
    at_open_points(point, &readings, at, || match which? {
        LEAST_FIRST => Some(Stated::Answer(BuiltinResult::Value(least))),
        REST => Some(Stated::Nothing),
        _ => None,
    })
}

/// Whether `choice` of `arguments` is at a ground range map that binds two or more keys, where
/// `choice-key` gives one of them that the text does not select (rangemap-choice-which-key):
/// the class `item` of `super::chosen_value`, read on the argument as `chosen_key` reads it.
pub(super) fn chooses_among_several_keys(arguments: &[Term]) -> bool {
    let [map] = arguments else {
        return false;
    };
    read(map).is_some_and(|pieces| match pieces.as_slice() {
        [] => false,
        [piece] => &piece.high - &piece.low > BigInt::from(1),
        _ => true,
    })
}
