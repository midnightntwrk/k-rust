//! Concrete `LIST` hooks: per-call operations on the internal list
//! representation; a responsibility, not an algorithm; no counter of its own, no worklist.
//!
//! Each hook is a few operations of the persistent positional tree that holds the list's items
//! (card `backend.term.chunked`), so for a list argument of `n` items:
//!
//! - `size` and `sizeMInt`: `O(1)`, the root summary's count; `element`, `unit`: `O(1)`.
//! - `get` and `getMInt`: one descent by position, `O(log n)` where a vector read in `O(1)`;
//!   measured on a rewrite loop reading every item of lists of 2,000 to 16,000 items, a read
//!   costs about the same (177 K instructions, the rewrite step) with either, so the descent is
//!   not visible.
//! - `concat`: one join, `O(log n)` for `n` the longer operand's items.
//! - `update` and `updateMInt`: one path copy, `O(log n)`; `range`: two splits, `O(log n)`;
//!   `updateAll`: two splits and two joins, `O(log n)` for `n` the longer operand's items.
//! - `make`: a bulk load of the `n` copies, `O(n)`; `in`: a scan, `O(n)` (no summary orders the
//!   items of a list by value).

use super::{Stated, Undefinedness};
use num_bigint::{BigInt, BigUint, Sign};
use num_traits::ToPrimitive;

use k_rust_kore::names::BuiltinSort;

use super::{
    BuiltinResult, HookResult, ResultCollection, UnsupportedHookReason, bool_term,
    collection_item::{self, Operand},
    describe_int, expect_arity, expect_sort, int_term,
    mint::{BY_NAME, by_name, no_width, read_mint, width_zero, word_term},
    read_int,
    result_collection::ListResult,
    values_differ,
};
use crate::{
    matching::SortGraph,
    open_point::{self, OpenPoint},
    term::{Items, MIntWidth, Sort, Term, TermKind, mint_width},
};

/// An application of a `LIST` operation off the indices or counts its prose describes, the open
/// point list-off-range (kk:t356-list-off-range): every such point is open in K's text, and a
/// negative index of an index-taking update is also read either way ((4)). `at` is the argument
/// holding the index or count. `answer` gives what a reading of the parameter states there
/// ([`Stated::Nothing`] where it states nothing at the instance, `None` where krust computes
/// nothing of what it states); the reading taken is the parameter's choice
/// (`super::at_open_point`: a default-mode run takes and records it, a strict run stops, work
/// that holds in every reading leaves the application unevaluated).
fn off_range(
    at: &Term,
    answer: impl FnOnce(&'static str) -> Option<Stated>,
) -> HookResult<BuiltinResult> {
    let point = OpenPoint::LIST_OFF_RANGE;
    let reading = open_point::chosen_reading(point, false);
    #[cfg(test)]
    let answering = tests::ANSWERING.get().or(reading);
    #[cfg(not(test))]
    let answering = reading;
    super::at_open_point(point, &[reading], at, || answer(answering?))
}

/// What `reading` states at a list-off-range point where only the from-end count may state a
/// value: `no-value` none (`\bottom`); `from-back-update` `from_end`: the update counted from
/// the end in band (4) ([`from_end_start`]), and elsewhere nothing ([`Stated::Nothing`]: "Of
/// the other points the text states nothing", t356-list-off-range/entry.toml:176), or `None`
/// where krust computes neither (an open list whose known tails do not hold the position,
/// which may lie in band (4) or off the list); `rest` nothing, through `super::at_open_point`'s
/// rule for it (`None`).
fn read_off_range(reading: &str, from_end: impl FnOnce() -> Option<Stated>) -> Option<Stated> {
    match reading {
        open_point::NO_VALUE => Some(Stated::Answer(BuiltinResult::Bottom(Undefinedness::Stated))),
        open_point::FROM_BACK_UPDATE => from_end(),
        _ => None,
    }
}

/// `from-back-update` at a list-off-range point that is in no band (4), where the reading
/// states nothing: `get`, `range` and `make` off their range, and an update at or past the end.
fn nothing_from_the_end() -> Option<Stated> {
    Some(Stated::Nothing)
}

/// kk:t356-list-off-range's band (4): where the `replaced` items an update writes from a
/// negative `index` of a list of `size` items begin when the index counts from the end, as
/// `L[i]`'s does: `-size <= index` and `index + replaced <= 0`, at `size + index`. `None` at
/// every other index: a non-negative one, band (2) (`index + replaced > size`, `updateList`'s
/// exception sentence) and band (3) (off the list under either count).
fn from_end_start(size: usize, index: &BigInt, replaced: usize) -> Option<usize> {
    if index.sign() != Sign::Minus {
        return None;
    }
    let back = (-index).to_usize()?;
    (back <= size && replaced <= back).then(|| size - back)
}

/// An application of `LIST.getMInt`, `LIST.updateMInt` or `LIST.sizeMInt` off what their prose
/// describes, the open point list-mint-variants-off-range (kk:t456-list-mint-variants-off-range
/// (6)-(8)): an index whose unsigned value is off the list, an update index whose top bit is 1,
/// a size beyond the width's unsigned bound. `at` is the argument holding the index or the list.
/// `stated` is whether the instance is an update whose top-bit-1 index lies in the list, the one
/// instance at which `unsigned-index` states a value, the list `update` gives (`None` where the
/// list cannot be written in the result sort); everywhere else `unsigned-index` is as `rest`
/// leaves the point ([`Stated::Nothing`]). `no-value` gives none at every instance. The policy
/// `unsigned-index-else-none` takes `unsigned-index` where `stated` and `no-value` elsewhere, and
/// the reading is taken as `super::at_open_point` says (a default-mode run takes and records it,
/// a strict run stops, work that holds in every reading leaves the application unevaluated).
fn mint_off_range(
    at: &Term,
    stated: bool,
    update: impl FnOnce() -> Option<Term>,
) -> HookResult<BuiltinResult> {
    let point = OpenPoint::LIST_MINT_VARIANTS_OFF_RANGE;
    let reading = open_point::chosen_reading(point, stated);
    super::at_open_point(point, &[reading], at, || match reading? {
        open_point::NO_VALUE => Some(Stated::Answer(BuiltinResult::Bottom(Undefinedness::Stated))),
        open_point::UNSIGNED_INDEX if stated => {
            update().map(|list| Stated::Answer(BuiltinResult::Value(list)))
        }
        open_point::UNSIGNED_INDEX => Some(Stated::Nothing),
        _ => None,
    })
}

pub(super) fn evaluate(
    hook: &str,
    arguments: &[Term],
    sorts: Option<&SortGraph>,
    result: ResultCollection<'_>,
    result_sort: Option<&Sort>,
) -> HookResult<BuiltinResult> {
    // At a sort of kind `Other` (a text's own List sort, a List cell collection's) a hook's
    // answer rests on the point hook-at-declared-sort (`super::carried_to_declared_sort`), but
    // where the application writes the collection term (`super::undeclared_hook_site`).
    let site = super::undeclared_hook_site(hook, arguments, &result);
    let computed = evaluate_hook(hook, arguments, sorts, result, result_sort)?;
    match site {
        Some(at) => super::carried_to_declared_sort(at, computed),
        None => Ok(computed),
    }
}

/// [`evaluate`], as the library's operation computes it.
fn evaluate_hook(
    hook: &str,
    arguments: &[Term],
    sorts: Option<&SortGraph>,
    result: ResultCollection<'_>,
    result_sort: Option<&Sort>,
) -> HookResult<BuiltinResult> {
    let result = match hook {
        "LIST.concat" => concat(arguments, result),
        "LIST.element" => element(arguments, result),
        "LIST.in" => contains(arguments, sorts),
        "LIST.size" => size(arguments),
        "LIST.unit" => unit(arguments, result),
        "LIST.get" => return get(arguments),
        "LIST.make" => return make(arguments, result),
        "LIST.range" => return range(arguments, result),
        "LIST.update" => return update(arguments, result),
        "LIST.updateAll" => return update_all(arguments, result),
        "LIST.getMInt" => return get_mint(arguments),
        "LIST.updateMInt" => return update_mint(arguments, result),
        "LIST.sizeMInt" => return size_mint(arguments, result_sort),
        _ => {
            return Ok(BuiltinResult::Unsupported(
                UnsupportedHookReason::NotImplemented,
            ));
        }
    }?;
    Ok(result.into())
}

/// `L1 L2`: the operands' trees joined where they meet (the left's heads, or its tails, before
/// the right's heads), `O(log n)` nodes built for operands of up to `n` items, whatever their
/// lengths; an opaque middle of either keeps its place.
fn concat(arguments: &[Term], result: ResultCollection<'_>) -> HookResult<Option<Term>> {
    expect_arity("LIST.concat", arguments, 2)?;
    let [left, right] = arguments else {
        unreachable!()
    };
    let built = match (left.kind(), right.kind()) {
        (
            TermKind::List {
                definition: left_definition,
                heads: left_heads,
                rest: left_rest,
            },
            TermKind::List {
                definition: right_definition,
                heads: right_heads,
                rest: right_rest,
            },
        ) => {
            if left_definition != right_definition {
                return Ok(None);
            }
            let Some(into) = result.list(Some(left_definition)) else {
                return Ok(None);
            };
            let from = &left_definition.element_sort;
            let items = |terms: &Items<Term>| into.items(terms, from);
            let (Some(left_heads), Some(right_heads)) = (items(left_heads), items(right_heads))
            else {
                return Ok(None);
            };
            let (heads, rest) = match (left_rest, right_rest) {
                (None, _) => {
                    let rest = match right_rest {
                        Some((middle, tails)) => {
                            let Some(tails) = items(tails) else {
                                return Ok(None);
                            };
                            Some((middle.clone(), tails))
                        }
                        None => None,
                    };
                    (left_heads.join(&right_heads), rest)
                }
                (Some((middle, tails)), None) => {
                    let Some(tails) = items(tails) else {
                        return Ok(None);
                    };
                    (left_heads, Some((middle.clone(), tails.join(&right_heads))))
                }
                (Some(_), Some(_)) => return Ok(None),
            };
            into.build_items(heads, rest)
        }
        (
            TermKind::List {
                definition,
                heads,
                rest: None,
            },
            _,
        ) => {
            let Some(into) = result.list(Some(definition)) else {
                return Ok(None);
            };
            let Some(heads) = into.items(heads, &definition.element_sort) else {
                return Ok(None);
            };
            into.build_items(heads, Some((right.clone(), Items::new())))
        }
        (
            _,
            TermKind::List {
                definition,
                heads,
                rest: None,
            },
        ) => {
            let Some(into) = result.list(Some(definition)) else {
                return Ok(None);
            };
            let Some(heads) = into.items(heads, &definition.element_sort) else {
                return Ok(None);
            };
            into.build_items(Items::new(), Some((left.clone(), heads)))
        }
        _ => None,
    };
    Ok(built)
}

fn element(arguments: &[Term], result: ResultCollection<'_>) -> HookResult<Option<Term>> {
    expect_arity("LIST.element", arguments, 1)?;
    let Some(into) = result.list(None) else {
        return Ok(None);
    };
    let Some(element) = into.element(arguments[0].clone()) else {
        return Ok(None);
    };
    Ok(into.build(vec![element], None))
}

fn get(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("LIST.get", arguments, 2)?;
    let [list, index] = arguments else {
        unreachable!()
    };
    let TermKind::List { heads, rest, .. } = list.kind() else {
        return Ok(BuiltinResult::NotApplicable);
    };
    // Off the list, at an offset that is no position of it from either end, the sentence names
    // no element and K's text says nothing (kk:t356-list-off-range (1), (3)): list-off-range,
    // where `no-value` gives none and `from-back-update` states nothing, as `rest`. Every offset
    // is off the empty list.
    let off_the_list = || {
        off_range(index, |reading| {
            read_off_range(reading, nothing_from_the_end)
        })
    };
    if heads.is_empty() && rest.is_none() {
        return off_the_list();
    }
    let Some(index_value) = read_int(index) else {
        expect_sort("LIST.get", index, &Sort::builtin(BuiltinSort::Int))?;
        return Ok(BuiltinResult::NotApplicable);
    };
    let found = if index_value.sign() != Sign::Minus {
        index_value
            .to_usize()
            .and_then(|index| heads.get(index).cloned())
    } else {
        let known_tail = match rest {
            None => heads,
            Some((_, tails)) => tails,
        };
        (-index_value)
            .to_usize()
            .and_then(|distance| distance.checked_sub(1))
            .and_then(|offset| known_tail.len().checked_sub(offset + 1))
            .and_then(|index| known_tail.get(index).cloned())
    };
    match found {
        Some(element) => Ok(BuiltinResult::Value(element)),
        None if rest.is_none() => off_the_list(),
        None => Ok(BuiltinResult::NotApplicable),
    }
}

/// `E in L`: `true` when `E` is syntactically one of `L`'s known elements, which every instance
/// of `L` holds (the heads and, of an open list, the tails around its opaque middle); `false` only
/// for a closed list whose every element is apart from `E`, since an open list's middle may hold
/// any element; unevaluated otherwise. `E` is read as an element of `L`'s element sort
/// (`collection_item`).
fn contains(arguments: &[Term], sorts: Option<&SortGraph>) -> HookResult<Option<Term>> {
    expect_arity("LIST.in", arguments, 2)?;
    let [element, list] = arguments else {
        unreachable!()
    };
    let TermKind::List {
        definition,
        heads,
        rest,
    } = list.kind()
    else {
        return Ok(None);
    };
    let element = match collection_item::read(sorts, element, &definition.element_sort) {
        Operand::Element(element) => element,
        Operand::Wider { item, sort } => {
            return Ok((rest.is_none()
                && collection_item::absent_above(
                    sorts,
                    item,
                    &sort,
                    &definition.element_sort,
                    heads.iter(),
                ))
            .then(|| bool_term(false)));
        }
        Operand::Unrelated => return Ok(None),
    };
    let tails = rest.as_ref().map(|(_, tails)| tails.iter());
    if heads
        .iter()
        .chain(tails.into_iter().flatten())
        .any(|item| *item == *element)
    {
        // `E` is one of the list's items as a term, which makes it the item only where the term
        // denotes at most one element (`Term::at_most_one_element_read`): at a hookless literal
        // sentence (b) of kk:t440-hookless-token-dv, the point `KEQUAL`'s `true` reads on the
        // same literal, and at a constructor no written sentence states one value of
        // kk:t400-ctor-functional's `one-value`. Asked here, where the answer is settled.
        return Ok(element.at_most_one_element_read().then(|| bool_term(true)));
    }
    Ok((rest.is_none()
        && heads
            .iter()
            .all(|head| values_differ(sorts, &element, head)))
    .then(|| bool_term(false)))
}

/// `makeList(N, V)`: `N` copies of `V`, built in `O(log² N)` nodes ([`Items::repeat`]): one node
/// stands for every subtree of the copies that holds the same items in the same shape, so the
/// application holds memory logarithmic in `N`, not proportional to it, and every length the
/// list's tree counts is computed ([`bounded_list_length`]).
fn make(arguments: &[Term], result: ResultCollection<'_>) -> HookResult<BuiltinResult> {
    expect_arity("LIST.make", arguments, 2)?;
    let [length, value] = arguments else {
        unreachable!()
    };
    let Some(length) = read_int(length) else {
        expect_sort("LIST.make", length, &Sort::builtin(BuiltinSort::Int))?;
        return Ok(BuiltinResult::NotApplicable);
    };
    let Some(into) = result.list(None) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let Some(value) = into.element(value.clone()) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    // No list has a negative number of elements, and K's text says nothing at such a length
    // (kk:t356-list-off-range (1), (3)): list-off-range, where `no-value` gives none and
    // `from-back-update` states nothing, as `rest`.
    if length.sign() == Sign::Minus {
        return off_range(&arguments[0], |reading| {
            read_off_range(reading, nothing_from_the_end)
        });
    }
    let concrete_length = match bounded_list_length(&length) {
        Ok(length) => length,
        Err(reason) => return Ok(BuiltinResult::Unsupported(reason)),
    };
    Ok(into
        .build_items(Items::repeat(&value, concrete_length), None)
        .into())
}

/// A nonnegative `makeList` length as a number of elements, or `ResultTooLarge` when the list's
/// tree cannot count it: a tree counts its items in a `usize`, so a longer list exists and the
/// backend does not build it.
fn bounded_list_length(length: &BigInt) -> Result<usize, UnsupportedHookReason> {
    debug_assert!(
        length.sign() != Sign::Minus,
        "makeList of a negative length is undefined, checked by the caller"
    );
    length
        .to_usize()
        .ok_or_else(|| UnsupportedHookReason::ResultTooLarge {
            detail: format!(
                "a List result of length {} is longer than the {} items a list counts on this \
                 target",
                describe_int(length),
                usize::MAX,
            ),
        })
}

/// `range(L, front, back)`: `L` without its first `front` and last `back` items, cut from its
/// trees at those positions, `O(log n)` nodes; of an open list, the cuts fall in its heads and
/// its tails, which must be long enough to hold them.
fn range(arguments: &[Term], result: ResultCollection<'_>) -> HookResult<BuiltinResult> {
    expect_arity("LIST.range", arguments, 3)?;
    let [list, from_front, from_back] = arguments else {
        unreachable!()
    };
    let TermKind::List {
        definition,
        heads,
        rest,
    } = list.kind()
    else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let Some(front) = read_int(from_front) else {
        expect_sort("LIST.range", from_front, &Sort::builtin(BuiltinSort::Int))?;
        return Ok(BuiltinResult::NotApplicable);
    };
    let Some(back) = read_int(from_back) else {
        expect_sort("LIST.range", from_back, &Sort::builtin(BuiltinSort::Int))?;
        return Ok(BuiltinResult::NotApplicable);
    };
    let Some(into) = result.list(Some(definition)) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    // "removing `fromFront` elements from the front of the list and `fromBack` elements from
    // the back" describes removing counts the list holds; at a negative count, or at more
    // elements than the list has, it describes no list and K's text says nothing
    // (kk:t356-list-off-range (1), (3)): list-off-range, where `no-value` gives none and
    // `from-back-update` states nothing, as `rest`.
    let off_the_list = || {
        off_range(from_front, |reading| {
            read_off_range(reading, nothing_from_the_end)
        })
    };
    if front.sign() == Sign::Minus || back.sign() == Sign::Minus {
        return off_the_list();
    }
    let front = front.to_usize();
    let back = back.to_usize();
    let from = &definition.element_sort;
    let range = match rest {
        None => {
            let (Some(front), Some(back)) = (front, back) else {
                return off_the_list();
            };
            let Some(end) = heads.len().checked_sub(back) else {
                return off_the_list();
            };
            if front > end {
                return off_the_list();
            }
            let (range, _) = heads.split_at(front).1.split_at(end - front);
            into.items(&range, from)
                .and_then(|range| into.build_items(range, None))
        }
        Some((middle, tails)) => {
            let (Some(front), Some(back)) = (front, back) else {
                return Ok(BuiltinResult::NotApplicable);
            };
            if front > heads.len() || back > tails.len() {
                return Ok(BuiltinResult::NotApplicable);
            };
            let (_, heads) = heads.split_at(front);
            let (tails, _) = tails.split_at(tails.len() - back);
            match (into.items(&heads, from), into.items(&tails, from)) {
                (Some(heads), Some(tails)) => {
                    into.build_items(heads, Some((middle.clone(), tails)))
                }
                _ => None,
            }
        }
    };
    Ok(range.into())
}

fn size(arguments: &[Term]) -> HookResult<Option<Term>> {
    expect_arity("LIST.size", arguments, 1)?;
    let TermKind::List {
        heads, rest: None, ..
    } = arguments[0].kind()
    else {
        return Ok(None);
    };
    Ok(Some(int_term(BigInt::from(heads.len()))))
}

fn unit(arguments: &[Term], result: ResultCollection<'_>) -> HookResult<Option<Term>> {
    expect_arity("LIST.unit", arguments, 0)?;
    Ok(result
        .list(None)
        .and_then(|into| into.build(Vec::new(), None)))
}

/// `L[index <- value]`: the heads' tree with the one item replaced where it stands, the path to
/// it copied, `O(log n)` nodes.
fn update(arguments: &[Term], result: ResultCollection<'_>) -> HookResult<BuiltinResult> {
    expect_arity("LIST.update", arguments, 3)?;
    let [list, index, value] = arguments else {
        unreachable!()
    };
    let TermKind::List {
        definition,
        heads,
        rest,
    } = list.kind()
    else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let Some(index) = read_int(index) else {
        expect_sort("LIST.update", index, &Sort::builtin(BuiltinSort::Int))?;
        return Ok(BuiltinResult::NotApplicable);
    };
    let Some(into) = result.list(Some(definition)) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let from = &definition.element_sort;
    // The list with `value` at position `at` of its heads, or of its tails where `in_tails`.
    let replaced = |at: usize, in_tails: bool| -> Option<Term> {
        let value = into.element(value.clone())?;
        let mut heads = into.items(heads, from)?;
        let rest = match rest {
            Some((middle, tails)) => {
                let tails = into.items(tails, from)?;
                if in_tails {
                    Some((middle.clone(), tails.replace_at(at, value)))
                } else {
                    heads = heads.replace_at(at, value);
                    Some((middle.clone(), tails))
                }
            }
            None => {
                heads = heads.replace_at(at, value);
                None
            }
        };
        into.build_items(heads, rest)
    };
    // "a new `List` with a new value at a particular index" describes the update at an index
    // of the list. At or past the end K's text says nothing (kk:t356-list-off-range (1), (3)).
    // Whether a negative index counts from the end, as `L[I]`'s does, it does not say: at
    // `-size(L) <= I <= -1` it is read either way ((4), band (4)), and below `-size(L)` the index
    // is off the list under either count (band (3)). Each is list-off-range; the from-end count
    // (`from-back-update`) gives the update at `size(L) + I` in band (4), the position
    // counted from the end of an open list's known tails where they hold it. Below `-size(L)` of
    // a closed list it states nothing; on an open list whose tails do not hold the position,
    // which may be in band (4) or off the list, krust computes nothing of it.
    if index.sign() == Sign::Minus {
        return off_range(&arguments[1], |reading| {
            read_off_range(reading, || {
                let (at, in_tails) = match rest {
                    None => match from_end_start(heads.len(), &index, 1) {
                        Some(at) => (at, false),
                        None => return Some(Stated::Nothing),
                    },
                    Some((_, tails)) => (tails.len().checked_sub((-&index).to_usize()?)?, true),
                };
                replaced(at, in_tails).map(|value| Stated::Answer(BuiltinResult::Value(value)))
            })
        });
    }
    let off_the_end = || {
        if rest.is_none() {
            off_range(&arguments[1], |reading| {
                read_off_range(reading, nothing_from_the_end)
            })
        } else {
            Ok(BuiltinResult::NotApplicable)
        }
    };
    let Some(index) = index.to_usize() else {
        return off_the_end();
    };
    if index >= heads.len() {
        return off_the_end();
    }
    Ok(replaced(index, false).into())
}

/// `L[m]` (kk:t456-list-mint-variants-off-range (2)): "The indice can also be `MInt`, which is
/// interprested as an unsigned integer" (`domains.md`:963-965), so the element of `L` at the
/// offset `u`, the unsigned value of `m`, counted from the front, whatever `m`'s top bit. An
/// offset no element of a closed list holds is the open point list-mint-variants-off-range
/// ([`mint_off_range`]); on an open list, one its known heads do not hold may be held by its
/// middle, and the application is left unevaluated. An index of width 0 is refused
/// ([`width_zero`]).
fn get_mint(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("LIST.getMInt", arguments, 2)?;
    let [list, index] = arguments else {
        unreachable!()
    };
    let TermKind::List { heads, rest, .. } = list.kind() else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let Some(word) = read_mint(index) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    if word.width == Some(0) {
        return Ok(width_zero(
            "L[m] at an index of width 0",
            super::declared_total(),
        ));
    }
    match word.residue.to_usize().and_then(|at| heads.get(at)) {
        Some(element) => Ok(BuiltinResult::Value(element.clone())),
        None if rest.is_none() => mint_off_range(index, false, || None),
        None => Ok(BuiltinResult::NotApplicable),
    }
}

/// `L[m <- v]` (kk:t456-list-mint-variants-off-range (3)): where `m`'s top bit is 0 its signed
/// and unsigned values are one integer `u`, and where `u` lies in `L` the update is `L` with `v`
/// at offset `u`, the path to it copied. The sentence names no reading of the index (974-975), so
/// at a top bit of 1, and at an offset no element of a closed list holds, the application is the
/// open point list-mint-variants-off-range ([`mint_off_range`]), whose `unsigned-index` sets the
/// offset `u` where it lies in the list. On an open list an offset its known heads do not hold
/// is left unevaluated. An index of width 0 is refused ([`width_zero`]).
fn update_mint(arguments: &[Term], result: ResultCollection<'_>) -> HookResult<BuiltinResult> {
    expect_arity("LIST.updateMInt", arguments, 3)?;
    let [list, index, value] = arguments else {
        unreachable!()
    };
    let TermKind::List {
        definition,
        heads,
        rest,
    } = list.kind()
    else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let Some(word) = read_mint(index) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    if word.width == Some(0) {
        return Ok(width_zero(
            "L[m <- v] at an index of width 0",
            super::declared_total(),
        ));
    }
    let Some(into) = result.list(Some(definition)) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let Some(at) = word.residue.to_usize().filter(|at| *at < heads.len()) else {
        return if rest.is_none() {
            mint_off_range(index, false, || None)
        } else {
            Ok(BuiltinResult::NotApplicable)
        };
    };
    let from = &definition.element_sort;
    let replaced = || replace_head(into, from, heads, rest.as_ref(), at, value);
    // The top bit is set exactly where the signed reading is negative.
    if word.signed().sign() == Sign::Minus {
        return mint_off_range(index, true, replaced);
    }
    Ok(replaced().into())
}

/// The list of `heads` with `value` at `at`, and of `rest` unchanged, written in the result sort
/// `into`; `from` is the argument's element sort.
fn replace_head(
    into: ListResult<'_>,
    from: &Sort,
    heads: &Items<Term>,
    rest: Option<&(Term, Items<Term>)>,
    at: usize,
    value: &Term,
) -> Option<Term> {
    let value = into.element(value.clone())?;
    let heads = into.items(heads, from)?.replace_at(at, value);
    let rest = match rest {
        Some((middle, tails)) => Some((middle.clone(), into.items(tails, from)?)),
        None => None,
    };
    into.build_items(heads, rest)
}

/// `size(L)` at `MInt{W}`, the application's sort (kk:t456-list-mint-variants-off-range (4)):
/// "the size is interpreted as an unsigned integer" (`domains.md`:1034), so the machine integer
/// of `W` bits whose unsigned value is the number of elements of a closed list, where that is at
/// most `2^W - 1`. Beyond the bound no machine integer of `W` bits has the size as its value,
/// the open point list-mint-variants-off-range ([`mint_off_range`], (8)). An open list's size is
/// unknown, and at a sort that names no width the application is kk:t468-rand-uuid-results'
/// point ([`super::mint::undescribed_rest`]), withheld where declared `total` ([`no_width`]); a
/// width of 0 is refused
/// ([`width_zero`]).
fn size_mint(arguments: &[Term], result_sort: Option<&Sort>) -> HookResult<BuiltinResult> {
    expect_arity("LIST.sizeMInt", arguments, 1)?;
    let Some(sort) = result_sort else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let width = match mint_width(sort) {
        None => return Ok(BuiltinResult::NotApplicable),
        // K declares `size(L)` at `MInt{Width}` function and not total (`domains.md`:1040), which
        // kk:t405-hook-attribute (14) routes to kk:t468-rand-uuid-results' point at a sort that
        // names no width (kk:t823-mint-no-width (9)); a text that declares it `total` is
        // outside both, and withheld. Whether it declares one value is the declaration's
        // existence bases (`super::declared_existence`), a strict run stopping at t397's point
        // where it rests on `functional{}()` alone.
        Some(MIntWidth::NoWidth) => {
            if !super::declared_existence(&arguments[0])? {
                return super::mint::undescribed_rest(&arguments[0]);
            }
            return Ok(no_width("size(L)"));
        }
        Some(MIntWidth::Bits(0)) => {
            return Ok(width_zero("size(L) at width 0", super::declared_total()));
        }
        Some(MIntWidth::Bits(width)) => Some(width),
        Some(MIntWidth::Unrepresentable) => None,
    };
    let TermKind::List {
        heads, rest: None, ..
    } = arguments[0].kind()
    else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let size = BigUint::from(heads.len());
    if width.is_some_and(|width| size.bits() > width) {
        // Beyond the bound of the width the result sort's name writes: the outcome rests on
        // that reading of kk:t800-mint-kore-width as well as on list-mint-variants-off-range's,
        // and both are recorded, or stopped at, together.
        let point = OpenPoint::LIST_MINT_VARIANTS_OFF_RANGE;
        let reading = open_point::chosen_reading(point, false);
        let width_point = OpenPoint::MINT_KORE_WIDTH;
        let width_reading = open_point::chosen_reading(width_point, false);
        return super::at_open_points(
            point,
            &[(point, reading), (width_point, width_reading)],
            &arguments[0],
            || {
                if width_reading? != BY_NAME.reading {
                    // krust reads no width but the one the name writes.
                    return None;
                }
                match reading? {
                    open_point::NO_VALUE => {
                        Some(Stated::Answer(BuiltinResult::Bottom(Undefinedness::Stated)))
                    }
                    // `unsigned-index` states nothing at a size.
                    open_point::UNSIGNED_INDEX => Some(Stated::Nothing),
                    _ => None,
                }
            },
        );
    }
    // The width is the result sort's, which no literal reaches.
    by_name(&arguments[0], BuiltinResult::Value(word_term(sort, &size)))
}

/// `updateList(dest, index, src)`: `dest` cut before `index` and after the `m` items `src`
/// replaces, and the three trees joined, `O(log n)` nodes whatever `m` is: `src`'s tree is
/// shared, not copied.
fn update_all(arguments: &[Term], result: ResultCollection<'_>) -> HookResult<BuiltinResult> {
    expect_arity("LIST.updateAll", arguments, 3)?;
    let [original, index, updates] = arguments else {
        unreachable!()
    };
    let (
        TermKind::List {
            definition,
            heads: original,
            rest: None,
        },
        TermKind::List {
            definition: update_definition,
            heads: updates,
            rest: None,
        },
    ) = (original.kind(), updates.kind())
    else {
        return Ok(BuiltinResult::NotApplicable);
    };
    if definition != update_definition {
        return Ok(BuiltinResult::NotApplicable);
    }
    let Some(index) = read_int(index) else {
        expect_sort("LIST.updateAll", index, &Sort::builtin(BuiltinSort::Int))?;
        return Ok(BuiltinResult::NotApplicable);
    };
    if result.list(Some(definition)).is_none() {
        return Ok(BuiltinResult::NotApplicable);
    }
    let (size, replaced) = (original.len(), updates.len());
    let from = &definition.element_sort;
    // `dest` with the `replaced` items from position `start` replaced by `src`'s.
    let spliced = |start: usize| -> Option<Term> {
        let into = result.list(Some(definition))?;
        let (original, updates) = (into.items(original, from)?, into.items(updates, from)?);
        let (before, rest) = original.split_at(start);
        let (_, after) = rest.split_at(replaced);
        into.build_items(before.join(&updates).join(&after), None)
    };
    // Past the end, "Having `index + N > K` yields an exception", which states neither a value
    // nor its absence (kk:t356-list-off-range (2), band (2)). At a negative index "the `N`
    // elements starting at `index`" are elements of `dest` only under a from-end count, which
    // the sentence does not state: at `-K <= index` with `index + N <= 0` it is read either way
    // (band (4)), and elsewhere the index is off the list under either count (band (3)). Each is
    // list-off-range; the from-end count (`from-back-update`) gives the update from
    // `K + index` in band (4), and states nothing in bands (2) and (3).
    let off_the_list = || {
        off_range(&arguments[1], |reading| {
            read_off_range(reading, || match from_end_start(size, &index, replaced) {
                Some(start) => {
                    spliced(start).map(|value| Stated::Answer(BuiltinResult::Value(value)))
                }
                None => Some(Stated::Nothing),
            })
        })
    };
    let Some(start) = index.to_usize() else {
        return off_the_list();
    };
    match start.checked_add(replaced) {
        Some(end) if end <= size => Ok(spliced(start).into()),
        _ => off_the_list(),
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use super::*;
    use crate::term::{CollectionMetadata, CollectionSymbols, ListDefinition, Variable};

    fn definition() -> Arc<ListDefinition> {
        Arc::new(ListDefinition {
            symbols: CollectionSymbols {
                unit: "unit".into(),
                element: "element".into(),
                concat: "concat".into(),
            },
            element_sort: Sort::simple("SortItem"),
            list_sort: "SortItems".into(),
            set_kind: crate::term::SetSortKind::Library,
        })
    }

    fn items() -> CollectionMetadata {
        CollectionMetadata::List(definition())
    }

    fn into(collection: &CollectionMetadata) -> ResultCollection<'_> {
        ResultCollection::declared(Some(collection), None)
    }

    fn item(value: &str) -> Term {
        Term::raw_domain_value(Sort::simple("SortItem"), value)
    }

    fn integer(value: i64) -> Term {
        int_term(BigInt::from(value))
    }

    /// `get` and `size` of a one-item list of a `LIST.List` sort of kind `Other` (a text's own
    /// List sort whose element is not at `KItem`, or a List cell collection's; its element's F1
    /// written, so the list's own value rests on no reading), against the library's sort, the
    /// one difference. K's text does not state the LIST hooks there (kk:t207-hook-result-sort
    /// (6), (7)): the library operation's answer is `hook-carries`', which a default-mode run
    /// takes and records and at which a strict run stops. Building the list
    /// (`LIST.element`) writes the collection term and reads nothing at either sort.
    #[test]
    fn hooks_over_a_list_of_kind_other_rest_on_hook_carries() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{HOOK_CARRIES, OpenPoint, ReadingMode, parameter_reading};
        let carries = parameter_reading!(OpenPoint::HOOK_AT_DECLARED_SORT, HOOK_CARRIES);
        let other = Arc::new(ListDefinition {
            set_kind: crate::term::SetSortKind::Other {
                element_value_written: true,
            },
            ..(*definition()).clone()
        });
        for (definition, carried) in [(other, true), (definition(), false)] {
            let list = Term::list(definition.clone(), vec![item("a")], None);
            let lists = CollectionMetadata::List(definition.clone());
            let get = || {
                evaluate(
                    "LIST.get",
                    &[list.clone(), integer(0)],
                    None,
                    into(&items()),
                    None,
                )
            };
            let size = || {
                evaluate(
                    "LIST.size",
                    std::slice::from_ref(&list),
                    None,
                    into(&items()),
                    None,
                )
            };
            for (name, evaluation, answer) in [
                ("get", &get as &dyn Fn() -> _, item("a")),
                ("size", &size, integer(1)),
            ] {
                let answer = BuiltinResult::Value(answer);
                let recorded = if carried { vec![carries] } else { vec![] };
                assert_eq!(
                    in_mode(ReadingMode::Default, evaluation),
                    Ok((answer.clone(), recorded)),
                    "{name}, default: {definition:?}"
                );
                let strict = if carried {
                    Err(OpenPoint::HOOK_AT_DECLARED_SORT)
                } else {
                    Ok((answer, vec![]))
                };
                assert_eq!(
                    in_mode(ReadingMode::Strict, evaluation),
                    strict,
                    "{name}, strict: {definition:?}"
                );
            }
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                assert_eq!(
                    in_mode(mode, || evaluate(
                        "LIST.element",
                        &[item("a")],
                        None,
                        into(&lists),
                        None
                    )),
                    Ok((BuiltinResult::Value(list.clone()), vec![])),
                    "element, {mode:?}: {definition:?}"
                );
            }
        }
    }

    #[test]
    fn fu17_list_membership_separates_symbolic_elements() {
        let int = Sort::simple("SortInt");
        let element_sort = Sort::simple("SortItem");
        // The constructors' one value is stated (form F1), as a kompiled text states it, so that
        // reading two of their terms as one element rests on no reading of kk:t400.
        let application = |name, variable| {
            let mut symbol = crate::term::Symbol::constructor(name, vec![int], element_sort);
            symbol.attributes =
                symbol
                    .attributes
                    .with_stated_facts(crate::term::StatedSymbolFacts::new(
                        true,
                        false,
                        Default::default(),
                    ));
            Term::application(
                Arc::new(symbol),
                Vec::new(),
                vec![Term::variable(Variable::new(variable, int))],
            )
        };
        let a = application("a", "A");
        let b = application("b", "B");
        let collection = Term::list(definition(), vec![a.clone()], None);
        assert_eq!(
            super::super::evaluate_hook("LIST.in", &[b.clone(), collection.clone()])
                .unwrap()
                .unwrap(),
            BuiltinResult::Value(bool_term(false))
        );
        assert_eq!(
            super::super::evaluate_hook("LIST.in", &[a.clone(), collection.clone()])
                .unwrap()
                .unwrap(),
            BuiltinResult::Value(bool_term(true))
        );
        let open = Term::list(
            definition(),
            vec![a.clone()],
            Some((
                Term::variable(Variable::new("REST", Sort::simple("SortItems"))),
                Vec::new(),
            )),
        );
        assert_eq!(
            super::super::evaluate_hook("LIST.in", &[b, open])
                .unwrap()
                .unwrap(),
            BuiltinResult::NotApplicable,
        );
        let variable = Term::variable(Variable::new("C", element_sort));
        assert_eq!(
            super::super::evaluate_hook("LIST.in", &[variable, collection])
                .unwrap()
                .unwrap(),
            BuiltinResult::NotApplicable
        );
    }

    #[test]
    fn get_indexes_complete_lists_from_both_ends() {
        let list = Term::list(definition(), vec![item("a"), item("b"), item("c")], None);

        assert_eq!(
            get(&[list.clone(), integer(1)]),
            Ok(BuiltinResult::Value(item("b")))
        );
        assert_eq!(
            get(&[list.clone(), integer(-1)]),
            Ok(BuiltinResult::Value(item("c")))
        );
        assert_eq!(
            get(&[list, integer(-3)]),
            Ok(BuiltinResult::Value(item("a")))
        );
    }

    #[test]
    fn get_uses_only_the_known_ends_of_an_opaque_list() {
        let middle = Term::variable(Variable::new("REST", Sort::simple("SortItems")));
        let list = Term::list(
            definition(),
            vec![item("a")],
            Some((middle, vec![item("b"), item("c")])),
        );

        assert_eq!(
            get(&[list.clone(), integer(0)]),
            Ok(BuiltinResult::Value(item("a")))
        );
        assert_eq!(
            get(&[list.clone(), integer(1)]),
            Ok(BuiltinResult::NotApplicable)
        );
        assert_eq!(
            get(&[list.clone(), integer(-1)]),
            Ok(BuiltinResult::Value(item("c")))
        );
        assert_eq!(get(&[list, integer(-3)]), Ok(BuiltinResult::NotApplicable));
    }

    #[test]
    fn range_preserves_an_opaque_middle_when_the_drops_are_known() {
        let middle = Term::variable(Variable::new("REST", Sort::simple("SortItems")));
        let list = Term::list(
            definition(),
            vec![item("a"), item("b")],
            Some((middle.clone(), vec![item("c"), item("d")])),
        );
        let expected = Term::list(
            definition(),
            vec![item("b")],
            Some((middle, vec![item("c")])),
        );

        assert_eq!(
            range(&[list, integer(1), integer(1)], into(&items())),
            Ok(BuiltinResult::Value(expected))
        );
    }

    /// Every instance of an open list holds its known elements, heads and tails alike, so an
    /// element syntactically equal to one is a member; none is ever known not to be one, since
    /// the opaque middle may hold any element.
    #[test]
    fn membership_in_an_open_list_holds_on_a_known_element_and_is_never_false() {
        let middle = Term::variable(Variable::new("REST", Sort::simple("SortItems")));
        let list = Term::list(
            definition(),
            vec![item("a")],
            Some((middle, vec![item("c")])),
        );

        assert_eq!(
            contains(&[item("a"), list.clone()], None),
            Ok(Some(bool_term(true)))
        );
        assert_eq!(
            contains(&[item("c"), list.clone()], None),
            Ok(Some(bool_term(true)))
        );
        assert_eq!(contains(&[item("b"), list], None), Ok(None));
    }

    #[test]
    fn membership_is_false_only_for_a_fully_known_constructor_list() {
        let concrete = Term::list(definition(), vec![item("a")], None);
        let unknown = Term::variable(Variable::new("X", Sort::simple("SortItem")));

        assert_eq!(
            contains(&[item("b"), concrete.clone()], None),
            Ok(Some(bool_term(false)))
        );
        assert_eq!(contains(&[unknown, concrete], None), Ok(None));
    }

    /// `makeList` builds its result in the list sort the applied symbol declares, and a symbol
    /// whose result sort is no list sort gets no value from it.
    #[test]
    fn make_builds_the_declared_result_list() {
        let BuiltinResult::Value(made) = make(&[integer(2), item("x")], into(&items())).unwrap()
        else {
            panic!("LIST.make should evaluate")
        };
        assert_eq!(
            made,
            Term::list(definition(), vec![item("x"), item("x")], None)
        );
        for result in [
            ResultCollection::declared(None, None),
            ResultCollection::undeclared(None),
        ] {
            assert_eq!(
                make(&[integer(2), item("x")], result),
                Ok(BuiltinResult::NotApplicable)
            );
        }
    }

    #[test]
    fn concat_update_and_size_cover_the_remaining_list_operations() {
        let definition = definition();
        let left = Term::list(definition.clone(), vec![item("a")], None);
        let right = Term::list(definition.clone(), vec![item("b"), item("c")], None);
        let joined = Term::list(
            definition.clone(),
            vec![item("a"), item("b"), item("c")],
            None,
        );
        let changed = Term::list(definition, vec![item("a"), item("x"), item("c")], None);

        assert_eq!(
            concat(&[left, right], into(&items())),
            Ok(Some(joined.clone()))
        );
        assert_eq!(
            update(&[joined.clone(), integer(1), item("x")], into(&items())),
            Ok(BuiltinResult::Value(changed))
        );
        assert_eq!(size(&[joined]), Ok(Some(integer(3))));
    }

    /// The LIST hooks that cut, join or replace a long list edit its trees: each computes the
    /// own summaries of at most the items of the leaves its edits copy, a leaf and a neighbour
    /// at each cut, junction or replaced position, not one per item of the list, and the result
    /// is the list of the items it should hold.
    #[test]
    fn hooks_that_cut_join_or_replace_a_long_list_summarize_only_the_leaves_they_edit() {
        const ITEMS: usize = 4096;
        let leaf = crate::term::chunked::DEFAULT_BRANCHING;
        let numbers = |values: &[usize]| -> Vec<Term> {
            values
                .iter()
                .map(|value| item(&value.to_string()))
                .collect()
        };
        let closed = |items: Vec<Term>| Term::list(definition(), items, None);
        let all = (0..ITEMS).collect::<Vec<_>>();
        let base = closed(numbers(&all));
        let middle = Term::variable(Variable::new("REST", Sort::simple("SortItems")));
        let open = Term::list(
            definition(),
            numbers(&all),
            Some((middle.clone(), numbers(&all))),
        );
        let edited = |at: usize, with: &[usize]| {
            let mut items = all.clone();
            items.splice(at..at + with.len(), with.iter().copied());
            numbers(&items)
        };
        let appended = numbers(&all.iter().copied().chain([ITEMS]).collect::<Vec<_>>());
        let prepended = numbers(
            &[ITEMS]
                .into_iter()
                .chain(all.iter().copied())
                .collect::<Vec<_>>(),
        );
        let cases: Vec<(&str, Vec<Term>, usize, Term)> = vec![
            (
                "LIST.concat",
                vec![base.clone(), closed(numbers(&[ITEMS]))],
                1,
                closed(appended),
            ),
            (
                "LIST.concat",
                vec![closed(numbers(&[ITEMS])), base.clone()],
                1,
                closed(prepended),
            ),
            (
                "LIST.concat",
                vec![base.clone(), base.clone()],
                1,
                closed(numbers(
                    &all.iter().chain(&all).copied().collect::<Vec<_>>(),
                )),
            ),
            (
                "LIST.range",
                vec![base.clone(), integer(1000), integer(1000)],
                2,
                closed(numbers(&all[1000..ITEMS - 1000])),
            ),
            (
                "LIST.range",
                vec![open.clone(), integer(1000), integer(1000)],
                2,
                Term::list(
                    definition(),
                    numbers(&all[1000..]),
                    Some((middle, numbers(&all[..ITEMS - 1000]))),
                ),
            ),
            (
                "LIST.update",
                vec![base.clone(), integer(2000), item("x")],
                1,
                {
                    let mut items = numbers(&all);
                    items[2000] = item("x");
                    closed(items)
                },
            ),
            (
                "LIST.updateAll",
                vec![base.clone(), integer(1000), closed(numbers(&[7, 8, 9]))],
                4,
                closed(edited(1000, &[7, 8, 9])),
            ),
            (
                "LIST.updateAll",
                vec![base.clone(), integer(1000), base_part(&base, 3000)],
                4,
                closed(edited(1000, &all[..3000])),
            ),
        ];
        for (name, arguments, edits, expected) in cases {
            let mut result = None;
            let summaries = crate::term::items::element_summaries_during(|| {
                result = Some(evaluate(name, &arguments, None, into(&items()), None));
            });
            let result = match result {
                Some(Ok(BuiltinResult::Value(result))) => result,
                other => panic!("{name}: {other:?}"),
            };
            assert_eq!(result, expected, "{name}");
            assert!(
                summaries <= edits * 2 * leaf,
                "{name}: {summaries} item summaries for {edits} edits of leaves of at most {leaf}"
            );
        }
    }

    /// The first `items` items of `list`, a closed list, as a list sharing its nodes.
    fn base_part(list: &Term, items: usize) -> Term {
        let TermKind::List {
            heads, rest: None, ..
        } = list.kind()
        else {
            panic!("a closed list: {list:?}");
        };
        Term::list_of_items(definition(), heads.split_at(items).0, None)
    }

    #[test]
    fn concat_is_indeterminate_with_two_opaque_middles() {
        let definition = definition();
        let left_rest = Term::variable(Variable::new("LEFT", Sort::simple("SortItems")));
        let right_rest = Term::variable(Variable::new("RIGHT", Sort::simple("SortItems")));
        let left = Term::list(
            definition.clone(),
            vec![item("a")],
            Some((left_rest, vec![item("b")])),
        );
        let right = Term::list(
            definition,
            vec![item("c")],
            Some((right_rest, vec![item("d")])),
        );

        assert_eq!(concat(&[left, right], into(&items())), Ok(None));
    }

    /// The machine-integer literal `text` of width `width`.
    fn word(width: u32, text: &str) -> Term {
        Term::raw_domain_value(mint_sort(width), text)
    }

    fn mint_sort(width: u32) -> Sort {
        Sort::application(
            k_rust_kore::names::MINT_SORT,
            vec![Sort::simple(format!("Sort{width}"))],
        )
    }

    fn closed(values: &[&str]) -> Term {
        Term::list(
            definition(),
            values.iter().map(|value| item(value)).collect(),
            None,
        )
    }

    /// `size(L)` at a sort that names no width (`MInt{SortFoo}`) asks the declaration's
    /// existence bases (`super::super::declared_existence`): where the one value rests on
    /// `functional{}()` alone (kk:t397-functional-attribute-alone), a strict run not granted
    /// `functional-axiom` stops at t397's point and asks nothing of kk:t468-rand-uuid-results,
    /// whose point is reached only under t397's other readings. The contrast differs in the
    /// cause alone: declared a function and not total (`domains.md`:1040), the run stops at
    /// t468's point (kk:t405-hook-attribute (14), kk:t823-mint-no-width (9)). At `MInt{Sort8}`
    /// the size 3 is a value resting on kk:t800-mint-kore-width's `by-name`, the answer whatever
    /// the declaration: the run stops there and asks nothing of t397, so the first point its
    /// scope stops at is mint-kore-width's too (the width alone differs; a8, 2026-12-03: open
    /// exactly what the answer rests on).
    #[test]
    fn size_at_no_width_stops_at_the_point_its_existence_rests_on() {
        use crate::builtin::{Application, BuiltinError, Totality};
        use crate::open_point::{ReadingMode, ReadingScope};
        use crate::stop::Unwind;
        let stopped_at = |width: &str, total: Totality| {
            let sort = Sort::application(k_rust_kore::names::MINT_SORT, vec![Sort::simple(width)]);
            let arguments = [closed(&["a", "b", "c"])];
            let scope = ReadingScope::enter(ReadingMode::Strict);
            let result = {
                let _application = Application::enter(total, &arguments);
                size_mint(&arguments, Some(&sort))
            };
            let stopped = match result {
                Err(Unwind::Fail(error)) => match *error {
                    BuiltinError::OpenPoint { points, .. } => points.single(),
                    other => panic!("{other:?}"),
                },
                other => panic!("{other:?}"),
            };
            let opened = scope.opened().and_then(|points| points.single());
            assert_eq!(opened, stopped, "{width}, {total:?}");
            stopped
        };
        let rests = Totality::RestsOnFunctionalAttribute;
        assert_eq!(
            stopped_at("SortFoo", rests),
            Some(OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING)
        );
        assert_eq!(
            stopped_at("SortFoo", Totality::Stated(false)),
            Some(OpenPoint::RANDOM_AND_UUID_RESULTS)
        );
        assert_eq!(stopped_at("Sort8", rests), Some(OpenPoint::MINT_KORE_WIDTH));
        // A default-mode run at `MInt{Sort8}` records `by-name` alone, the one reading the
        // value rests on, and not t397's `functional-axiom`.
        let sort = Sort::application(k_rust_kore::names::MINT_SORT, vec![Sort::simple("Sort8")]);
        let arguments = [closed(&["a", "b", "c"])];
        let (result, readings) =
            crate::builtin::open_point_scopes::in_mode(ReadingMode::Default, || {
                let _application = Application::enter(rests, &arguments);
                size_mint(&arguments, Some(&sort))
            })
            .expect("a default-mode run takes by-name");
        assert!(matches!(result, BuiltinResult::Value(_)), "{result:?}");
        assert_eq!(readings, vec![BY_NAME]);
    }

    /// `evaluation` in a strict scope: a value no reading is taken for.
    fn assert_determined(expected: &Term, evaluation: impl Fn() -> HookResult<BuiltinResult>) {
        use crate::open_point::{ReadingMode, ReadingScope};
        let scope = ReadingScope::enter(ReadingMode::Strict);
        assert_eq!(evaluation(), Ok(BuiltinResult::Value(expected.clone())));
        assert_eq!(scope.readings(), []);
        assert_eq!(scope.opened(), None);
    }

    /// kk:t456-list-mint-variants-off-range's stated values, at `L = a b c`: `L[m]` at the
    /// unsigned value of `m` whatever its top bit (`L[1p8] = b`, and `L[2p2] = c`, `2p2` signed
    /// -2), `L[m <- v]` at a top bit of 0 in the list (`L[1p8 <- x] = a x c`), and `size(L)` at
    /// `MInt{W}` within `2^W - 1` (`3p8`, and `3p2` at the bound of width 2). Each is determined:
    /// a strict run takes no reading. On an open list an offset past its known heads is left
    /// unevaluated, as is a size.
    #[test]
    fn mint_variants_read_the_unsigned_index_and_size() {
        let list = closed(&["a", "b", "c"]);
        assert_determined(&item("b"), || get_mint(&[list.clone(), word(8, "1p8")]));
        assert_determined(&item("c"), || get_mint(&[list.clone(), word(2, "2p2")]));
        assert_determined(&closed(&["a", "x", "c"]), || {
            update_mint(&[list.clone(), word(8, "1p8"), item("x")], into(&items()))
        });
        // A size's width is its result sort's, which no literal reaches: the value rests on
        // mint-kore-width's `by-name` (kk:t800-mint-kore-width (5)), which a default-mode run
        // records and a strict run stops at.
        for (width, size) in [(8, "3p8"), (2, "3p2")] {
            crate::builtin::open_point_scopes::assert_reads(
                OpenPoint::MINT_KORE_WIDTH,
                "by-name",
                &BuiltinResult::Value(word(width, size)),
                || size_mint(std::slice::from_ref(&list), Some(&mint_sort(width))),
            );
        }
        let open = Term::list(
            definition(),
            vec![item("a")],
            Some((
                Term::variable(Variable::new("M", Sort::simple("SortItems"))),
                vec![item("z")],
            )),
        );
        assert_eq!(
            get_mint(&[open.clone(), word(8, "1p8")]),
            Ok(BuiltinResult::NotApplicable)
        );
        assert_eq!(
            update_mint(&[open.clone(), word(8, "1p8"), item("x")], into(&items())),
            Ok(BuiltinResult::NotApplicable)
        );
        assert_eq!(
            size_mint(&[open], Some(&mint_sort(8))),
            Ok(BuiltinResult::NotApplicable)
        );
    }

    /// kk:t456-list-mint-variants-off-range's open points, each the point
    /// list-mint-variants-off-range: a strict run stops there, and a default-mode run takes the
    /// policy `unsigned-index-else-none`'s pick and records it. At `L = a b c`: `unsigned-index`
    /// at an update whose top-bit-1 index lies in the list, `L[2p2 <- x] = a b x`; `no-value` off
    /// the list (`L[3p8]`, `L[255p8]`, `.List[0p8]`, `L[3p8 <- x]`, and `L[3p2 <- x]`, whose top
    /// bit is 1 too) and at a size beyond the width's bound (`size(a b c d)` at `MInt{2}`).
    #[test]
    fn mint_variants_off_their_prose_are_the_point_list_mint_variants_off_range() {
        use crate::builtin::open_point_scopes::assert_reads;
        use open_point::{NO_VALUE, UNSIGNED_INDEX};
        let point = OpenPoint::LIST_MINT_VARIANTS_OFF_RANGE;
        let list = closed(&["a", "b", "c"]);
        assert_reads(
            point,
            UNSIGNED_INDEX,
            &BuiltinResult::Value(closed(&["a", "b", "x"])),
            || update_mint(&[list.clone(), word(2, "2p2"), item("x")], into(&items())),
        );
        let none = BuiltinResult::Bottom(Undefinedness::Stated);
        for (index, list) in [
            (word(8, "3p8"), list.clone()),
            (word(8, "255p8"), list.clone()),
            (word(8, "0p8"), closed(&[])),
        ] {
            assert_reads(point, NO_VALUE, &none, || {
                get_mint(&[list.clone(), index.clone()])
            });
        }
        for index in [word(8, "3p8"), word(2, "3p2")] {
            assert_reads(point, NO_VALUE, &none, || {
                update_mint(&[list.clone(), index.clone(), item("x")], into(&items()))
            });
        }
        // A size beyond the bound rests on the width as well, the one the result sort's name
        // writes (mint-kore-width's `by-name`): a default-mode run records both readings, and a
        // strict run stops at list-mint-variants-off-range.
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{ParameterReading, ReadingMode};
        let four = closed(&["a", "b", "c", "d"]);
        let size = || size_mint(std::slice::from_ref(&four), Some(&mint_sort(2)));
        assert_eq!(in_mode(ReadingMode::Strict, size), Err(point));
        let (result, readings) = in_mode(ReadingMode::Default, size).expect("a default-mode run");
        assert_eq!(result, none);
        assert_eq!(readings.len(), 2, "{readings:?}");
        assert!(
            readings.contains(&ParameterReading::of(point, NO_VALUE)),
            "{readings:?}"
        );
        assert!(readings.contains(&super::BY_NAME), "{readings:?}");
    }

    /// A width of 0 is refused under the ticket MINTLIST-WIDTH-ZERO, at an index (`L[0p0]`,
    /// `L[0p0 <- x]`) and at `size(L)`'s sort: no entry rules it (kk:t800-mint-kore-width (8)).
    /// The three are not declared `total`, so the application is left unevaluated, its
    /// definedness unknown.
    #[test]
    fn mint_variants_refuse_width_zero() {
        let list = closed(&["a"]);
        let refused = |result: HookResult<BuiltinResult>| {
            matches!(
                &result,
                Ok(BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                    defined: false,
                    detail,
                    point: None,
                    ..
                })) if detail.contains("MINTLIST-WIDTH-ZERO")
            )
        };
        assert!(refused(get_mint(&[list.clone(), word(0, "0p0")])));
        assert!(refused(update_mint(
            &[list.clone(), word(0, "0p0"), item("x")],
            into(&items())
        )));
        assert!(refused(size_mint(&[list], Some(&mint_sort(0)))));
    }

    /// `L[I]` past the end and `makeList` of a negative length are `\bottom` in every model;
    /// `L[I <- V]`, `updateList` and `range` out of range are outside the inputs their
    /// descriptions cover, where the evaluator's `\bottom` is one model's (GAP K2).
    #[test]
    fn partial_list_hooks_answer_list_off_range_off_their_range() {
        let definition = definition();
        let list = Term::list(definition.clone(), vec![item("a"), item("b")], None);
        let replacement = Term::list(definition, vec![item("x"), item("y")], None);
        let off_range: [Box<dyn Fn() -> HookResult<BuiltinResult>>; 5] = [
            Box::new(|| get(&[list.clone(), integer(2)])),
            Box::new(|| update(&[list.clone(), integer(-1), item("x")], into(&items()))),
            Box::new(|| {
                update_all(
                    &[list.clone(), integer(1), replacement.clone()],
                    into(&items()),
                )
            }),
            Box::new(|| range(&[list.clone(), integer(2), integer(1)], into(&items()))),
            Box::new(|| make(&[integer(-1), item("x")], into(&items()))),
        ];
        for (index, evaluation) in off_range.iter().enumerate() {
            assert_answers_off_range(index, evaluation);
        }
    }

    /// `evaluation`, at a list-off-range point, in each scope: the registry's default, `no-value`,
    /// in a default-mode run, which records it; a stop at the point in a strict one; the
    /// application left unevaluated, its definedness unknown, outside every run.
    fn assert_answers_off_range(index: usize, evaluation: &dyn Fn() -> HookResult<BuiltinResult>) {
        use crate::open_point::{ReadingMode, ReadingScope};
        {
            let scope = ReadingScope::enter(ReadingMode::Default);
            assert_eq!(
                evaluation(),
                Ok(BuiltinResult::Bottom(Undefinedness::Stated)),
                "{index}"
            );
            assert_eq!(
                scope.readings(),
                [crate::open_point::parameter_reading!(
                    crate::open_point::OpenPoint::LIST_OFF_RANGE,
                    "no-value"
                )],
                "{index}"
            );
        }
        {
            let scope = ReadingScope::enter(ReadingMode::Strict);
            assert!(
                matches!(
                    evaluation(),
                    Err(crate::stop::Unwind::Fail(failure))
                        if matches!(*failure, super::super::BuiltinError::OpenPoint { points, .. }
                            if points == OpenPoint::LIST_OFF_RANGE)
                ),
                "{index}"
            );
            assert_eq!(
                scope.opened(),
                Some(OpenPoint::LIST_OFF_RANGE.into()),
                "{index}"
            );
            assert_eq!(scope.readings(), [], "{index}");
        }
        assert!(
            matches!(
                evaluation(),
                Ok(BuiltinResult::Unsupported(
                    UnsupportedHookReason::Unspecified { defined: false, .. }
                ))
            ),
            "{index}"
        );
    }

    thread_local! {
        /// The reading `off_range` answers with in place of the registry's (which it still
        /// records): a test of what another reading than the default gives.
        pub(super) static ANSWERING: std::cell::Cell<Option<&'static str>> =
            const { std::cell::Cell::new(None) };
    }

    /// `evaluation` answering with `reading` at a list-off-range point, in a default-mode run.
    fn answering(
        reading: &'static str,
        evaluation: impl FnOnce() -> HookResult<BuiltinResult>,
    ) -> HookResult<BuiltinResult> {
        let _scope =
            crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
        ANSWERING.set(Some(reading));
        let result = evaluation();
        ANSWERING.set(None);
        result
    }

    /// kk:t356-list-off-range at `L = ListItem(1) ListItem(2)`: under `from-back-update` the
    /// updates at a negative index in band (4) (`-size <= index`, `index + n <= 0`) count from
    /// the end, `updateList(L, -1, ListItem(8)) = ListItem(1) ListItem(8)` and
    /// `L[-1 <- 9] = ListItem(1) ListItem(9)`; band (3) (`updateList(L, -1, ListItem(8)
    /// ListItem(9))`, `L[-3 <- 9]`), band (2) and the other operations off range state nothing,
    /// so the application stays unevaluated; under `no-value` each has no value.
    #[test]
    fn each_reading_of_list_off_range_gives_its_own_answer() {
        let definition = definition();
        let list = |items: &[&str]| {
            Term::list(
                definition.clone(),
                items.iter().map(|value| item(value)).collect(),
                None,
            )
        };
        let pair = list(&["1", "2"]);
        let unevaluated = |result: HookResult<BuiltinResult>| {
            matches!(
                result,
                Ok(BuiltinResult::Unsupported(
                    UnsupportedHookReason::Unspecified { defined: false, .. }
                ))
            )
        };
        let from_back = open_point::FROM_BACK_UPDATE;
        assert_eq!(
            answering(from_back, || update_all(
                &[pair.clone(), integer(-1), list(&["8"])],
                into(&items())
            )),
            Ok(BuiltinResult::Value(list(&["1", "8"])))
        );
        assert_eq!(
            answering(from_back, || update_all(
                &[pair.clone(), integer(-2), list(&["8", "9"])],
                into(&items())
            )),
            Ok(BuiltinResult::Value(list(&["8", "9"])))
        );
        assert_eq!(
            answering(from_back, || update(
                &[pair.clone(), integer(-1), item("9")],
                into(&items())
            )),
            Ok(BuiltinResult::Value(list(&["1", "9"])))
        );
        assert_eq!(
            answering(from_back, || update(
                &[pair.clone(), integer(-2), item("9")],
                into(&items())
            )),
            Ok(BuiltinResult::Value(list(&["9", "2"])))
        );
        // Band (3), band (2) and the points with no index-taking update.
        for evaluation in [
            Box::new(|| {
                update_all(
                    &[pair.clone(), integer(-1), list(&["8", "9"])],
                    into(&items()),
                )
            }) as Box<dyn Fn() -> HookResult<BuiltinResult>>,
            Box::new(|| update(&[pair.clone(), integer(-3), item("9")], into(&items()))),
            Box::new(|| update(&[pair.clone(), integer(2), item("9")], into(&items()))),
            Box::new(|| {
                update_all(
                    &[pair.clone(), integer(1), list(&["8", "9"])],
                    into(&items()),
                )
            }),
            Box::new(|| get(&[pair.clone(), integer(-3)])),
            Box::new(|| range(&[pair.clone(), integer(1), integer(2)], into(&items()))),
            Box::new(|| make(&[integer(-1), item("0")], into(&items()))),
        ] {
            assert!(unevaluated(answering(from_back, &evaluation)));
            assert_eq!(
                answering(open_point::NO_VALUE, &evaluation),
                Ok(BuiltinResult::Bottom(Undefinedness::Stated))
            );
        }
        // An open list's known tails hold a from-end position of every instance.
        let middle = Term::variable(Variable::new("REST", Sort::simple("SortItems")));
        let open = |tails: &[&str]| {
            Term::list(
                definition.clone(),
                vec![item("a")],
                Some((
                    middle.clone(),
                    tails.iter().map(|value| item(value)).collect(),
                )),
            )
        };
        assert_eq!(
            answering(from_back, || update(
                &[open(&["1", "2"]), integer(-1), item("9")],
                into(&items())
            )),
            Ok(BuiltinResult::Value(open(&["1", "9"])))
        );
        assert!(unevaluated(answering(from_back, || update(
            &[open(&["1", "2"]), integer(-3), item("9")],
            into(&items())
        ))));
    }

    /// `LIST.get` at index 5 of a one-item list, at a symbol declared `total`, evaluated through
    /// the dispatch (which enters the application's scope with its arguments): over a ground
    /// item the application left unevaluated is defined at every site that leaves it so; over a
    /// residual item, an application of a partial function that nothing evaluates, its
    /// definedness is unknown at each. Application is pointwise: the list, and the `get` of it,
    /// denote nothing wherever the item does, and the declaration, which gives a value at
    /// arguments that have values (kk:t465's `function` and `total`), does not decide whether
    /// it has one. The sites: a default-mode run, whose choice's no value meets the declaration's
    /// one value and is withheld (no reading, no definedness claimed; a8's interim ruling,
    /// 2026-12-05); work that withholds, at that withholding and, answering `from-back-update`
    /// ("of the other points the text states nothing", `Stated::Nothing`) in place of the
    /// choice, at the withholding arm; and an evaluation that reads only the definedness
    /// (`path_facts::suspend`), withheld too. Each case asserts the arm that answered (its
    /// detail). Only the item differs between the case and its contrast. Moved: over the
    /// residual item each was `defined: true`; at LP7FIX the default, excluded and
    /// definedness-read arms became the withholding (`defined: false` over either item).
    #[test]
    fn a_total_list_get_over_a_residual_item_leaves_its_definedness_unknown() {
        use crate::open_point::{FROM_BACK_UPDATE, ReadingMode, ReadingScope};
        let point = OpenPoint::LIST_OFF_RANGE;
        let source = Sort::simple("SortS");
        let mut partial =
            crate::term::Symbol::constructor("partial", vec![source], Sort::simple("SortItem"));
        partial
            .attributes
            .set_symbol_type(crate::term::SymbolType::Function(
                crate::term::FunctionType::Partial,
            ));
        let residual = Term::application(
            Arc::new(partial),
            Vec::new(),
            vec![Term::raw_domain_value(source, "a")],
        );
        assert!(!residual.attributes().ceil_free());
        let at_total = |item: &Term| {
            super::super::evaluate_hook_with_context(
                "LIST.get",
                &[
                    Term::list(definition(), vec![item.clone()], None),
                    integer(5),
                ],
                None,
                ResultCollection::undeclared(None),
                None,
                None,
                None,
                None,
                true,
                &mut None,
            )
        };
        // The arm that answered, by its detail, and the definedness it gives.
        #[derive(Debug, PartialEq)]
        enum Arm {
            Withheld,
            Answered,
        }
        let left = |result: HookResult<BuiltinResult>| match result {
            Ok(BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                defined,
                point: None,
                detail,
                ..
            })) if detail.contains(&format!("the open point {point}"))
                && detail.contains(super::super::NO_VALUE_BESIDE_STATED_ONE_VALUE_TICKET) =>
            {
                Some((Arm::Withheld, defined))
            }
            Ok(BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                defined,
                point: Some(at),
                detail,
                ..
            })) if at == point => {
                let arm = if detail.contains("no reading taken here gives") {
                    Arm::Answered
                } else {
                    panic!("{detail}")
                };
                Some((arm, defined))
            }
            _ => None,
        };
        for (item, defined) in [(item("a"), true), (residual, false)] {
            {
                let scope = ReadingScope::enter(ReadingMode::Default);
                assert_eq!(
                    left(at_total(&item)),
                    Some((Arm::Withheld, false)),
                    "default: {item:?}"
                );
                assert_eq!(scope.readings(), vec![], "default: {item:?}");
            }
            {
                // The registry's choice gives no value, which meets the declaration's one value
                // and is withheld in work that withholds too; answering with `from-back-update`
                // (which states nothing here) in its place reaches the withholding arm itself.
                let withholding = ReadingScope::withholding();
                assert_eq!(
                    left(at_total(&item)),
                    Some((Arm::Withheld, false)),
                    "withheld beside the one value: {item:?}"
                );
                ANSWERING.set(Some(FROM_BACK_UPDATE));
                let withheld = at_total(&item);
                ANSWERING.set(None);
                assert_eq!(
                    left(withheld),
                    Some((Arm::Answered, defined)),
                    "withheld: {item:?}"
                );
                assert_eq!(withholding.opened(), None, "withheld: {item:?}");
            }
            // Reading only the definedness: some reading gives no value, and the declaration
            // excludes none, so the point is answered as at a step that reads the value.
            assert_eq!(
                left(crate::path_facts::suspend(|| at_total(&item))),
                Some((Arm::Withheld, false)),
                "definedness read: {item:?}"
            );
        }
    }

    /// A length the list's tree cannot count is refused, and the refusal names the length and
    /// the count.
    #[test]
    fn make_length_above_usize_is_unsupported() {
        let length = BigInt::from(1_u8) << usize::BITS;
        assert_eq!(
            make(&[int_term(length), item("x")], into(&items())),
            Ok(BuiltinResult::Unsupported(
                UnsupportedHookReason::ResultTooLarge {
                    detail: format!(
                        "a List result of length a {}-bit integer is longer than the {} items a \
                         list counts on this target",
                        usize::BITS + 1,
                        usize::MAX,
                    ),
                }
            ))
        );
    }

    /// Every length a list counts is computed, up to `usize::MAX`, and the result holds that
    /// many copies of the value: its length, its items at both ends, and an edit at a position
    /// far inside it.
    #[test]
    fn make_computes_every_length_a_list_counts() {
        for length in [0, 3, 1 << 40, usize::MAX] {
            let Ok(BuiltinResult::Value(list)) =
                make(&[int_term(length.into()), item("x")], into(&items()))
            else {
                panic!("makeList({length}, x) is computed");
            };
            let TermKind::List {
                heads, rest: None, ..
            } = list.kind()
            else {
                panic!("makeList({length}, x) is a closed list");
            };
            assert_eq!(heads.len(), length);
            if length > 0 {
                assert_eq!(heads.first(), Some(&item("x")));
                assert_eq!(heads.last(), Some(&item("x")));
                let edited = heads.replace_at(length / 2, item("y"));
                assert_eq!(edited.get(length / 2), Some(&item("y")));
                assert_eq!(
                    edited.get(length / 2 - usize::from(length > 1)),
                    Some(&item("x"))
                );
            }
        }
    }

    /// One `makeList` application holds memory that grows with the levels of its tree, not with
    /// its length: measured with the test allocator between `2^12` and `2^24` copies, the peak
    /// grows by less than one handle per leaf the copies would fill if each leaf were its own
    /// node (a tree of one reference per copy grows by at least `B` times that). The tree of
    /// `2^24` copies has three more levels, each a few nodes of at most `B` handles: 5,312 bytes
    /// measured, against 4 MiB for the bound and 128 MiB for one reference per copy.
    #[test]
    fn make_holds_memory_logarithmic_in_its_length() {
        let metadata = items();
        let peak = |length: u64| {
            let arguments = [int_term(length.into()), item("x")];
            let (result, peak) =
                crate::peak_memory::peak_during(|| make(&arguments, into(&metadata)));
            assert!(matches!(result, Ok(BuiltinResult::Value(_))));
            peak
        };
        let (shorter, longer) = (1_u64 << 12, 1_u64 << 24);
        let growth = peak(longer).saturating_sub(peak(shorter));
        let references = (longer - shorter) * size_of::<Term>() as u64;
        let branching = crate::term::chunked::DEFAULT_BRANCHING as u64;
        assert!(
            growth < references / branching,
            "the peak grew by {growth} bytes over {references} bytes of references"
        );
    }

    #[test]
    fn indices_above_usize_are_out_of_range_for_concrete_lists() {
        let definition = definition();
        let list = Term::list(definition.clone(), vec![item("a"), item("b")], None);
        let replacement = Term::list(definition, vec![item("x")], None);
        let index = int_term(BigInt::from(1_u8) << usize::BITS);
        let off_range: [Box<dyn Fn() -> HookResult<BuiltinResult>>; 4] = [
            Box::new(|| get(&[list.clone(), index.clone()])),
            Box::new(|| range(&[list.clone(), index.clone(), integer(0)], into(&items()))),
            Box::new(|| update(&[list.clone(), index.clone(), item("x")], into(&items()))),
            Box::new(|| {
                update_all(
                    &[list.clone(), index.clone(), replacement.clone()],
                    into(&items()),
                )
            }),
        ];
        for (position, evaluation) in off_range.iter().enumerate() {
            assert_answers_off_range(position, evaluation);
        }
    }
}
