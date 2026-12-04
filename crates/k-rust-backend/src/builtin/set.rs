//! Deterministic `SET` hooks: per-call operations on the internal set representation; a
//! responsibility, not an algorithm; no counter of its own, no worklist.
//!
//! Each hook is a few operations of the persistent tree that holds the set's elements (card
//! `backend.term.chunked`), so for a set argument of `n` elements, `s` of them not
//! constructor-like, and `m` elements in the smaller of two set arguments:
//!
//! - `size`: `O(1)`, the root summary's count; `element`, `unit`: `O(1)`.
//! - `in`: one search, `O(log n)`; an element the search does not find is decided absent as a map
//!   key is (`MAP` hooks): `O(s log n)` for a constructor-like element, `O(n)` otherwise. An
//!   element declared at a sort above the element sort that is no injected element is compared
//!   with each element injected into its sort, `O(n)` (`collection_item`).
//! - `concat`: the union of the two trees, `O(m log(n/m + 1))`, a repeated element read from the
//!   union's summary.
//! - `union`, `difference`, `intersection`: one search (and a path copy, or one item of a
//!   bulk-loaded result) per element of the smaller operand, `O(m log n)`; `inclusion`: one search
//!   in the right set per element of the left, `O(m log n)` for `m` left elements.
//! - `set2list`, `list2set`: `O(n)` and `O(n log n)`, the size of the result.
//! - `choice`: the first stored element, one descent of the tree, `O(log n)`.

use super::Undefinedness;
use std::sync::Arc;

use num_bigint::BigInt;

use super::{
    BuiltinResult, HookResult, ResultCollection, UnsupportedHookReason, answer_reading_one_values,
    bool_term,
    collection_item::{self, Operand},
    expect_arity, int_term, values_differ,
};
use crate::{
    matching::SortGraph,
    term::{Items, SetDefinition, Term, TermKind},
};

pub(super) fn evaluate(
    hook: &str,
    arguments: &[Term],
    sorts: Option<&SortGraph>,
    result: ResultCollection<'_>,
) -> HookResult<BuiltinResult> {
    // A hooked application is strict in its arguments, and an internal set that holds an
    // element twice is `\bottom`: set concatenation is nilpotent (`Term::set`). A `ceil_free`
    // set has pairwise distinct elements, so only other sets are asked, and their elements'
    // summary says whether two adjacent ones are equal (`Term::repeated_set_element`).
    if let Some(repeat) = arguments.iter().find(|argument| {
        !argument.attributes().ceil_free() && argument.repeated_set_element().is_some()
    }) {
        // At a sort where the repeat's value is the open point hook-at-declared-sort
        // (`SetSortKind`), the argument is `\bottom` under the reading `hook-carries`, and the
        // application with it; it is answered as every point is (`answered_at_open_point`). A
        // `total` declaration of this hook states a value at every argument that has one, and
        // so excludes nothing about an argument that has none: the point is answered here
        // whatever the declaration (not `at_open_point`), and the repeat, not `ceil_free`,
        // leaves the application's definedness unknown (`builtin::arguments_defined`).
        if let TermKind::Set { definition, .. } = repeat.kind()
            && let Some(point) = definition.set_kind.repeat_open_point()
        {
            let reading = crate::open_point::chosen_reading(point, false);
            // `dedup` gives the argument the set of its elements once each, which krust does
            // not compute here (`None`).
            return super::answered_at_open_point(point, &[(point, reading)], repeat, || {
                (reading? == crate::open_point::HOOK_CARRIES).then_some(super::Stated::Answer(
                    BuiltinResult::Bottom(Undefinedness::Stated),
                ))
            });
        }
        // A repeated element is `\bottom` only where it denotes at most one element
        // (`Term::at_most_one_element_read`: a hookless literal's sentence (b) of
        // kk:t440-hookless-token-dv, a constructor's `one-value` of kk:t400).
        if repeat
            .repeated_set_element()
            .is_some_and(|element| !element.at_most_one_element_read())
        {
            return Ok(BuiltinResult::NotApplicable);
        }
        return Ok(BuiltinResult::Bottom(Undefinedness::Stated));
    }
    // At a sort of kind `Other` a hook's answer rests on the point hook-at-declared-sort
    // (`super::carried_to_declared_sort`), but where the application writes the collection
    // term or is a member order site (`super::undeclared_hook_site`).
    let site = super::undeclared_hook_site(hook, arguments, &result);
    let computed = evaluate_hook(hook, arguments, sorts, result)?;
    match site {
        Some(at) => super::carried_to_declared_sort(at, computed),
        None => Ok(computed),
    }
}

/// [`evaluate`] past the arguments' repeated elements, as the library's operation computes it.
fn evaluate_hook(
    hook: &str,
    arguments: &[Term],
    sorts: Option<&SortGraph>,
    result: ResultCollection<'_>,
) -> HookResult<BuiltinResult> {
    let result = match hook {
        "SET.concat" => return concat(arguments, result),
        "SET.element" => element(arguments, result),
        "SET.unit" => unit(arguments, result),
        "SET.in" => contains(arguments, sorts),
        "SET.difference" => difference(arguments, sorts, result),
        "SET.set2list" => to_list(arguments, result),
        "SET.size" => size(arguments),
        "SET.intersection" => intersection(arguments, sorts, result),
        "SET.union" => union(arguments, result),
        "SET.list2set" => list_to_set(arguments, result),
        "SET.inclusion" => inclusion(arguments, sorts),
        "SET.choice" => return choice(arguments),
        _ => {
            return Ok(BuiltinResult::Unsupported(
                UnsupportedHookReason::NotImplemented,
            ));
        }
    }?;
    Ok(result.into())
}

/// `choice(S)`: some element of `S`, the same element for the same set (`domains.md`), from a
/// `function` that is not `total`.
///
/// The empty set has no element, and K's text states neither a value of `choice(.Set)` nor that
/// there is none (kk:t206-collection-order-choice (4)): the open point
/// collection-order-and-choice, whose default `empty-no-value` gives none
/// (`super::absent_at_open_point`). A set of one element `E` has that element, and every
/// function the declaration admits gives it, whether or not `E` is constructor-like. A set with
/// an opaque rest beside at most one element may be a set of one element under an instance, so
/// the application waits for one.
///
/// A set of two or more elements has two or more elements wherever it is defined (set
/// concatenation is nilpotent), and which of them the hook gives is not a consequence of the
/// definition (kk:t206-collection-order-choice (3)): it is the open point collection-member-order
/// (kk:t451-collection-member-order), where every evaluation leaves the application unevaluated
/// (`super::member_order` in an execution, `super::implementation_chosen` elsewhere), its own
/// value in every model, so nothing rests on the point and nothing stops. The evaluator still
/// gives the element `Set2List` lists first, the first of the set's stored elements
/// (`concrete_set`), which no evaluation takes as the application's value: the classification
/// reads only that there is one. An element that is not constructor-like, or an opaque rest, may
/// put another element first in an instance, so the evaluator waits. The first element is one
/// descent of the tree, `O(log n)`.
fn choice(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("SET.choice", arguments, 1)?;
    let TermKind::Set { elements, rest, .. } = arguments[0].kind() else {
        return Ok(BuiltinResult::NotApplicable);
    };
    Ok(match (elements.len(), rest) {
        (0, None) => {
            // `empty-some-value` states a value it does not name, and no reading states
            // nothing here.
            return super::absent_at_open_point(
                crate::open_point::OpenPoint::COLLECTION_ORDER_AND_CHOICE,
                crate::open_point::EMPTY_NO_VALUE,
                &[],
                &arguments[0],
            );
        }
        (1, None) => BuiltinResult::Value(
            elements
                .get(0)
                .expect("a one-element set's element")
                .clone(),
        ),
        _ => match concrete_set(&arguments[0]).and_then(|(_, elements)| elements.first()) {
            Some(element) => BuiltinResult::Value(element.clone()),
            None => BuiltinResult::NotApplicable,
        },
    })
}

/// `S1 S2`, the disjoint union: `\bottom` when the operands share an element, because set
/// concatenation is nilpotent (`SetItem(X) SetItem(X)` is `\bottom`; the union is `|Set`).
/// Syntactically equal elements are equal values, so a shared one decides the overlap on every
/// instance. Elements that are not syntactically equal stay apart in the result, and the
/// result's definedness (`ceil_term`) carries the condition that they differ.
fn concat(arguments: &[Term], result: ResultCollection<'_>) -> HookResult<BuiltinResult> {
    expect_arity("SET.concat", arguments, 2)?;
    let [left, right] = arguments else {
        unreachable!()
    };
    let (
        TermKind::Set {
            definition: left_definition,
            elements: left_elements,
            rest: left_rest,
        },
        TermKind::Set {
            definition: right_definition,
            elements: right_elements,
            rest: right_rest,
        },
    ) = (left.kind(), right.kind())
    else {
        return Ok(BuiltinResult::NotApplicable);
    };
    if left_definition != right_definition || (left_rest.is_some() && right_rest.is_some()) {
        return Ok(BuiltinResult::NotApplicable);
    }
    let Some(into) = result.set(Some(left_definition)) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    // An element both operands hold makes the concatenation `\bottom`. Each operand holds an
    // element once (`evaluate`) and holds its elements ordered, so in the ordered union of the
    // two the occurrences of an element both hold stand side by side, which the union's summary
    // records (`collision`): the check costs the union, `O(m log(n/m + 1))` nodes for operands
    // of `n` and `m` elements, rather than a pass over both.
    let united = left_elements.union(right_elements);
    let holds_hookless = left_elements.summary().extra.holds_hookless_key()
        && right_elements.summary().extra.holds_hookless_key();
    if united.summary().collision {
        // The least element both hold, adjacent in the union, is shared only where it denotes
        // at most one element (`Term::at_most_one_element_read`, which asks
        // kk:t440-hookless-token-dv's sentence (b) where that element holds a hookless
        // literal). The overlap rests on that one element alone: whether other elements are
        // apart (sentence (a)) decides nothing here.
        if united
            .iter()
            .zip(united.iter().skip(1))
            .find(|(left, right)| left == right)
            .is_some_and(|(shared, _)| !shared.at_most_one_element_read())
        {
            return Ok(BuiltinResult::NotApplicable);
        }
        // At a sort where the overlap's value is the open point hook-at-declared-sort
        // (`SetSortKind`), the concatenation is the set holding the shared element twice, the
        // open term. Under the reading `hook-carries` the hook is the library's operation at
        // this sort too, whose concatenation of sets sharing an element has no value; the point
        // is answered as every point is (`absent_at_open_point`).
        if let Some(point) = left_definition.set_kind.repeat_open_point() {
            // `dedup` gives the union, each element once, which krust does not compute here.
            return super::absent_at_open_point(
                point,
                crate::open_point::HOOK_CARRIES,
                &[],
                &Term::set_of_items(
                    left_definition.clone(),
                    united,
                    left_rest.clone().or_else(|| right_rest.clone()),
                ),
            );
        }
        return Ok(BuiltinResult::Bottom(Undefinedness::Stated));
    }
    // Elements of the two operands that differ only at hookless literals are apart only under
    // kk:t440-hookless-token-dv's sentence (a), on which the union's definedness rests: asked
    // once the union is built, so that a union that does not fit the declared collection rests
    // on no reading.
    let built = into.build_from(
        united,
        &left_definition.element_sort,
        left_rest.clone().or_else(|| right_rest.clone()),
    );
    Ok(super::answer_reading_hookless(built, holds_hookless).into())
}

fn element(arguments: &[Term], result: ResultCollection<'_>) -> HookResult<Option<Term>> {
    expect_arity("SET.element", arguments, 1)?;
    let Some(into) = result.set(None) else {
        return Ok(None);
    };
    let Some(element) = into.element(arguments[0].clone()) else {
        return Ok(None);
    };
    Ok(into.build(vec![element], None))
}

fn unit(arguments: &[Term], result: ResultCollection<'_>) -> HookResult<Option<Term>> {
    expect_arity("SET.unit", arguments, 0)?;
    Ok(result
        .set(None)
        .and_then(|into| into.build(Vec::new(), None)))
}

/// `E in S`, the element `E` read as an element of `S`'s element sort (`collection_item`).
fn contains(arguments: &[Term], sorts: Option<&SortGraph>) -> HookResult<Option<Term>> {
    expect_arity("SET.in", arguments, 2)?;
    let [element, set] = arguments else {
        unreachable!()
    };
    let TermKind::Set {
        definition,
        elements,
        rest,
    } = set.kind()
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
                    elements.iter(),
                ))
            .then(|| bool_term(false)));
        }
        Operand::Unrelated => return Ok(None),
    };
    if place_of(elements, &element).is_ok() {
        // `E` is one of the set's elements as a term, which makes it the element only where the
        // term denotes at most one element (`Term::at_most_one_element_read`): at a hookless
        // literal sentence (b) of kk:t440-hookless-token-dv, the point `KEQUAL`'s `true` reads
        // on the same literal, and at a constructor no written sentence states one value of
        // kk:t400-ctor-functional's `one-value`. Asked here, where the answer is settled.
        Ok(element.at_most_one_element_read().then(|| bool_term(true)))
    } else if absent(sorts, &element, elements, rest) {
        Ok(Some(bool_term(false)))
    } else {
        Ok(None)
    }
}

/// The place of `element` among `elements`, syntactically: `Ok` with the index of an element
/// that is the same term, or `Err` with the index at which it would go.
///
/// `elements` are the elements of a set argument as `Term::set` stores them, in the order of
/// `Term`, under which two terms compare equal exactly when they are the same term, so a binary
/// search decides whether `element` is among them in `O(log n)` comparisons.
fn place_of(elements: &Items<Term>, element: &Term) -> Result<usize, usize> {
    elements.search_by(|existing| {
        #[cfg(test)]
        compared_with_an_element();
        existing.cmp(element)
    })
}

#[cfg(test)]
thread_local! {
    /// Test builds: the elements of a set this thread's `SET.in` has compared an element with,
    /// by the search (`place_of`) or element by element (`absent`).
    static ELEMENT_COMPARISONS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn compared_with_an_element() {
    ELEMENT_COMPARISONS.with(|count| count.set(count.get() + 1));
}

/// Whether `element`, which is none of `elements` syntactically, is a value the set does not
/// hold.
///
/// Without a rest, the set holds its elements and nothing else. Strict operands make apartness
/// a difference of values, so an element different from each of the set's is absent. Two
/// different constructor-like terms are apart by their texts in every reading where what they
/// hold together separates them (`items::TextSeparation`: no sort at both a domain value and a
/// built node, and every application a constructor whose no confusion every reading of
/// kk:t396-ctor-attribute-alone states), so an `element` that is so apart from every
/// constructor-like element of the set is compared only with the elements that are not
/// constructor-like: the elements' summary counts them and leads to them
/// (`Items::symbolic_keyed`), `O(s log n)` nodes for `s` such elements among `n`. A free
/// constructor's application against a domain value, at any position, is apart under no
/// reading of kk:t396-ctor-attribute-alone (its (13)), so any other element is compared with
/// each element.
fn absent(
    sorts: Option<&SortGraph>,
    element: &Term,
    elements: &Items<Term>,
    rest: &Option<Term>,
) -> bool {
    let differs = |existing: &Term| {
        #[cfg(test)]
        compared_with_an_element();
        values_differ(sorts, element, existing)
    };
    // A constructor-like element holding a domain value whose separation rests on a reading
    // (`head::ReadingPair`: a hookless literal, a Float zero token) may differ from a
    // constructor-like element of the set only there, where the two are apart only under it: it
    // is compared with every element.
    let summary = &elements.summary().extra;
    rest.is_none()
        && if summary.constructor_like_keys_apart_from(element)
            && !(element.holds_reading_pair_value() && summary.holds_reading_pair_key())
        {
            elements.symbolic_keyed().all(differs)
        } else {
            elements.iter().all(differs)
        }
}

/// `S1 -Set S2`, the elements of `S1` that are none of `S2`'s, of two closed sets of
/// constructor-like elements (`concrete_set`), for which being none of them syntactically is
/// being a different value.
///
/// Both operands are ordered trees. When `S2` is the smaller, each of its `m` elements is
/// searched in `S1` and removed from it where found, a path copy each, so the result shares the
/// rest of `S1`'s tree: `O(m log n)`. Otherwise the elements of `S1` are each searched in `S2`
/// and those not found are loaded into a new tree, `O(n log m)` for the `n <= m` elements of
/// `S1`.
fn difference(
    arguments: &[Term],
    sorts: Option<&SortGraph>,
    result: ResultCollection<'_>,
) -> HookResult<Option<Term>> {
    expect_arity("SET.difference", arguments, 2)?;
    let [left, right] = arguments else {
        unreachable!()
    };
    let Some((definition, left_elements)) = concrete_set(left) else {
        return Ok(None);
    };
    let Some((right_definition, right_elements)) = concrete_set(right) else {
        return Ok(None);
    };
    if definition != right_definition {
        return Ok(None);
    }
    let Some(into) = result.set(Some(definition)) else {
        return Ok(None);
    };
    // The elements both hold, each removed, every element of it.
    let mut removed = Vec::new();
    let kept = if right_elements.len() < left_elements.len() {
        right_elements
            .iter()
            .fold(left_elements.clone(), |kept, element| {
                match kept.search(element) {
                    Ok(index) => {
                        removed.push(element);
                        kept.remove_at(index).0
                    }
                    Err(_) => kept,
                }
            })
    } else {
        Items::from_vec(
            left_elements
                .iter()
                .filter(|element| {
                    let found = right_elements.search(element).is_ok();
                    if found {
                        removed.push(*element);
                    }
                    !found
                })
                .cloned()
                .collect(),
        )
    };
    // A kept element is one the right operand does not hold as a term, which makes it none of
    // the right operand's values only where it differs from each of its elements (`absent`).
    // Two constructor-like terms that differ only at the two zero tokens of a Float format
    // (`head::ReadingPair`) are different values only under `written-sign` of
    // float-zero-literal-sign, so each kept element holding such a value, against a right
    // operand holding one, is compared there, reading the point, once the result is built. A
    // kept element whose text does not separate it from the right elements'
    // (`items::TextSeparation`: a free constructor's application against a domain value, at any
    // position, is apart under no reading of kk:t396-ctor-attribute-alone, its (13)) is not
    // apart from them by its text, and is compared with each too.
    let right_summary = &right_elements.summary().extra;
    let reading_pairs = right_summary.holds_reading_pair_key();
    let apart_by_text = left_elements
        .summary()
        .extra
        .constructor_like_keys_apart_with(right_summary);
    let compared: Vec<Term> = if reading_pairs || !apart_by_text {
        kept.iter()
            .filter(|element| {
                (reading_pairs && element.holds_reading_float())
                    || !right_summary.constructor_like_keys_apart_from(element)
            })
            .cloned()
            .collect()
    } else {
        Vec::new()
    };
    let built = into
        .build_from(kept, &definition.element_sort, None)
        .filter(|_| {
            compared
                .iter()
                .all(|element| absent(sorts, element, right_elements, &None))
        });
    // Elements that differ only at hookless literals are different values only under
    // kk:t440-hookless-token-dv's sentence (a), and removing an equal one removes all of its
    // elements only where it denotes at most one element (`Term::at_most_one_element_read`: a
    // hookless literal's sentence (b), a constructor's `one-value`, at the first removed element
    // that needs it). Both are asked once the result is built: a result that does not fit the
    // declared collection rests on no reading.
    let built = super::answer_reading_hookless(
        built,
        left_elements.summary().extra.holds_hookless_key()
            && right_elements.summary().extra.holds_hookless_key(),
    );
    Ok(super::answer_reading_one_elements(built, removed))
}

/// Whether `Set2List` of `arguments` lists two or more elements, in an order the definition
/// leaves open (`super::implementation_chosen`).
pub(super) fn lists_several_items(arguments: &[Term]) -> bool {
    matches!(arguments, [set] if concrete_set(set).is_some_and(|(_, elements)| elements.len() >= 2))
}

/// Whether `choice` and `Set2List` of `arguments` depend on collection-member-order
/// (kk:t451-collection-member-order, `super::member_order`): a set that stores two or more
/// elements, which has two or more members wherever it is defined.
pub(super) fn member_order_site(arguments: &[Term]) -> bool {
    matches!(arguments, [set] if matches!(set.kind(), TermKind::Set { elements, .. } if elements.len() >= 2))
}

fn to_list(arguments: &[Term], result: ResultCollection<'_>) -> HookResult<Option<Term>> {
    expect_arity("SET.set2list", arguments, 1)?;
    let Some((definition, elements)) = concrete_set(&arguments[0]) else {
        return Ok(None);
    };
    let Some(into) = result.list(None) else {
        return Ok(None);
    };
    Ok(into
        .elements(elements, &definition.element_sort)
        .and_then(|elements| into.build(elements, None)))
}

fn size(arguments: &[Term]) -> HookResult<Option<Term>> {
    expect_arity("SET.size", arguments, 1)?;
    let Some((_, elements)) = concrete_set(&arguments[0]) else {
        return Ok(None);
    };
    Ok(Some(int_term(BigInt::from(elements.len()))))
}

/// `S1 /\Set S2` (`SET.intersection`), the elements both closed sets of constructor-like
/// elements hold, for which being the same term is being the same value: each element of the
/// smaller operand is searched in the larger, `O(m log n)` for operands of `m <= n` elements, and
/// those found, in order, are loaded into a new tree.
fn intersection(
    arguments: &[Term],
    sorts: Option<&SortGraph>,
    result: ResultCollection<'_>,
) -> HookResult<Option<Term>> {
    expect_arity("SET.intersection", arguments, 2)?;
    let [left, right] = arguments else {
        unreachable!()
    };
    let Some((definition, left_elements)) = concrete_set(left) else {
        return Ok(None);
    };
    let Some((right_definition, right_elements)) = concrete_set(right) else {
        return Ok(None);
    };
    if definition != right_definition {
        return Ok(None);
    }
    let Some(into) = result.set(Some(definition)) else {
        return Ok(None);
    };
    let (smaller, larger) = smaller_first(left_elements, right_elements);
    let (common, dropped): (Vec<&Term>, Vec<&Term>) = smaller
        .iter()
        .partition(|element| larger.search(element).is_ok());
    let built = into.build_from(
        Items::from_vec(common.iter().map(|&element| element.clone()).collect()),
        &definition.element_sort,
        None,
    );
    // A common element is kept as one element only where it denotes at most one
    // (`Term::at_most_one_element_read`), and an element the larger operand does not hold as a
    // term is dropped only where it differs from each of its elements (`absent`: two that differ
    // only at a reading pair, two hookless literals of different texts, are apart only under its
    // reading, the point `KEQUAL`'s `false` reads), both asked once the result is built.
    Ok(answer_reading_one_values(built, common).filter(|_| {
        dropped
            .iter()
            .all(|element| absent(sorts, element, larger, &None))
    }))
}

/// The two operands, the one with fewer elements first (the left one when they hold as many).
fn smaller_first<'a>(
    left: &'a Items<Term>,
    right: &'a Items<Term>,
) -> (&'a Items<Term>, &'a Items<Term>) {
    if right.len() < left.len() {
        (right, left)
    } else {
        (left, right)
    }
}

/// `S1 |Set S2`, the set of the elements of either set.
///
/// A value of the union holds each value of either operand once, so it is the set of the left
/// operand's elements and of the right operand's elements that are none of the left's. That set
/// is determined only when each element of one operand is known to be equal to, or different
/// from, each element of the other. Constructor-like elements are both: two of them denote the
/// same value exactly when they are the same term. So two closed sets of constructor-like
/// elements (`concrete_set`) have a union: the larger operand with the smaller's elements it
/// lacks, a common element kept once. Any other operands give no result: an element that may or
/// may not equal one of the other operand's makes the union's size undecided, and a set with
/// a rest holds elements the hook cannot see.
fn union(arguments: &[Term], result: ResultCollection<'_>) -> HookResult<Option<Term>> {
    expect_arity("SET.union", arguments, 2)?;
    let [left, right] = arguments else {
        unreachable!()
    };
    let Some((definition, left_elements)) = concrete_set(left) else {
        return Ok(None);
    };
    let Some((right_definition, right_elements)) = concrete_set(right) else {
        return Ok(None);
    };
    if definition != right_definition {
        return Ok(None);
    }
    let Some(into) = result.set(Some(definition)) else {
        return Ok(None);
    };
    // The elements of the smaller operand that the larger lacks, each found missing by a search,
    // united with the larger operand's tree: `O(m log n)` for operands of `m <= n` elements, and
    // the result shares the larger tree's nodes that receive none of them.
    let (smaller, larger) = smaller_first(left_elements, right_elements);
    let (mut missing, mut shared) = (Vec::new(), Vec::new());
    for element in smaller.iter() {
        if larger.search(element).is_err() {
            missing.push(element.clone());
        } else {
            shared.push(element);
        }
    }
    // A missing element is a value the larger operand lacks only where its text separates it
    // from each of the larger's elements (`items::TextSeparation`): an element that is not so
    // separated (a free constructor's application against a domain value, at any position,
    // apart under no reading of kk:t396-ctor-attribute-alone, its (13)) leaves the union's size
    // undecided. So does one holding a domain value whose separation from another rests on a
    // reading (`head::ReadingPair`: `0.0` against `-0.0` is two elements only under
    // `written-sign` of float-zero-literal-sign) against a larger operand holding one: the hook
    // takes no reading, and the equation's difference asks it.
    let larger_summary = &larger.summary().extra;
    let reading_pairs = larger_summary.holds_reading_pair_key();
    if (reading_pairs
        || !smaller
            .summary()
            .extra
            .constructor_like_keys_apart_with(larger_summary))
        && missing.iter().any(|element| {
            (reading_pairs && element.holds_reading_pair_value())
                || !larger_summary.constructor_like_keys_apart_from(element)
        })
    {
        return Ok(None);
    }
    let built = into.build_from(
        larger.union(&Items::from_vec(missing)),
        &definition.element_sort,
        None,
    );
    // An element both hold is kept once only where it denotes at most one element
    // (`Term::at_most_one_element_read`), asked once the result is built.
    Ok(answer_reading_one_values(built, shared))
}

fn list_to_set(arguments: &[Term], result: ResultCollection<'_>) -> HookResult<Option<Term>> {
    expect_arity("SET.list2set", arguments, 1)?;
    let TermKind::List {
        definition,
        heads,
        rest: None,
    } = arguments[0].kind()
    else {
        return Ok(None);
    };
    if heads
        .iter()
        .any(|element| !element.attributes().constructor_like)
    {
        return Ok(None);
    }
    // Two different items are two elements only where their texts separate them
    // (`items::TextSeparation`): a free constructor's application against a domain value, at
    // any position, is apart under no reading of kk:t396-ctor-attribute-alone (its (13)), and two
    // items holding domain values whose separation rests on a reading (`head::ReadingPair`) are
    // apart only under it, which the hook does not take: the set's size is undecided.
    let summary = &heads.summary().extra;
    if !summary.constructor_like_keys_apart_with(summary)
        || heads
            .iter()
            .filter(|item| item.holds_reading_pair_value())
            .nth(1)
            .is_some()
    {
        return Ok(None);
    }
    let Some(into) = result.set(None) else {
        return Ok(None);
    };
    // The set of the list's elements: a list may repeat one, and the set holds it once. This
    // is not a concatenation, so the repeat is removed here (`Term::set` keeps repeats).
    let Some(mut elements) = into.elements(heads, &definition.element_sort) else {
        return Ok(None);
    };
    elements.sort();
    let repeats: Vec<Term> = elements
        .windows(2)
        .filter(|pair| pair[0] == pair[1])
        .map(|pair| pair[0].clone())
        .collect();
    elements.dedup();
    // A repeat is one element only where it denotes at most one
    // (`Term::at_most_one_element_read`), asked once the result is built.
    Ok(answer_reading_one_values(
        into.build(elements, None),
        &repeats,
    ))
}

fn inclusion(arguments: &[Term], sorts: Option<&SortGraph>) -> HookResult<Option<Term>> {
    expect_arity("SET.inclusion", arguments, 2)?;
    let [left, right] = arguments else {
        unreachable!()
    };
    let Some((left_definition, left_elements)) = concrete_set(left) else {
        return Ok(None);
    };
    let Some((right_definition, right_elements)) = concrete_set(right) else {
        return Ok(None);
    };
    if left_definition != right_definition {
        return Ok(None);
    }
    let missing: Vec<&Term> = left_elements
        .iter()
        .filter(|element| right_elements.search(element).is_err())
        .collect();
    if missing.is_empty() {
        // `true` reads each left element as the right one that is the same term, which it is
        // only where the term denotes at most one element (`Term::at_most_one_element_read`: a
        // hookless literal's sentence (b), a constructor's `one-value`).
        return Ok(left_elements
            .iter()
            .all(Term::at_most_one_element_read)
            .then(|| bool_term(true)));
    }
    // `false` rests on a left element that differs from each right one (`absent`). One that
    // differs from a right element only at a reading pair (two hookless literals of different
    // texts) is apart from it only under that pair's reading, the point `KEQUAL`'s `false`
    // reads, so the elements that hold no such value are tried first, and a reading is asked
    // only where none of them settles the answer.
    let (reading_free, reading): (Vec<&Term>, Vec<&Term>) = missing
        .into_iter()
        .partition(|element| !element.holds_reading_pair_value());
    Ok(reading_free
        .into_iter()
        .chain(reading)
        .any(|element| absent(sorts, element, right_elements, &None))
        .then(|| bool_term(false)))
}

/// The definition and the elements of `term` when it is a set without a rest whose elements are
/// all constructor-like, which the elements' summary counts (`Items::symbolic_keys`).
fn concrete_set(term: &Term) -> Option<(&Arc<SetDefinition>, &Items<Term>)> {
    let TermKind::Set {
        definition,
        elements,
        rest: None,
    } = term.kind()
    else {
        return None;
    };
    (elements.symbolic_keys() == 0).then_some((definition, elements))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::{BTreeMap, BTreeSet};

    use crate::term::{CollectionMetadata, CollectionSymbols, ListDefinition, Sort, Variable};

    fn shape(name: &str) -> Arc<ListDefinition> {
        Arc::new(ListDefinition {
            symbols: CollectionSymbols {
                unit: format!("{name}-unit").into(),
                element: format!("{name}-element").into(),
                concat: format!("{name}-concat").into(),
            },
            element_sort: Sort::simple("SortKItem"),
            list_sort: name.into(),
            set_kind: crate::term::SetSortKind::Library,
        })
    }

    fn set_definition() -> Arc<SetDefinition> {
        shape("SortSet")
    }

    fn list_definition() -> Arc<ListDefinition> {
        shape("SortList")
    }

    fn sets() -> CollectionMetadata {
        CollectionMetadata::Set(set_definition())
    }

    fn lists() -> CollectionMetadata {
        CollectionMetadata::List(list_definition())
    }

    fn into(collection: &CollectionMetadata) -> ResultCollection<'_> {
        ResultCollection::declared(Some(collection), None)
    }

    fn item(value: &str) -> Term {
        Term::raw_domain_value(Sort::simple("SortKItem"), value)
    }

    /// A constructor of one `SortInt` argument whose sentences are written as a kompiled text
    /// writes them: one value (F1), so that reading two of its terms as one element rests on no
    /// reading of kk:t400-ctor-functional, and one way (F3) and apart from the tests' other
    /// constructors `a`, `b` and `c` (F2), so that no separation rests on
    /// kk:t396-ctor-attribute-alone.
    fn stated_constructor(name: &str) -> Arc<crate::term::Symbol> {
        let mut symbol = crate::term::Symbol::constructor(
            name,
            vec![Sort::simple("SortInt")],
            Sort::simple("SortKItem"),
        );
        symbol.attributes =
            symbol
                .attributes
                .with_stated_facts(crate::term::StatedSymbolFacts::new(
                    true,
                    true,
                    ["a", "b", "c"]
                        .into_iter()
                        .map(crate::term::Name::from)
                        .collect(),
                ));
        Arc::new(symbol)
    }

    fn set(values: &[&str]) -> Term {
        Term::set(
            set_definition(),
            values.iter().map(|value| item(value)).collect(),
            None,
        )
    }

    /// `c(1) in SetItem(c(1))` at a constructor `c` no written sentence states one value of is
    /// `true` only where `c(1)` denotes at most one element, kk:t400-ctor-functional's
    /// `one-value`: under `at-least-one` the operand may be one element of `c(1)` and the set
    /// hold another. A default-mode scope takes the reading and records it, a strict one stops
    /// there, and work no run answers with leaves the application. Absence (`c(1) in
    /// SetItem(c(2))`) rests on a difference of values and asks nothing.
    #[test]
    fn membership_of_a_constructor_term_reads_its_one_value() {
        use crate::open_point::{ONE_VALUE, OpenPoint, ReadingMode, ReadingScope};
        let int = Sort::simple("SortInt");
        let c = Arc::new(crate::term::Symbol::constructor(
            "c",
            vec![int],
            Sort::simple("SortKItem"),
        ));
        let term = |value: &str| {
            Term::application(
                c.clone(),
                Vec::new(),
                vec![Term::raw_domain_value(int, value)],
            )
        };
        let collection = Term::set(set_definition(), vec![term("1")], None);
        let member = || super::super::evaluate_hook("SET.in", &[term("1"), collection.clone()]);
        let absent = || super::super::evaluate_hook("SET.in", &[term("2"), collection.clone()]);
        let truth = BuiltinResult::Value(bool_term(true));
        let falsity = BuiltinResult::Value(bool_term(false));

        assert_ne!(member().unwrap().unwrap(), truth, "no run's scope");
        assert_eq!(absent().unwrap().unwrap(), falsity, "no run's scope");

        let default = ReadingScope::enter(ReadingMode::Default);
        assert_eq!(absent().unwrap().unwrap(), falsity);
        assert!(default.readings().is_empty());
        assert_eq!(member().unwrap().unwrap(), truth);
        assert_eq!(default.readings(), [ONE_VALUE]);
        drop(default);

        let strict = ReadingScope::enter(ReadingMode::Strict);
        assert_ne!(member().unwrap().unwrap(), truth);
        assert_eq!(
            strict.opened(),
            Some(OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT.into())
        );
    }

    #[test]
    fn fu17_set_membership_separates_symbolic_elements() {
        let int = Sort::simple("SortInt");
        let element_sort = Sort::simple("SortKItem");
        let application = |name, variable| {
            Term::application(
                stated_constructor(name),
                Vec::new(),
                vec![Term::variable(Variable::new(variable, int))],
            )
        };
        let a = application("a", "A");
        let b = application("b", "B");
        let collection = Term::set(set_definition(), vec![a.clone()], None);
        assert_eq!(
            super::super::evaluate_hook("SET.in", &[b.clone(), collection.clone()])
                .unwrap()
                .unwrap(),
            BuiltinResult::Value(bool_term(false))
        );
        assert_eq!(
            super::super::evaluate_hook("SET.in", &[a.clone(), collection.clone()])
                .unwrap()
                .unwrap(),
            BuiltinResult::Value(bool_term(true))
        );
        let open = Term::set(
            set_definition(),
            vec![a.clone()],
            Some(Term::variable(Variable::new(
                "REST",
                Sort::simple("SortSet"),
            ))),
        );
        assert_eq!(
            super::super::evaluate_hook("SET.in", &[b, open.clone()])
                .unwrap()
                .unwrap(),
            BuiltinResult::NotApplicable,
        );
        assert_eq!(
            super::super::evaluate_hook("SET.in", &[a, open])
                .unwrap()
                .unwrap(),
            BuiltinResult::Value(bool_term(true)),
        );
        let variable = Term::variable(Variable::new("C", element_sort));
        assert_eq!(
            super::super::evaluate_hook("SET.in", &[variable, collection])
                .unwrap()
                .unwrap(),
            BuiltinResult::NotApplicable
        );
    }

    #[test]
    fn concrete_set_algebra_matches_kore() {
        let left = set(&["a", "b"]);
        let right = set(&["b", "c"]);

        assert_eq!(
            difference(&[left.clone(), right.clone()], None, into(&sets())),
            Ok(Some(set(&["a"])))
        );
        assert_eq!(
            intersection(&[left.clone(), right.clone()], None, into(&sets())),
            Ok(Some(set(&["b"])))
        );
        assert_eq!(
            inclusion(&[set(&["a"]), left.clone()], None),
            Ok(Some(bool_term(true)))
        );
        assert_eq!(inclusion(&[right, left], None), Ok(Some(bool_term(false))));
    }

    #[test]
    fn membership_and_size_require_concrete_sets() {
        let concrete = set(&["a", "b"]);
        let symbolic = Term::set(
            set_definition(),
            vec![Term::variable(Variable::new(
                "X",
                Sort::simple("SortKItem"),
            ))],
            None,
        );

        assert_eq!(
            contains(&[item("a"), concrete.clone()], None),
            Ok(Some(bool_term(true)))
        );
        assert_eq!(
            contains(&[item("c"), concrete.clone()], None),
            Ok(Some(bool_term(false)))
        );
        assert_eq!(
            size(std::slice::from_ref(&concrete)),
            Ok(Some(int_term(BigInt::from(2))))
        );
        assert_eq!(contains(&[item("a"), symbolic], None), Ok(None));
    }

    #[test]
    fn list_and_set_conversions_are_deterministic() {
        let list = Term::list(
            list_definition(),
            vec![item("b"), item("a"), item("b")],
            None,
        );
        let expected_set = set(&["a", "b"]);

        assert_eq!(
            list_to_set(&[list], into(&sets())),
            Ok(Some(expected_set.clone()))
        );
        assert_eq!(
            to_list(&[expected_set], into(&lists())),
            Ok(Some(Term::list(
                list_definition(),
                vec![item("a"), item("b")],
                None,
            )))
        );
    }

    #[test]
    fn concat_preserves_one_opaque_remainder() {
        let rest = Term::variable(Variable::new("REST", Sort::simple("SortSet")));
        let left = Term::set(set_definition(), vec![item("a")], Some(rest.clone()));
        let right = set(&["b"]);

        assert_eq!(
            concat(&[left, right], into(&sets())),
            Ok(BuiltinResult::Value(Term::set(
                set_definition(),
                vec![item("a"), item("b")],
                Some(rest)
            )))
        );
    }

    #[test]
    fn concat_of_sets_sharing_an_element_is_bottom() {
        assert_eq!(
            concat(&[set(&["a", "b"]), set(&["b", "c"])], into(&sets())),
            Ok(BuiltinResult::Bottom(Undefinedness::Stated))
        );
        let rest = Term::variable(Variable::new("REST", Sort::simple("SortSet")));
        let left = Term::set(set_definition(), vec![item("a")], Some(rest));
        assert_eq!(
            concat(&[left, set(&["a"])], into(&sets())),
            Ok(BuiltinResult::Bottom(Undefinedness::Stated))
        );
        assert_eq!(
            concat(&[set(&["a"]), set(&["b"])], into(&sets())),
            Ok(BuiltinResult::Value(set(&["a", "b"])))
        );
    }

    #[test]
    fn a_set_argument_holding_an_element_twice_makes_the_hook_bottom() {
        let repeated = Term::set(set_definition(), vec![item("a"), item("a")], None);
        assert_eq!(repeated.repeated_set_element(), Some(&item("a")));
        for (hook, arguments) in [
            ("SET.size", vec![repeated.clone()]),
            ("SET.in", vec![item("a"), repeated.clone()]),
            ("SET.difference", vec![repeated.clone(), set(&["b"])]),
            ("SET.set2list", vec![repeated]),
        ] {
            assert_eq!(
                evaluate(hook, &arguments, None, into(&lists())),
                Ok(BuiltinResult::Bottom(Undefinedness::Stated)),
                "{hook}"
            );
        }
    }

    /// A cell collection's `Set` sort, at which a set holding an element twice is the open point
    /// hook-at-declared-sort (`SetSortKind::CellCollection`).
    fn cell_set_definition() -> Arc<SetDefinition> {
        Arc::new(ListDefinition {
            set_kind: crate::term::SetSortKind::CellCollection,
            ..(*shape("SortXCellSet")).clone()
        })
    }

    fn cell_set(values: &[&str]) -> Term {
        Term::set(
            cell_set_definition(),
            values.iter().map(|value| item(value)).collect(),
            None,
        )
    }

    /// At a cell collection's sort, the concatenation of two sets sharing an element, and a hook
    /// given a set holding an element twice, are the open point hook-at-declared-sort: a strict
    /// run stops there; a default-mode run takes `hook-carries`, under which the hook is the
    /// library's operation, whose concatenation of sets sharing an element has no value, and
    /// records it; work that takes no reading leaves the application unevaluated with its
    /// definedness unknown. Sets with no element in common are concatenated in every mode,
    /// taking no reading: the point is the overlap and nothing else.
    #[test]
    fn an_overlap_at_a_cell_collection_sort_is_the_point_hook_at_declared_sort() {
        use crate::builtin::open_point_scopes::{assert_reads, in_mode};
        use crate::open_point::{HOOK_CARRIES, OpenPoint, ReadingMode, ReadingScope};
        let point = OpenPoint::HOOK_AT_DECLARED_SORT;
        let cells = CollectionMetadata::Set(cell_set_definition());
        let overlap = || {
            concat(
                &[cell_set(&["a", "b"]), cell_set(&["b", "c"])],
                into(&cells),
            )
        };
        let bottom = BuiltinResult::Bottom(Undefinedness::Stated);
        assert_reads(point, HOOK_CARRIES, &bottom, overlap);
        let repeated = Term::set(cell_set_definition(), vec![item("a"), item("a")], None);
        assert_reads(point, HOOK_CARRIES, &bottom, || {
            evaluate(
                "SET.size",
                std::slice::from_ref(&repeated),
                None,
                into(&lists()),
            )
        });
        {
            let _withholding = ReadingScope::withholding();
            assert!(matches!(
                overlap(),
                Ok(BuiltinResult::Unsupported(
                    UnsupportedHookReason::Unspecified { defined: false, .. }
                ))
            ));
        }
        for mode in [ReadingMode::Strict, ReadingMode::Default] {
            assert_eq!(
                in_mode(mode, || concat(
                    &[cell_set(&["a"]), cell_set(&["b"])],
                    into(&cells)
                )),
                Ok((BuiltinResult::Value(cell_set(&["a", "b"])), vec![])),
                "{mode:?}"
            );
        }
    }

    /// `SET.in` decided by comparing the element with each element of the set: syntactic
    /// membership, else absence when there is no rest and the element is apart from each.
    fn membership_by_scan(element: &Term, set: &Term) -> Option<bool> {
        let TermKind::Set { elements, rest, .. } = set.kind() else {
            return None;
        };
        if elements.iter().any(|existing| existing == element) {
            Some(true)
        } else if rest.is_none()
            && elements
                .iter()
                .all(|existing| values_differ(None, element, existing))
        {
            Some(false)
        } else {
            None
        }
    }

    fn membership(element: &Term, set: &Term) -> Option<bool> {
        contains(&[element.clone(), set.clone()], None)
            .unwrap()
            .map(|answer| answer == bool_term(true))
    }

    /// Sets of every size up to 33 hold the even numbers below twice their size; membership of
    /// every number up to one past the last is what the set says. The elements' text order
    /// (`"10"` before `"2"`) is not their numeric order, and the search follows the terms'
    /// order, not the numbers'.
    #[test]
    fn membership_answers_the_elements_at_every_place_in_sets_of_every_size() {
        for size in 0..=33_u32 {
            let held = (0..size).map(|index| 2 * index).collect::<BTreeSet<_>>();
            let texts = held.iter().map(u32::to_string).collect::<Vec<_>>();
            let collection = set(&texts.iter().map(String::as_str).collect::<Vec<_>>());
            assert!(collection.attributes().constructor_like);
            for probe in 0..=2 * size + 1 {
                let probed = item(&probe.to_string());
                assert_eq!(
                    super::super::evaluate_hook("SET.in", &[probed.clone(), collection.clone()])
                        .unwrap()
                        .unwrap(),
                    BuiltinResult::Value(bool_term(held.contains(&probe))),
                    "size {size}, element {probe}"
                );
                assert_eq!(
                    membership(&probed, &collection),
                    membership_by_scan(&probed, &collection),
                    "size {size}, element {probe}"
                );
            }
        }
    }

    /// Every set drawn from ground elements, a variable and symbolic constructor applications,
    /// closed or with a rest, answers membership of each of those elements and of others exactly
    /// as comparing with each element does: present, absent, and undecided alike. The shortcut
    /// applies only to constructor-like elements whose text separates them from every
    /// constructor-like element of the set (`items::TextSeparation`); a symbolic element either
    /// way leaves the
    /// comparison with each element to decide. An application of a constructor against a
    /// `SortKItem` domain value is apart under no reading of kk:t396-ctor-attribute-alone (its
    /// (13)), so such a pair leaves absence undecided even in a default-mode run.
    #[test]
    fn membership_of_symbolic_elements_and_sets_is_decided_as_by_comparing_with_each_element() {
        let _default =
            crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
        let int = Sort::simple("SortInt");
        let element_sort = Sort::simple("SortKItem");
        let application = |name, argument: Term| {
            Term::application(stated_constructor(name), Vec::new(), vec![argument])
        };
        let symbolic = |name| Term::variable(Variable::new(name, int));
        let one = Term::raw_domain_value(int, "1");
        let pool = [
            item("0"),
            item("1"),
            item("2"),
            Term::variable(Variable::new("X", element_sort)),
            application("a", symbolic("A")),
            application("a", one.clone()),
            application("b", symbolic("B")),
        ];
        let probes = pool.iter().cloned().chain([
            item("3"),
            Term::variable(Variable::new("Y", element_sort)),
            application("a", symbolic("C")),
            application("b", one),
            application("c", symbolic("D")),
        ]);
        let probes = probes.collect::<Vec<_>>();
        let rest = Term::variable(Variable::new("REST", Sort::simple("SortSet")));
        let mut answers = BTreeMap::<Option<bool>, usize>::new();
        for chosen in 0..1_u32 << pool.len() {
            let elements = pool
                .iter()
                .enumerate()
                .filter(|(index, _)| chosen & (1 << index) != 0)
                .map(|(_, element)| element.clone())
                .collect::<Vec<_>>();
            for rest in [None, Some(rest.clone())] {
                let collection = Term::set(set_definition(), elements.clone(), rest);
                for probed in &probes {
                    let answer = membership(probed, &collection);
                    assert_eq!(
                        answer,
                        membership_by_scan(probed, &collection),
                        "{probed:?} in {collection:?}"
                    );
                    *answers.entry(answer).or_default() += 1;
                }
            }
        }
        assert_eq!(
            answers.keys().copied().collect::<Vec<_>>(),
            [None, Some(false), Some(true)],
            "every outcome is exercised"
        );
    }

    /// `SetItem(a(1))` against a closed set holding the `SortKItem` domain value `0`: a free
    /// constructor's application against a domain value is apart under no reading of
    /// kk:t396-ctor-attribute-alone (its (13)), so membership is undecided in every mode, asking
    /// nothing, and so are the hooks whose answer rests on the two being different values
    /// (difference, intersection, inclusion, union). The contrasts differ only in the kind of the
    /// set's element: against `1`, two domain values of one sort, and against `b(1)`, two free
    /// constructors that no sentence equates (t396 (4)), every answer is decided, reading
    /// nothing.
    #[test]
    fn a_constructor_against_a_domain_value_is_undecided_and_one_kind_is_decided() {
        use crate::builtin::open_point_scopes::in_scope;
        use crate::open_point::ReadingMode;
        let int = Sort::simple("SortInt");
        let probe = applied("a", Term::raw_domain_value(int, "1"));
        let closed = |element: Term| Term::set(set_definition(), vec![element], None);
        let hooks = |held: &Term| {
            let (one, other) = (closed(probe.clone()), closed(held.clone()));
            [
                membership(&probe, &other).map(|held| held.to_string()),
                difference(&[one.clone(), other.clone()], None, into(&sets()))
                    .unwrap()
                    .map(|_| "difference".to_owned()),
                intersection(&[one.clone(), other.clone()], None, into(&sets()))
                    .unwrap()
                    .map(|_| "intersection".to_owned()),
                inclusion(&[one.clone(), other.clone()], None)
                    .unwrap()
                    .map(|_| "inclusion".to_owned()),
                union(&[one, other], into(&sets()))
                    .unwrap()
                    .map(|_| "union".to_owned()),
            ]
        };
        let decided = [
            Some("false".to_owned()),
            Some("difference".to_owned()),
            Some("intersection".to_owned()),
            Some("inclusion".to_owned()),
            Some("union".to_owned()),
        ];
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            assert_eq!(
                in_scope(mode, || hooks(&item("0"))),
                ([None, None, None, None, None], Vec::new(), None),
                "{mode:?}: a constructor against a domain value"
            );
            assert_eq!(
                in_scope(mode, || hooks(&applied(
                    "b",
                    Term::raw_domain_value(int, "1")
                ))),
                (decided.clone(), Vec::new(), None),
                "{mode:?}: two free constructors"
            );
            let one = item("1");
            assert_eq!(
                in_scope(mode, || membership(&one, &closed(item("0")))),
                (Some(false), Vec::new(), None),
                "{mode:?}: two domain values"
            );
        }
    }

    /// `SetItem(w(a(1)))` against a closed set holding `w(0)`, `0` a domain value of `a`'s sort:
    /// the roots are one free constructor's, and the terms differ only where `a(1)` meets `0`, a
    /// free constructor's application against a domain value, apart under no reading of
    /// kk:t396-ctor-attribute-alone (its (13)). So membership is undecided in every mode, asking
    /// nothing, as the comparison with each element answers, and so are the hooks whose answer
    /// rests on the two being different values; the elements' text separates nothing
    /// (`items::TextSeparation`: `0` and `a(1)` are a domain value and a built node of one sort).
    /// The contrast differs only at that position: against `w(a(2))` the terms differ at two
    /// `Int` domain values below free constructors whose no confusion every reading states
    /// (t396 (4)), and every answer is decided, reading nothing.
    #[test]
    fn a_constructor_against_a_domain_value_below_one_constructor_is_undecided() {
        use crate::builtin::open_point_scopes::in_scope;
        use crate::open_point::ReadingMode;
        let (int, inner) = (Sort::simple("SortInt"), Sort::simple("SortInner"));
        let a = |value: &str| {
            let symbol = crate::term::Symbol::constructor("a", vec![int], inner);
            Term::application(
                Arc::new(symbol),
                Vec::new(),
                vec![Term::raw_domain_value(int, value)],
            )
        };
        let w = |argument: Term| {
            let symbol =
                crate::term::Symbol::constructor("w", vec![inner], Sort::simple("SortKItem"));
            Term::application(Arc::new(symbol), Vec::new(), vec![argument])
        };
        let probe = w(a("1"));
        let closed = |element: Term| Term::set(set_definition(), vec![element], None);
        let hooks = |held: &Term| {
            let (one, other) = (closed(probe.clone()), closed(held.clone()));
            [
                membership(&probe, &other).map(|held| held.to_string()),
                membership_by_scan(&probe, &other).map(|held| format!("scan {held}")),
                difference(&[one.clone(), other.clone()], None, into(&sets()))
                    .unwrap()
                    .map(|_| "difference".to_owned()),
                intersection(&[one.clone(), other.clone()], None, into(&sets()))
                    .unwrap()
                    .map(|_| "intersection".to_owned()),
                inclusion(&[one.clone(), other.clone()], None)
                    .unwrap()
                    .map(|_| "inclusion".to_owned()),
                union(&[one, other], into(&sets()))
                    .unwrap()
                    .map(|_| "union".to_owned()),
            ]
        };
        let decided = [
            Some("false".to_owned()),
            Some("scan false".to_owned()),
            Some("difference".to_owned()),
            Some("intersection".to_owned()),
            Some("inclusion".to_owned()),
            Some("union".to_owned()),
        ];
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            assert_eq!(
                in_scope(mode, || hooks(&w(Term::raw_domain_value(inner, "0")))),
                ([None, None, None, None, None, None], Vec::new(), None),
                "{mode:?}: a constructor against a domain value below w"
            );
            assert_eq!(
                in_scope(mode, || hooks(&w(a("2")))),
                (decided.clone(), Vec::new(), None),
                "{mode:?}: two Int domain values below w and a"
            );
        }
    }

    /// `{0.0} |Set {-0.0}`: the two `Float` zero tokens are two values only under
    /// `written-sign` of float-zero-literal-sign (`head::ReadingPair`), so the hook, which takes
    /// no reading, gives no result in any mode and asks nothing, leaving the union to the
    /// equation, whose difference asks the point. `SET.list2set` of the two is undecided the same
    /// way. The contrast differs only in the second element: `1.0` is apart from `0.0` in every
    /// reading, and both are decided, reading nothing.
    #[test]
    fn a_union_of_the_two_float_zeros_takes_no_reading_and_gives_no_result() {
        use crate::builtin::open_point_scopes::in_scope;
        use crate::open_point::ReadingMode;
        let float = |text: &str| {
            Term::domain_value_of(
                crate::term::DomainKind::Float,
                Sort::simple("SortFloat"),
                text,
            )
        };
        let closed = |element: Term| Term::set(set_definition(), vec![element], None);
        let hooks = |other: &str| {
            let list = Term::list(list_definition(), vec![float("0.0"), float(other)], None);
            (
                union(&[closed(float("0.0")), closed(float(other))], into(&sets()))
                    .unwrap()
                    .map(|set| format!("{set:?}")),
                list_to_set(&[list], into(&sets()))
                    .unwrap()
                    .map(|set| format!("{set:?}")),
            )
        };
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            assert_eq!(
                in_scope(mode, || hooks("-0.0")),
                ((None, None), Vec::new(), None),
                "{mode:?}: the two zeros"
            );
            let (decided, read, stop) = in_scope(mode, || hooks("1.0"));
            assert!(
                decided.0.is_some() && decided.1.is_some(),
                "{mode:?}: {decided:?}"
            );
            assert_eq!((read, stop), (Vec::new(), None), "{mode:?}: 0.0 and 1.0");
        }
    }

    /// In a constructor-like set, `SET.in` compares a constructor-like element with the elements
    /// the binary search visits and with no other: a held element is found by the search, and
    /// one not held differs from every element without being compared with each (`absent`).
    /// The search's own count bounds those comparisons by one binary search per level of the
    /// elements' tree (`Items::search_comparison_bound`).
    #[test]
    fn membership_compares_the_element_only_with_the_elements_the_search_visits() {
        const ELEMENTS: u32 = 4096;
        let texts = (1..=ELEMENTS)
            .map(|index| (2 * index).to_string())
            .collect::<Vec<_>>();
        let collection = set(&texts.iter().map(String::as_str).collect::<Vec<_>>());
        assert!(collection.attributes().constructor_like);
        let TermKind::Set { elements, .. } = collection.kind() else {
            unreachable!("a set term")
        };
        let compared_by = |run: &dyn Fn()| {
            ELEMENT_COMPARISONS.with(|count| count.set(0));
            run();
            ELEMENT_COMPARISONS.with(std::cell::Cell::get)
        };
        let bound = elements.search_comparison_bound();
        for probe in [2, ELEMENTS, 2 * ELEMENTS, 1, ELEMENTS + 1, 2 * ELEMENTS + 1] {
            let probed = item(&probe.to_string());
            let searched = compared_by(&|| {
                let _ = place_of(elements, &probed);
            });
            assert!(
                searched <= bound,
                "element {probe}: the search compares {searched}, bound {bound}"
            );
            let made = compared_by(&|| {
                assert_eq!(
                    super::super::evaluate_hook("SET.in", &[probed.clone(), collection.clone()])
                        .unwrap()
                        .unwrap(),
                    BuiltinResult::Value(bool_term(probe % 2 == 0)),
                    "element {probe}"
                );
            });
            assert_eq!(
                made, searched,
                "element {probe}: {made} elements compared, the search compares {searched}"
            );
        }
    }

    /// The absence of a constructor-like element from a set is decided by comparing it with the
    /// elements that are not constructor-like only: with three such elements among 4,096
    /// constructor applications, `SET.in` of an element of another constructor compares it with
    /// the elements its search visits and the three, and answers as the comparison with each
    /// element does.
    #[test]
    fn absence_of_a_constructor_like_element_compares_it_only_with_the_symbolic_elements() {
        const ELEMENTS: u32 = 4096;
        let int = Sort::simple("SortInt");
        let ground =
            (0..ELEMENTS).map(|index| applied("c", Term::raw_domain_value(int, index.to_string())));
        let symbolic = (0..3)
            .map(|index| applied("c", Term::variable(Variable::new(format!("X{index}"), int))));
        let collection = Term::set(set_definition(), ground.chain(symbolic).collect(), None);
        let TermKind::Set { elements, .. } = collection.kind() else {
            unreachable!("a set term")
        };
        let probe = applied("d", Term::raw_domain_value(int, "1"));
        ELEMENT_COMPARISONS.with(|count| count.set(0));
        assert_eq!(membership(&probe, &collection), Some(false));
        let compared = ELEMENT_COMPARISONS.with(std::cell::Cell::get);
        assert_eq!(membership_by_scan(&probe, &collection), Some(false));
        let bound = elements.search_comparison_bound() + 3;
        assert!(
            compared <= bound,
            "{compared} elements compared, bound {bound}"
        );
    }

    /// The SET hooks that add, remove or keep a few elements of a large set edit its tree: each
    /// computes the own summaries of at most the elements of the leaves its edits copy (a leaf
    /// and a neighbour each), not one per element of the set, and the result holds the elements
    /// it should.
    #[test]
    fn hooks_that_change_a_few_elements_summarize_only_the_leaves_they_edit() {
        const ELEMENTS: u32 = 4096;
        let leaf = crate::term::chunked::DEFAULT_BRANCHING;
        let numbers = |values: &[u32]| {
            Term::set(
                set_definition(),
                values
                    .iter()
                    .map(|value| item(&value.to_string()))
                    .collect(),
                None,
            )
        };
        let base = numbers(&(1..=ELEMENTS).map(|index| 2 * index).collect::<Vec<_>>());
        let n = ELEMENTS as usize;
        for (name, arguments, size) in [
            ("SET.concat", vec![base.clone(), numbers(&[9])], n + 1),
            ("SET.concat", vec![numbers(&[9]), base.clone()], n + 1),
            ("SET.union", vec![base.clone(), numbers(&[8, 9])], n + 1),
            ("SET.union", vec![numbers(&[8, 9]), base.clone()], n + 1),
            (
                "SET.difference",
                vec![base.clone(), numbers(&[8, 9])],
                n - 1,
            ),
            ("SET.intersection", vec![base.clone(), numbers(&[8, 9])], 1),
            ("SET.intersection", vec![numbers(&[8, 9]), base.clone()], 1),
        ] {
            let mut result = None;
            let summaries = crate::term::items::element_summaries_during(|| {
                result = Some(hook(name, &arguments));
            });
            let Some(BuiltinResult::Value(result)) = result else {
                panic!("{name}: {result:?}");
            };
            let TermKind::Set { elements, .. } = result.kind() else {
                panic!("{name}: {result:?}");
            };
            assert_eq!(elements.len(), size, "{name}");
            assert!(
                summaries <= 2 * leaf,
                "{name}: {summaries} element summaries for one edit of leaves of at most {leaf}"
            );
        }
        assert_eq!(
            hook("SET.concat", &[base.clone(), numbers(&[8])]),
            BuiltinResult::Bottom(Undefinedness::Stated)
        );
        assert_eq!(
            hook("SET.concat", &[numbers(&[2 * ELEMENTS]), base]),
            BuiltinResult::Bottom(Undefinedness::Stated)
        );
    }

    fn hook(name: &str, arguments: &[Term]) -> BuiltinResult {
        super::super::evaluate_hook(name, arguments)
            .unwrap()
            .unwrap()
    }

    /// A constructor application `name(argument)` of sort `KItem` on an `Int`: an ordinary
    /// constructor, its one value stated (form F1) as a kompiled text states it.
    fn applied(name: &str, argument: Term) -> Term {
        let mut symbol = crate::term::Symbol::constructor(
            name,
            vec![Sort::simple("SortInt")],
            Sort::simple("SortKItem"),
        );
        symbol.attributes =
            symbol
                .attributes
                .with_stated_facts(crate::term::StatedSymbolFacts::new(
                    true,
                    false,
                    BTreeSet::new(),
                ));
        Term::application(Arc::new(symbol), Vec::new(), vec![argument])
    }

    /// The constructor-like element `n` of the pool the union tests draw from: domain values
    /// and constructor applications, so that sets mix kinds of terms.
    fn pooled(n: u8) -> Term {
        if n.is_multiple_of(2) {
            item(&n.to_string())
        } else {
            applied(
                "c",
                Term::raw_domain_value(Sort::simple("SortInt"), n.to_string()),
            )
        }
    }

    /// `S1 |Set S2` as the `domains.md` equation computes it: `S1 (S2 -Set S1)`.
    fn union_by_equation(left: &Term, right: &Term) -> BuiltinResult {
        let BuiltinResult::Value(missing) = hook("SET.difference", &[right.clone(), left.clone()])
        else {
            return BuiltinResult::NotApplicable;
        };
        hook("SET.concat", &[left.clone(), missing])
    }

    proptest::proptest! {
        #![proptest_config(proptest::prelude::ProptestConfig::with_cases(64))]

        /// On closed sets of constructor-like elements of one kind only (domain values, or
        /// constructor applications), the hook gives the set the equation gives, the set of the
        /// elements of both, whether the operands overlap, nest, or are disjoint. A `SortKItem`
        /// domain value against a constructor's application of that sort is apart under no
        /// reading of kk:t396-ctor-attribute-alone (its (13)), so where both kinds meet a
        /// missing element may be one of the other operand's: the hook decides nothing there,
        /// or the union of the texts where every missing element is separated from the other
        /// operand's elements anyway. The equation's difference may stay undecided where the
        /// hook is not: `{c(5)} |Set {0, c(5)}` misses nothing, while `{0, c(5)} -Set {c(5)}`
        /// asks whether `0` is `c(5)`.
        #[test]
        fn union_of_constructor_like_sets_is_the_equations_set(
            left in proptest::collection::btree_set(0..16_u8, 0..10),
            right in proptest::collection::btree_set(0..16_u8, 0..10),
        ) {
            let build = |chosen: &BTreeSet<u8>| {
                Term::set(set_definition(), chosen.iter().copied().map(pooled).collect(), None)
            };
            let (left_set, right_set) = (build(&left), build(&right));
            let union = hook("SET.union", &[left_set.clone(), right_set.clone()]);
            let texts = BuiltinResult::Value(build(&left.union(&right).copied().collect()));
            let both = || left.iter().chain(&right);
            if both().all(|n| n.is_multiple_of(2)) || both().all(|n| !n.is_multiple_of(2)) {
                proptest::prop_assert_eq!(&union, &union_by_equation(&left_set, &right_set));
                proptest::prop_assert_eq!(union, texts);
            } else {
                proptest::prop_assert!(
                    union == texts || union == BuiltinResult::NotApplicable,
                    "{:?}",
                    union
                );
            }
        }
    }

    #[test]
    fn union_keeps_a_common_element_once_and_takes_an_empty_operand_as_no_element() {
        let cases = [
            (set(&["a", "b"]), set(&["b", "c"]), set(&["a", "b", "c"])),
            (set(&["a", "b"]), set(&["a", "b"]), set(&["a", "b"])),
            (set(&["a"]), set(&["a", "b", "c"]), set(&["a", "b", "c"])),
            (
                set(&["a", "c"]),
                set(&["b", "d"]),
                set(&["a", "b", "c", "d"]),
            ),
            (set(&[]), set(&["a"]), set(&["a"])),
            (set(&["a"]), set(&[]), set(&["a"])),
            (set(&[]), set(&[]), set(&[])),
        ];
        for (left, right, expected) in cases {
            assert_eq!(
                hook("SET.union", &[left.clone(), right.clone()]),
                BuiltinResult::Value(expected),
                "{left:?} |Set {right:?}"
            );
        }
    }

    /// An element that may or may not equal one of the other operand's, or a rest whose
    /// elements are not seen, leaves the union's elements undecided: the hook gives no result
    /// and the equation applies as before.
    #[test]
    fn union_with_a_symbolic_element_or_a_rest_gives_no_result() {
        let element_sort = Sort::simple("SortKItem");
        let variable = Term::variable(Variable::new("X", element_sort));
        let symbolic_application = applied(
            "c",
            Term::variable(Variable::new("A", Sort::simple("SortInt"))),
        );
        let rest = Term::variable(Variable::new("REST", Sort::simple("SortSet")));
        let closed = set(&["a", "b"]);
        let undecided = [
            Term::set(set_definition(), vec![variable], None),
            Term::set(
                set_definition(),
                vec![symbolic_application, item("a")],
                None,
            ),
            Term::set(set_definition(), vec![item("c")], Some(rest.clone())),
            Term::set(set_definition(), Vec::new(), Some(rest.clone())),
            rest,
        ];
        for operand in undecided {
            for arguments in [
                [operand.clone(), closed.clone()],
                [closed.clone(), operand.clone()],
            ] {
                assert_eq!(
                    hook("SET.union", &arguments),
                    BuiltinResult::NotApplicable,
                    "{arguments:?}"
                );
            }
        }
    }

    fn choice_of(set: Term) -> BuiltinResult {
        super::super::evaluate_hook("SET.choice", &[set])
            .unwrap()
            .unwrap()
    }

    /// The empty set has no element, and `choice` is partial: the application is undefined.
    /// `Set2List` and `choice` of two or more constructor-like elements are `order` and `item`;
    /// of one element they are determined.
    #[test]
    fn set_listings_and_choices_of_several_elements_are_order_and_item() {
        let of = |elements: &[Term]| Term::set(set_definition(), elements.to_vec(), None);
        let class = |hook: &str, set: Term| {
            crate::builtin::chosen_value(hook, &[set], crate::builtin::HookOutcome::Unknown, false)
                .map(|chosen| chosen.class)
        };
        let two = of(&[Term::int(1), Term::int(2)]);
        let one = of(&[Term::int(1)]);
        assert_eq!(
            class("SET.set2list", two.clone()),
            Some(crate::builtin::ChosenClass::Order)
        );
        assert_eq!(
            class("SET.choice", two),
            Some(crate::builtin::ChosenClass::Item)
        );
        assert_eq!(class("SET.set2list", one.clone()), None);
        assert_eq!(class("SET.choice", one), None);
    }

    /// kk:t206-collection-order-choice (4): `choice(.Set)` is the open point
    /// collection-order-and-choice, whose default `empty-no-value` a default-mode run takes and
    /// records; a strict run stops there. (Moved: it was a silent `\bottom`.) The evaluator's own
    /// member at two elements (the context-free evaluation, no execution's) stops nothing and
    /// records no reading: only an execution that takes it stops a strict run
    /// (`hook_open_points` of the backend's tests).
    #[test]
    fn choice_of_the_empty_collection_is_the_open_point() {
        use crate::builtin::open_point_scopes::{assert_reads, in_mode};
        use crate::open_point::{EMPTY_NO_VALUE, OpenPoint, ReadingMode};
        let point = OpenPoint::COLLECTION_ORDER_AND_CHOICE;
        let choice = |set: Term| {
            super::super::evaluate_hook("SET.choice", &[set])
                .unwrap()
                .map_err(Into::into)
        };
        assert_reads(
            point,
            EMPTY_NO_VALUE,
            &BuiltinResult::Bottom(Undefinedness::Stated),
            || choice(set(&[])),
        );
        let two = Term::set(set_definition(), vec![Term::int(1), Term::int(2)], None);
        for mode in [ReadingMode::Strict, ReadingMode::Default] {
            assert_eq!(
                in_mode(mode, || choice(two.clone())),
                Ok((BuiltinResult::Value(Term::int(1)), vec![])),
                "{mode:?}"
            );
        }
    }

    /// A set of one element has that element, which every admitted choice gives, also when it is
    /// a variable; with a rest beside it the set may hold other elements, so the application
    /// waits.
    #[test]
    fn choice_of_a_one_item_collection_is_its_item_even_symbolic() {
        assert_eq!(choice_of(set(&["a"])), BuiltinResult::Value(item("a")));
        let x = Term::variable(Variable::new("X", Sort::simple("SortKItem")));
        assert_eq!(
            choice_of(Term::set(set_definition(), vec![x.clone()], None)),
            BuiltinResult::Value(x.clone())
        );
        let rest = Term::variable(Variable::new("R", Sort::simple("SortSet")));
        assert_eq!(
            choice_of(Term::set(set_definition(), vec![x], Some(rest.clone()))),
            BuiltinResult::NotApplicable
        );
        assert_eq!(choice_of(rest), BuiltinResult::NotApplicable);
    }

    /// The first element `Set2List` lists of `set`, which lists in the set's stored order.
    fn first_listed_element(set: &Term) -> Term {
        let Ok(Some(list)) = to_list(std::slice::from_ref(set), into(&lists())) else {
            panic!("Set2List of {set:?} is not evaluated");
        };
        let TermKind::List { heads, .. } = list.kind() else {
            panic!("Set2List of {set:?} is no list: {list:?}");
        };
        heads.first().expect("an element").clone()
    }

    /// `choice` of a closed set of two or more constructor-like elements is the element
    /// `Set2List` lists first, k-rust's documented order (the decimal text order for `Int`
    /// elements). The stored order is a function of the set's value: the same set built by
    /// concatenations in either order, or with two spellings of one `Float` element, gives the
    /// same element. A symbolic element beside others, or an opaque rest, may put another
    /// element first in an instance, so the application waits.
    #[test]
    fn choice_is_the_first_element_set2list_lists() {
        let of = |elements: &[Term]| Term::set(set_definition(), elements.to_vec(), None);
        let int = |value: i64| Term::int(value);
        let three = of(&[int(3), int(1), int(2)]);
        assert_eq!(choice_of(three.clone()), BuiltinResult::Value(int(1)));
        assert_eq!(first_listed_element(&three), int(1));
        let text_order = of(&[int(10), int(2)]);
        assert_eq!(choice_of(text_order.clone()), BuiltinResult::Value(int(10)));
        assert_eq!(first_listed_element(&text_order), int(10));
        let concatenated = |first: &Term, second: &Term| {
            let BuiltinResult::Value(set) = hook("SET.concat", &[first.clone(), second.clone()])
            else {
                panic!("the concatenation is evaluated");
            };
            set
        };
        let (ten, two) = (of(&[int(10)]), of(&[int(2)]));
        assert_eq!(
            choice_of(concatenated(&ten, &two)),
            choice_of(concatenated(&two, &ten))
        );
        let float = |text: &str| {
            Term::domain_value_of(
                crate::term::DomainKind::Float,
                Sort::simple("SortFloat"),
                text,
            )
        };
        let written = of(&[float("2.0"), float("1.5")]);
        let respelled = of(&[float("0.2e1"), float("1.5")]);
        assert_eq!(choice_of(written.clone()), choice_of(respelled));
        assert_eq!(
            choice_of(written.clone()),
            BuiltinResult::Value(first_listed_element(&written))
        );
        let x = Term::variable(Variable::new("X", Sort::simple("SortKItem")));
        let rest = Term::variable(Variable::new("R", Sort::simple("SortSet")));
        for undecided in [
            of(&[int(1), x]),
            Term::set(set_definition(), vec![int(1), int(2)], Some(rest)),
        ] {
            assert_eq!(
                choice_of(undecided.clone()),
                BuiltinResult::NotApplicable,
                "{undecided:?}"
            );
        }
    }

    /// `SET.difference` and `SET.concat` of sets whose elements differ only at hookless
    /// literals rest on kk:t440-hookless-token-dv: the kept elements are apart from the removed
    /// ones and the concatenated ones from each other (sentence (a)), a removed element is one
    /// element (sentence (b)). Each reads the point only where it answers. Where the result
    /// does not fit the declared collection (an element sort the elements are not of, an opaque
    /// rest of another set sort), the hook gives no answer, which rests on no reading: a
    /// default-mode run records nothing and a strict run does not stop. Moved: each hook asked
    /// the point before it built the result.
    #[test]
    fn hookless_elements_are_read_only_where_the_hook_answers() {
        use crate::builtin::open_point_scopes::assert_reads_only_where_answering;
        use crate::open_point::{DISTINCT_ELEMENTS, OpenPoint};
        let point = OpenPoint::HOOKLESS_TOKEN_LITERAL;
        let hookless = |text: &str| {
            Term::domain_value_of(
                crate::term::DomainKind::Token,
                Sort::simple("SortKItem"),
                text,
            )
        };
        let (k1, k2) = (hookless("k1"), hookless("k2"));
        let other_elements = CollectionMetadata::Set(Arc::new(ListDefinition {
            element_sort: Sort::simple("SortOther"),
            ..(*shape("SortOtherSet")).clone()
        }));
        let other_sort = CollectionMetadata::Set(shape("SortSetB"));

        let left = Term::set(
            set_definition(),
            vec![k1.clone(), k2.clone(), item("a")],
            None,
        );
        let right = Term::set(set_definition(), vec![k1.clone()], None);
        let kept = Term::set(set_definition(), vec![k2.clone(), item("a")], None);
        let library = sets();
        let difference_in = |declared: &CollectionMetadata| {
            difference(&[left.clone(), right.clone()], None, into(declared)).unwrap()
        };
        assert_reads_only_where_answering(point, DISTINCT_ELEMENTS, Some(Some(kept)), None, || {
            difference_in(&library)
        });
        assert_reads_only_where_answering(point, DISTINCT_ELEMENTS, None, None, || {
            difference_in(&other_elements)
        });

        let rest = Term::variable(Variable::new("R", Sort::simple("SortSet")));
        let left = Term::set(set_definition(), vec![k1.clone()], Some(rest.clone()));
        let right = Term::set(set_definition(), vec![k2.clone()], None);
        let united = Term::set(set_definition(), vec![k1, k2], Some(rest));
        let concat_in = |declared: &CollectionMetadata| {
            concat(&[left.clone(), right.clone()], into(declared)).unwrap()
        };
        assert_reads_only_where_answering(
            point,
            DISTINCT_ELEMENTS,
            Some(BuiltinResult::Value(united)),
            BuiltinResult::NotApplicable,
            || concat_in(&library),
        );
        assert_reads_only_where_answering(
            point,
            DISTINCT_ELEMENTS,
            None,
            BuiltinResult::NotApplicable,
            || concat_in(&other_sort),
        );
    }
}
