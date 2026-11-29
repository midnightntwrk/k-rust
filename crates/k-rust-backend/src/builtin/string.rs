//! Deterministic `STRING` hooks: per-call operations on strings.

use super::Undefinedness;
use num_bigint::{BigInt, Sign};
use num_traits::ToPrimitive;

use k_rust_kore::kore::ast::KoreString;
use k_rust_kore::kore::string::LiteralEncoding;
use k_rust_kore::names::BuiltinSort;

use super::{
    BuiltinResult, DeclarationFacts, HookResult, Stated, UnsupportedHookReason, bool_term,
    expect_arity, int_term, read_int,
};
use crate::{
    definition::DomainValueBound,
    externalize,
    term::{
        DomainKind, Sort, Term, TermKind,
        domain::{TextRejection, validate_text},
    },
};

/// The application a `STRING` hook evaluates, beyond its arguments: its declared result sort,
/// the declarations of the definition it belongs to, and whether its symbol is declared `total`.
#[derive(Clone, Copy)]
pub(super) struct Declaration<'a> {
    pub(super) result_sort: Option<&'a Sort>,
    pub(super) facts: Option<&'a dyn DeclarationFacts<Sort = Sort>>,
    pub(super) total: bool,
}

pub(super) fn evaluate(
    hook: &str,
    arguments: &[Term],
    declaration: Declaration<'_>,
) -> HookResult<BuiltinResult> {
    match hook {
        "STRING.eq" => compare(hook, arguments, |left, right| left == right),
        "STRING.ne" => compare(hook, arguments, |left, right| left != right),
        "STRING.lt" => compare(hook, arguments, |left, right| left < right),
        "STRING.le" => compare(hook, arguments, |left, right| left <= right),
        "STRING.gt" => compare(hook, arguments, |left, right| left > right),
        "STRING.ge" => compare(hook, arguments, |left, right| left >= right),
        "STRING.concat" => concatenate(arguments),
        "STRING.substr" => substring(arguments),
        "STRING.length" => length(arguments),
        "STRING.countAllOccurrences" => count_all_occurrences(arguments),
        "STRING.replaceAll" => replace_all(arguments),
        "STRING.find" => find(arguments, false),
        "STRING.rfind" => find(arguments, true),
        "STRING.string2base" => string_to_base(arguments),
        "STRING.base2string" => base_to_string(arguments),
        "STRING.string2int" => string_to_int(arguments),
        "STRING.int2string" => int_to_string(arguments),
        "STRING.chr" => chr(arguments),
        "STRING.ord" => ord(arguments),
        "STRING.token2string" => token_to_string(arguments),
        "STRING.string2token" => string_to_token(arguments, declaration),
        // The conversions between a `Float` and its literal text (`builtin::float`).
        "STRING.string2float" | "STRING.float2string" => super::float::evaluate(hook, arguments),
        _ => Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::NotImplemented,
        )),
    }
}

fn compare(
    hook: &str,
    arguments: &[Term],
    comparison: impl Fn(&[u8], &[u8]) -> bool,
) -> HookResult<BuiltinResult> {
    expect_arity(hook, arguments, 2)?;
    // A term compared with itself: each comparison is reflexive (`==String`, `<=String`,
    // `>=String`) or irreflexive (`=/=String`, `<String`, `>String`) on every string, so its value
    // is the one it has on any string equal to itself, such as the empty one, wherever the term is
    // defined. The application is strict; the caller states the argument's definedness
    // (`simplify::hook_argument_definedness`). A domain value is read below instead: a payload
    // that is not UTF-8 is no `String` value, so no comparison of it is evaluated.
    if arguments[0] == arguments[1] && !matches!(arguments[0].kind(), TermKind::DomainValue { .. })
    {
        return Ok(BuiltinResult::Value(bool_term(comparison(&[], &[]))));
    }
    let Some((left, right)) = read_string(&arguments[0]).zip(read_string(&arguments[1])) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    // UTF-8 orders byte strings as it orders the code point sequences they encode.
    let holds = comparison(left.as_bytes(), right.as_bytes());
    // In the byte sense two different strings may be one ("Ā", "\xc4\x80") and order
    // otherwise ("Ā" below "\xc5").
    let rests = (holds_above_255(left) || holds_above_255(right))
        && comparison(&byte_spelling(left), &byte_spelling(right)) != holds;
    above_255(rests, &arguments[0], || {
        Ok(BuiltinResult::Value(bool_term(holds)))
    })
}

fn concatenate(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("STRING.concat", arguments, 2)?;
    let Some((left, right)) = read_string(&arguments[0]).zip(read_string(&arguments[1])) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let mut result = String::with_capacity(left.len().saturating_add(right.len()));
    result.push_str(left);
    result.push_str(right);
    Ok(BuiltinResult::Value(string_term(result)))
}

/// `substrString(S, START, END)`, the code points of `S` in `[START..END)`. `domains.md` declares
/// it `total` and says it "is only defined on valid indices (i.e., it is defined when
/// `startIndex < endIndex` and `endIndex` is less than or equal to the string length)". A `total`
/// symbol has a value on every argument, so "only defined" cannot exclude one: outside the valid
/// indices the application is defined and the text gives it no value.
/// - `0 <= START < END <= lengthString(S)`: the described substring.
/// - `START == END`: `START < END` fails, so the empty range is outside this sentence, although
///   `[START..END)` holds no code point. At `0` and at `lengthString(S)` of a non-empty `S`,
///   `domains.md`'s own `replaceFirst` rule (STRING-COMMON, beside `substrString`'s
///   declaration), part of the hook's specification, fixes it nonetheless:
///   `replaceFirst(S, S, R)` "replaces exactly one ocurrence of the string, the first
///   occurrence" (`domains.md`:1844-1845), which gives `R`, and its rule (:1901-1903) gives
///   `substrString(S, 0, 0) +String R +String substrString(S, |S|, |S|)` (`findString(S, S, 0)`
///   is 0, a search from below the length), so both have length 0 and are `""` in every model
///   (kk:t171-substr-empty-range, the edge empty ranges). Every other empty range is the open
///   point substr-empty-range-inside (kk:t171-substr-empty-range), whose default `empty-range`
///   gives `""` ([`empty_range_inside`]):
///   - strictly inside the string (`0 < START == END < lengthString(S)`), where no `domains.md`
///     text or rule reaches the application (the rules of `replaceFirst`, `replace`,
///     `countAllOccurrences`, `findChar` and `rfindChar` take a prefix from 0 or a suffix up to
///     the length);
///   - `(0, 0)` of `""`, the empty string's one empty range: the edge derivation does not reach
///     it, since at `S = ""` its search would start at the length, and `substrString` is no
///     search, so its value there rests on `empty-range` and on no reading of a search from the
///     length;
///   - an empty range below 0 or past the length: kk:t182-substr-past-length and
///     kk:t183-substr-negative-start both take `START < END` and leave `START == END` to
///     kk:t171-substr-empty-range, whose reading `empty-range` speaks of every empty range.
/// - `END < START`, at every such pair, below 0 or past the length included: the open point
///   substr-start-after-end (kk:t170-substr-invalid-indices), whose default `empty-string` gives
///   `""`, the interval `[START..END)` holding no index ([`start_after_end`]).
/// - `START < 0` and `START < END`, whatever `END` is: the open point substr-negative-start
///   (kk:t183-substr-negative-start); and `0 <= START < END` with `END` past the length: the
///   open point substr-end-past-length (kk:t182-substr-past-length). The two sets of pairs are
///   disjoint, so an instance meets one point. The default of each, `characters-in-range`, gives
///   the code points of `S` at the indices of `[START..END)` that exist: both ends clamped into
///   `[0, lengthString(S)]` ([`characters_in_range`]). The point is chosen from the indices as
///   given, before any clamping.
fn substring(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("STRING.substr", arguments, 3)?;
    let Some(value) = read_string(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let Some((start, end)) = read_int(&arguments[1]).zip(read_int(&arguments[2])) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let length = BigInt::from(value.chars().count());
    if start > end {
        return start_after_end(&arguments[1]);
    }
    if start == end {
        if length.sign() != Sign::NoSign && (start.sign() == Sign::NoSign || start == length) {
            return Ok(BuiltinResult::Value(string_term("")));
        }
        return empty_range_inside(&arguments[1]);
    }
    if start.sign() == Sign::Minus {
        return characters_in_range(
            crate::open_point::OpenPoint::SUBSTR_NEGATIVE_START,
            value,
            (&start, &end),
            &arguments[1],
        );
    }
    if end > length {
        return characters_in_range(
            crate::open_point::OpenPoint::SUBSTR_END_PAST_LENGTH,
            value,
            (&start, &end),
            &arguments[1],
        );
    }
    let substring = code_points(value, &start, &end);
    // `0 <= START < END <= lengthString(S)`, within the byte length too: the byte sense takes
    // the bytes at `[START..END)`.
    let rests = holds_above_255(value) && {
        let (from, to) = (start.to_usize(), end.to_usize());
        from.zip(to).is_none_or(|(from, to)| {
            byte_spelling(substring) != byte_spelling(value).get(from..to).unwrap_or_default()
        })
    };
    above_255(rests, &arguments[0], || {
        Ok(BuiltinResult::Value(string_term(substring)))
    })
}

/// The code points of `value` at the indices of `[start..end)` that exist: both ends clamped
/// into `[0, lengthString(value)]`, as integers of any size.
fn code_points<'a>(value: &'a str, start: &BigInt, end: &BigInt) -> &'a str {
    let offset = |index: &BigInt| {
        if index.sign() == Sign::Minus {
            return 0;
        }
        index
            .to_usize()
            .and_then(|unit| {
                code_point_offsets(value)
                    .chain(std::iter::once(value.len()))
                    .nth(unit)
            })
            .unwrap_or(value.len())
    };
    let (start, end) = (offset(start), offset(end));
    if start >= end { "" } else { &value[start..end] }
}

/// `substrString(S, START, END)` at `START < END` off `0 <= START < END <= lengthString(S)`
/// (`at` the start index): `point` is substr-negative-start or substr-end-past-length
/// ([`substring`]). The reading `characters-in-range` gives the code points of `S` at the
/// indices of `[START..END)` that exist ([`code_points`]), and `rest` names none; read as
/// [`start_after_end`] is.
fn characters_in_range(
    point: crate::open_point::OpenPoint,
    value: &str,
    (start, end): (&BigInt, &BigInt),
    at: &Term,
) -> HookResult<BuiltinResult> {
    let reading = crate::open_point::chosen_reading(point, false);
    super::at_open_point(point, &[reading], at, || {
        (reading? == crate::open_point::CHARACTERS_IN_RANGE).then(|| {
            Stated::Answer(BuiltinResult::Value(string_term(code_points(
                value, start, end,
            ))))
        })
    })
}

/// `substrString(S, START, END)` at `START > END` (`at` the start index): the open point
/// substr-start-after-end (kk:t170-substr-invalid-indices). The symbol is total, and the range
/// sentence's interval `[START..END)` holds no index there; under the default `empty-string`
/// the value is `""`, and `rest` names none. The reading the parameter's choice takes is read
/// as `super::at_open_point` says: a default-mode run takes it, records it and gives `""`; a
/// strict run stops; work that must hold in every reading leaves the application unevaluated.
fn start_after_end(at: &Term) -> HookResult<BuiltinResult> {
    empty_at_open_point(
        crate::open_point::OpenPoint::SUBSTR_START_AFTER_END,
        crate::open_point::EMPTY_STRING,
        at,
    )
}

/// `substrString(S, I, I)` at every empty range but `0` and `lengthString(S)` of a non-empty `S`
/// (`at` the start index): `0 < I < lengthString(S)`, `(0, 0)` of `""`, and any `I` below 0 or
/// past the length; the open point substr-empty-range-inside
/// (kk:t171-substr-empty-range) ([`substring`]). Under the default `empty-range` the
/// value is `""`, and `rest` names none; read as [`start_after_end`] is.
fn empty_range_inside(at: &Term) -> HookResult<BuiltinResult> {
    empty_at_open_point(
        crate::open_point::OpenPoint::SUBSTR_EMPTY_RANGE_INSIDE,
        crate::open_point::EMPTY_RANGE,
        at,
    )
}

/// `substrString` at `point`, where the reading `empty` gives `""` and every other reading
/// names no value (`super::at_open_point`).
fn empty_at_open_point(
    point: crate::open_point::OpenPoint,
    empty: &'static str,
    at: &Term,
) -> HookResult<BuiltinResult> {
    let reading = crate::open_point::chosen_reading(point, false);
    super::at_open_point(point, &[reading], at, || {
        (reading? == empty).then(|| Stated::Answer(BuiltinResult::Value(string_term(""))))
    })
}

fn length(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("STRING.length", arguments, 1)?;
    let Some(value) = read_string(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    // A code point above U+00FF is two to four bytes in the byte sense.
    above_255(holds_above_255(value), &arguments[0], || {
        Ok(BuiltinResult::Value(int_term(BigInt::from(
            value.chars().count(),
        ))))
    })
}

/// `countAllOccurrences(S, N)` is the number of occurrences of `N` in `S` found from the left,
/// each search starting after the previous match: the `domains.md` equations count one at the
/// first occurrence and continue on the rest of `S` after it. For an empty `N` those equations
/// give `countAllOccurrences(S, "") = 1 +Int countAllOccurrences(S, "")` (the empty needle is
/// found at 0 and nothing is consumed), which no integer satisfies, against the prose's count:
/// the registry row count-empty-needle, a departure decided `rest`, read at [`empty_needle`]
/// whatever `S` is, a symbolic one included; the unevaluated application also keeps the
/// simplifier from applying the diverging equations.
///
/// Where two occurrences of a non-empty `N` overlap, the prose's count of the indices `N`
/// occurs at and the equations' count from the left differ (string-count-overlapping-occurrences,
/// decided `rest`): a default-mode run takes krust's pick `left-to-right`, the equations' count,
/// and records it; a strict run stops; work that must hold in every reading leaves the
/// application unevaluated. Where the two counts agree no reading is taken.
///
/// Matching the UTF-8 of `N` in the UTF-8 of `S` finds exactly the occurrences that start and end
/// on code point boundaries, since no code point's encoding starts inside another's.
fn count_all_occurrences(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("STRING.countAllOccurrences", arguments, 2)?;
    // At a haystack holding a code point above U+00FF the byte sense counts `""` before each of
    // its bytes and after the last, `m + 1` and not `n + 1`.
    let wide = read_string(&arguments[0]).is_some_and(holds_above_255);
    if let Some(answer) = empty_needle(COUNT_PICK.0, &[COUNT_PICK], &arguments[1], wide, || {
        let haystack = read_string(&arguments[0])?;
        Some(BuiltinResult::Value(int_term(
            BigInt::from(haystack.chars().count()) + 1,
        )))
    }) {
        return answer;
    }
    let Some((haystack, needle)) = read_string(&arguments[0]).zip(read_string(&arguments[1]))
    else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let count = haystack.matches(needle).count();
    let rests = (holds_above_255(haystack) || holds_above_255(needle))
        && byte_occurrences(&byte_spelling(haystack), &byte_spelling(needle))?.len() != count;
    // Where occurrences overlap, the prose's count of every index an occurrence starts at and
    // the equations' count from the left differ: string-count-overlapping-occurrences, decided
    // `rest`, where a default-mode run takes krust's pick `left-to-right`, `count`.
    if occurrences_at_every_index(haystack, needle)? != count {
        let coupled: &[(crate::open_point::OpenPoint, &'static str)] = if rests {
            &[(
                crate::open_point::OpenPoint::STRING_CODE_POINT_ABOVE_255,
                CODE_POINTS,
            )]
        } else {
            &[]
        };
        return rest_at(
            crate::open_point::OpenPoint::STRING_COUNT_OVERLAPPING_OCCURRENCES,
            LEFT_TO_RIGHT,
            &[],
            coupled,
            &arguments[0],
            i64::try_from(count).unwrap_or(i64::MAX),
        );
    }
    above_255(rests, &arguments[0], || {
        Ok(BuiltinResult::Value(int_term(BigInt::from(count))))
    })
}

/// string-count-overlapping-occurrences' krust pick, a reading of its entry and the mutant id of
/// its haskell and krust columns: `countAllOccurrences(S, N)` counts the occurrences found from
/// the left, each search resuming after the previous match, as the `domains.md` equations do.
const LEFT_TO_RIGHT: &str = "left-to-right";

/// The number of code point indices of `haystack` at which the non-empty `needle` occurs,
/// overlapping occurrences included (the entry's `every-index`). It differs from the count from
/// the left exactly where two occurrences overlap.
fn occurrences_at_every_index(haystack: &str, needle: &str) -> HookResult<usize> {
    let mut count = 0;
    for (step, offset) in code_point_offsets(haystack).enumerate() {
        if step % 1024 == 0 {
            crate::stop::check()?;
        }
        if haystack[offset..].starts_with(needle) {
            count += 1;
        }
    }
    Ok(count)
}

/// `replaceAll(S, N, R)` replaces the occurrences `countAllOccurrences(S, N)` counts, found from
/// the left without overlap, by `R` (the `domains.md` equation `replace(S, N, R,
/// countAllOccurrences(S, N))`); for an empty `N` that count, and so this value, is not
/// determined.
fn replace_all(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("STRING.replaceAll", arguments, 3)?;
    // At a haystack holding a code point above U+00FF the byte sense also puts a nonempty `R`
    // between the bytes of each such code point; an empty `R` gives `S` in both senses, and at a
    // haystack of code points up to U+00FF the two agree whatever `R` holds.
    let wide = read_string(&arguments[0]).is_some_and(holds_above_255)
        && read_string(&arguments[2]).is_some_and(|replacement| !replacement.is_empty());
    if let Some(answer) = empty_needle(
        REPLACE_PAST_LENGTH_PICK.0,
        &[REPLACE_PAST_LENGTH_PICK, COUNT_PICK],
        &arguments[1],
        wide,
        || {
            let (haystack, replacement) =
                read_string(&arguments[0]).zip(read_string(&arguments[2]))?;
            Some(replaced_at_every_position(haystack, replacement))
        },
    ) {
        return answer;
    }
    let (Some(haystack), Some(needle), Some(replacement)) = (
        read_string(&arguments[0]),
        read_string(&arguments[1]),
        read_string(&arguments[2]),
    ) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    // The result's length follows from the number of occurrences, which a caller with a bound on
    // the results it uses (`super::result_bound`) checks before the result is built: it can be
    // quadratic in the arguments' length.
    if let Some(bound) = super::result_bound() {
        let count = haystack.matches(needle).count() as u64;
        let bytes = (haystack.len() as u64 - count * needle.len() as u64)
            .saturating_add(count.saturating_mul(replacement.len() as u64));
        if bytes.saturating_mul(8) > bound {
            return Ok(BuiltinResult::Unsupported(
                UnsupportedHookReason::ResultTooLarge {
                    detail: format!(
                        "replaceAll gives a string of {bytes} bytes, beyond the caller's bound of \
                         {bound} bits"
                    ),
                },
            ));
        }
    }
    let replaced = haystack.replace(needle, replacement);
    let rests =
        (holds_above_255(haystack) || holds_above_255(needle) || holds_above_255(replacement)) && {
            let (bytes, needle) = (byte_spelling(haystack), byte_spelling(needle));
            let mut in_bytes = Vec::with_capacity(bytes.len());
            let mut from = 0;
            for at in byte_occurrences(&bytes, &needle)? {
                in_bytes.extend_from_slice(&bytes[from..at]);
                in_bytes.extend(byte_spelling(replacement));
                from = at + needle.len();
            }
            in_bytes.extend_from_slice(&bytes[from..]);
            byte_spelling(&replaced) != in_bytes
        };
    // Where two occurrences of the needle share a code point, the String the hook gives rests on
    // string-replace-overlapping-occurrences (kk:t785-replace-overlap, decided `rest`): krust
    // takes the occurrences from the left without overlap, the row's mutant
    // `consume-disjoint-matches`, which a default-mode run records. Two occurrences overlap
    // exactly where the occurrences at every index outnumber those found from the left.
    let overlapping =
        occurrences_at_every_index(haystack, needle)? != haystack.matches(needle).count();
    at_own_pick(
        crate::open_point::OpenPoint::STRING_REPLACE_OVERLAPPING_OCCURRENCES,
        CONSUME_DISJOINT_MATCHES,
        overlapping,
        &arguments[0],
        || {
            above_255(rests, &arguments[0], || {
                Ok(BuiltinResult::Value(string_term(replaced)))
            })
        },
    )
}

/// `replaceAll(S, "", R)` under krust's picks ([`empty_needle`]): `R` at each of the `n + 1`
/// positions at which `""` occurs, before each code point and after the last. A caller's bound on
/// the results it uses (`super::result_bound`) is checked first, as at a nonempty needle.
fn replaced_at_every_position(haystack: &str, replacement: &str) -> BuiltinResult {
    let positions = haystack.chars().count() as u64 + 1;
    if let Some(bound) = super::result_bound() {
        let bytes = (haystack.len() as u64)
            .saturating_add(positions.saturating_mul(replacement.len() as u64));
        if bytes.saturating_mul(8) > bound {
            return BuiltinResult::Unsupported(UnsupportedHookReason::ResultTooLarge {
                detail: format!(
                    "replaceAll gives a string of {bytes} bytes, beyond the caller's bound of \
                     {bound} bits"
                ),
            });
        }
    }
    let mut result = String::new();
    for character in haystack.chars() {
        result.push_str(replacement);
        result.push(character);
    }
    result.push_str(replacement);
    BuiltinResult::Value(string_term(result))
}

/// `countAllOccurrences(S, "")` (`point` count-empty-needle) or `replaceAll(S, "", R)` (`point`
/// replace-empty-needle, `also` count-empty-needle: it is `replace` at that count,
/// `domains.md`:1917), at every `S`, a symbolic one included; `None` at a needle that is not
/// the empty string. Both rows are departures that take `rest` here, coupled to where `""`
/// occurs: search-at-length's one shared choice, decided `rest`, whose two live senses (`""` at
/// the length or not) give different counts at every `S` (`n + 1` by the text, `n` by LLVM).
/// count-empty-needle's default is `rest`; replace-empty-needle's policy
/// `description-within-length-else-rest` picks `rest` at `replaceAll`, whose count is that rest
/// (no `description` states a value here, `chosen_reading`'s `stated` false).
///
/// At a haystack that is a value, a default-mode run takes krust's own picks at the three rows
/// (`picks`, `point`'s and `also`'s: count-empty-needle's `description`, `n + 1` occurrences of
/// `""`; replace-empty-needle's `description-past-length`, `R` before each code point and after
/// the last; search-at-length's `occurs-at-length`, the occurrence at the length those count),
/// records them, and gives `value`, what they give; it is `None` at a symbolic haystack, where
/// the run records the rows' `rest` and leaves the application unevaluated, defined (the symbols
/// are `total`) where its arguments are. A strict run stops at `point`
/// (`super::at_open_points`), and work that must hold in every reading leaves the application
/// so.
fn empty_needle(
    point: crate::open_point::OpenPoint,
    picks: &[(crate::open_point::OpenPoint, &'static str)],
    needle: &Term,
    wide: bool,
    value: impl FnOnce() -> Option<BuiltinResult>,
) -> Option<HookResult<BuiltinResult>> {
    use crate::open_point::{
        DESCRIPTION, OpenPoint, REST, chosen_or_picked, chosen_reading, is_krust_pick,
    };
    if !read_string(needle).is_some_and(str::is_empty) {
        return None;
    }
    // Only a default-mode run takes the picks (`chosen_or_picked`), so only it computes them.
    let value = (crate::open_point::current() == Some(crate::open_point::ReadingMode::Default))
        .then(value)
        .flatten();
    // Where the picks' value counts code points and the byte sense's differs (`wide`), it rests
    // on string-code-point-above-255 too, at krust's pick `code-points`.
    let code_points =
        (wide && value.is_some()).then_some((OpenPoint::STRING_CODE_POINT_ABOVE_255, CODE_POINTS));
    let readings: Vec<_> = picks
        .iter()
        .copied()
        .chain(std::iter::once((
            OpenPoint::SEARCH_AT_LENGTH,
            OCCURS_AT_LENGTH,
        )))
        .chain(code_points)
        .map(|(of, pick)| match value {
            Some(_) => (of, chosen_or_picked(of, false, pick)),
            None => (of, chosen_reading(of, false)),
        })
        .collect();
    let picked = readings
        .iter()
        .all(|(of, reading)| is_krust_pick(*of, *reading));
    Some(super::at_open_points(point, &readings, needle, || {
        if picked {
            return value.map(Stated::Answer);
        }
        readings
            .iter()
            .all(|(of, reading)| match *reading {
                Some(REST) => true,
                Some(DESCRIPTION) => *of != OpenPoint::SEARCH_AT_LENGTH,
                _ => false,
            })
            .then_some(Stated::Nothing)
    }))
}

/// count-empty-needle's krust pick, the entry's reading `description` ([`empty_needle`]).
const COUNT_PICK: (crate::open_point::OpenPoint, &str) = (
    crate::open_point::OpenPoint::COUNT_EMPTY_NEEDLE,
    crate::open_point::DESCRIPTION,
);
/// replace-empty-needle's krust pick where its policy gives `rest` (past the length, and at
/// `replaceAll`): `description-past-length`, a mutant id of the row's text column, `R` after the
/// last code point too. It is not the policy's `description`, which the registry decides only
/// within the length ([`empty_needle`]).
const REPLACE_PAST_LENGTH_PICK: (crate::open_point::OpenPoint, &str) = (
    crate::open_point::OpenPoint::REPLACE_EMPTY_NEEDLE,
    "description-past-length",
);

/// `findString(S, N, I)` is the first occurrence of N in S starting at or after code point I,
/// and `rfindString(S, N, I)` the last starting at or before it, -1 when there is none.
///
/// `domains.md` describes a search for an occurrence "starting at a certain `index`" of the
/// haystack, and "Returns `-1` if the substring is not found". The positions at which an
/// occurrence of a needle can start are `0..=lengthString(S)` (the empty needle occurs at the
/// length), the same range the section's valid indices give an end index (`endIndex` "less than
/// or equal to the string length"), so a start in it is a described search, the length
/// included. No value of `substrString` rests on this reading: `substrString("", 0, 0)` is the
/// empty string's one empty range, read at substr-empty-range-inside ([`substring`]).
/// The registry rows decide the rest:
/// - `findString` past the length is -1 at every needle, the empty one included (no occurrence
///   starts past the length, kk:t172-find-out-of-range, settled): no reading.
/// - A negative `I` is the open point find-negative-index for `findString` and rfind-below-zero
///   for `rfindString`, both decided `rest`, which names no value; a default-mode run takes
///   krust's picks there, `from-start` (`search(S, N, 0)`) and `bound-at-or-before` (-1)
///   ([`rest_at`]).
/// - Whether `""` occurs at the length `n` is search-at-length, decided `rest`, one shared
///   choice: `findString(S, "", n)` and `rfindString(S, "", I)` at `I >= n` read it, and
///   rfind also reads rfind-direction there; a default-mode run takes krust's pick
///   `occurs-at-length`, `n` at both ([`rest_at`]).
/// - `rfindString` takes rfind-direction's `at-or-before` wherever the last occurrence at or
///   before `I` and the last at or after it differ, past the length included, and records it
///   ([`directed`]); where the two agree it takes no reading. `rfindString(S, "", I)` at
///   `0 <= I < n` is such a place: `at-or-before` gives `I`, whether or not `""` occurs at the
///   length, and `at-or-after` the last occurrence of `""` at or after `I` (`n` where `""`
///   occurs at the length), so the reading is recorded there too.
///
/// `findChar` and `rfindChar` have no evaluator: their `domains.md` equations pass `I` to these
/// two hooks, so their points are read through them.
fn find(arguments: &[Term], reverse: bool) -> HookResult<BuiltinResult> {
    let hook = if reverse {
        "STRING.rfind"
    } else {
        "STRING.find"
    };
    expect_arity(hook, arguments, 3)?;
    let Some((haystack, needle)) = read_string(&arguments[0]).zip(read_string(&arguments[1]))
    else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let Some(start) = read_int(&arguments[2]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    use crate::open_point::OpenPoint;
    let at = &arguments[2];
    let length = BigInt::from(haystack.chars().count());
    let found = |index: i64| Ok(BuiltinResult::Value(int_term(BigInt::from(index))));
    // A code point index, where the byte sense counts bytes.
    let answered = |index: i64| -> HookResult<BuiltinResult> {
        let rests = (holds_above_255(haystack) || holds_above_255(needle))
            && byte_search(
                &byte_spelling(haystack),
                &byte_spelling(needle),
                &start,
                reverse,
            )? != Some(index);
        above_255(rests, &arguments[0], || found(index))
    };
    if start.sign() == Sign::Minus {
        if reverse {
            // krust's pick `bound-at-or-before`: no position at or before `I < 0`, so -1.
            return rest_at(
                OpenPoint::RFIND_BELOW_ZERO,
                BOUND_AT_OR_BEFORE,
                &[],
                &[],
                at,
                search(haystack, needle, &start, true)?,
            );
        }
        // krust's pick `from-start`: `search(S, N, 0)`. At the empty haystack and needle that
        // is 0, the length, so it rests on search-at-length too, read at krust's pick there.
        let mut coupled = Vec::new();
        if needle.is_empty() && haystack.is_empty() {
            coupled.push((OpenPoint::SEARCH_AT_LENGTH, OCCURS_AT_LENGTH));
        }
        let index = search(haystack, needle, &BigInt::from(0), false)?;
        // The search from 0 counts code points; where the byte sense's from 0 differs, the
        // value rests on string-code-point-above-255 too, at krust's pick `code-points`.
        if (holds_above_255(haystack) || holds_above_255(needle))
            && byte_search(
                &byte_spelling(haystack),
                &byte_spelling(needle),
                &BigInt::from(0),
                false,
            )? != Some(index)
        {
            coupled.push((OpenPoint::STRING_CODE_POINT_ABOVE_255, CODE_POINTS));
        }
        return rest_at(
            OpenPoint::FIND_NEGATIVE_INDEX,
            FROM_START,
            &[],
            &coupled,
            at,
            index,
        );
    }
    if needle.is_empty() && start >= length {
        if !reverse && start > length {
            // `""` occurs at no index past the length, in every reading.
            return answered(-1);
        }
        // Whether `""` occurs at the length: search-at-length's one shared choice, whose krust
        // pick `occurs-at-length` gives `n` here. rfind's value there turns on the direction
        // too (at or after the length only that occurrence can be found).
        let also: &[OpenPoint] = if reverse {
            &[OpenPoint::RFIND_DIRECTION]
        } else {
            &[]
        };
        let index = search(haystack, needle, &start, reverse)?;
        // The byte sense measures `I` against the byte length `m`: below it the search (at
        // rfind-direction's `at-or-before`) gives `I`, and at or past it `occurs-at-length`
        // gives `m`. Where that differs from the code-point value (`rfindString(S, "", I)` at a
        // wide `S` and `I >= n`, but `I = n < m`), the value rests on
        // string-code-point-above-255 too, at krust's pick `code-points`.
        let bytes = byte_spelling(haystack);
        let in_bytes = byte_search(&bytes, &[], &start, reverse)?
            .unwrap_or_else(|| i64::try_from(bytes.len()).unwrap_or(i64::MAX));
        let coupled: &[(OpenPoint, &'static str)] =
            if holds_above_255(haystack) && in_bytes != index {
                &[(OpenPoint::STRING_CODE_POINT_ABOVE_255, CODE_POINTS)]
            } else {
                &[]
            };
        return rest_at(
            OpenPoint::SEARCH_AT_LENGTH,
            OCCURS_AT_LENGTH,
            also,
            coupled,
            at,
            index,
        );
    }
    if !reverse {
        return answered(search(haystack, needle, &start, false)?);
    }
    let before = search(haystack, needle, &start, true)?;
    // `0 <= I < n` at the empty needle: `at-or-before` gives `I`, and `at-or-after` the last
    // occurrence of `""`, which rests on whether it occurs at the length; the directions are
    // read there whatever that choice is (KCore's search-at-length row).
    if !needle.is_empty() && before == last_at_or_after(haystack, needle, &start)? {
        return answered(before);
    }
    directed(before, at)
}

/// `rfindString(S, N, I)` where its two directions differ (`at` the start index): the open point
/// rfind-direction (kk:t245-rfind-direction, point direction), whose default `at-or-before`
/// gives `before`, the last occurrence at or before `I`; `at-or-after` would give the last at or
/// after it, a value krust does not compute (`super::at_open_point`).
fn directed(before: i64, at: &Term) -> HookResult<BuiltinResult> {
    let point = crate::open_point::OpenPoint::RFIND_DIRECTION;
    let reading = crate::open_point::chosen_reading(point, false);
    super::at_open_point(point, &[reading], at, || {
        (reading? == crate::open_point::AT_OR_BEFORE)
            .then(|| Stated::Answer(BuiltinResult::Value(int_term(BigInt::from(before)))))
    })
}

/// find-negative-index's krust pick (a mutant id of its own text and haskell columns):
/// `findString(S, N, I)` at `I < 0` is the first occurrence from 0.
const FROM_START: &str = "from-start";
/// rfind-below-zero's krust pick, the entry's reading: `rfindString(S, N, I)` at `I < 0` is -1,
/// no position being at or before `I`.
const BOUND_AT_OR_BEFORE: &str = "bound-at-or-before";
/// search-at-length's krust pick (a mutant id of its text column): `""` occurs at the length,
/// so `findString(S, "", n) = n` and `rfindString(S, "", I) = n` at `I >= n`.
const OCCURS_AT_LENGTH: &str = "occurs-at-length";
/// string-code-point-above-255's krust pick (the mutant id of its text, haskell and krust
/// columns): a String is a sequence of code points, and a hook answers on them.
const CODE_POINTS: &str = "code-points";
/// string-replace-overlapping-occurrences' krust pick (the mutant id of its text and haskell
/// columns): `replaceAll` replaces the occurrences found from the left, each search after the
/// previous match, so of two occurrences sharing a code point only the first is replaced.
const CONSUME_DISJOINT_MATCHES: &str = "consume-disjoint-matches";

/// The application at `point`, whose parameter is decided `rest`, beside the parameters of
/// `also`, whose readings the outcome rests on as well (`at` the argument holding the point). A
/// default-mode run takes krust's own pick there (`pick`, `crate::open_point::chosen_or_picked`)
/// with the picks of `coupled`, the rows its value rests on as well, records them all with the
/// readings of `also`, and gives `value`, the integer the picks give; a strict run stops at
/// `point`; work that must hold in every reading leaves the application unevaluated
/// (`super::at_open_points`).
fn rest_at(
    point: crate::open_point::OpenPoint,
    pick: &'static str,
    also: &[crate::open_point::OpenPoint],
    coupled: &[(crate::open_point::OpenPoint, &'static str)],
    at: &Term,
    value: i64,
) -> HookResult<BuiltinResult> {
    use crate::open_point::{REST, chosen_or_picked, chosen_reading, is_krust_pick};
    let own = chosen_or_picked(point, false, pick);
    let picked = is_krust_pick(point, own);
    let coupled: Vec<_> = coupled
        .iter()
        .filter(|_| picked)
        .map(|(other, pick)| (*other, chosen_or_picked(*other, false, pick)))
        .collect();
    let readings: Vec<_> = std::iter::once((point, own))
        .chain(
            also.iter()
                .map(|other| (*other, chosen_reading(*other, false))),
        )
        .chain(coupled.iter().copied())
        .collect();
    super::at_open_points(point, &readings, at, || match own? {
        REST => Some(Stated::Nothing),
        _ if picked && coupled.iter().all(|(of, taken)| is_krust_pick(*of, *taken)) => Some(
            Stated::Answer(BuiltinResult::Value(int_term(BigInt::from(value)))),
        ),
        _ => None,
    })
}

/// The last occurrence of `needle` in `haystack` at a code point position at least `start`
/// (`start >= 0`), or -1: `rfindString` under rfind-direction's `at-or-after` ([`find`]).
fn last_at_or_after(haystack: &str, needle: &str, start: &BigInt) -> HookResult<i64> {
    let start = usize::try_from(saturating_i64(start).max(0)).unwrap_or(usize::MAX);
    let mut starts = code_point_offsets(haystack).collect::<Vec<_>>();
    let units = starts.len();
    starts.push(haystack.len());
    for (step, unit) in (start.min(units + 1)..=units).rev().enumerate() {
        if step % 1024 == 0 {
            crate::stop::check()?;
        }
        if haystack[starts[unit]..].starts_with(needle) {
            return Ok(i64::try_from(unit).unwrap_or(i64::MAX));
        }
    }
    Ok(-1)
}

/// k-rust's `findString(haystack, needle, start)` (`reverse` false) or `rfindString` ([`find`]):
/// the code point index of the occurrence, or -1.
fn search(haystack: &str, needle: &str, start: &BigInt, reverse: bool) -> HookResult<i64> {
    if reverse && start.sign() == Sign::Minus {
        return Ok(-1);
    }
    let start = saturating_i64(start);
    let start = usize::try_from(start.max(0)).unwrap_or(usize::MAX);
    // `starts[unit]` is the byte offset at which code point `unit` starts, the end of the
    // haystack after the last. The UTF-8 of the needle occurring at the start of a code point
    // ends on the end of one, since no code point's encoding starts inside another's.
    let mut starts = code_point_offsets(haystack).collect::<Vec<_>>();
    let units = starts.len();
    starts.push(haystack.len());
    let occurs_at = |unit: usize| haystack[starts[unit]..].starts_with(needle);
    let candidates: Box<dyn Iterator<Item = usize>> = if reverse {
        Box::new((0..=start.min(units)).rev())
    } else {
        Box::new(start.min(units + 1)..=units)
    };
    let mut found = None;
    for (step, unit) in candidates.enumerate() {
        if step % 1024 == 0 {
            crate::stop::check()?;
        }
        if occurs_at(unit) {
            found = Some(unit);
            break;
        }
    }
    Ok(found
        .and_then(|index| i64::try_from(index).ok())
        .unwrap_or(-1))
}

/// Byte offsets at which the code points of a `String` value, stored as UTF-8, start.
fn code_point_offsets(value: &str) -> impl Iterator<Item = usize> + '_ {
    value.char_indices().map(|(offset, _)| offset)
}

/// Whether `value` holds a code point above U+00FF, where a `STRING` hook's answer may rest on
/// row string-code-point-above-255 ([`above_255`]).
fn holds_above_255(value: &str) -> bool {
    value.chars().any(|character| u32::from(character) > 0xff)
}

/// `value` in the sense of row string-code-point-above-255's mutant `utf8-bytes`: a String is a
/// sequence of bytes, each code point up to U+00FF the one byte of its number and each above it
/// the bytes of its UTF-8 encoding. The sense is not injective: `"Ā"` and `"\xc4\x80"` are
/// both `C4 80` in it, where the code-point sense holds two different strings. At a string whose
/// code points are all at most U+00FF the two senses agree on every operation, being the same
/// sequence of numbers.
fn byte_spelling(value: &str) -> Vec<u8> {
    let mut bytes = Vec::with_capacity(value.len());
    for character in value.chars() {
        match u8::try_from(u32::from(character)) {
            Ok(byte) => bytes.push(byte),
            Err(_) => bytes.extend_from_slice(character.encode_utf8(&mut [0; 4]).as_bytes()),
        }
    }
    bytes
}

/// The starts of the occurrences of the non-empty `needle` in `haystack` found from the left,
/// each search after the previous match: `countAllOccurrences` and `replaceAll` in the byte
/// sense ([`byte_spelling`]).
fn byte_occurrences(haystack: &[u8], needle: &[u8]) -> HookResult<Vec<usize>> {
    let mut starts = Vec::new();
    let mut at = 0;
    while !needle.is_empty() && at + needle.len() <= haystack.len() {
        if at % 1024 == 0 {
            crate::stop::check()?;
        }
        if haystack[at..].starts_with(needle) {
            starts.push(at);
            at += needle.len();
        } else {
            at += 1;
        }
    }
    Ok(starts)
}

/// `findString` (`reverse` false) or `rfindString` at `start >= 0` in the byte sense
/// ([`byte_spelling`]), the reverse search taking rfind-direction's decided `at-or-before`:
/// the byte index of the occurrence, or -1. `None` where that search asks whether `""` occurs
/// at the length, search-at-length's point, which gives the byte sense no value to compare.
fn byte_search(
    haystack: &[u8],
    needle: &[u8],
    start: &BigInt,
    reverse: bool,
) -> HookResult<Option<i64>> {
    let start = usize::try_from(saturating_i64(start).max(0)).unwrap_or(usize::MAX);
    let length = haystack.len();
    let index = |index: usize| i64::try_from(index).unwrap_or(i64::MAX);
    if needle.is_empty() {
        return Ok(match (reverse, start.cmp(&length)) {
            (false, std::cmp::Ordering::Greater) => Some(-1),
            (_, std::cmp::Ordering::Less) => Some(index(start)),
            _ => None,
        });
    }
    let Some(last) = length.checked_sub(needle.len()) else {
        return Ok(Some(-1));
    };
    let candidates: Box<dyn Iterator<Item = usize>> = if reverse {
        Box::new((0..=start.min(last)).rev())
    } else {
        Box::new(start..=last)
    };
    for (step, at) in candidates.enumerate() {
        if step % 1024 == 0 {
            crate::stop::check()?;
        }
        if haystack[at..].starts_with(needle) {
            return Ok(Some(index(at)));
        }
    }
    Ok(Some(-1))
}

/// A `STRING` hook's `answer`, the code-point sense's, where `rests` says whether it rests on
/// row string-code-point-above-255 (kk:t713-string-code-point-above-255, decided `rest`): a
/// String involved holds a code point above U+00FF and the hook's answer differs under the
/// row's mutant `utf8-bytes` ([`byte_spelling`]). Where it does not rest, the answer is the
/// same in both senses and nothing is read. Where it does (`at` the argument holding the
/// point):
/// - a default-mode run takes krust's own pick, the code-point answer (the row's krust column,
///   mutant `code-points`, [`CODE_POINTS`]), records it by that name, never as `rest`, and
///   gives it (`crate::open_point::chosen_or_picked`; the pick is no registry decision);
/// - a strict run stops there, and work that must hold in every reading (no scope, a
///   withholding one) leaves the application unevaluated, as at any `rest`
///   (`super::at_open_point`).
fn above_255(
    rests: bool,
    at: &Term,
    answer: impl FnOnce() -> HookResult<BuiltinResult>,
) -> HookResult<BuiltinResult> {
    at_own_pick(
        crate::open_point::OpenPoint::STRING_CODE_POINT_ABOVE_255,
        CODE_POINTS,
        rests,
        at,
        answer,
    )
}

/// A `STRING` hook's `answer`, krust's own value `pick`, where `rests` says whether it rests on
/// `point`, a row decided `rest` whose senses differ at the instance; as at [`above_255`], which
/// is this at string-code-point-above-255: where it does not rest nothing is read, and where it
/// does a default-mode run takes `pick`, records it by that name and gives `answer`, a strict
/// run stops there, work that must hold in every reading leaves the application unevaluated,
/// and an Explore run takes its assigned reading.
fn at_own_pick(
    point: crate::open_point::OpenPoint,
    pick: &'static str,
    rests: bool,
    at: &Term,
    answer: impl FnOnce() -> HookResult<BuiltinResult>,
) -> HookResult<BuiltinResult> {
    use crate::open_point::{REST, chosen_or_picked, is_krust_pick};
    if !rests {
        return answer();
    }
    let reading = chosen_or_picked(point, false, pick);
    // Only krust's pick computes krust's answer; a caller's `answer` is a value already
    // computed, or one that reads only points of its own, which a pick taken here records with
    // it.
    let picked = if is_krust_pick(point, reading) {
        Some(answer()?)
    } else {
        None
    };
    super::at_open_point(point, &[reading], at, || match reading? {
        REST => Some(Stated::Nothing),
        _ => picked.map(Stated::Answer),
    })
}

fn string_to_base(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("STRING.string2base", arguments, 2)?;
    let Some(value) = read_string(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let Some(base) = read_int(&arguments[1]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    // Scoped (GAP K2), both sites: "This radix can be anywhere between 2 and 36" bounds the
    // inputs the conversion is described for, and the text describes the `String` it reads by
    // the digits of the radix; a radix outside the bounds, or a text off that syntax, is an
    // input the description does not cover, and nothing there excludes a value.
    let Some(base) = read_base(&base) else {
        return Ok(BuiltinResult::Bottom(Undefinedness::Undescribed));
    };
    Ok(parse_integer(value, base).map(int_term).map_or(
        BuiltinResult::Bottom(Undefinedness::Undescribed),
        BuiltinResult::Value,
    ))
}

/// An optional sign followed by one or more digits of `radix`, in either case. The integer
/// parser alone would also skip `_` separators, which are not digits.
fn parse_integer(value: &str, radix: u32) -> Option<BigInt> {
    let digits = value.strip_prefix(['+', '-']).unwrap_or(value);
    let well_formed =
        !digits.is_empty() && digits.chars().all(|character| character.is_digit(radix));
    well_formed
        .then(|| BigInt::parse_bytes(value.as_bytes(), radix))
        .flatten()
}

/// `Base2String(I, N)`, `N` in `2..=36`, writes `I` in radix `N`. At a radix above 10 the digits
/// from 10 up are letters, whose case is the open point base2string-letter-case
/// (kk:t466-string-int-conversions-off-syntax): a result that holds one rests on it, and a
/// default-mode run takes `lowercase` and records it, a strict run stops, and work that must hold
/// in every reading leaves the application unevaluated (`super::at_open_point`); `uppercase`
/// gives the same digits in upper case. A result of the digits 0 to 9 and the sign alone reads
/// the same in either case and takes no reading.
fn base_to_string(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("STRING.base2string", arguments, 2)?;
    let Some(value) = read_int(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let Some(base) = read_int(&arguments[1]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    // Scoped (GAP K2): "This radix can be anywhere between 2 and 36" bounds the inputs the
    // conversion is described for; outside them the text says nothing.
    let Some(base) = read_base(&base) else {
        return Ok(BuiltinResult::Bottom(Undefinedness::Undescribed));
    };
    let text = value.to_str_radix(base);
    if !text.bytes().any(|byte| byte.is_ascii_alphabetic()) {
        return Ok(BuiltinResult::Value(string_term(text)));
    }
    let point = crate::open_point::OpenPoint::BASE2STRING_LETTER_CASE;
    let reading = crate::open_point::chosen_reading(point, false);
    super::at_open_point(point, &[reading], &arguments[0], || {
        let text = match reading? {
            crate::open_point::LOWERCASE => text,
            crate::open_point::UPPERCASE => text.to_ascii_uppercase(),
            _ => return None,
        };
        Some(Stated::Answer(BuiltinResult::Value(string_term(text))))
    })
}

fn string_to_int(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("STRING.string2int", arguments, 1)?;
    let Some(value) = read_string(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    // Scoped (GAP K2): "The String will be represented in the syntax of the `INT` module"
    // describes the strings the conversion reads; a text off that syntax is an input the
    // description does not cover, and nothing there excludes a value.
    Ok(parse_integer(value, 10).map(int_term).map_or(
        BuiltinResult::Bottom(Undefinedness::Undescribed),
        BuiltinResult::Value,
    ))
}

fn int_to_string(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("STRING.int2string", arguments, 1)?;
    let Some(value) = read_int(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    Ok(BuiltinResult::Value(string_term(value.to_string())))
}

/// `chrChar` at a number that is no code point, or `ordChar` at a string that is not one code
/// point (`at`): the open point chr-ord-off-range (kk:t174-chr-off-range). Neither is `total`
/// in K's text, and there the text states neither a value nor that there is none; the reading
/// `no-value` gives none, which a default-mode run takes and records
/// (`super::absent_at_open_point`). At a symbol a definition declares `total` the declaration
/// excludes `no-value`, and the application is a defined value left unevaluated, taking no
/// reading (`super::at_open_point`).
fn off_the_characters(at: &Term) -> HookResult<BuiltinResult> {
    // `some-value` states a value it does not name (t174-chr-off-range/entry.toml:39); no
    // reading states nothing here.
    super::absent_at_open_point(
        crate::open_point::OpenPoint::CHR_ORD_OFF_RANGE,
        crate::open_point::NO_VALUE,
        &[],
        at,
    )
}

/// `chrChar(N)` is the string of the one code point N. A number outside the code points
/// `[0, 0x10FFFF]` is no character: the open point [`off_the_characters`].
///
/// A surrogate's number (U+D800 to U+DFFF) is the open point chrchar-surrogate-number
/// (kk:t712-chrchar-surrogate), decided `rest`: K's string syntax writes a surrogate (`\uFFFF`
/// is "a code point between 0x0000 and 0xffff"), and KORE's string literals, in which every
/// `String` domain value is written, cannot. `STRING.chr` is not `total`, so no value is
/// excluded there, and krust picks `no-value`: a default-mode run takes it, records it and gives
/// `\bottom`, which every model of that reading gives, the recorded reading naming the choice
/// (`Undefinedness::Stated`, as at [`off_the_characters`]: an undescribed `\bottom` is the
/// chosen-value class `outside-domain`'s, `super::chosen_value`); a strict run stops there, and
/// work that must hold in every reading leaves the application unevaluated
/// (`super::at_open_point`). At a symbol a definition declares `total` the declaration excludes
/// `no-value` and gives the application a value no reading krust computes names: it is left
/// unevaluated, defined where its argument is and naming the point, with no reading recorded,
/// `rest` included, and no stop in default mode (`super::at_open_points`'s total rule); a strict
/// run there still takes the row's `rest` and stops.
fn chr(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("STRING.chr", arguments, 1)?;
    // A symbolic code point may be valid on some instances and invalid on others.
    let Some(value) = read_int(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let Some(value) = value.to_u32().filter(|value| *value <= 0x10ffff) else {
        return off_the_characters(&arguments[0]);
    };
    if let Some(character) = char::from_u32(value) {
        // A character above U+00FF, no surrogate: the byte sense holds no string of one such
        // character, and gives no value.
        return above_255(value > 0xff, &arguments[0], || {
            Ok(BuiltinResult::Value(string_term(character.to_string())))
        });
    }
    use crate::open_point::{NO_VALUE, OpenPoint, chosen_or_picked, is_krust_pick};
    let point = OpenPoint::CHRCHAR_SURROGATE_NUMBER;
    let reading = chosen_or_picked(point, false, NO_VALUE);
    // Under `rest` (`None`) the application left unevaluated is the reading's answer.
    super::at_open_point(point, &[reading], &arguments[0], || {
        is_krust_pick(point, reading)
            .then_some(Stated::Answer(BuiltinResult::Bottom(Undefinedness::Stated)))
    })
}

/// `ordChar(S)` is the number of the one code point of S. A string of any other length is the
/// open point [`off_the_characters`].
fn ord(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("STRING.ord", arguments, 1)?;
    let Some(value) = read_string(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let mut characters = value.chars();
    let (Some(character), None) = (characters.next(), characters.next()) else {
        return off_the_characters(&arguments[0]);
    };
    // One character above U+00FF is two to four bytes in the byte sense, no character: the byte
    // sense gives no value. A string of several characters is off the characters in both.
    above_255(u32::from(character) > 0xff, &arguments[0], || {
        Ok(BuiltinResult::Value(int_term(BigInt::from(u32::from(
            character,
        )))))
    })
}

/// The token's code points as a `String`. A `Bytes` payload holds one byte per code point, every
/// other payload their UTF-8 (`kore::string::LiteralEncoding`).
fn token_to_string(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("STRING.token2string", arguments, 1)?;
    let TermKind::DomainValue { sort, value } = arguments[0].kind() else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let value = if sort.is_builtin(BuiltinSort::Bytes) {
        KoreString::from(
            value
                .as_bytes()
                .iter()
                .map(|byte| char::from(*byte))
                .collect::<String>(),
        )
    } else {
        value.clone()
    };
    Ok(BuiltinResult::Value(Term::domain_value_of(
        DomainKind::String,
        Sort::builtin(BuiltinSort::String),
        value,
    )))
}

/// `String2Token(S)` (`STRING.string2token`, declared at the result sort of its application) is
/// the domain value of that sort whose text is the code points of `S`, read as the definition
/// reads a literal of the sort: with the kind the sort's declaration gives
/// ([`DeclarationFacts::domain_kind`]), validated and stored in the kind's canonical text, so
/// that `"07"` at a sort hooked `INT.Int` is the integer 7. The payload is stored in the encoding
/// of the sort's KORE name, as every KORE reader stores it (`LiteralEncoding::of_domain_value`).
///
/// A text that names no element of the sort has no value the definition gives: the application
/// of a `total` declaration has a value the definition does not determine (`Unspecified`), and
/// that of a partial one is undefined (`\bottom`). A text that names an element whose canonical
/// text is beyond a bound of k-rust is the resource refusal whatever the declaration's
/// totality, never `\bottom`. Without the declarations of a definition, or at a sort without
/// domain values, the result sort has no kind, and the application is not evaluated.
fn string_to_token(arguments: &[Term], declaration: Declaration<'_>) -> HookResult<BuiltinResult> {
    expect_arity("STRING.string2token", arguments, 1)?;
    let Some(text) = read_string(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let (Some(result_sort), Some(facts)) = (declaration.result_sort, declaration.facts) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let names_no_element = || {
        Ok(if declaration.total {
            BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                detail: format!(
                    "String2Token of {}: the text names no element of {}",
                    described_text(text),
                    externalize::sort(result_sort)
                ),
                // The declaration is `total`: the application has a value of the result sort in
                // every model of the definition, which only leaves open which one, so its
                // `\ceil` holds. Its one argument is a literal here (`read_string` above), so
                // every argument is defined: no residual argument reaches this site.
                defined: true,
                defined_at_defined_arguments: true,
                point: None,
            })
        } else {
            // Scoped (GAP K2): the text describes the conversion only at `Id` ("Convert a
            // `String` to an `Id` with the specified name", `domains.md`, "Program identifiers")
            // and `KVar`, sorts whose tokens are every text, so it reads a text that names an
            // element of the sort; a text that names none, at a sort whose kind restricts its
            // texts, is an input the description does not cover, and nothing there excludes a
            // value.
            BuiltinResult::Bottom(Undefinedness::Undescribed)
        })
    };
    let Some(kind) = facts.domain_kind(result_sort) else {
        // A closed sort with domain values and no kind is a sort hooked `MINT.MInt` that names no
        // width, so no text is a literal of it. A sort whose argument is still a sort variable
        // has a width not yet known, and a sort without domain values has no token: neither is
        // decided.
        return if facts.has_domain_values(result_sort) && !result_sort.has_variable() {
            names_no_element()
        } else {
            Ok(BuiltinResult::NotApplicable)
        };
    };
    let encoding = if result_sort.is_builtin(BuiltinSort::Bytes) {
        LiteralEncoding::Bytes
    } else {
        LiteralEncoding::Utf8
    };
    // A code point above U+00FF has no byte of `SortBytes`'s payload. For the `Bytes` kind it
    // names no byte, as in a literal; for any other kind the text names an element that this
    // payload encoding cannot hold, so the application is not decided.
    let Some(value) = encoding.store(text) else {
        return if kind == DomainKind::Bytes {
            names_no_element()
        } else {
            Ok(BuiltinResult::NotApplicable)
        };
    };
    match validate_text(kind, result_sort, &value) {
        Ok(()) => Ok(BuiltinResult::Value(Term::domain_value_of(
            kind,
            *result_sort,
            value,
        ))),
        Err(TextRejection::NamesNoElement(_)) => names_no_element(),
        // A value of a hookless sort with sort arguments is outside hookless-token-literal's
        // scope (kk:t440-hookless-token-dv [ruling.kore] (3)): no value is built there.
        Err(TextRejection::HooklessParametricSort) => Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::NotImplemented,
        )),
        Err(TextRejection::BeyondBound(bound)) => Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::ResultTooLarge {
                detail: format!(
                    "String2Token of {}: the value it names at {} is beyond a bound of the \
                     backend: {}",
                    described_text(text),
                    externalize::sort(result_sort),
                    match bound {
                        DomainValueBound::MIntResidue { .. } =>
                            "its canonical text is beyond the bound on the integers the backend \
                             computes",
                        DomainValueBound::FloatCanonicalText { .. } =>
                            "its canonical text, the exact decimal of the Float value it rounds \
                             to, is beyond MAX_FLOAT_CANONICAL_BITS",
                        DomainValueBound::FloatFormat =>
                            "the backend does not compute a Float format whose precision or \
                             exponent-bits field is 1",
                    }
                ),
            },
        )),
    }
}

/// A string operand as a message shows it: quoted when it is short, otherwise by its length.
fn described_text(text: &str) -> String {
    if text.len() <= 64 {
        format!("{text:?}")
    } else {
        format!("a string of {} bytes", text.len())
    }
}

/// The radix of `String2Base` and `Base2String`. `domains.md` says it "can be anywhere between 2
/// and 36" and gives the digits of exactly those radixes; both hooks are partial, so outside that
/// range there is no conversion the definition describes, and the application is undefined.
fn read_base(base: &BigInt) -> Option<u32> {
    base.to_u32().filter(|base| (2..=36).contains(base))
}

fn saturating_i64(value: &BigInt) -> i64 {
    value.to_i64().unwrap_or_else(|| {
        if value.sign() == Sign::Minus {
            i64::MIN
        } else {
            i64::MAX
        }
    })
}

/// A `String` domain value's code points, stored as UTF-8 (`kore::string::LiteralEncoding`).
/// Every reader stores them so; a payload built otherwise is not a `String` value these hooks
/// evaluate.
pub(super) fn read_string(term: &Term) -> Option<&str> {
    let TermKind::DomainValue { sort, value } = term.kind() else {
        return None;
    };
    sort.is_builtin(BuiltinSort::String)
        .then(|| value.as_utf8().ok())
        .flatten()
}

fn string_term(value: impl AsRef<str>) -> Term {
    Term::string(value)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn evaluate(hook: &str, arguments: Vec<Term>) -> BuiltinResult {
        super::evaluate(hook, &arguments, declared(None)).unwrap()
    }

    /// [`evaluate`] in a default-mode run's scope, which takes krust's code-point answer where
    /// it rests on string-code-point-above-255 and records it as krust's pick `code-points`,
    /// and records nothing else.
    fn evaluate_by_default(hook: &str, arguments: Vec<Term>) -> BuiltinResult {
        let (result, readings) = crate::builtin::open_point_scopes::in_mode(
            crate::open_point::ReadingMode::Default,
            || super::evaluate(hook, &arguments, declared(None)),
        )
        .expect("a default-mode run does not stop");
        let picked = crate::open_point::ParameterReading::of(
            crate::open_point::OpenPoint::STRING_CODE_POINT_ABOVE_255,
            CODE_POINTS,
        );
        assert!(
            readings.iter().all(|reading| *reading == picked),
            "{hook} {arguments:?}: {readings:?}"
        );
        result
    }

    /// An application declared at `result_sort`, outside any definition, not `total`.
    fn declared(result_sort: Option<&Sort>) -> Declaration<'_> {
        Declaration {
            result_sort,
            facts: None,
            total: false,
        }
    }

    /// A `SortString` domain value holding `payload` as given, UTF-8 or not.
    fn string_payload(payload: Vec<u8>) -> Term {
        Term::raw_domain_value(Sort::builtin(BuiltinSort::String), payload)
    }

    /// In a default-mode run: outside one each of these rests on string-code-point-above-255
    /// and is withheld.
    #[test]
    fn evaluates_string_operations_by_code_point() {
        assert_eq!(
            evaluate_by_default("STRING.length", vec![string_term("a🦀é")]),
            BuiltinResult::Value(int_term(BigInt::from(3)))
        );
        assert_eq!(
            evaluate_by_default(
                "STRING.substr",
                vec![string_term("a🦀é"), int_term(1.into()), int_term(2.into())]
            ),
            BuiltinResult::Value(string_term("🦀"))
        );
        assert_eq!(
            evaluate_by_default(
                "STRING.find",
                vec![string_term("a🦀é🦀"), string_term("🦀"), int_term(2.into())]
            ),
            BuiltinResult::Value(int_term(BigInt::from(3)))
        );
    }

    /// `countAllOccurrences` and `replaceAll` take the occurrences found from the left, each
    /// search after the previous match; with an empty needle the `domains.md` equations give
    /// `count = 1 + count`, so neither value is determined, whatever the haystack. Moved:
    /// `replaceAll("aaa", "aa", "x")` gave `"xa"` here, outside a run's scope; its two
    /// occurrences share a code point, so it rests on string-replace-overlapping-occurrences
    /// and is withheld here ([`replace_all_at_overlapping_occurrences_rests_on_the_row`]).
    #[test]
    fn count_and_replace_all_take_leftmost_disjoint_matches_and_no_empty_needle() {
        let count = |haystack: Term, needle: &str| {
            evaluate(
                "STRING.countAllOccurrences",
                vec![haystack, string_term(needle)],
            )
        };
        let replace_all = |haystack: Term, needle: &str, replacement: &str| {
            evaluate(
                "STRING.replaceAll",
                vec![haystack, string_term(needle), string_term(replacement)],
            )
        };
        for (haystack, needle, occurrences, replaced) in [
            ("abab", "ab", 2, "xx"),
            ("a🦀é🦀", "🦀", 2, "axéx"),
            ("abc", "d", 0, "abc"),
            ("", "a", 0, ""),
        ] {
            assert_eq!(
                count(string_term(haystack), needle),
                BuiltinResult::Value(int_term(BigInt::from(occurrences))),
                "countAllOccurrences({haystack:?}, {needle:?})"
            );
            assert_eq!(
                replace_all(string_term(haystack), needle, "x"),
                BuiltinResult::Value(string_term(replaced)),
                "replaceAll({haystack:?}, {needle:?}, \"x\")"
            );
        }
        // Overlapping occurrences: the count is string-count-overlapping-occurrences' point
        // (every index 2, from the left 1), and `replaceAll` is
        // string-replace-overlapping-occurrences' point; work outside a reading scope withholds
        // both.
        for (hook, result) in [
            ("countAllOccurrences", count(string_term("aaa"), "aa")),
            ("replaceAll", replace_all(string_term("aaa"), "aa", "x")),
        ] {
            assert!(
                matches!(
                    result,
                    BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified { .. })
                ),
                "{hook}(\"aaa\", \"aa\"): {result:?}"
            );
        }
        let symbolic = Term::variable(crate::term::Variable::new(
            "S",
            Sort::builtin(BuiltinSort::String),
        ));
        for haystack in [string_term("ab"), string_term(""), symbolic.clone()] {
            assert!(
                matches!(
                    count(haystack.clone(), ""),
                    BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified { .. })
                ),
                "countAllOccurrences({haystack:?}, \"\")"
            );
            assert!(
                matches!(
                    replace_all(haystack.clone(), "", "x"),
                    BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified { .. })
                ),
                "replaceAll({haystack:?}, \"\", \"x\")"
            );
        }
        assert_eq!(count(symbolic, "a"), BuiltinResult::NotApplicable);
    }

    /// `replaceAll(S, N, R)` where two occurrences of `N` in `S` share a code point rests on
    /// string-replace-overlapping-occurrences (decided `rest`): a default-mode run gives krust's
    /// disjoint matches and records them as its pick `consume-disjoint-matches`, a strict run
    /// stops at the row, and work outside a run's scope leaves the application unevaluated;
    /// `"aaaa"` with `"aa"` is such an instance, its occurrences at 0, 1 and 2 overlapping,
    /// although its disjoint matches leave nothing over. Where no two occurrences overlap
    /// (`"abab"` with `"ab"`), nothing is read.
    #[test]
    fn replace_all_at_overlapping_occurrences_rests_on_the_row() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{OpenPoint, ParameterReading, ReadingMode};
        let point = OpenPoint::STRING_REPLACE_OVERLAPPING_OCCURRENCES;
        let replace_all = |haystack: &str, needle: &str, replacement: &str| {
            vec![
                string_term(haystack),
                string_term(needle),
                string_term(replacement),
            ]
        };
        for (arguments, expected) in [
            (replace_all("aaa", "aa", "b"), "ba"),
            (replace_all("aaaa", "aa", "b"), "bb"),
            (replace_all("xababay", "aba", ""), "xbay"),
            (replace_all("🦀🦀🦀", "🦀🦀", "c"), "c🦀"),
        ] {
            let evaluation = || super::evaluate("STRING.replaceAll", &arguments, declared(None));
            assert_eq!(
                in_mode(ReadingMode::Default, evaluation),
                Ok((
                    BuiltinResult::Value(string_term(expected)),
                    vec![ParameterReading::of(point, CONSUME_DISJOINT_MATCHES)]
                )),
                "{arguments:?}: default"
            );
            assert_eq!(
                in_mode(ReadingMode::Strict, evaluation),
                Err(point),
                "{arguments:?}: strict"
            );
            assert!(
                matches!(
                    evaluation(),
                    Ok(BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                        point: Some(at),
                        ..
                    })) if at == point
                ),
                "{arguments:?}: withheld outside a run"
            );
        }
        for (arguments, expected) in [
            (replace_all("abab", "ab", "x"), "xx"),
            (replace_all("aXa", "a", "b"), "bXb"),
            (replace_all("aa", "aa", "b"), "b"),
        ] {
            let evaluation = || super::evaluate("STRING.replaceAll", &arguments, declared(None));
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                assert_eq!(
                    in_mode(mode, evaluation),
                    Ok((BuiltinResult::Value(string_term(expected)), vec![])),
                    "{arguments:?}: {mode:?}"
                );
            }
        }
    }

    /// In a default-mode run, as at [`evaluates_string_operations_by_code_point`].
    #[test]
    fn a_character_is_one_code_point_long() {
        for code_point in [233, 0xd7ff, 0xe000, 0x1f980] {
            let BuiltinResult::Value(character) =
                evaluate_by_default("STRING.chr", vec![int_term(code_point.into())])
            else {
                panic!("chrChar({code_point}) is defined");
            };
            assert_eq!(
                evaluate_by_default("STRING.length", vec![character]),
                BuiltinResult::Value(int_term(BigInt::from(1))),
                "lengthString(chrChar({code_point}))"
            );
        }
    }

    #[test]
    fn find_matches_whole_code_points_only() {
        // U+00C3, the code point whose number is the first byte of the UTF-8 of "é", does not
        // occur in "é" (U+00E9).
        assert_eq!(
            evaluate(
                "STRING.find",
                vec![string_term("é"), string_term("\u{c3}"), int_term(0.into())]
            ),
            BuiltinResult::Value(int_term(BigInt::from(-1)))
        );
        assert_eq!(
            evaluate(
                "STRING.find",
                vec![
                    string_term("\u{c3}x\u{c3}"),
                    string_term("\u{c3}"),
                    int_term(1.into())
                ]
            ),
            BuiltinResult::Value(int_term(BigInt::from(2)))
        );
        // Moved: the empty needle at the length gave 2 here; it is the open point
        // search-at-length (cause: KCore's row search-at-length, default rest), which outside a
        // run's scope takes no reading and leaves the application unevaluated.
        assert!(matches!(
            evaluate(
                "STRING.find",
                vec![string_term("aé"), string_term(""), int_term(2.into())]
            ),
            BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                point: Some(crate::open_point::OpenPoint::SEARCH_AT_LENGTH),
                ..
            })
        ));
        // Past the length `""` occurs nowhere: -1 in every reading (moved back from the open
        // point find-past-end, which the release drops).
        assert_eq!(
            evaluate(
                "STRING.find",
                vec![string_term("aé"), string_term(""), int_term(3.into())]
            ),
            BuiltinResult::Value(int_term(BigInt::from(-1)))
        );
    }

    #[test]
    /// The code points up to U+00FF, the ones a `\xNN` escape writes, are characters like any
    /// other, a NUL included, and order by their numbers.
    fn string_operations_take_every_code_point_up_to_255() {
        let low = || string_term("\u{ff}\u{80}\u{0}A");
        assert_eq!(
            evaluate("STRING.length", vec![low()]),
            BuiltinResult::Value(int_term(BigInt::from(4)))
        );
        assert_eq!(
            evaluate(
                "STRING.substr",
                vec![low(), int_term(1.into()), int_term(3.into())]
            ),
            BuiltinResult::Value(string_term("\u{80}\u{0}"))
        );
        assert_eq!(
            evaluate(
                "STRING.find",
                vec![low(), string_term("\u{80}\u{0}"), int_term(0.into())]
            ),
            BuiltinResult::Value(int_term(BigInt::from(1)))
        );
        assert_eq!(
            evaluate(
                "STRING.concat",
                vec![string_term("\u{ff}"), string_term("\u{80}\u{0}")]
            ),
            BuiltinResult::Value(string_term("\u{ff}\u{80}\u{0}"))
        );
        assert_eq!(
            evaluate("STRING.eq", vec![low(), low()]),
            BuiltinResult::Value(bool_term(true))
        );
        // In a default-mode run: U+00FF below U+0100 and é below € are the code-point order, and
        // the byte sense orders both pairs the other way (FF above C4 80, E9 above E2 82 AC), so
        // they rest on string-code-point-above-255.
        for (left, right) in [("\u{80}", "\u{ff}"), ("\u{ff}", "\u{100}"), ("é", "€")] {
            assert_eq!(
                evaluate_by_default("STRING.lt", vec![string_term(left), string_term(right)]),
                BuiltinResult::Value(bool_term(true)),
                "{left:?} <String {right:?}"
            );
        }
    }

    /// A payload that is not UTF-8 is not how any reader stores a `String` value, so the hooks do
    /// not evaluate it.
    #[test]
    fn a_payload_that_is_not_utf8_is_no_string_value() {
        let stray = || string_payload(vec![0xff, 0x80, 0x00, b'A']);
        for (hook, arguments) in [
            ("STRING.length", vec![stray()]),
            ("STRING.ord", vec![string_payload(vec![0xe9])]),
            ("STRING.eq", vec![stray(), stray()]),
            ("STRING.concat", vec![stray(), string_term("a")]),
        ] {
            assert_eq!(
                evaluate(hook, arguments),
                BuiltinResult::NotApplicable,
                "{hook}"
            );
        }
    }

    #[test]
    fn converts_strings_in_decimal_and_explicit_bases() {
        assert_eq!(
            evaluate("STRING.string2int", vec![string_term("-42")]),
            BuiltinResult::Value(int_term(BigInt::from(-42)))
        );
        assert_eq!(
            evaluate(
                "STRING.string2base",
                vec![string_term("-ff"), int_term(16.into())]
            ),
            BuiltinResult::Value(int_term(BigInt::from(-255)))
        );
        // A result of the digits 0 to 9 and the sign alone reads no letter case
        // (`base_to_string_reads_the_letter_case_at_a_letter_digit`).
        for (value, base, text) in [(-255, 10, "-255"), (-255, 2, "-11111111"), (9, 16, "9")] {
            assert_eq!(
                evaluate(
                    "STRING.base2string",
                    vec![int_term(value.into()), int_term(base.into())]
                ),
                BuiltinResult::Value(string_term(text)),
                "Base2String({value}, {base})"
            );
        }
        assert_eq!(
            evaluate("STRING.string2int", vec![string_term("4x")]),
            BuiltinResult::Bottom(Undefinedness::Undescribed)
        );
    }

    /// kk:t466-string-int-conversions-off-syntax, point base2string-letter-case: a result of
    /// `Base2String` that holds a digit from 10 up rests on the letters' case. A strict run stops
    /// there, a default-mode run takes `lowercase`, records it, and gives the lower-case letters,
    /// and outside a run's scope the application is left unevaluated. A result of the digits 0 to 9 and the sign alone,
    /// a radix above 10 included, takes no reading in any mode.
    #[test]
    fn base_to_string_reads_the_letter_case_at_a_letter_digit() {
        use crate::builtin::open_point_scopes::{assert_reads, in_mode};
        use crate::open_point::{LOWERCASE, OpenPoint, ReadingMode};
        let point = OpenPoint::BASE2STRING_LETTER_CASE;
        let base_to_string = |value: i64, base: i64| {
            move || {
                super::evaluate(
                    "STRING.base2string",
                    &[int_term(value.into()), int_term(base.into())],
                    declared(None),
                )
            }
        };
        for (value, base, lower) in [
            (255, 16, "ff"),
            (-255, 16, "-ff"),
            (10, 11, "a"),
            (35, 36, "z"),
        ] {
            assert_reads(
                point,
                LOWERCASE,
                &BuiltinResult::Value(string_term(lower)),
                base_to_string(value, base),
            );
            assert!(
                matches!(
                    base_to_string(value, base)(),
                    Ok(BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                        point: Some(stopped),
                        ..
                    })) if stopped == point
                ),
                "Base2String({value}, {base}) outside a scope"
            );
        }
        for (value, base, text) in [(9, 16, "9"), (-9, 36, "-9"), (255, 36, "73"), (5, 2, "101")] {
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                assert_eq!(
                    in_mode(mode, base_to_string(value, base)),
                    Ok((BuiltinResult::Value(string_term(text)), vec![])),
                    "Base2String({value}, {base}) {mode:?}"
                );
            }
        }
    }

    /// In a default-mode run, as at [`evaluates_string_operations_by_code_point`].
    #[test]
    fn converts_unicode_scalar_values() {
        assert_eq!(
            evaluate_by_default("STRING.chr", vec![int_term(0x1f980.into())]),
            BuiltinResult::Value(string_term("🦀"))
        );
        assert_eq!(
            evaluate_by_default("STRING.ord", vec![string_term("🦀")]),
            BuiltinResult::Value(int_term(BigInt::from(0x1f980)))
        );
    }

    /// kk:t713-string-code-point-above-255, decided `rest`: where a String involved holds a code
    /// point above U+00FF and the answer differs under the mutant `utf8-bytes` (the row's
    /// measured values: lengths 2 and 4, `substrString` [196], `findString` 3, `==String` true at
    /// `"\xc4\x80"`), a strict run stops at the row, work outside a run's scope leaves the
    /// application unevaluated, and a default-mode run gives the code-point answer, krust's own
    /// pick, and records it by name, `code-points`, not `rest`. Moved: the default-mode run
    /// recorded nothing here before krust's picks at the rows decided `rest` were recordable
    /// (`Parameter::krust_pick`).
    #[test]
    fn an_answer_that_turns_on_a_code_point_above_255_rests_on_the_row() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{OpenPoint, ReadingMode};
        let point = OpenPoint::STRING_CODE_POINT_ABOVE_255;
        let int = |value: i64| BuiltinResult::Value(int_term(value.into()));
        let string = |value: &str| BuiltinResult::Value(string_term(value));
        let cases: Vec<(&str, Vec<Term>, BuiltinResult)> = vec![
            ("STRING.length", vec![string_term("Ā")], int(1)),
            ("STRING.length", vec![string_term("aĀb")], int(3)),
            (
                "STRING.substr",
                vec![string_term("aĀb"), int_term(1.into()), int_term(2.into())],
                string("Ā"),
            ),
            (
                "STRING.find",
                vec![string_term("aĀb"), string_term("b"), int_term(0.into())],
                int(2),
            ),
            (
                "STRING.find",
                vec![string_term("Ā"), string_term("\u{80}"), int_term(0.into())],
                int(-1),
            ),
            (
                "STRING.rfind",
                vec![string_term("aĀb"), string_term("b"), int_term(2.into())],
                int(2),
            ),
            ("STRING.ord", vec![string_term("Ā")], int(256)),
            ("STRING.chr", vec![int_term(256.into())], string("Ā")),
            ("STRING.chr", vec![int_term(0x1f980.into())], string("🦀")),
            (
                "STRING.eq",
                vec![string_term("Ā"), string_term("\u{c4}\u{80}")],
                BuiltinResult::Value(bool_term(false)),
            ),
            (
                "STRING.ne",
                vec![string_term("Ā"), string_term("\u{c4}\u{80}")],
                BuiltinResult::Value(bool_term(true)),
            ),
            (
                "STRING.lt",
                vec![string_term("Ā"), string_term("\u{c5}")],
                BuiltinResult::Value(bool_term(false)),
            ),
            (
                "STRING.countAllOccurrences",
                vec![string_term("Ā"), string_term("\u{80}")],
                int(0),
            ),
            (
                "STRING.replaceAll",
                vec![string_term("Ā"), string_term("\u{80}"), string_term("x")],
                string("Ā"),
            ),
        ];
        for (hook, arguments, expected) in cases {
            let evaluation = || super::evaluate(hook, &arguments, declared(None));
            assert_eq!(
                in_mode(ReadingMode::Default, evaluation),
                Ok((
                    expected,
                    vec![crate::open_point::ParameterReading::of(point, CODE_POINTS)]
                )),
                "{hook} {arguments:?}: default"
            );
            assert_eq!(
                in_mode(ReadingMode::Strict, evaluation),
                Err(point),
                "{hook} {arguments:?}: strict"
            );
            assert!(
                matches!(
                    evaluation(),
                    Ok(BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                        point: Some(at),
                        ..
                    })) if at == point
                ),
                "{hook} {arguments:?}: withheld outside a run"
            );
        }
    }

    /// The byte sense of string-code-point-above-255 gives the row's measured values at the KORE
    /// strings `[256]` and `[97, 256, 98]`: lengths 2 and 4, `substrString(S, 1, 2)` the byte
    /// `[128]` and `[196]`, `findString(S, "b", 0)` -1 and 3, and `"Ā"` one string with
    /// `"\xc4\x80"`.
    #[test]
    fn the_byte_sense_gives_the_rows_measured_values() {
        let (one, three) = (byte_spelling("Ā"), byte_spelling("aĀb"));
        assert_eq!(one, [0xc4, 0x80]);
        assert_eq!((one.len(), three.len()), (2, 4));
        assert_eq!((&one[1..2], &three[1..2]), (&[128][..], &[196][..]));
        let search = |haystack: &[u8]| byte_search(haystack, b"b", &BigInt::from(0), false);
        assert_eq!(
            (search(&one).ok(), search(&three).ok()),
            (Some(Some(-1)), Some(Some(3)))
        );
        assert_eq!(one, byte_spelling("\u{c4}\u{80}"));
    }

    /// Where the answer is the same under the code-point sense and the byte sense of
    /// string-code-point-above-255, nothing rests on the row: at a String of code points all at
    /// most U+00FF (`"\xc4\x80"` is two of them, `"é"` one), and at one holding U+0100 where the
    /// bytes agree (equal strings, a prefix, a search before the wide character, a count of
    /// characters at most U+00FF that no wide character's bytes hold). Every mode, and work outside
    /// a run, gives the code-point answer and records nothing.
    #[test]
    fn an_answer_the_two_senses_share_reads_nothing() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::ReadingMode;
        let int = |value: i64| BuiltinResult::Value(int_term(value.into()));
        let string = |value: &str| BuiltinResult::Value(string_term(value));
        let cases: Vec<(&str, Vec<Term>, BuiltinResult)> = vec![
            ("STRING.length", vec![string_term("\u{c4}\u{80}")], int(2)),
            ("STRING.length", vec![string_term("é")], int(1)),
            ("STRING.ord", vec![string_term("é")], int(233)),
            ("STRING.chr", vec![int_term(255.into())], string("ÿ")),
            (
                "STRING.eq",
                vec![string_term("Ā"), string_term("Ā")],
                BuiltinResult::Value(bool_term(true)),
            ),
            (
                "STRING.eq",
                vec![string_term("Ā"), string_term("b")],
                BuiltinResult::Value(bool_term(false)),
            ),
            (
                "STRING.substr",
                vec![string_term("aĀb"), int_term(0.into()), int_term(1.into())],
                string("a"),
            ),
            (
                "STRING.find",
                vec![string_term("aĀb"), string_term("a"), int_term(0.into())],
                int(0),
            ),
            (
                "STRING.countAllOccurrences",
                vec![string_term("aĀa"), string_term("a")],
                int(2),
            ),
            (
                "STRING.concat",
                vec![string_term("a"), string_term("Ā")],
                string("aĀ"),
            ),
        ];
        for (hook, arguments, expected) in cases {
            let evaluation = || super::evaluate(hook, &arguments, declared(None));
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                assert_eq!(
                    in_mode(mode, evaluation),
                    Ok((expected.clone(), Vec::new())),
                    "{hook} {arguments:?}: {mode:?}"
                );
            }
            assert_eq!(evaluation().ok(), Some(expected), "{hook} {arguments:?}");
        }
    }

    /// kk:t174-chr-off-range: `ordChar` of a string that is not one code point (`"ab"`, `""`) and
    /// `chrChar` of a number that is no code point (-1, 0x110000) are the open point
    /// chr-ord-off-range: a strict run stops there, and a default-mode run takes `no-value`,
    /// records it, and gives no value. At a symbol declared `total` it is no point.
    #[test]
    fn a_conversion_off_the_characters_is_the_point_chr_ord_off_range() {
        use crate::builtin::open_point_scopes::{assert_reads, in_mode};
        use crate::open_point::{NO_VALUE, OpenPoint, ReadingMode};
        let point = OpenPoint::CHR_ORD_OFF_RANGE;
        let stated = BuiltinResult::Bottom(Undefinedness::Stated);
        for text in ["ab", ""] {
            assert_reads(point, NO_VALUE, &stated, || {
                super::evaluate("STRING.ord", &[string_term(text)], declared(None))
            });
        }
        for number in [-1, 0x110000] {
            assert_reads(point, NO_VALUE, &stated, || {
                super::evaluate("STRING.chr", &[int_term(number.into())], declared(None))
            });
        }
        // At a symbol declared `total` (the application's scope, `crate::builtin::Application`)
        // the declaration excludes `no-value`, and every reading it leaves gives an unnamed
        // value: defined, unevaluated, in both modes, with no reading.
        let total = Declaration {
            result_sort: None,
            facts: None,
            total: true,
        };
        for (hook, argument) in [
            ("STRING.ord", string_term("ab")),
            ("STRING.chr", int_term((-1).into())),
        ] {
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                assert!(
                    matches!(
                        in_mode(mode, || {
                            let _application = crate::builtin::Application::enter(
                                true,
                                std::slice::from_ref(&argument),
                            );
                            super::evaluate(hook, std::slice::from_ref(&argument), total)
                        }),
                        Ok((
                            BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                                defined: true,
                                ..
                            }),
                            ref readings
                        )) if readings.is_empty()
                    ),
                    "{hook} {mode:?}"
                );
            }
        }
    }

    /// `substrString` has its value on the valid indices `0 <= start < end <= length`, and the
    /// `replaceFirst` rule of `domains.md` fixes the empty range at 0 and at the length of the
    /// non-empty `"hello"`, taking no reading; outside a run's scope the open points substr-start-after-end (`start > end`)
    /// and substr-empty-range-inside (`(2, 2)`) take no reading and leave the application
    /// unevaluated, naming the point ([`substr_and_find_read_their_open_points`]); so do
    /// substr-negative-start (`start < 0`, `start < end`) and substr-end-past-length (`0 <=
    /// start < end`, `end` past the length), at indices of any size.
    ///
    /// Moved: `(2, 2)` gave `""` here, marked `outside-domain` by `chosen_value` in an execution;
    /// it is now the open point substr-empty-range-inside, read only in a run's scope (cause:
    /// KCore's registry row substr-empty-range-inside, default `empty-range`); `(3, 1)` is still
    /// left unevaluated here, but now at the point substr-start-after-end (cause: that row,
    /// default `empty-string`). Moved again: `(-2, 3)`, `(-3, -1)` and `(-2^100, 2^100)` named no
    /// point and now name substr-negative-start, `(1, 10)` substr-end-past-length (cause: KCore's
    /// registry rows of kk:t183-substr-negative-start and kk:t182-substr-past-length, default
    /// `characters-in-range`); the empty ranges `(6, 6)` and `(2^100, 2^100)` past the length
    /// named none and now name substr-empty-range-inside (cause: both entries leave `start ==
    /// end` to kk:t171-substr-empty-range, whose `empty-range` speaks of every empty range).
    #[test]
    fn substr_is_unspecified_outside_valid_indices() {
        for (start, end, expected) in [(0, 0, ""), (5, 5, ""), (1, 3, "el"), (0, 5, "hello")] {
            assert_eq!(
                evaluate(
                    "STRING.substr",
                    vec![
                        string_term("hello"),
                        int_term(start.into()),
                        int_term(end.into())
                    ],
                ),
                BuiltinResult::Value(string_term(expected)),
                "substrString(hello, {start}, {end})"
            );
        }
        use crate::open_point::OpenPoint;
        let beyond_i64: BigInt = BigInt::from(1_u8) << 100;
        for (start, end, point) in [
            (
                BigInt::from(-2),
                BigInt::from(3),
                Some(OpenPoint::SUBSTR_NEGATIVE_START),
            ),
            (
                BigInt::from(1),
                BigInt::from(10),
                Some(OpenPoint::SUBSTR_END_PAST_LENGTH),
            ),
            (
                BigInt::from(3),
                BigInt::from(1),
                Some(OpenPoint::SUBSTR_START_AFTER_END),
            ),
            (
                BigInt::from(2),
                BigInt::from(2),
                Some(OpenPoint::SUBSTR_EMPTY_RANGE_INSIDE),
            ),
            (
                BigInt::from(-3),
                BigInt::from(-1),
                Some(OpenPoint::SUBSTR_NEGATIVE_START),
            ),
            (
                BigInt::from(6),
                BigInt::from(6),
                Some(OpenPoint::SUBSTR_EMPTY_RANGE_INSIDE),
            ),
            (
                -&beyond_i64,
                beyond_i64.clone(),
                Some(OpenPoint::SUBSTR_NEGATIVE_START),
            ),
            (
                beyond_i64.clone(),
                beyond_i64.clone(),
                Some(OpenPoint::SUBSTR_EMPTY_RANGE_INSIDE),
            ),
        ] {
            assert!(
                matches!(
                    evaluate(
                        "STRING.substr",
                        vec![
                            string_term("hello"),
                            int_term(start.clone()),
                            int_term(end.clone())
                        ],
                    ),
                    BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                        point: found,
                        ..
                    }) if found == point
                ),
                "substrString(hello, {start}, {end})"
            );
        }
    }

    /// The at-length group is one shared choice, search-at-length (whether `""` occurs at the
    /// length), decided rest: in default mode every site of the group records it and computes
    /// no value, `findString(S, "", n)` (the empty haystack's `(0)` included), `rfindString(S,
    /// "", I)` at `I >= n` (with rfind-direction), `countAllOccurrences(S, "")` (with its own row
    /// count-empty-needle's `rest`) and `replaceAll(S, "", R)` (with replace-empty-needle's and
    /// count-empty-needle's `rest`, being `replace` at the count); a strict run stops at each, at
    /// the site's own row. Mixing their answers would break equations 1896, 1904 and 1915. The
    /// contrast: `findString` at the empty needle below the length, and a nonempty needle, take
    /// no reading; `rfindString` at the empty needle below the length reads rfind-direction
    /// alone.
    ///
    /// Moved: count-empty-needle and replace-empty-needle recorded `description` here (cause:
    /// KCore's release 4 restates both as departures, count-empty-needle decided `rest` and
    /// replace-empty-needle under `description-within-length-else-rest`, `rest` at `replaceAll`).
    /// Moved: every site recorded the rows' `rest` and computed no value; a default-mode run
    /// takes krust's picks, search-at-length's `occurs-at-length`, count-empty-needle's
    /// `description` and replace-empty-needle's `description-past-length`, records them and
    /// gives their value, `n`, `n + 1` and `R` at each of the `n + 1` positions (cause: the
    /// owner's ruling, relayed by a8 2026-11-28, that krust picks its own value at a `rest` row
    /// in default mode). No pick is the registry's decision, `description-past-length` included:
    /// replace-empty-needle's `description` is decided only within the length.
    #[test]
    fn the_at_length_group_reads_one_shared_choice() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{
            AT_OR_BEFORE, DESCRIPTION, OpenPoint, ParameterReading, ReadingMode,
        };
        let at = |hook: &'static str, arguments: Vec<Term>| {
            move || super::evaluate(hook, &arguments, declared(None))
        };
        let shared = ParameterReading::of(OpenPoint::SEARCH_AT_LENGTH, OCCURS_AT_LENGTH);
        let count = ParameterReading::of(OpenPoint::COUNT_EMPTY_NEEDLE, DESCRIPTION);
        let replace = ParameterReading::of(REPLACE_PAST_LENGTH_PICK.0, REPLACE_PAST_LENGTH_PICK.1);
        let s = |text: &str| string_term(text);
        let i = |index: i64| int_term(index.into());
        let int = |value: i64| BuiltinResult::Value(i(value));
        for (site, evaluation, halt, value, readings) in [
            (
                "findString(abc, \"\", 3)",
                at("STRING.find", vec![s("abc"), s(""), i(3)]),
                OpenPoint::SEARCH_AT_LENGTH,
                int(3),
                vec![shared],
            ),
            (
                "findString(\"\", \"\", 0)",
                at("STRING.find", vec![s(""), s(""), i(0)]),
                OpenPoint::SEARCH_AT_LENGTH,
                int(0),
                vec![shared],
            ),
            (
                "findString(\"\", \"\", -1)",
                at("STRING.find", vec![s(""), s(""), i(-1)]),
                OpenPoint::FIND_NEGATIVE_INDEX,
                int(0),
                vec![
                    ParameterReading::of(OpenPoint::FIND_NEGATIVE_INDEX, FROM_START),
                    shared,
                ],
            ),
            (
                "rfindString(abc, \"\", 7)",
                at("STRING.rfind", vec![s("abc"), s(""), i(7)]),
                OpenPoint::SEARCH_AT_LENGTH,
                int(3),
                vec![
                    shared,
                    ParameterReading::of(OpenPoint::RFIND_DIRECTION, AT_OR_BEFORE),
                ],
            ),
            (
                "countAllOccurrences(abc, \"\")",
                at("STRING.countAllOccurrences", vec![s("abc"), s("")]),
                OpenPoint::COUNT_EMPTY_NEEDLE,
                int(4),
                vec![count, shared],
            ),
            (
                "replaceAll(ab, \"\", x)",
                at("STRING.replaceAll", vec![s("ab"), s(""), s("x")]),
                OpenPoint::REPLACE_EMPTY_NEEDLE,
                BuiltinResult::Value(s("xaxbx")),
                vec![replace, count, shared],
            ),
            (
                "replaceAll(\"\", \"\", x)",
                at("STRING.replaceAll", vec![s(""), s(""), s("x")]),
                OpenPoint::REPLACE_EMPTY_NEEDLE,
                BuiltinResult::Value(s("x")),
                vec![replace, count, shared],
            ),
        ] {
            let Ok((result, taken)) = in_mode(ReadingMode::Default, &evaluation) else {
                panic!("{site}: default mode stopped");
            };
            assert_eq!(result, value, "{site}");
            for reading in &taken {
                let row =
                    crate::open_point::Parameter::named(reading.parameter).expect("a registry row");
                assert!(
                    row.krust_pick(reading.reading) || reading.parameter == "rfind-direction",
                    "{site}: {reading:?} is no krust pick"
                );
            }
            assert!(taken.contains(&shared), "{site}: {taken:?}");
            assert_eq!(taken.len(), readings.len(), "{site}: {taken:?}");
            for reading in &readings {
                assert!(taken.contains(reading), "{site}: {taken:?}");
            }
            assert_eq!(
                in_mode(ReadingMode::Strict, &evaluation),
                Err(halt),
                "{site}"
            );
        }
        for (site, evaluation, value) in [
            (
                "findString(abc, \"\", 1)",
                at("STRING.find", vec![s("abc"), s(""), i(1)]),
                1,
            ),
            (
                "countAllOccurrences(abab, b)",
                at("STRING.countAllOccurrences", vec![s("abab"), s("b")]),
                2,
            ),
        ] {
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                assert_eq!(
                    in_mode(mode, &evaluation),
                    Ok((BuiltinResult::Value(int_term(value.into())), Vec::new())),
                    "{mode:?} {site}"
                );
            }
        }
        // `rfindString(S, "", I)` below the length reads rfind-direction alone: `at-or-before`
        // gives `I` whatever search-at-length is, so that choice is not taken. Moved: it was a
        // contrast above, `I` with no reading (cause: KCore's corrected search-at-length row,
        // which gives it as rfind-direction's pick, recorded).
        for start in [0, 2] {
            crate::builtin::open_point_scopes::assert_reads(
                OpenPoint::RFIND_DIRECTION,
                AT_OR_BEFORE,
                &BuiltinResult::Value(int_term(start.into())),
                at("STRING.rfind", vec![s("abc"), s(""), i(start)]),
            );
        }
    }

    /// Work that must hold in every reading (outside a run's reading scope: a proof, a probe)
    /// takes no pick at a row decided `rest`: at every site where a default-mode run takes
    /// krust's own value (`the_at_length_group_reads_one_shared_choice`,
    /// `substr_and_find_read_their_open_points`, `chrChar` at a surrogate's number) the
    /// application is left unevaluated, naming its point, and no reading is taken.
    #[test]
    fn krust_picks_are_withheld_outside_a_run() {
        use crate::open_point::OpenPoint;
        let s = |text: &str| string_term(text);
        let i = |index: i64| int_term(index.into());
        let find = |needle: &str, start: i64| vec![s("abc"), s(needle), i(start)];
        for (site, hook, arguments, point) in [
            (
                "findString(abc, c, -1)",
                "STRING.find",
                find("c", -1),
                OpenPoint::FIND_NEGATIVE_INDEX,
            ),
            (
                "rfindString(abc, c, -1)",
                "STRING.rfind",
                find("c", -1),
                OpenPoint::RFIND_BELOW_ZERO,
            ),
            (
                "findString(abc, \"\", 3)",
                "STRING.find",
                find("", 3),
                OpenPoint::SEARCH_AT_LENGTH,
            ),
            (
                "countAllOccurrences(abc, \"\")",
                "STRING.countAllOccurrences",
                vec![s("abc"), s("")],
                OpenPoint::COUNT_EMPTY_NEEDLE,
            ),
            (
                "replaceAll(ab, \"\", x)",
                "STRING.replaceAll",
                vec![s("ab"), s(""), s("x")],
                OpenPoint::REPLACE_EMPTY_NEEDLE,
            ),
            (
                "chrChar(55296)",
                "STRING.chr",
                vec![i(0xd800)],
                OpenPoint::CHRCHAR_SURROGATE_NUMBER,
            ),
        ] {
            assert!(
                matches!(
                    evaluate(hook, arguments),
                    BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                        point: Some(found),
                        ..
                    }) if found == point
                ),
                "{site}"
            );
        }
    }

    /// At a symbolic haystack krust computes no pick at the empty needle, so a default-mode run
    /// records the rows' `rest` there, and only with the application left unevaluated: no
    /// value and no `\bottom` is ever given beside a recorded `rest`.
    #[test]
    fn an_empty_needle_in_a_symbolic_haystack_records_rest_only_unevaluated() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{REST, ReadingMode};
        let symbolic = Term::variable(crate::term::Variable::new(
            "S",
            Sort::builtin(BuiltinSort::String),
        ));
        for (hook, arguments) in [
            (
                "STRING.countAllOccurrences",
                vec![symbolic.clone(), string_term("")],
            ),
            (
                "STRING.replaceAll",
                vec![symbolic.clone(), string_term(""), string_term("x")],
            ),
        ] {
            let (result, readings) = in_mode(ReadingMode::Default, || {
                super::evaluate(hook, &arguments, declared(None))
            })
            .unwrap_or_else(|point| panic!("{hook}: stopped at {point}"));
            assert!(
                matches!(
                    result,
                    BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified { .. })
                ),
                "{hook}: {result:?}"
            );
            assert!(
                !readings.is_empty() && readings.iter().all(|reading| reading.reading == REST),
                "{hook}: {readings:?}"
            );
        }
    }

    /// The open points of `substrString` and `findString`, each read as `super::at_open_point`
    /// says: a strict run stops there, and a default-mode run takes the default, records it and
    /// gives its value. `substrString` at every `start > end` (below 0 and past the length
    /// included) reads `empty-string` of substr-start-after-end; at an empty range strictly
    /// inside or off the string, and at `(0, 0)` of `""`, `empty-range` of
    /// substr-empty-range-inside; at `start < end` with a negative start or an end past the
    /// length, `characters-in-range` of substr-negative-start or substr-end-past-length;
    /// `findString` past the length is -1 with no reading, and from a negative start, as
    /// `rfindString` there, reads `rest` of find-negative-index (rfind-below-zero), which
    /// computes nothing; `rfindString` reads `at-or-before` of rfind-direction where its
    /// directions differ. The contrasts take no reading: a valid range, the empty ranges at the
    /// edges of a non-empty string, and `rfindString` where the directions agree.
    #[test]
    fn substr_and_find_read_their_open_points() {
        use crate::builtin::open_point_scopes::{assert_reads, in_mode};
        use crate::open_point::{
            AT_OR_BEFORE, CHARACTERS_IN_RANGE, EMPTY_RANGE, EMPTY_STRING, OpenPoint, ReadingMode,
        };
        let substr = |start: i64, end: i64| {
            move || {
                super::evaluate(
                    "STRING.substr",
                    &[
                        string_term("hello"),
                        int_term(start.into()),
                        int_term(end.into()),
                    ],
                    declared(None),
                )
            }
        };
        let empty = BuiltinResult::Value(string_term(""));
        for (start, end) in [(3, 1), (1, 0), (10, 7), (0, -1), (-1, -3)] {
            assert_reads(
                OpenPoint::SUBSTR_START_AFTER_END,
                EMPTY_STRING,
                &empty,
                substr(start, end),
            );
        }
        for index in [1, 2, 4, -1, 6] {
            assert_reads(
                OpenPoint::SUBSTR_EMPTY_RANGE_INSIDE,
                EMPTY_RANGE,
                &empty,
                substr(index, index),
            );
        }
        // `(0, 0)` of the empty string is its one empty range, which the edge derivation of a
        // non-empty string does not reach: its `""` is `empty-range`'s, read and recorded, and
        // rests on no search from the length. Moved: it gave `""` with no reading, resting on
        // a search from the length being described (cause: KCore's row
        // substr-empty-range-inside, whose reason gives `""` there by the default).
        for index in [0, 1, -1] {
            assert_reads(
                OpenPoint::SUBSTR_EMPTY_RANGE_INSIDE,
                EMPTY_RANGE,
                &empty,
                move || {
                    super::evaluate(
                        "STRING.substr",
                        &[
                            string_term(""),
                            int_term(index.into()),
                            int_term(index.into()),
                        ],
                        declared(None),
                    )
                },
            );
        }
        for (start, end, point, expected) in [
            (-1, 2, OpenPoint::SUBSTR_NEGATIVE_START, "he"),
            (-3, -1, OpenPoint::SUBSTR_NEGATIVE_START, ""),
            (-1, 9, OpenPoint::SUBSTR_NEGATIVE_START, "hello"),
            (2, 9, OpenPoint::SUBSTR_END_PAST_LENGTH, "llo"),
            (5, 9, OpenPoint::SUBSTR_END_PAST_LENGTH, ""),
        ] {
            assert_reads(
                point,
                CHARACTERS_IN_RANGE,
                &BuiltinResult::Value(string_term(expected)),
                substr(start, end),
            );
        }
        let find = |hook: &'static str, start: i64| {
            move || {
                super::evaluate(
                    hook,
                    &[string_term("abc"), string_term("c"), int_term(start.into())],
                    declared(None),
                )
            }
        };
        // Past the end findString is -1 at every needle in both modes, with no reading. Moved:
        // it read find-past-end's `not-found`, recorded (cause: the release drops the row; no
        // occurrence starts past the length, kk:t172-find-out-of-range, settled).
        for start in [4, 5, 100] {
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                assert_eq!(
                    in_mode(mode, find("STRING.find", start)),
                    Ok((BuiltinResult::Value(int_term(BigInt::from(-1))), Vec::new())),
                    "{mode:?} findString(abc, c, {start})"
                );
            }
        }
        // find-negative-index and rfind-below-zero are decided `rest`, where a default-mode run
        // takes krust's pick and records it: `from-start` (the first `c` from 0, 2) and
        // `bound-at-or-before` (-1); a strict run stops there. Moved (rfind below 0): -1,
        // marked `outside-domain` in an execution (cause: KCore's row rfind-below-zero, a
        // departure decided rest). Moved: both recorded `rest` and left the application
        // unevaluated (cause: the owner's ruling, relayed by a8 2026-11-28, that krust picks its
        // own value at a `rest` row in default mode).
        for (point, hook, pick, value) in [
            (OpenPoint::FIND_NEGATIVE_INDEX, "STRING.find", FROM_START, 2),
            (
                OpenPoint::RFIND_BELOW_ZERO,
                "STRING.rfind",
                BOUND_AT_OR_BEFORE,
                -1,
            ),
        ] {
            for start in [-1, -2, -100] {
                assert_reads(
                    point,
                    pick,
                    &BuiltinResult::Value(int_term(BigInt::from(value))),
                    find(hook, start),
                );
                assert!(!point.parameter().choice.admits(pick), "{pick}");
            }
        }
        // rfind-direction's `at-or-before` where the directions differ, recorded: the last `c`
        // at or before 1 is none, and past the length it is 2 (at or after 5 none is). The
        // contrast: at 2 both directions give 2, and no reading is taken in either mode.
        for (start, expected) in [(1, -1), (5, 2)] {
            assert_reads(
                OpenPoint::RFIND_DIRECTION,
                AT_OR_BEFORE,
                &BuiltinResult::Value(int_term(BigInt::from(expected))),
                find("STRING.rfind", start),
            );
        }
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            assert_eq!(
                in_mode(mode, find("STRING.rfind", 2)),
                Ok((BuiltinResult::Value(int_term(BigInt::from(2))), Vec::new())),
                "{mode:?}"
            );
        }
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            for (evaluation, expected) in [
                (
                    Box::new(substr(1, 3)) as Box<dyn Fn() -> HookResult<BuiltinResult>>,
                    BuiltinResult::Value(string_term("el")),
                ),
                (Box::new(substr(0, 0)), empty.clone()),
                (Box::new(substr(5, 5)), empty.clone()),
                (
                    Box::new(find("STRING.find", 3)),
                    BuiltinResult::Value(int_term(BigInt::from(-1))),
                ),
                // Moved: rfindString past the length was this contrast; where the needle occurs
                // it reads rfind-direction now (cause: KCore's row rfind-direction, asserted
                // above), and the directions agree at 2.
                (
                    Box::new(find("STRING.rfind", 2)),
                    BuiltinResult::Value(int_term(BigInt::from(2))),
                ),
            ] {
                assert_eq!(
                    in_mode(mode, &*evaluation),
                    Ok((expected, vec![])),
                    "{mode:?}"
                );
            }
        }
    }

    /// A number outside the code points is no character: outside a run's scope, `chrChar` of one
    /// is withheld as `Unspecified`, the open point chr-ord-off-range taking no reading
    /// (`a_conversion_off_the_characters_is_the_point_chr_ord_off_range`). Whether a String holds
    /// a surrogate code point the definition does not settle (K's string syntax writes one,
    /// KORE's literals cannot), the open point chrchar-surrogate-number, so outside a run's scope
    /// `chrChar` of one stays unevaluated as `Unspecified`, taking no reading.
    /// `ordChar(chrChar(N)) == N` wherever `chrChar(N)` is computed.
    #[test]
    fn chr_of_a_surrogate_or_a_non_code_point_is_unspecified() {
        for code_point in [0xd800, 0xdbff, 0xdc00, 0xdfff] {
            assert!(
                matches!(
                    evaluate("STRING.chr", vec![int_term(code_point.into())]),
                    BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified { .. })
                ),
                "chrChar({code_point})"
            );
        }
        // In a default-mode run, as at `evaluates_string_operations_by_code_point`.
        for code_point in [0, 0xd7ff, 0xe000, 0x10ffff] {
            let BuiltinResult::Value(character) =
                evaluate_by_default("STRING.chr", vec![int_term(code_point.into())])
            else {
                panic!("chrChar({code_point}) is defined");
            };
            assert_eq!(
                evaluate_by_default("STRING.ord", vec![character]),
                BuiltinResult::Value(int_term(code_point.into())),
                "ordChar(chrChar({code_point}))"
            );
        }
        // Moved by chr-ord-off-range (kk:t174-chr-off-range): no longer a silent `\bottom`.
        for code_point in [-1, 0x110000] {
            assert!(
                matches!(
                    evaluate("STRING.chr", vec![int_term(code_point.into())]),
                    BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                        defined: false,
                        ..
                    })
                ),
                "chrChar({code_point})"
            );
        }
        assert_eq!(
            evaluate_by_default("STRING.chr", vec![int_term(0x1f980.into())]),
            BuiltinResult::Value(string_term("🦀"))
        );
    }

    /// The code point a `\xNN` escape writes is U+00NN, whose number is the escape's; a string
    /// of more or fewer than one code point is the open point chr-ord-off-range, withheld outside
    /// a run's scope.
    #[test]
    fn ord_of_an_escaped_code_point_is_its_value() {
        for (literal, expected) in [(r#""\xe9""#, 233), (r#""\x80""#, 128), (r#""\xff""#, 255)] {
            let value = k_rust_kore::kore::string::unquote(literal).unwrap();
            assert_eq!(
                evaluate("STRING.ord", vec![string_term(value.as_utf8().unwrap())]),
                BuiltinResult::Value(int_term(BigInt::from(expected))),
                "ordChar({literal})"
            );
        }
        assert_eq!(
            evaluate("STRING.ord", vec![string_term("é")]),
            BuiltinResult::Value(int_term(BigInt::from(233)))
        );
        // Moved by chr-ord-off-range (kk:t174-chr-off-range): no longer an `outside-domain`
        // `\bottom`.
        for text in ["\u{ff}\u{fe}", "\u{ff}a", ""] {
            assert!(
                matches!(
                    evaluate("STRING.ord", vec![string_term(text)]),
                    BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                        defined: false,
                        ..
                    })
                ),
                "ordChar({text:?})"
            );
        }
    }

    /// `Id2String` (`STRING.token2string`) reads a token's text back as a `String`. Without a
    /// definition the result sort of `String2Id` (`STRING.string2token`) has no kind, so the
    /// application is not decided, nor on a string the hook cannot read; with one, the token is
    /// built by the kind of its sort (`tests::domain_values` of the crate).
    #[test]
    fn token2string_reads_a_token_and_string2token_needs_a_definition() {
        let id = Sort::simple("SortId");
        for text in ["x", "_42"] {
            assert_eq!(
                evaluate(
                    "STRING.token2string",
                    vec![Term::raw_domain_value(id, text)]
                ),
                BuiltinResult::Value(string_term(text)),
                "Id2String({text:?})"
            );
            assert_eq!(
                super::evaluate(
                    "STRING.string2token",
                    &[string_term(text)],
                    declared(Some(&id))
                )
                .unwrap(),
                BuiltinResult::NotApplicable,
                "String2Id({text:?}) without a definition"
            );
        }
        assert_eq!(
            evaluate("STRING.string2token", vec![string_term("x")]),
            BuiltinResult::NotApplicable
        );
        let symbolic = Term::variable(crate::term::Variable::new(
            "S",
            Sort::builtin(BuiltinSort::String),
        ));
        assert_eq!(
            super::evaluate("STRING.string2token", &[symbolic], declared(Some(&id))).unwrap(),
            BuiltinResult::NotApplicable
        );
    }

    /// A symbolic code point may be valid on some instances, so `chrChar` of it is not decided.
    #[test]
    fn chr_of_a_symbolic_code_point_is_undecided() {
        let code_point = Term::variable(crate::term::Variable::new(
            "C",
            Sort::builtin(BuiltinSort::Int),
        ));
        assert_eq!(
            evaluate("STRING.chr", vec![code_point]),
            BuiltinResult::NotApplicable
        );
    }

    /// `findString` is the first occurrence starting at or after its index; a start at the end
    /// is a position of the haystack, and `""` there is the open point search-at-length. Past the
    /// end no needle occurs, so the search is -1 with no reading; a negative start is the open
    /// point find-negative-index. Each open point, outside a run's scope, takes no reading and
    /// leaves the application unevaluated naming it ([`substr_and_find_read_their_open_points`]
    /// reads them).
    ///
    /// Moved: past the end gave -1 here, marked `outside-domain` by `chosen_value` in an
    /// execution (cause: KCore's registry row find-past-end, default `not-found`, read only in a
    /// run's scope). Moved: a negative start searched from 0 here (`("l", -5)` gave 2, `("",
    /// -1)` 0, `("h", -2^100)` 0), marked `outside-domain` in an execution (cause: KCore's
    /// registry row find-negative-index, default `rest`, which names no value).
    #[test]
    fn find_searches_forward_from_any_index() {
        let at_point = |haystack: &str, needle: &str, start: BigInt, point| {
            assert!(
                matches!(
                    evaluate(
                        "STRING.find",
                        vec![string_term(haystack), string_term(needle), int_term(start.clone())],
                    ),
                    BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                        point: Some(found),
                        ..
                    }) if found == point
                ),
                "findString({haystack:?}, {needle:?}, {start})"
            );
        };
        use crate::open_point::OpenPoint;
        let beyond_i64: BigInt = BigInt::from(1_u8) << 100;
        at_point("hello", "", BigInt::from(5), OpenPoint::SEARCH_AT_LENGTH);
        at_point("a🦀é🦀", "", BigInt::from(4), OpenPoint::SEARCH_AT_LENGTH);
        at_point("", "", BigInt::from(0), OpenPoint::SEARCH_AT_LENGTH);
        at_point(
            "hello",
            "l",
            BigInt::from(-5),
            OpenPoint::FIND_NEGATIVE_INDEX,
        );
        at_point(
            "hello",
            "",
            BigInt::from(-1),
            OpenPoint::FIND_NEGATIVE_INDEX,
        );
        at_point("hello", "h", -&beyond_i64, OpenPoint::FIND_NEGATIVE_INDEX);
        // Moved: -1 here, past the code-point length 4; the byte sense finds `""` at byte 5 of
        // the ten (cause: KCore's row string-code-point-above-255, decided rest).
        at_point(
            "a🦀é🦀",
            "",
            BigInt::from(5),
            OpenPoint::STRING_CODE_POINT_ABOVE_255,
        );
        // Past the length no needle occurs, the empty one included: -1 with no reading (moved:
        // find-past-end's not-found, recorded, before the release dropped the row). A nonempty
        // needle at the length is -1 in every reading too.
        for (haystack, needle, start) in [
            ("hello", "", BigInt::from(6)),
            ("a🦀é🦀", "", BigInt::from(11)),
            ("hello", "", beyond_i64.clone()),
            ("hello", "o", BigInt::from(5)),
            ("hello", "l", BigInt::from(9)),
        ] {
            assert_eq!(
                evaluate(
                    "STRING.find",
                    vec![
                        string_term(haystack),
                        string_term(needle),
                        int_term(start.clone())
                    ],
                ),
                BuiltinResult::Value(int_term(BigInt::from(-1))),
                "findString({haystack:?}, {needle:?}, {start})"
            );
        }
        for (needle, start, expected) in [("l", 1, 2), ("l", 3, 3), ("", 4, 4), ("h", 0, 0)] {
            assert_eq!(
                evaluate(
                    "STRING.find",
                    vec![
                        string_term("hello"),
                        string_term(needle),
                        int_term(start.into()),
                    ],
                ),
                BuiltinResult::Value(int_term(expected.into())),
                "findString(hello, {needle:?}, {start})"
            );
        }
    }

    /// `rfindString` outside a run's scope: a value where its two directions agree, and an
    /// unevaluated application naming the point elsewhere: rfind-direction where the last
    /// occurrence at or before the index and the last at or after it differ, past the length
    /// included, and at the empty needle below the length, search-at-length at the empty needle
    /// at or past the length, rfind-below-zero below 0.
    ///
    /// Moved (cause: KCore's rows rfind-direction, search-at-length and rfind-below-zero): these
    /// were all values here, k-rust's at-or-before search, -1 below 0, marked `outside-domain`
    /// off the haystack in an execution. The empty needle below the length was the index with
    /// no reading (cause: KCore's corrected search-at-length row, rfind-direction's pick there).
    #[test]
    fn rfind_searches_back_from_any_index() {
        use crate::open_point::OpenPoint;
        let beyond_i64: BigInt = BigInt::from(1_u8) << 100;
        for (haystack, needle, start, expected) in [
            (
                "hello",
                "l",
                BigInt::from(4),
                Err(OpenPoint::RFIND_DIRECTION),
            ),
            (
                "hello",
                "l",
                BigInt::from(2),
                Err(OpenPoint::RFIND_DIRECTION),
            ),
            (
                "hello",
                "l",
                BigInt::from(1),
                Err(OpenPoint::RFIND_DIRECTION),
            ),
            (
                "hello",
                "l",
                BigInt::from(100),
                Err(OpenPoint::RFIND_DIRECTION),
            ),
            (
                "hello",
                "l",
                beyond_i64.clone(),
                Err(OpenPoint::RFIND_DIRECTION),
            ),
            (
                "a🦀é🦀",
                "🦀",
                BigInt::from(2),
                Err(OpenPoint::RFIND_DIRECTION),
            ),
            (
                "hello",
                "",
                beyond_i64.clone(),
                Err(OpenPoint::SEARCH_AT_LENGTH),
            ),
            (
                "hello",
                "",
                BigInt::from(5),
                Err(OpenPoint::SEARCH_AT_LENGTH),
            ),
            ("", "", BigInt::from(0), Err(OpenPoint::SEARCH_AT_LENGTH)),
            (
                "hello",
                "h",
                BigInt::from(-1),
                Err(OpenPoint::RFIND_BELOW_ZERO),
            ),
            (
                "hello",
                "",
                -beyond_i64.clone(),
                Err(OpenPoint::RFIND_BELOW_ZERO),
            ),
            (
                "hello",
                "",
                BigInt::from(3),
                Err(OpenPoint::RFIND_DIRECTION),
            ),
            (
                "hello",
                "",
                BigInt::from(0),
                Err(OpenPoint::RFIND_DIRECTION),
            ),
            // Moved: the directions agree at 3, which was the value here; the byte sense's last
            // occurrence at or before 3 is the crab's first, at byte 1 (cause: KCore's row
            // string-code-point-above-255, decided rest).
            (
                "a🦀é🦀",
                "🦀",
                BigInt::from(3),
                Err(OpenPoint::STRING_CODE_POINT_ABOVE_255),
            ),
            // The contrast: where the directions agree.
            ("hello", "o", BigInt::from(4), Ok(4)),
            ("hello", "z", BigInt::from(2), Ok(-1)),
            ("hello", "z", BigInt::from(9), Ok(-1)),
        ] {
            let result = evaluate(
                "STRING.rfind",
                vec![
                    string_term(haystack),
                    string_term(needle),
                    int_term(start.clone()),
                ],
            );
            match expected {
                Ok(index) => assert_eq!(
                    result,
                    BuiltinResult::Value(int_term(BigInt::from(index))),
                    "rfindString({haystack:?}, {needle:?}, {start})"
                ),
                Err(point) => assert!(
                    matches!(
                        result,
                        BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                            point: Some(found),
                            ..
                        }) if found == point
                    ),
                    "rfindString({haystack:?}, {needle:?}, {start}): {result:?}"
                ),
            }
        }
        // U+00C3, the code point numbered like the first byte of the UTF-8 of "é", does not
        // occur in "é".
        assert_eq!(
            evaluate(
                "STRING.rfind",
                vec![string_term("é"), string_term("\u{c3}"), int_term(1.into())]
            ),
            BuiltinResult::Value(int_term(BigInt::from(-1)))
        );
    }

    /// The radix "can be anywhere between 2 and 36" (`domains.md`), and both hooks are partial:
    /// outside that range the description covers no conversion, in either direction, and the
    /// evaluator's answer is `\bottom`, one model's (`Undescribed`; GAP K2).
    #[test]
    fn bases_outside_two_through_thirty_six_are_undefined() {
        for (hook, value) in [
            ("STRING.string2base", string_term("11")),
            ("STRING.base2string", int_term(255.into())),
        ] {
            for base in [-2_i64, 0, 1, 37, 1 << 40] {
                assert_eq!(
                    evaluate(hook, vec![value.clone(), int_term(base.into())]),
                    BuiltinResult::Bottom(Undefinedness::Undescribed),
                    "{hook} base {base}"
                );
            }
            for base in [2, 36] {
                assert!(
                    matches!(
                        evaluate(hook, vec![value.clone(), int_term(base.into())]),
                        BuiltinResult::Value(_)
                    ),
                    "{hook} base {base}"
                );
            }
        }
    }

    /// `String2Int` reads an optional sign and decimal digits, and `String2Base` the digits of
    /// its base in either case; a `_` separator is neither, so such strings are undefined.
    #[test]
    fn integer_conversions_accept_only_signed_digits() {
        let to_int = |text: &str| evaluate("STRING.string2int", vec![string_term(text)]);
        let to_base = |text: &str, base: i64| {
            evaluate(
                "STRING.string2base",
                vec![string_term(text), int_term(base.into())],
            )
        };
        assert_eq!(to_int("+15"), BuiltinResult::Value(int_term(15.into())));
        assert_eq!(to_int("-007"), BuiltinResult::Value(int_term((-7).into())));
        assert_eq!(
            to_base("fF", 16),
            BuiltinResult::Value(int_term(255.into()))
        );
        for text in ["1_0", "1_", "_1", "-_1", "", "+", "-", "+-1", " 1", "1e3"] {
            assert_eq!(
                to_int(text),
                BuiltinResult::Bottom(Undefinedness::Undescribed),
                "{text:?}"
            );
        }
        assert_eq!(
            to_base("f_f", 16),
            BuiltinResult::Bottom(Undefinedness::Undescribed)
        );
        assert_eq!(
            to_base("12", 2),
            BuiltinResult::Bottom(Undefinedness::Undescribed)
        );
        // A radix numeral carries the sign of `String2Int`'s syntax, so that `String2Base` reads
        // back every `Base2String`, negative ones included.
        assert_eq!(
            to_base("+fF", 16),
            BuiltinResult::Value(int_term(255.into()))
        );
        assert_eq!(
            to_base("-z", 36),
            BuiltinResult::Value(int_term((-35).into()))
        );
        for text in ["+", "-", "+-1", "--1", "1-"] {
            assert_eq!(
                to_base(text, 16),
                BuiltinResult::Bottom(Undefinedness::Undescribed),
                "{text:?}"
            );
        }
    }
}
