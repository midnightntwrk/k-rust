//! Deterministic `STRING` hooks: per-call operations on strings.

use super::Undefinedness;
use num_bigint::{BigInt, Sign};
use num_traits::ToPrimitive;

use k_rust_kore::kore::ast::{KoreString, TextForm};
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

/// The application a `STRING` hook evaluates, beyond its arguments: its declared result sort and
/// the declarations of the definition it belongs to. Whether its symbol is declared `total` is
/// the application's scope's (`super::declared_total`), read only at the step whose answer
/// depends on it.
#[derive(Clone, Copy)]
pub(super) struct Declaration<'a> {
    pub(super) result_sort: Option<&'a Sort>,
    pub(super) facts: Option<&'a dyn DeclarationFacts<Sort = Sort>>,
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
        "STRING.token2string" => token_to_string(arguments, declaration),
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
    //
    // That value is the comparison's only where the term denotes one string, since the
    // application compares each string the term denotes with each: a variable does, and a term
    // in which no count rests on a reading. Where the term holds a constructor no written
    // sentence states one value of, or a hookless literal, it denotes one string only under
    // kk:t400-ctor-functional's `one-value`, or kk:t440-hookless-token-dv's sentence (b) (ruling
    // a8, which sites ask t400 (3')), asked here where the value rests on it
    // ([`Term::at_most_one_element_read`]); not read, the comparison is left to the reading
    // below, which evaluates no such term.
    if arguments[0] == arguments[1]
        && !matches!(arguments[0].kind(), TermKind::DomainValue { .. })
        && arguments[0].at_most_one_element_read()
    {
        return Ok(BuiltinResult::Value(bool_term(comparison(&[], &[]))));
    }
    let Some((left, right)) = read_string(&arguments[0]).zip(read_string(&arguments[1])) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    // UTF-8 orders byte strings as it orders the code point sequences they encode. A String is
    // a sequence of code points, a code point above U+00FF one character as one below it
    // (kk:t713-string-code-point-above-255, settled).
    let holds = comparison(left.as_bytes(), right.as_bytes());
    Ok(BuiltinResult::Value(bool_term(holds)))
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
    let Some(value) = read_indexed(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let Some((start, end)) = read_int(&arguments[1]).zip(read_int(&arguments[2])) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let length = BigInt::from(value.length());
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
    let substring = value.code_points(&start, &end);
    Ok(BuiltinResult::Value(string_term(substring)))
}

/// A `String` value's code points, read for `STRING.length` and `STRING.substr`, which index
/// them ([`read_indexed`]).
#[derive(Clone, Copy)]
enum Indexed<'a> {
    /// A payload of ASCII bytes alone ([`TextForm::Ascii`]). Each byte below 0x80 is a whole
    /// UTF-8 sequence, one code point, so the code point at index `i` is the byte at offset `i`
    /// and the value has as many code points as bytes: indices are byte offsets, read in O(1),
    /// with no pass over the text.
    Ascii(&'a [u8]),
    /// Any other UTF-8 payload ([`TextForm::Utf8`]): a code point may take several bytes, so
    /// indices are found by walking the code points ([`code_points`]).
    Text(&'a str),
}

impl<'a> Indexed<'a> {
    /// The number of code points (kk:t713-string-code-point-above-255, settled).
    fn length(self) -> usize {
        match self {
            Self::Ascii(bytes) => bytes.len(),
            Self::Text(text) => text.chars().count(),
        }
    }

    /// The code points at the indices of `[start..end)` that exist: both ends clamped into
    /// `[0, lengthString(value)]`, as integers of any size. On an ASCII payload an index is
    /// its byte offset, so the clamped indices slice the bytes directly; the slice is ASCII, so
    /// UTF-8, and reading it as text checks only its own bytes.
    fn code_points(self, start: &BigInt, end: &BigInt) -> &'a str {
        match self {
            Self::Ascii(bytes) => {
                let offset = |index: &BigInt| {
                    if index.sign() == Sign::Minus {
                        return 0;
                    }
                    index
                        .to_usize()
                        .map_or(bytes.len(), |unit| unit.min(bytes.len()))
                };
                let (start, end) = (offset(start), offset(end));
                if start >= end {
                    return "";
                }
                std::str::from_utf8(&bytes[start..end]).expect("ASCII bytes are UTF-8")
            }
            Self::Text(text) => code_points(text, start, end),
        }
    }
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
    value: Indexed<'_>,
    (start, end): (&BigInt, &BigInt),
    at: &Term,
) -> HookResult<BuiltinResult> {
    let reading = crate::open_point::chosen_reading(point, false);
    super::at_open_point(point, &[reading], at, || {
        (reading? == crate::open_point::CHARACTERS_IN_RANGE).then(|| {
            Stated::Answer(BuiltinResult::Value(string_term(
                value.code_points(start, end),
            )))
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
    let Some(value) = read_indexed(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    Ok(BuiltinResult::Value(int_term(BigInt::from(value.length()))))
}

/// `countAllOccurrences(S, N)` is the number of occurrences of `N` in `S` found from the left,
/// each search starting after the previous match: the `domains.md` equations count one at the
/// first occurrence and continue on the rest of `S` after it. For an empty `N` those equations
/// give `countAllOccurrences(S, "") = 1 +Int countAllOccurrences(S, "")` (the empty needle is
/// found at 0 and nothing is consumed), which no integer satisfies, against the prose's count:
/// the registry row count-empty-needle, a departure whose default is `description` (`n + 1`),
/// read at [`empty_needle`] where `S` is a value; at a symbolic `S` the application is left
/// unevaluated, reading nothing, which also keeps the simplifier from applying the diverging
/// equations.
///
/// Where two occurrences of a non-empty `N` overlap, the prose's count of the indices `N`
/// occurs at and the equations' count from the left differ (string-count-overlapping-occurrences,
/// decided `left-to-right`): a default-mode run takes the default, the equations' count, and
/// records it; a strict run stops; work that must hold in every reading leaves the application
/// unevaluated. Where the two counts agree no reading is taken.
///
/// Matching the UTF-8 of `N` in the UTF-8 of `S` finds exactly the occurrences that start and end
/// on code point boundaries, since no code point's encoding starts inside another's.
fn count_all_occurrences(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("STRING.countAllOccurrences", arguments, 2)?;
    if let Some(answer) = empty_needle(
        COUNT_DESCRIPTION.0,
        &[COUNT_DESCRIPTION],
        &arguments[1],
        read_string(&arguments[0]).map(|haystack| {
            move || BuiltinResult::Value(int_term(BigInt::from(haystack.chars().count()) + 1))
        }),
    ) {
        return answer;
    }
    let Some((haystack, needle)) = read_string(&arguments[0]).zip(read_string(&arguments[1]))
    else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let count = haystack.matches(needle).count();
    // Where occurrences overlap, the prose's count of every index an occurrence starts at and
    // the equations' count from the left differ: string-count-overlapping-occurrences, decided
    // `left-to-right`, `count`, which a default-mode run takes and records. Under another
    // reading named for the run krust computes nothing here.
    if occurrences_at_every_index(haystack, needle)? != count {
        use crate::open_point::{OpenPoint, chosen_reading};
        let point = OpenPoint::STRING_COUNT_OVERLAPPING_OCCURRENCES;
        let reading = chosen_reading(point, false);
        return super::at_open_points(point, &[(point, reading)], &arguments[0], || {
            (reading? == LEFT_TO_RIGHT)
                .then(|| Stated::Answer(BuiltinResult::Value(int_term(BigInt::from(count)))))
        });
    }
    Ok(BuiltinResult::Value(int_term(BigInt::from(count))))
}

/// string-count-overlapping-occurrences' default, a reading of its entry:
/// `countAllOccurrences(S, N)` counts the occurrences found from the left, each search resuming
/// after the previous match, as the `domains.md` equations do.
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
/// countAllOccurrences(S, N))`); for an empty `N` that count is count-empty-needle's and the
/// replacement replace-empty-needle's ([`empty_needle`]).
///
/// Where two occurrences of the needle share a code point, the occurrences replaced are those
/// found from the left without overlap, each search after the previous match
/// (kk:t785-replace-overlap, settled): `replaceAll("aaa", "aa", "b")` is `"ba"`.
fn replace_all(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("STRING.replaceAll", arguments, 3)?;
    if let Some(answer) = empty_needle(
        REPLACE_DESCRIPTION.0,
        &[REPLACE_DESCRIPTION, COUNT_DESCRIPTION],
        &arguments[1],
        read_string(&arguments[0])
            .zip(read_string(&arguments[2]))
            .map(|(haystack, replacement)| {
                move || replaced_at_every_position(haystack, replacement)
            }),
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
    // `str::replace` takes the occurrences from the left, each search after the previous match.
    let replaced = haystack.replace(needle, replacement);
    Ok(BuiltinResult::Value(string_term(replaced)))
}

/// `replaceAll(S, "", R)` under the defaults ([`empty_needle`]): `R` at each of the `n + 1`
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
/// the empty string. Both rows are departures whose default is `description`, coupled to
/// whether `""` occurs at the length: search-at-length's one shared choice, whose default
/// `occurs-at-length` gives the `n + 1` occurrences of `""` the two count.
///
/// `value` computes what the readings of `picks` (`point`'s and `also`'s: count-empty-needle's
/// `description`, `n + 1` occurrences of `""`; replace-empty-needle's `description`, `R` before
/// each of those `n + 1` positions, after the last code point too) and search-at-length's
/// `occurs-at-length` give, at a haystack (and a replacement) that is a value; `None` where an
/// argument is no value. Where the registry's choice at each row is the reading named here, a
/// default-mode run takes and records them and gives `value`, which rests on them, and a strict
/// run stops at `point` (`super::at_open_points`); work that must hold in every reading leaves
/// the application unevaluated. Where a row's choice is another reading, krust computes nothing
/// there.
///
/// Where an argument is no value (`value` is `None`), krust computes no value under any reading
/// and the application is left unevaluated, defined where the symbol is declared `total` and
/// its arguments are defined: that answer rests on the declaration alone, which holds whichever
/// reading is taken, so no reading is taken or recorded and nothing stops, in every mode
/// (ruling a8: a hook records or stops only where its answer rests on the reading). So too
/// where the value computed is a refusal (a result above the caller's bound,
/// `super::gives_an_answer`): no answer is given, so none rests on the readings.
fn empty_needle<V: FnOnce() -> BuiltinResult>(
    point: crate::open_point::OpenPoint,
    picks: &[(crate::open_point::OpenPoint, &'static str)],
    needle: &Term,
    value: Option<V>,
) -> Option<HookResult<BuiltinResult>> {
    use crate::open_point::{OpenPoint, chosen_reading};
    if !read_string(needle).is_some_and(str::is_empty) {
        return None;
    }
    let Some(value) = value else {
        return Some(Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::Unspecified {
                detail: format!(
                    "the application is at the open point {point} at an argument that is no \
                     value: krust computes no value there, and the application left unevaluated \
                     rests on no reading"
                ),
                defined: super::total_at_defined_arguments(),
                defined_at_defined_arguments: super::declared_total(),
                at_a_silence: false,
                point: Some(point),
            },
        )));
    };
    let named: Vec<_> = picks
        .iter()
        .copied()
        .chain(std::iter::once((
            OpenPoint::SEARCH_AT_LENGTH,
            OCCURS_AT_LENGTH,
        )))
        .map(|(of, reading)| (of, chosen_reading(of, false), reading))
        .collect();
    let computed = named
        .iter()
        .all(|(_, chosen, reading)| *chosen == Some(*reading));
    let readings: Vec<_> = named.iter().map(|(of, chosen, _)| (*of, *chosen)).collect();
    if !computed {
        return Some(super::at_open_points(point, &readings, needle, || None));
    }
    let value: HookResult<BuiltinResult> = Ok(value());
    if !super::gives_an_answer(&value) {
        return Some(value);
    }
    Some(super::at_open_points(point, &readings, needle, || {
        value.ok().map(Stated::Answer)
    }))
}

/// count-empty-needle's default, the entry's reading `description` ([`empty_needle`]).
const COUNT_DESCRIPTION: (crate::open_point::OpenPoint, &str) = (
    crate::open_point::OpenPoint::COUNT_EMPTY_NEEDLE,
    crate::open_point::DESCRIPTION,
);
/// replace-empty-needle's default, the entry's reading `description`: `R` before each of the
/// first `min(K, n + 1)` indices, so at `replaceAll`, whose count is `n + 1`, after the last code
/// point too ([`empty_needle`]).
const REPLACE_DESCRIPTION: (crate::open_point::OpenPoint, &str) = (
    crate::open_point::OpenPoint::REPLACE_EMPTY_NEEDLE,
    crate::open_point::DESCRIPTION,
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
/// - `findString` at a negative `I` is the search from 0 (kk:t184-find-negative-index,
///   settled): no reading of its own. `rfindString` at a negative `I` is the open point
///   rfind-below-zero, whose default `bound-at-or-before` gives -1 ([`rest_at`]).
/// - Whether `""` occurs at the length `n` is search-at-length, one shared choice:
///   `findString(S, "", n)` and `rfindString(S, "", I)` at `I >= n` read it, and rfind also
///   reads rfind-direction there; its default `occurs-at-length` gives `n` at both
///   ([`rest_at`]).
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
    let answered = |index: i64| Ok(BuiltinResult::Value(int_term(BigInt::from(index))));
    if start.sign() == Sign::Minus && reverse {
        // rfind-below-zero's `bound-at-or-before`: no position at or before `I < 0`, so -1.
        return rest_at(
            OpenPoint::RFIND_BELOW_ZERO,
            BOUND_AT_OR_BEFORE,
            &[],
            at,
            search(haystack, needle, &start, true)?,
        );
    }
    // `findString(S, N, I)` at `I < 0` is the search from the start, `findString(S, N, 0)`
    // (kk:t184-find-negative-index, settled), which reads what a search from 0 reads
    // (search-at-length at the empty haystack and needle).
    let start = if start.sign() == Sign::Minus {
        BigInt::from(0)
    } else {
        start
    };
    if needle.is_empty() && start >= length {
        if !reverse && start > length {
            // `""` occurs at no index past the length, in every reading.
            return answered(-1);
        }
        // Whether `""` occurs at the length: search-at-length's one shared choice, whose
        // default `occurs-at-length` gives `n` here. rfind's value there turns on the direction
        // too (at or after the length only that occurrence can be found).
        let also: &[OpenPoint] = if reverse {
            &[OpenPoint::RFIND_DIRECTION]
        } else {
            &[]
        };
        let index = search(haystack, needle, &start, reverse)?;
        return rest_at(
            OpenPoint::SEARCH_AT_LENGTH,
            OCCURS_AT_LENGTH,
            also,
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

/// rfind-below-zero's default, the entry's reading: `rfindString(S, N, I)` at `I < 0` is -1,
/// no position being at or before `I`.
const BOUND_AT_OR_BEFORE: &str = "bound-at-or-before";
/// search-at-length's default: `""` occurs at the length, so `findString(S, "", n) = n` and
/// `rfindString(S, "", I) = n` at `I >= n`.
const OCCURS_AT_LENGTH: &str = "occurs-at-length";

/// The application at `point`, beside the parameters of `also`, whose readings the outcome
/// rests on as well (`at` the argument holding the point), where `value` is the integer the
/// reading `reading` of `point` gives. That reading is taken where it is the registry's choice,
/// or, where the choice is `rest`, krust's own pick (`crate::open_point::chosen_or_picked`): a
/// default-mode run then records it with the readings of `also` and gives `value`. Under
/// another choice krust computes nothing there. A strict run stops at `point`; work that must
/// hold in every reading leaves the application unevaluated (`super::at_open_points`).
fn rest_at(
    point: crate::open_point::OpenPoint,
    reading: &'static str,
    also: &[crate::open_point::OpenPoint],
    at: &Term,
    value: i64,
) -> HookResult<BuiltinResult> {
    use crate::open_point::{REST, chosen_or_picked, chosen_reading};
    let own = chosen_or_picked(point, false, reading);
    let readings: Vec<_> = std::iter::once((point, own))
        .chain(
            also.iter()
                .map(|other| (*other, chosen_reading(*other, false))),
        )
        .collect();
    super::at_open_points(point, &readings, at, || match own? {
        REST => Some(Stated::Nothing),
        taken if taken == reading => Some(Stated::Answer(BuiltinResult::Value(int_term(
            BigInt::from(value),
        )))),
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

fn string_to_base(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("STRING.string2base", arguments, 2)?;
    let Some(value) = read_string(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let Some(base) = read_int(&arguments[1]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    // No value, both sites, in every model (`Stated`). "This radix can be anywhere between 2
    // and 36" (domains.md:1826) states the radix domain, and a radix outside it falls outside
    // (kk:t173-string2base-sign, settled). The digits that "will be used" at each radix
    // (:1826-1828) state the strings' domain: a string holding a character that is no digit of
    // the radix falls outside it (kk:t466-string-int-conversions-off-syntax (8)(a), point
    // string2base-off-digits). On the premise that the parenthetical of :1820-1822 reaches the
    // radix conversions, which t173 takes for the optional sign, its "nonempty" places `""`
    // outside too (t466 (8)(b), string2base-empty). Off a domain a function that is not total is
    // "not defined" (:14-15): no value. Leading zeros are no point (t466 (9)): they are digits.
    let Some(base) = read_base(&base) else {
        return Ok(BuiltinResult::Bottom(Undefinedness::Stated));
    };
    Ok(parse_integer(value, base).map(int_term).map_or(
        BuiltinResult::Bottom(Undefinedness::Stated),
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
    // No value in every model (`Stated`): "This radix can be anywhere between 2 and 36"
    // (domains.md:1826) states the radix domain, and off it a function that is not total is "not
    // defined" (:14-15) (kk:t466-string-int-conversions-off-syntax (6), point
    // base2string-radix-off-range). A negative integer is inside the domain, and on the reach
    // premise of :1820-1823 it is written with its sign (t466 (7), base2string-negative):
    // `Base2String(-5, 2)` is "-101".
    let Some(base) = read_base(&base) else {
        return Ok(BuiltinResult::Bottom(Undefinedness::Stated));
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
    // No value in every model (`Stated`): "The String will be represented in the syntax of the
    // `INT` module (i.e., a nonempty sequence of digits optionally prefixed by a sign)"
    // (domains.md:1820-1822) states the strings of the conversion, a domain, and off it a
    // function that is not total is "not defined" (:14-15)
    // (kk:t466-string-int-conversions-off-syntax (5), point string2int-off-syntax). Leading
    // zeros are digits of that syntax: "+007" is 7 (t466 (2), (9)).
    Ok(parse_integer(value, 10).map(int_term).map_or(
        BuiltinResult::Bottom(Undefinedness::Stated),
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
/// point: no value, settled (kk:t174-chr-off-range). The one sentence describing the two
/// functions (domains.md:1738-1739) pairs a character, "a string containing a single code
/// point", with the number of that code point, and the code points are the integers 0 to
/// 0x10FFFF. So the integers `chrChar` converts are the numbers of characters, and the strings
/// `ordChar` converts are the characters: an argument outside is off the function's domain,
/// where the prelude says a function that is not total is "not defined" (domains.md:14-15), no
/// value in every model (`Undefinedness::Stated`). No reading is taken or recorded, and no run
/// stops at a hook here, in either mode. At a symbol a definition declares `total` the
/// declaration contradicts the text there, and the application is `\bottom` as at every
/// `\bottom` the text states.
fn off_the_characters() -> HookResult<BuiltinResult> {
    Ok(BuiltinResult::Bottom(Undefinedness::Stated))
}

/// The reading of string-surrogate-code-points (kk:t802-string-surrogate-characters) under
/// which `chrChar` at a surrogate's number has no value, checked against the registry when
/// the build evaluates it.
const SCALAR_VALUES_ONLY: crate::open_point::ParameterReading =
    crate::open_point::ParameterReading::at(
        crate::open_point::OpenPoint::STRING_SURROGATE_CODE_POINTS,
        crate::open_point::SCALAR_VALUES_ONLY,
    );

/// `chrChar(N)` is the string of the one code point N. A number outside the code points
/// `[0, 0x10FFFF]` is no character: no value, [`off_the_characters`].
///
/// A surrogate's number (U+D800 to U+DFFF) is a code point's, and whether a String holds that
/// code point is the open point string-surrogate-code-points (kk:t802-string-surrogate-characters;
/// kk:t712-chrchar-surrogate's readings are its readings, same_as). chrChar(N) is the character
/// whose number is N. Under the default `scalar-values-only` no String holds a surrogate, so no
/// character has the number and the application has no value, which every model of that
/// reading gives (`Undefinedness::Stated`); under `surrogates-are-characters` it is the String of
/// the one code point, which KORE cannot write and krust does not compute. `STRING.chr` is not
/// `total`, so no value is excluded there: a default-mode run takes `scalar-values-only`, records
/// it and gives `\bottom`; a strict run stops there, and work that must hold in every reading
/// leaves the application unevaluated (`super::absent_at_open_point`). At a symbol a definition
/// declares `total` the declaration states one value there, which excludes no reading: it meets
/// `scalar-values-only`'s no value (ruling REACH). A strict run stops at the point, and a
/// default-mode run takes `scalar-values-only`, records it and gives `\bottom`, which the step
/// that took it meets with the declaration's one value, so the text has no model there under
/// the defaults (`super::at_open_points`). Work in no scope takes no reading: the application
/// is left unevaluated, defined at defined arguments by the declaration, the one thing every
/// model of the text gives it, and warned of nowhere.
fn chr(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("STRING.chr", arguments, 1)?;
    // A symbolic code point may be valid on some instances and invalid on others.
    let Some(value) = read_int(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let Some(value) = value.to_u32().filter(|value| *value <= 0x10ffff) else {
        return off_the_characters();
    };
    if let Some(character) = char::from_u32(value) {
        // One code point, a character above U+00FF as one below it
        // (kk:t713-string-code-point-above-255, settled).
        return Ok(BuiltinResult::Value(string_term(character.to_string())));
    }
    // `surrogates-are-characters` states a value KORE cannot write, which krust does not
    // compute: the application left unevaluated is its answer. No reading states nothing here.
    super::absent_at_open_point(
        crate::open_point::OpenPoint::STRING_SURROGATE_CODE_POINTS,
        SCALAR_VALUES_ONLY.reading,
        &[],
        &arguments[0],
    )
}

/// `ordChar(S)` is the number of the one code point of S. A string of any other length is no
/// character: no value, [`off_the_characters`].
fn ord(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("STRING.ord", arguments, 1)?;
    let Some(value) = read_string(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let mut characters = value.chars();
    let (Some(character), None) = (characters.next(), characters.next()) else {
        return off_the_characters();
    };
    // The number of the one code point, above U+00FF as below it
    // (kk:t713-string-code-point-above-255, settled).
    Ok(BuiltinResult::Value(int_term(BigInt::from(u32::from(
        character,
    )))))
}

/// The token's code points as a `String`. A payload stores them in the encoding of its sort's
/// name (`kore::string::LiteralEncoding::of_domain_value`): one byte per code point at
/// `SortBytes`, their UTF-8 at every other name, a sort hooked `BYTES.Bytes` under another name
/// included. So the encoding is read off the name here, not the hook.
///
/// kk:t527-token2string states the value at a token of a sort with no hook only, where each
/// element is given by one text, its name (t527 (2), (3)): the declaration's facts say which
/// sort that is, its kind [`DomainKind::Token`]. At a sort with a hook (`INT.Int`, and every
/// other) two texts may write one element, so the text is no function of the element, and t527
/// (4) states nothing there, nor does another entry or registry row: the application is
/// withheld, no value given and no reading recorded in either mode, the token's text not read.
/// (Bool is the one hooked sort whose elements each have one text, but no entry states its
/// value either, so it is withheld too.)
/// Without a definition's facts the sort's hook is not known, so the application is not
/// evaluated.
fn token_to_string(arguments: &[Term], declaration: Declaration<'_>) -> HookResult<BuiltinResult> {
    expect_arity("STRING.token2string", arguments, 1)?;
    let TermKind::DomainValue { sort, value } = arguments[0].kind() else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let Some(facts) = declaration.facts else {
        return Ok(BuiltinResult::NotApplicable);
    };
    match facts.domain_kind(sort) {
        Some(DomainKind::Token) => {}
        Some(_) => {
            // Withheld: no value, and nothing read or recorded, no entry or registry row giving
            // a reading here.
            return Ok(super::withheld_at_a_silence(
                "STRING.token2string at a token of a sort with a hook, at which no sentence \
                 states the String (kk:t527-token2string (4))"
                    .to_owned(),
            ));
        }
        None => return Ok(BuiltinResult::NotApplicable),
    }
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
/// A text that names no element of the sort is the open point string-to-token-no-element
/// (kk:t529-string2token-hooked-sort), read at [`names_no_element`]. A text that names an
/// element whose canonical text is beyond a bound of k-rust is the resource refusal whatever the
/// declaration's totality, never `\bottom`. Without the declarations of a definition, or at a
/// sort without domain values, the result sort has no kind, and the application is not
/// evaluated.
fn string_to_token(arguments: &[Term], declaration: Declaration<'_>) -> HookResult<BuiltinResult> {
    expect_arity("STRING.string2token", arguments, 1)?;
    let Some(text) = read_string(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let (Some(result_sort), Some(facts)) = (declaration.result_sort, declaration.facts) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let names_no_element = || names_no_element(&arguments[0]);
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
    // A sort hooked `KVAR.KVar` has the kind `UnknownHook`, every text of which is a domain value,
    // and its elements are the identifiers alone (kk:t742-kvar-sort (3)): `"1x"` names no KVar.
    if facts.is_kvar_sort(result_sort) && !k_rust_domain::is_kvar_text(text.as_bytes()) {
        return names_no_element();
    }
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
        // A format with a field of 1 is no size bound: the backend reads no value of it, as every
        // Float hook at it is refused (`builtin::float`), so the application is unsupported.
        Err(TextRejection::BeyondBound(DomainValueBound::FloatFormat)) => Ok(
            BuiltinResult::Unsupported(UnsupportedHookReason::ArgumentOutOfRange {
                detail: format!(
                    "String2Token of {} at {}: the backend does not compute a Float format whose \
                     precision or exponent-bits field is 1",
                    described_text(text),
                    externalize::sort(result_sort),
                ),
            }),
        ),
        Err(TextRejection::BeyondBound(bound)) => Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::ResultTooLarge {
                detail: format!(
                    "String2Token of {}: the value it names at {} is beyond a resource bound of \
                     the build: {}",
                    described_text(text),
                    externalize::sort(result_sort),
                    match bound {
                        DomainValueBound::MIntResidue { .. } =>
                            "its canonical text is beyond the bound on the integers the backend \
                             computes",
                        DomainValueBound::FloatCanonicalText { .. }
                        | DomainValueBound::FloatFormat =>
                            "its canonical text, the exact decimal of the Float value it rounds \
                             to, is beyond MAX_FLOAT_CANONICAL_BITS",
                    }
                ),
            },
        )),
    }
}

/// `String2Token(S)` where `S` (held by `at`) names no element of the application's result
/// sort: the open point string-to-token-no-element (kk:t529-string2token-hooked-sort). The sort
/// has a hook here: at a sort with no hook every text is a token of it
/// (kk:t443-hookless-token-beyond-regex), so no text reaches this site there. The sites are a
/// text off the literals of the kind the sort's hook gives (`"abc"` at a sort hooked `INT.Int`),
/// a code point above U+00FF at a sort hooked `BYTES.Bytes`, a text that is no identifier at a
/// sort hooked `KVAR.KVar` (`String2KVar("1x")`, and `String2KVar("_-1")`, which `freshKVar(-1)`
/// gives by its rule; kk:t742-kvar-sort (2)-(3), [`k_rust_domain::is_kvar_text`]), and any text
/// at a closed sort hooked `MINT.MInt` that names no width, which has no literal (whether such a
/// sort has elements at all is mint-sort-without-width's, a row not read here).
///
/// The default `unnamed-element` states that the application of a `total` declaration is one
/// element of the sort that no sentence names, and no rule may assume which: krust computes none,
/// so its answer is the application left unevaluated, defined, naming the point
/// ([`Stated::Nothing`], whose outcome is defined exactly where the symbol is declared `total`
/// and every argument is, `super::at_open_point`; the one argument is a literal here). A text
/// that names an element (`"07"` at `INT.Int`, which is 7) never reaches this site, so the
/// reading changes no value krust computes.
///
/// What the reading does not cover: it rests on the declaration's `total` (the entry's three
/// sentences meet only there), and a partial declaration states no value. There no sentence
/// excludes `\bottom` or any element, and the reading names neither, so the application is left
/// unevaluated with its definedness unknown, as a proof route left it before the row (an
/// execution then took k-rust's `\bottom`, an `outside-domain` value, which no reading names
/// now). The point is still asked there, since the readings differ there too: `no-model`'s token
/// is no element, so the application has no value, while `unnamed-element` leaves it open.
///
/// A default-mode run takes `unnamed-element` and records it; a strict run stops there; work
/// that must hold in every reading leaves the application unevaluated, taking no reading. The
/// answer is settled before the point is asked (every refusal of [`string_to_token`] is decided
/// first), so nothing asked here is undone. Under `no-model` or `rest`, named for a run, krust
/// computes nothing here (`None`).
///
/// The declaration is read only by [`super::at_open_point`], where the result depends on it;
/// nothing here asks it ahead of that (where it rests on `functional{}()` alone, kk:t397).
fn names_no_element(at: &Term) -> HookResult<BuiltinResult> {
    use crate::open_point::{OpenPoint, UNNAMED_ELEMENT, chosen_reading};
    let point = OpenPoint::STRING_TO_TOKEN_NO_ELEMENT;
    let reading = chosen_reading(point, false);
    super::at_open_point(point, &[reading], at, || {
        (reading? == UNNAMED_ELEMENT).then_some(Stated::Nothing)
    })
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

/// The kk entry that settles the no value a `STRING` hook states at `arguments`
/// (`Undefinedness::Stated`), the one each producing site above cites: kk:t174-chr-off-range
/// for `chrChar` off the code points and `ordChar` off one code point
/// ([`off_the_characters`]); kk:t466-string-int-conversions-off-syntax for `String2Int` off
/// INT's syntax, `String2Base` off its radix's digits and `Base2String` at a radix outside
/// `2..36` (its points string2int-off-syntax, string2base-off-digits, string2base-empty and
/// base2string-radix-off-range); kk:t173-string2base-sign for `String2Base` at a radix outside
/// `2..36` (its point string2base-radix-off-range). `None` for any other hook, and for `chrChar`
/// of a surrogate's number, whose no value is string-surrogate-code-points' decided reading
/// (kk:t802-string-surrogate-characters), recorded where the run takes it and no entry that
/// settles it (ruling REACH). Only read where the hook stated no value at those arguments (a
/// `total` symbol's contradicted claim, `simplify::ContradictedTotal::hook_entry`).
pub(crate) fn stated_no_value_entry(hook: &str, arguments: &[Term]) -> Option<&'static str> {
    match hook {
        // The argument is the integer the hook read (its sort is the integers by its hook, which
        // the message's reader, outside the evaluation, has no sort table to tell), so its
        // domain value's text is read as one.
        "STRING.chr"
            if arguments
                .first()
                .and_then(|argument| match argument.kind() {
                    crate::term::TermKind::DomainValue { value, .. } => {
                        value.as_utf8().ok()?.parse::<u32>().ok()
                    }
                    _ => None,
                })
                .is_some_and(|number| (0xd800..=0xdfff).contains(&number)) =>
        {
            None
        }
        "STRING.chr" | "STRING.ord" => Some("kk:t174-chr-off-range"),
        "STRING.string2int" | "STRING.base2string" => {
            Some("kk:t466-string-int-conversions-off-syntax")
        }
        "STRING.string2base" => {
            let radix_off_range = arguments
                .get(1)
                .and_then(read_int)
                .is_some_and(|base| read_base(&base).is_none());
            Some(if radix_off_range {
                "kk:t173-string2base-sign"
            } else {
                "kk:t466-string-int-conversions-off-syntax"
            })
        }
        _ => None,
    }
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

/// A `String` domain value's code points, stored as UTF-8 (`kore::string::LiteralEncoding`), at
/// every sort the definition under evaluation hooks `STRING.String` (kk:t405-hook-attribute D:
/// such a sort is the Strings whatever its name, `super::reads_as_builtin`, as for Int and
/// Float). Every reader stores them so; a payload built otherwise is not a `String` value these
/// hooks evaluate.
pub(super) fn read_string(term: &Term) -> Option<&str> {
    string_payload(term)?.as_utf8().ok()
}

/// [`read_string`]'s value, read for indexing ([`Indexed`]): `None` exactly where
/// [`read_string`] gives `None`, since the payload's [`TextForm`] is `NotUtf8` exactly where
/// `as_utf8` fails. The form is kept on the payload, so a value indexed again (a scan calling
/// `lengthString` and `substrString` once per character) does not read its bytes again.
fn read_indexed(term: &Term) -> Option<Indexed<'_>> {
    let value = string_payload(term)?;
    match value.text_form() {
        TextForm::NotUtf8 => None,
        TextForm::Ascii => Some(Indexed::Ascii(value.as_bytes())),
        TextForm::Utf8 => value.as_utf8().ok().map(Indexed::Text),
    }
}

/// The payload of a `String` domain value ([`read_string`]), before it is read as text.
fn string_payload(term: &Term) -> Option<&KoreString> {
    let TermKind::DomainValue { sort, value } = term.kind() else {
        return None;
    };
    if !super::reads_as_builtin(sort, BuiltinSort::String, DomainKind::String) {
        return None;
    }
    Some(value)
}

fn string_term(value: impl AsRef<str>) -> Term {
    Term::string(value)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// On an ASCII payload, indexing by byte offset gives what walking the code points gives:
    /// the same length and, at every pair of indices from below 0 to past the end, the same
    /// substring. Every string over a small ASCII alphabet up to length 4 is checked, and one
    /// UTF-8 payload takes the walk.
    #[test]
    fn ascii_indexing_by_byte_agrees_with_the_code_point_walk() {
        let alphabet = ['a', 'Z', ' ', '\u{7f}', '\0'];
        let mut texts = vec![String::new()];
        let mut frontier = vec![String::new()];
        for _ in 0..4 {
            frontier = frontier
                .iter()
                .flat_map(|text| alphabet.iter().map(move |c| format!("{text}{c}")))
                .collect();
            texts.extend(frontier.iter().cloned());
        }
        for text in &texts {
            let term = string_term(text);
            let indexed = read_indexed(&term).expect("a String value");
            assert!(matches!(indexed, Indexed::Ascii(_)));
            assert_eq!(indexed.length(), text.chars().count());
            let bound = i64::try_from(text.len()).unwrap();
            for start in -2..=bound + 2 {
                for end in -2..=bound + 2 {
                    let (start, end) = (BigInt::from(start), BigInt::from(end));
                    assert_eq!(
                        indexed.code_points(&start, &end),
                        code_points(text, &start, &end),
                        "{text:?} [{start}..{end})"
                    );
                }
            }
            let huge = BigInt::from(u128::MAX);
            assert_eq!(
                indexed.code_points(&BigInt::from(0), &huge),
                code_points(text, &BigInt::from(0), &huge)
            );
        }
        let term = string_term("a\u{1f980}\u{e9}");
        let indexed = read_indexed(&term).expect("a String value");
        assert!(matches!(indexed, Indexed::Text(_)));
        assert_eq!(indexed.length(), 3);
        assert_eq!(
            indexed.code_points(&BigInt::from(1), &BigInt::from(3)),
            "\u{1f980}\u{e9}"
        );
    }

    /// A `String` term compared with itself takes the comparison's value at equal operands only
    /// where it denotes one string (ruling a8, which sites ask t400 (3')). A variable does in
    /// every reading: no scope stops or records. A constructor application of sort `String`
    /// whose one value no written sentence states does only under kk:t400-ctor-functional's
    /// `one-value`: a strict run stops at it and leaves the comparison unevaluated, a
    /// default-mode run takes the value and records the reading. The contrast differs only in
    /// the compared term.
    #[test]
    fn a_string_term_compared_with_itself_asks_the_count_unless_it_denotes_one_string() {
        use crate::open_point::{ONE_VALUE, OpenPoint, ReadingMode, ReadingScope};
        use crate::term::{Symbol, Variable};
        let string = Sort::builtin(BuiltinSort::String);
        let symbol = std::sync::Arc::new(Symbol::constructor("c", vec![], string));
        let constant = Term::application(symbol, vec![], vec![]);
        let variable = Term::variable(Variable::new("S", string));
        let le = |term: &Term| evaluate("STRING.le", vec![term.clone(), term.clone()]);
        let truth = BuiltinResult::Value(bool_term(true));
        {
            let stops = crate::open_point::stops();
            let _scope = ReadingScope::enter(ReadingMode::Strict);
            assert_eq!(le(&variable), truth);
            assert_eq!(crate::open_point::stopped_since(&stops), None);
            assert_eq!(le(&constant), BuiltinResult::NotApplicable);
            assert_eq!(
                crate::open_point::stopped_since(&stops),
                Some(OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT.into())
            );
        }
        let scope = ReadingScope::enter(ReadingMode::Default);
        assert_eq!(le(&variable), truth);
        assert!(scope.readings().is_empty());
        assert_eq!(le(&constant), truth);
        assert_eq!(scope.readings(), [ONE_VALUE]);
    }

    fn evaluate(hook: &str, arguments: Vec<Term>) -> BuiltinResult {
        super::evaluate(hook, &arguments, declared(None)).unwrap()
    }

    /// [`evaluate`] in a default-mode run's scope, which records nothing: a code point above
    /// U+00FF is one character (kk:t713-string-code-point-above-255, settled).
    fn evaluate_by_default(hook: &str, arguments: Vec<Term>) -> BuiltinResult {
        let (result, readings) = crate::builtin::open_point_scopes::in_mode(
            crate::open_point::ReadingMode::Default,
            || super::evaluate(hook, &arguments, declared(None)),
        )
        .expect("a default-mode run does not stop");
        assert!(readings.is_empty(), "{hook} {arguments:?}: {readings:?}");
        result
    }

    /// An application declared at `result_sort`, outside any definition (outside an
    /// application's scope, so not `total`).
    fn declared(result_sort: Option<&Sort>) -> Declaration<'_> {
        Declaration {
            result_sort,
            facts: None,
        }
    }

    /// A `SortString` domain value holding `payload` as given, UTF-8 or not.
    fn string_payload(payload: Vec<u8>) -> Term {
        Term::raw_domain_value(Sort::builtin(BuiltinSort::String), payload)
    }

    /// In a default-mode run, which records nothing here.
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
    /// search after the previous match; with an empty needle the two rows' defaults decide them
    /// (count-empty-needle, replace-empty-needle), which work outside a run's scope withholds,
    /// whatever the haystack. `replaceAll("aaa", "aa", "x")` is `"xa"`
    /// (kk:t785-replace-overlap, settled), with no reading.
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
        // (every index 2, from the left 1), which work outside a reading scope withholds.
        let overlapping = count(string_term("aaa"), "aa");
        assert!(
            matches!(
                overlapping,
                BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified { .. })
            ),
            "countAllOccurrences(\"aaa\", \"aa\"): {overlapping:?}"
        );
        assert_eq!(
            replace_all(string_term("aaa"), "aa", "x"),
            BuiltinResult::Value(string_term("xa"))
        );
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

    /// `replaceAll(S, N, R)` where two occurrences of `N` in `S` share a code point replaces
    /// the occurrences found from the left, each search after the previous match
    /// (kk:t785-replace-overlap, settled): every mode gives that value and reads nothing.
    /// `"aaaa"` with `"aa"` is such an instance, its occurrences at 0, 1 and 2 overlapping,
    /// although its disjoint matches leave nothing over.
    #[test]
    fn replace_all_at_overlapping_occurrences_takes_the_disjoint_matches() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::ReadingMode;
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
            (replace_all("abababa", "aba", "X"), "XbX"),
            (replace_all("xababay", "aba", ""), "xbay"),
            (replace_all("🦀🦀🦀", "🦀🦀", "c"), "c🦀"),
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
        // In a default-mode run: U+00FF below U+0100 and é below € are the code-point order
        // (kk:t713-string-code-point-above-255, settled).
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
            BuiltinResult::Bottom(Undefinedness::Stated)
        );
    }

    /// kk:t466-string-int-conversions-off-syntax and kk:t173-string2base-sign, the settled points
    /// of `String2Int`, `String2Base` and `Base2String`: off the domain a sentence states, no
    /// value in every model (`Stated`, so no `outside-domain` class), and inside it the value the
    /// text gives, in either reading mode with no reading taken. String2Int off INT's syntax
    /// (t466 (5)), Base2String at a radix outside 2 to 36 (6), String2Base off the radix's digits
    /// (8)(a), of the empty string (8)(b) and at a radix outside 2 to 36 (t173); Base2String of a
    /// negative integer is the signed numeral (t466 (7)); a leading 0 is a digit (t466 (2), (9)).
    ///
    /// Moved: each no-value case was `Undescribed`, one model's `\bottom` of class
    /// `outside-domain`, at the pending rows string-to-int-off-syntax and
    /// radix-conversion-off-domain (cause: the catalogue settles their points, so no row comes).
    #[test]
    fn the_settled_integer_conversion_points_give_the_texts_answer_and_no_class() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::builtin::{HookOutcome, chosen_value};
        use crate::open_point::ReadingMode;
        let no_value = [
            ("STRING.string2int", vec![string_term("abc")]),
            ("STRING.string2int", vec![string_term("")]),
            ("STRING.string2int", vec![string_term(" 7")]),
            ("STRING.string2int", vec![string_term("7.0")]),
            (
                "STRING.base2string",
                vec![int_term(5.into()), int_term(1.into())],
            ),
            (
                "STRING.base2string",
                vec![int_term(5.into()), int_term(37.into())],
            ),
            (
                "STRING.string2base",
                vec![string_term("12"), int_term(2.into())],
            ),
            (
                "STRING.string2base",
                vec![string_term("g"), int_term(16.into())],
            ),
            (
                "STRING.string2base",
                vec![string_term(""), int_term(10.into())],
            ),
            (
                "STRING.string2base",
                vec![string_term("1"), int_term(1.into())],
            ),
            (
                "STRING.string2base",
                vec![string_term("1"), int_term(37.into())],
            ),
        ];
        let values = [
            (
                "STRING.base2string",
                vec![int_term((-5).into()), int_term(2.into())],
                string_term("-101"),
            ),
            (
                "STRING.base2string",
                vec![int_term(5.into()), int_term(2.into())],
                string_term("101"),
            ),
            (
                "STRING.string2int",
                vec![string_term("7")],
                int_term(7.into()),
            ),
            (
                "STRING.string2int",
                vec![string_term("+007")],
                int_term(7.into()),
            ),
            (
                "STRING.string2int",
                vec![string_term("-0")],
                int_term(0.into()),
            ),
            (
                "STRING.string2int",
                vec![string_term("-12")],
                int_term((-12).into()),
            ),
            (
                "STRING.string2base",
                vec![string_term("-10"), int_term(2.into())],
                int_term((-2).into()),
            ),
            (
                "STRING.string2base",
                vec![string_term("0101"), int_term(2.into())],
                int_term(5.into()),
            ),
        ];
        let cases =
            no_value
                .into_iter()
                .map(|(hook, arguments)| {
                    (
                        hook,
                        arguments,
                        BuiltinResult::Bottom(Undefinedness::Stated),
                    )
                })
                .chain(values.into_iter().map(|(hook, arguments, value)| {
                    (hook, arguments, BuiltinResult::Value(value))
                }));
        for (hook, arguments, expected) in cases {
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                let (result, readings) =
                    in_mode(mode, || super::evaluate(hook, &arguments, declared(None)))
                        .unwrap_or_else(|point| {
                            panic!("{hook} {arguments:?} {mode:?}: stopped at {point:?}")
                        });
                assert_eq!(result, expected, "{hook} {arguments:?} {mode:?}");
                assert!(readings.is_empty(), "{hook} {arguments:?} {mode:?}");
            }
            let outcome = match &expected {
                BuiltinResult::Value(value) => HookOutcome::Value(value),
                _ => HookOutcome::Bottom(Undefinedness::Stated),
            };
            for total in [false, true] {
                assert_eq!(
                    chosen_value(hook, &arguments, outcome, total),
                    None,
                    "{hook} {arguments:?} total={total}"
                );
            }
        }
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

    /// kk:t713-string-code-point-above-255, settled: a code point above U+00FF is one character
    /// of a String, as one below it. Where a String involved holds one, every mode, and work
    /// outside a run, gives the code-point answer and records nothing (the dropped registry row
    /// string-code-point-above-255 read these instances before rel51).
    #[test]
    fn an_answer_at_a_code_point_above_255_is_the_code_point_answer() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::ReadingMode;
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
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                assert_eq!(
                    in_mode(mode, evaluation),
                    Ok((expected.clone(), vec![])),
                    "{hook} {arguments:?}: {mode:?}"
                );
            }
            assert_eq!(
                evaluation().ok(),
                Some(expected),
                "{hook} {arguments:?}: outside a run"
            );
        }
    }

    /// Where the answer is the same under the code-point sense and a byte sense, nothing was
    /// read even before rel51 dropped string-code-point-above-255: at a String of code points all at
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

    /// kk:t174-chr-off-range, settled: `ordChar` of a string that is not one code point (`"ab"`,
    /// `""`) and `chrChar` of a number that is no code point (-1, 0x110000) have no value, in
    /// both modes and outside a run's scope, with no reading and no stop; at a symbol declared
    /// `total` too, the declaration contradicting the text there. `chrChar` of a surrogate's
    /// number is the point string-surrogate-code-points (kk:t802-string-surrogate-characters,
    /// kk:t712-chrchar-surrogate its alias): a strict run stops there, and a default-mode run
    /// takes `scalar-values-only`, records it, and gives no value; at a `total` symbol it is no
    /// point. Moved: off the code points was the registry row of kk:t174, where a strict run
    /// stopped and a default-mode run recorded `no-value`, and at a `total` symbol the
    /// application was left unevaluated, defined (cause: CHRROWS, kk:t174 settled). Moved: a
    /// surrogate's number was kk:t712's own row, default `no-value` (cause: CHRROWS, t712's
    /// readings t802's).
    #[test]
    fn a_conversion_off_the_characters_has_no_value() {
        use crate::builtin::open_point_scopes::{assert_reads, in_mode};
        use crate::open_point::{OpenPoint, ReadingMode};
        let stated = BuiltinResult::Bottom(Undefinedness::Stated);
        // Declared `total` by the application's scope each case enters (`Application::enter`).
        let total = declared(None);
        let off: Vec<(&str, Term)> = vec![
            ("STRING.ord", string_term("ab")),
            ("STRING.ord", string_term("")),
            ("STRING.chr", int_term((-1).into())),
            ("STRING.chr", int_term(0x110000.into())),
        ];
        for (hook, argument) in &off {
            let arguments = std::slice::from_ref(argument);
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                assert_eq!(
                    in_mode(mode, || super::evaluate(hook, arguments, declared(None))),
                    Ok((stated.clone(), vec![])),
                    "{hook} {argument:?} {mode:?}"
                );
                assert_eq!(
                    in_mode(mode, || {
                        let _application = crate::builtin::Application::enter(true, arguments);
                        super::evaluate(hook, arguments, total)
                    }),
                    Ok((stated.clone(), vec![])),
                    "total {hook} {argument:?} {mode:?}"
                );
            }
            assert_eq!(
                super::evaluate(hook, arguments, declared(None)).ok(),
                Some(stated.clone()),
                "{hook} {argument:?} outside a run"
            );
        }
        // A surrogate's number, the point string-surrogate-code-points.
        for number in [0xd800, 0xdfff] {
            assert_reads(
                OpenPoint::STRING_SURROGATE_CODE_POINTS,
                crate::open_point::SCALAR_VALUES_ONLY,
                &stated,
                || super::evaluate("STRING.chr", &[int_term(number.into())], declared(None)),
            );
        }
        // At a symbol declared `total` (the application's scope, `crate::builtin::Application`)
        // the declaration's one value meets `scalar-values-only`'s no value, which it does not
        // exclude: the point is answered as at a partial symbol, a strict run stopping and a
        // default-mode run taking, recording and giving the no value, which the step that took
        // it meets with the one value (ruling REACH, KCore via a8, 2026-12-05). Re-pinned from
        // a withholding in both modes under ticket KK-KRUST-L3-NO-VALUE-BESIDE-STATED-ONE-VALUE
        // (a8's interim ruling, which REACH replaces).
        let argument = int_term(0xd800.into());
        assert_reads(
            OpenPoint::STRING_SURROGATE_CODE_POINTS,
            crate::open_point::SCALAR_VALUES_ONLY,
            &stated,
            || {
                let _application =
                    crate::builtin::Application::enter(true, std::slice::from_ref(&argument));
                super::evaluate("STRING.chr", std::slice::from_ref(&argument), total)
            },
        );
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
    /// Moved: each reading taken is the registry's default, no krust pick, and
    /// `findString("", "", -1)` reads search-at-length alone, the search from 0 being the text's
    /// (cause: KCore's rel51, search-at-length `occurs-at-length`, count-empty-needle and
    /// replace-empty-needle `description`, find-negative-index dropped as settled).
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
        let replace = ParameterReading::of(REPLACE_DESCRIPTION.0, REPLACE_DESCRIPTION.1);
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
                OpenPoint::SEARCH_AT_LENGTH,
                int(0),
                vec![shared],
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
                assert!(
                    reading.is_decided(),
                    "{site}: {reading:?} is no registry default"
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
    /// `substr_and_find_read_their_open_points`) the application is left unevaluated, naming its
    /// point, and no reading is taken.
    #[test]
    fn krust_picks_are_withheld_outside_a_run() {
        use crate::open_point::OpenPoint;
        let s = |text: &str| string_term(text);
        let i = |index: i64| int_term(index.into());
        let find = |needle: &str, start: i64| vec![s("abc"), s(needle), i(start)];
        // Moved: `findString(abc, c, -1)` was withheld here at find-negative-index; it is 2 in
        // every scope, the search from 0 (cause: KCore's rel51 drops the row, kk:t184 settled).
        assert_eq!(
            evaluate("STRING.find", find("c", -1)),
            BuiltinResult::Value(i(2))
        );
        for (site, hook, arguments, point) in [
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

    /// At a symbolic haystack krust computes no value at the empty needle: the application is
    /// left unevaluated, defined where the symbol is declared `total`, an answer that rests on
    /// the declaration alone and on no reading of the rows, so a default-mode run records
    /// nothing and a strict run does not stop (ruling a8). Moved: a default-mode run recorded
    /// the rows' defaults there and a strict run stopped. The answering twin, a concrete
    /// haystack, gives the value the defaults state, resting on them: a default-mode run
    /// records them (none of them `rest`), a strict run stops at the hook's row.
    #[test]
    fn an_empty_needle_in_a_symbolic_haystack_reads_nothing() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{OpenPoint, Parameter, REST, ReadingMode};
        let symbolic = Term::variable(crate::term::Variable::new(
            "S",
            Sort::builtin(BuiltinSort::String),
        ));
        for (hook, point, rest_arguments) in [
            (
                "STRING.countAllOccurrences",
                OpenPoint::COUNT_EMPTY_NEEDLE,
                vec![string_term("")],
            ),
            (
                "STRING.replaceAll",
                OpenPoint::REPLACE_EMPTY_NEEDLE,
                vec![string_term(""), string_term("x")],
            ),
        ] {
            let at = |haystack: &Term| {
                let arguments: Vec<_> = std::iter::once(haystack.clone())
                    .chain(rest_arguments.iter().cloned())
                    .collect();
                move || super::evaluate(hook, &arguments, declared(None))
            };
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                let (result, readings) = in_mode(mode, at(&symbolic))
                    .unwrap_or_else(|point| panic!("{hook} {mode:?}: stopped at {point}"));
                assert!(
                    matches!(
                        result,
                        BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified { .. })
                    ),
                    "{hook} {mode:?}: {result:?}"
                );
                assert_eq!(readings, [], "{hook} {mode:?}");
            }
            let concrete = string_term("ab");
            let (result, readings) = in_mode(ReadingMode::Default, at(&concrete))
                .unwrap_or_else(|point| panic!("{hook}: stopped at {point}"));
            assert!(
                matches!(result, BuiltinResult::Value(_)),
                "{hook}: {result:?}"
            );
            assert!(
                !readings.is_empty()
                    && readings.iter().all(|reading| {
                        reading.reading != REST
                            && Parameter::named(reading.parameter)
                                .is_some_and(|row| row.choice.admits(reading.reading))
                    }),
                "{hook}: {readings:?}"
            );
            assert_eq!(
                in_mode(ReadingMode::Strict, at(&concrete)),
                Err(point),
                "{hook}: strict"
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
    /// `findString` past the length is -1 with no reading, and from a negative start the search
    /// from 0 with none; `rfindString` from a negative start reads `bound-at-or-before` of
    /// rfind-below-zero; `rfindString` reads `at-or-before` of rfind-direction where its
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
        // rfind-below-zero's default `bound-at-or-before` gives -1, recorded; a strict run stops
        // there. `findString` from a negative start is the search from 0, the first `c` at 2,
        // in every mode with no reading. Moved: both were krust's picks at rows decided `rest`
        // (cause: KCore's rel51, rfind-below-zero's default `bound-at-or-before`, and
        // kk:t184-find-negative-index settled, its row dropped).
        for start in [-1, -2, -100] {
            assert_reads(
                OpenPoint::RFIND_BELOW_ZERO,
                BOUND_AT_OR_BEFORE,
                &BuiltinResult::Value(int_term(BigInt::from(-1))),
                find("STRING.rfind", start),
            );
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                assert_eq!(
                    in_mode(mode, find("STRING.find", start)),
                    Ok((BuiltinResult::Value(int_term(BigInt::from(2))), Vec::new())),
                    "{mode:?} findString(abc, c, {start})"
                );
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

    /// A number outside the code points is no character: `chrChar` of one has no value, outside a
    /// run's scope as in it (`a_conversion_off_the_characters_has_no_value`). A surrogate's number
    /// is the open point string-surrogate-code-points, so outside a run's scope `chrChar` of one
    /// stays unevaluated as `Unspecified`, taking no reading.
    /// `ordChar(chrChar(N)) == N` wherever `chrChar(N)` is computed.
    #[test]
    fn chr_of_a_surrogate_is_unspecified_and_of_a_non_code_point_has_no_value() {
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
        // Moved: withheld as `Unspecified` while kk:t174 was a registry row; no value since it
        // is settled (cause: CHRROWS).
        for code_point in [-1, 0x110000] {
            assert_eq!(
                evaluate("STRING.chr", vec![int_term(code_point.into())]),
                BuiltinResult::Bottom(Undefinedness::Stated),
                "chrChar({code_point})"
            );
        }
        assert_eq!(
            evaluate_by_default("STRING.chr", vec![int_term(0x1f980.into())]),
            BuiltinResult::Value(string_term("🦀"))
        );
    }

    /// The code point a `\xNN` escape writes is U+00NN, whose number is the escape's; a string
    /// of more or fewer than one code point is no character, and `ordChar` of it has no value
    /// (kk:t174-chr-off-range, settled).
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
        // Moved: withheld as `Unspecified` while kk:t174 was a registry row, and an
        // `outside-domain` `\bottom` before that; a stated no value since it is settled (cause:
        // CHRROWS).
        for text in ["\u{ff}\u{fe}", "\u{ff}a", ""] {
            assert_eq!(
                evaluate("STRING.ord", vec![string_term(text)]),
                BuiltinResult::Bottom(Undefinedness::Stated),
                "ordChar({text:?})"
            );
        }
    }

    /// Without a definition neither conversion is decided. `Id2String` (`STRING.token2string`)
    /// has a value only at a token of a sort with no hook (kk:t527-token2string), and without the
    /// declarations whether `SortId` carries a hook is not known. The result sort of `String2Id`
    /// (`STRING.string2token`) has no kind, so the application is not decided, nor on a string
    /// the hook cannot read. With a definition, `Id2String` reads the token's text and the token
    /// of `String2Id` is built by the kind of its sort (`tests::domain_values` of the crate).
    /// Moved: `Id2String` gave the token's text without a definition (cause: a sort with a hook
    /// is outside t527, and only the declarations say which sorts carry one).
    #[test]
    fn token2string_and_string2token_need_a_definition() {
        let id = Sort::simple("SortId");
        for text in ["x", "_42"] {
            assert_eq!(
                evaluate(
                    "STRING.token2string",
                    vec![Term::raw_domain_value(id, text)]
                ),
                BuiltinResult::NotApplicable,
                "Id2String({text:?}) without a definition"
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
    /// end no needle occurs, so the search is -1 with no reading; a negative start is the
    /// search from 0. Each open point, outside a run's scope, takes no reading and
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
        // Moved: a negative start was the open point of the registry row of
        // kk:t184-find-negative-index; it is the search from 0, with no reading (cause: KCore's
        // rel51 drops the row, the entry settled).
        for (needle, start, expected) in [
            ("l", BigInt::from(-5), 2),
            ("", BigInt::from(-1), 0),
            ("h", -&beyond_i64, 0),
        ] {
            assert_eq!(
                evaluate(
                    "STRING.find",
                    vec![
                        string_term("hello"),
                        string_term(needle),
                        int_term(start.clone())
                    ],
                ),
                BuiltinResult::Value(int_term(BigInt::from(expected))),
                "findString(hello, {needle:?}, {start})"
            );
        }
        // Past the length no needle occurs, the empty one included: -1 with no reading (moved:
        // find-past-end's not-found, recorded, before the release dropped the row). A nonempty
        // needle at the length is -1 in every reading too. Moved: `("a🦀é🦀", "", 5)` named the
        // byte sense's point here (cause: KCore's rel51, kk:t713 settled, its row dropped).
        for (haystack, needle, start) in [
            ("a🦀é🦀", "", BigInt::from(5)),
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
            // The contrast: where the directions agree (at 3 in "a🦀é🦀" too, moved back from
            // the byte sense's point; cause: KCore's rel51, kk:t713 settled).
            ("a🦀é🦀", "🦀", BigInt::from(3), Ok(3)),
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
    /// that sentence states the radix domain, and outside it, in either direction, the
    /// application has no value in every model (`Stated`; kk:t173-string2base-sign,
    /// kk:t466-string-int-conversions-off-syntax (6)). Moved: it was `Undescribed`, one model's
    /// `\bottom` (GAP K2), before the catalogue settled the points.
    #[test]
    fn bases_outside_two_through_thirty_six_are_undefined() {
        for (hook, value) in [
            ("STRING.string2base", string_term("11")),
            ("STRING.base2string", int_term(255.into())),
        ] {
            for base in [-2_i64, 0, 1, 37, 1 << 40] {
                assert_eq!(
                    evaluate(hook, vec![value.clone(), int_term(base.into())]),
                    BuiltinResult::Bottom(Undefinedness::Stated),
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
    /// its base in either case; a `_` separator is neither, so such strings have no value in
    /// every model (`Stated`; kk:t466-string-int-conversions-off-syntax (5), (8)). Moved: they
    /// were `Undescribed` before the catalogue settled the points.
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
                BuiltinResult::Bottom(Undefinedness::Stated),
                "{text:?}"
            );
        }
        assert_eq!(
            to_base("f_f", 16),
            BuiltinResult::Bottom(Undefinedness::Stated)
        );
        assert_eq!(
            to_base("12", 2),
            BuiltinResult::Bottom(Undefinedness::Stated)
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
                BuiltinResult::Bottom(Undefinedness::Stated),
                "{text:?}"
            );
        }
    }

    /// A definition whose Strings are the sort `SortS`, hooked `STRING.String`, with no sort
    /// named `SortString`.
    const RENAMED_STRING: &str = r#"[]
module MAIN
  hooked-sort SortS{} [hook{}("STRING.String"), hasDomainValues{}()]
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  sort SortK{} []
  hooked-symbol concat{}(SortS{}, SortS{}) : SortS{} [function{}(), total{}(), hook{}("STRING.concat")]
  hooked-symbol length{}(SortS{}) : SortInt{} [function{}(), total{}(), hook{}("STRING.length")]
  hooked-symbol log{}(SortS{}) : SortK{} [function{}(), total{}(), hook{}("IO.logString")]
endmodule []"#;

    /// kk:t405-hook-attribute D: a sort hooked `STRING.String` is the Strings whatever it is
    /// named. The `STRING` hooks read a `\dv` of `SortS` as the code points it writes and give
    /// their value at the application's declared sort, and `IO.logString` logs it. Before the
    /// readers keyed on the hook each application was left unevaluated (not applicable).
    #[test]
    fn string_hooks_read_and_write_a_string_sort_of_another_name() {
        use crate::evaluation::EvaluationMode;
        use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

        let syntax = parse_definition(RENAMED_STRING).expect("the definition parses");
        let definition = crate::definition::BackendDefinition::internalize(&syntax, "MAIN")
            .expect("the definition loads");
        let term = |pattern: &str| {
            definition
                .internalize_term(&parse_pattern(pattern).expect("the pattern parses"), &[])
                .unwrap_or_else(|error| panic!("{pattern}: {error}"))
        };
        let s = |text: &str| term(&format!(r#"\dv{{SortS{{}}}}("{text}")"#));
        let evaluate =
            |hook: &str, arguments: Vec<Term>, result: Sort| match super::super::evaluate_declared(
                hook,
                &arguments,
                &result,
                true,
                &definition,
                EvaluationMode::Execution,
                None,
            ) {
                Ok(Ok(result)) => result,
                Ok(Err(failure)) => panic!("{hook}: {failure:?}"),
                Err(stop) => panic!("{hook}: stopped: {stop:?}"),
            };
        assert_eq!(
            evaluate(
                "STRING.concat",
                vec![s("ab"), s("é")],
                Sort::simple("SortS")
            ),
            BuiltinResult::Value(s("abé"))
        );
        assert_eq!(
            evaluate(
                "STRING.length",
                vec![s("aé")],
                Sort::builtin(BuiltinSort::Int)
            ),
            BuiltinResult::Value(int_term(2.into()))
        );
        // `IO.logString` is no hook `evaluate_declared` takes: its reader, in the definition's
        // sort scope as the evaluation entry opens one.
        let _sorts = super::super::HookSorts::enter(Some(definition.sort_table()));
        assert_eq!(
            super::super::io_log_string(&[s("hé")]).expect("a log"),
            BuiltinResult::Effect(super::super::BuiltinEffect::UserLog("hé".into()))
        );
    }
}
