//! Deterministic `BYTES` hooks: per-call operations on byte strings.

use super::Undefinedness;
use num_bigint::{BigInt, BigUint, Sign};
use num_traits::{ToPrimitive, Zero};
use std::borrow::Cow;

use k_rust_kore::kore::string::LiteralEncoding;
use k_rust_kore::names::BuiltinSort;

use super::mint::{Word, read_mint};
use super::{
    BYTES_RESULT_PEAK_FACTOR, BuiltinResult, HookResult, ResultCap, TARGET_BYTES_RESULT_LEN,
    UnsupportedHookReason, describe_int, expect_arity, int_term, read_int,
};
use crate::allowance::Allowance;
use crate::open_point::{OpenPoint, SIGNED, UNSIGNED, chosen_reading};
use crate::term::{DomainKind, MIntWidth, Sort, Term, TermKind, mint_width};

#[derive(Clone, Copy, PartialEq)]
enum Endianness {
    Little,
    Big,
}

#[derive(Clone, Copy, PartialEq)]
enum Signedness {
    Signed,
    Unsigned,
}

/// `BYTES`' byte orders by the two marks of their symbols: the KORE id kompile writes and the
/// `symbol'Kywd'` it writes beside it from the same `symbol(_)` argument (domains.md's
/// `"LE" [symbol(littleEndianBytes)]` and `"BE" [symbol(bigEndianBytes)]`).
const ENDIANNESS_MARKS: [(&str, &str, Endianness); 2] = [
    (
        "LbllittleEndianBytes",
        "littleEndianBytes",
        Endianness::Little,
    ),
    ("LblbigEndianBytes", "bigEndianBytes", Endianness::Big),
];

/// `BYTES`' signednesses by the two marks of their symbols, as [`ENDIANNESS_MARKS`]
/// (`"Signed" [symbol(signedBytes)]` and `"Unsigned" [symbol(unsignedBytes)]`).
const SIGNEDNESS_MARKS: [(&str, &str, Signedness); 2] = [
    ("LblsignedBytes", "signedBytes", Signedness::Signed),
    ("LblunsignedBytes", "unsignedBytes", Signedness::Unsigned),
];

/// Whether a symbol declared `name` with the `symbol'Kywd'` strings `keywords` is recognised as
/// another of `marks`' constants by its id than by its keyword, or as one by one mark and none by
/// the other: the instance of the registry row hook-constant-recognition
/// (kk:t790-hook-constant-recognition) at an argument whose constants are `marks`. Two keywords
/// naming two constants recognise neither as the one constant the id names, so they part too.
fn marks_part_at<T: Copy + PartialEq>(
    marks: &[(&str, &str, T)],
    name: &str,
    keywords: &[impl AsRef<str>],
) -> bool {
    let by_id = marks
        .iter()
        .find(|(id, _, _)| *id == name)
        .map(|(_, _, constant)| *constant);
    let by_keyword = marks
        .iter()
        .filter(|(_, keyword, _)| keywords.iter().any(|written| written.as_ref() == *keyword))
        .map(|(_, _, constant)| *constant);
    by_keyword.ne(by_id)
}

/// Whether a symbol declared `name` with the `symbol'Kywd'` strings `keywords` has two marks
/// that part at some argument of `BYTES.int2bytes` or `BYTES.bytes2int` ([`marks_part_at`]):
/// what the load keeps of the keywords (`SymbolAttributes::parted_constant_keywords`). Where they
/// agree, every reading of the row recognises the symbol alike, and nothing is kept.
pub(crate) fn constant_marks_part(name: &str, keywords: &[&str]) -> bool {
    marks_part_at(&ENDIANNESS_MARKS, name, keywords)
        || marks_part_at(&SIGNEDNESS_MARKS, name, keywords)
}

/// A constant argument of `BYTES.int2bytes` or `BYTES.bytes2int`: the constant its symbol's id
/// names, which hook-constant-recognition's default `by-id` takes, and whether its keyword
/// recognises another or none there (`parts`), where that reading is what the answer rests on.
struct Recognised<T> {
    by_id: Option<T>,
    parts: bool,
}

/// `term` as one of `marks`' constants: a nullary application, recognised by its symbol's id
/// ([`Recognised`]).
fn recognise<T: Copy + PartialEq>(term: &Term, marks: &[(&str, &str, T)]) -> Recognised<T> {
    let TermKind::Application {
        symbol, arguments, ..
    } = term.kind()
    else {
        return Recognised {
            by_id: None,
            parts: false,
        };
    };
    if !arguments.is_empty() {
        return Recognised {
            by_id: None,
            parts: false,
        };
    }
    let name = symbol.name.as_ref();
    Recognised {
        by_id: marks
            .iter()
            .find(|(id, _, _)| *id == name)
            .map(|(_, _, constant)| *constant),
        parts: symbol
            .attributes
            .parted_constant_keywords()
            .is_some_and(|keywords| marks_part_at(marks, name, keywords)),
    }
}

/// The readings `BYTES.int2bytes` and `BYTES.bytes2int` pass where a constant argument's marks
/// part (`parts`): hook-constant-recognition's, which the answer by id rests on; none where they
/// agree, where every reading of the row recognises the arguments alike.
fn constant_readings(parts: bool) -> Vec<(OpenPoint, Option<&'static str>)> {
    let point = OpenPoint::HOOK_CONSTANT_RECOGNITION;
    if parts {
        vec![(point, chosen_reading(point, false))]
    } else {
        Vec::new()
    }
}

/// What `compute` answers by the constants recognised by id where some constant argument's marks
/// part (`parts`; `at` is the first such argument): the open point hook-constant-recognition,
/// whose default `by-id` is the reading the answer rests on. As `super::at_open_point` says, a
/// default-mode run takes it, records it and gives `compute`'s answer; a strict run stops; work
/// in no scope leaves the application unevaluated, as under the reading that recognises the
/// argument otherwise. Where the marks agree, `compute`'s answer is given and nothing is read.
fn by_id_where_marks_part(
    parts: bool,
    at: &Term,
    compute: impl FnOnce() -> HookResult<BuiltinResult>,
) -> HookResult<BuiltinResult> {
    if !parts {
        return compute();
    }
    let result = compute()?;
    let point = OpenPoint::HOOK_CONSTANT_RECOGNITION;
    let reading = chosen_reading(point, false);
    super::at_open_point(point, &[reading], at, || {
        (reading? == crate::open_point::BY_ID).then_some(super::Stated::Answer(result))
    })
}

/// `result_sort` and `total`: the application's declared result sort and whether its symbol is
/// declared `total`, which `lengthBytes` at `MInt{Width}` reads ([`length_mint`]).
pub(super) fn evaluate(
    hook: &str,
    arguments: &[Term],
    result_sort: Option<&Sort>,
    total: super::Totality,
) -> HookResult<BuiltinResult> {
    match hook {
        "BYTES.empty" => empty(arguments),
        "BYTES.bytes2string" => bytes_to_string(arguments),
        "BYTES.string2bytes" => string_to_bytes(arguments),
        "BYTES.decodeBytes" => decode_bytes(arguments),
        "BYTES.encodeBytes" => encode_bytes(arguments),
        "BYTES.update" => update(arguments),
        "BYTES.updateMInt" => update_mint(arguments),
        "BYTES.get" => get(arguments),
        "BYTES.getMInt" => get_mint(arguments),
        "BYTES.substr" => substring(arguments),
        "BYTES.substrMInt" => substring_mint(arguments),
        "BYTES.replaceAt" => replace_at(arguments),
        "BYTES.replaceAtMInt" => replace_at_mint(arguments),
        "BYTES.padRight" => pad(arguments, false, Allowance::of_process()),
        "BYTES.padRightMInt" => pad_mint(arguments, false, Allowance::of_process()),
        "BYTES.padLeft" => pad(arguments, true, Allowance::of_process()),
        "BYTES.padLeftMInt" => pad_mint(arguments, true, Allowance::of_process()),
        "BYTES.reverse" => reverse(arguments),
        "BYTES.length" => length(arguments),
        "BYTES.lengthMInt" => length_mint(arguments, result_sort, total),
        "BYTES.concat" => concatenate(arguments),
        "BYTES.int2bytes" => int_to_bytes(arguments, Allowance::of_process()),
        "BYTES.bytes2int" => bytes_to_int(arguments),
        "BYTES.memset" => memset(arguments),
        "BYTES.bytes2hex" => bytes_to_hex(arguments),
        _ => Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::NotImplemented,
        )),
    }
}

fn empty(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("BYTES.empty", arguments, 0)?;
    Ok(BuiltinResult::Value(bytes_term(&[])))
}

fn bytes_to_string(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("BYTES.bytes2string", arguments, 1)?;
    let Some(bytes) = read_bytes(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    Ok(BuiltinResult::Value(string_term(decode_8_bit(&bytes))))
}

/// `String2Bytes` of a string whose code points are each at most 255 is the bytes of those code
/// points, each code point `b` the byte `b`, as `Bytes2String` gives each byte the code point of
/// its value ([`bytes_to_string`]): the settled kk:t461-bytes-string-char-map states both
/// (latin1), so neither reads an open point, records a reading or stops a strict run, in any
/// mode. On a string holding a code point above 255 its value is one `Bytes` that no sentence
/// names: under latin1 no byte equals such a code point, so the copy sentence names none, and
/// `String2Bytes` being `total` it is one unnamed `Bytes` (kk:t461-bytes-string-char-map (3),
/// with kk:t296-total-silent-hook's settled totality). So the application is left unevaluated on
/// every route, taking no reading, and a strict run does not stop there. (The registry's pending
/// row string-to-bytes-wide-char is dropped: its point is this decided answer.)
fn string_to_bytes(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("BYTES.string2bytes", arguments, 1)?;
    let Some(value) = super::string::read_string(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let Some(bytes) = value
        .chars()
        .map(|character| u8::try_from(u32::from(character)).ok())
        .collect::<Option<Vec<_>>>()
    else {
        return Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::Unspecified {
                defined: false,
                defined_at_defined_arguments: false,
                at_a_silence: false,
                detail: "String2Bytes of a string holding a code point above 255 is one Bytes \
                         no sentence names (kk:t461-bytes-string-char-map (3))"
                    .into(),
                point: None,
            },
        ));
    };
    Ok(BuiltinResult::Value(bytes_term(&bytes)))
}

/// The encoding names BYTES-STRING-ENCODE lists: at any other `String`, `encodeBytes` and
/// `decodeBytes` have no value, whatever the second argument (kk:t540-bytes-encoding-unlisted-name,
/// settled: the list is a domain of the encoding argument, and a function is "not defined" off its
/// domain). The no value is stated by the text, under every reading.
const LISTED_ENCODINGS: [&str; 5] = ["UTF-8", "UTF-16LE", "UTF-16BE", "UTF-32LE", "UTF-32BE"];

fn decode_bytes(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("BYTES.decodeBytes", arguments, 2)?;
    let Some(encoding) = super::string::read_string(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    if !LISTED_ENCODINGS.contains(&encoding) {
        return Ok(BuiltinResult::Bottom(Undefinedness::Stated));
    }
    let Some(bytes) = read_bytes(&arguments[1]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let (decoded, code_unit) = match encoding {
        "UTF-8" => (std::str::from_utf8(&bytes).ok().map(str::to_owned), 1),
        "UTF-16LE" => (decode_utf16(&bytes, Endianness::Little), 2),
        "UTF-16BE" => (decode_utf16(&bytes, Endianness::Big), 2),
        "UTF-32LE" => (decode_utf32(&bytes, Endianness::Little), 4),
        "UTF-32BE" => (decode_utf32(&bytes, Endianness::Big), 4),
        _ => unreachable!("an unlisted encoding has no value above"),
    };
    // The Bytes that encode no String at one of the five names, whatever the application's
    // declaration. Bytes of no whole number of E's code units serialize no code unit sequence,
    // so they are the serialization of no String and fall outside the domain the named
    // encodings state: no value in every model (kk:t542-decodebytes-partial-code-unit,
    // settled; `Stated`, no reading). Bytes of whole code units that decode to no String are an
    // ill-formed sequence (kk:t541-decodebytes-ill-formed (2)), the decided row's point. The two
    // exhaust the decoders' `None`: a UTF-8 sequence is whole code units at every length, and
    // the UTF-16 and UTF-32 decoders give `None` only at a trailing partial unit or at an
    // ill-formed sequence of whole units. t541 rules its point at `decodeBytes` as K declares
    // it, `function` and not `total` (t541 (1), (4)): whether the application has a value there
    // is the row's question at a partial declaration as much as at one that claims one value.
    // The row's default `no-value` gives the application none: a default-mode run takes and
    // records the row, a strict run stops at it; where the declaration claims one value the no
    // value meets it and the run answers no model (ruling REACH, KCore via a8, 2026-12-05). The
    // other readings (`maximal-subparts`, `rest`) krust computes nothing of.
    let Some(decoded) = decoded else {
        if bytes.len() % code_unit != 0 {
            return Ok(BuiltinResult::Bottom(Undefinedness::Stated));
        }
        let point = OpenPoint::DECODEBYTES_ILL_FORMED_INPUT;
        let reading = chosen_reading(point, false);
        return super::at_open_point(point, &[reading], &arguments[1], || {
            (reading? == crate::open_point::NO_VALUE).then_some(super::Stated::Answer(
                BuiltinResult::Bottom(Undefinedness::Stated),
            ))
        });
    };
    Ok(BuiltinResult::Value(string_term(decoded)))
}

fn encode_bytes(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("BYTES.encodeBytes", arguments, 2)?;
    if super::string::read_string(&arguments[0])
        .is_some_and(|encoding| !LISTED_ENCODINGS.contains(&encoding))
    {
        return Ok(BuiltinResult::Bottom(Undefinedness::Stated));
    }
    let Some((encoding, contents)) =
        super::string::read_string(&arguments[0]).zip(super::string::read_string(&arguments[1]))
    else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let bytes = match encoding {
        "UTF-8" => contents.as_bytes().to_vec(),
        "UTF-16LE" => encode_utf16(contents, Endianness::Little),
        "UTF-16BE" => encode_utf16(contents, Endianness::Big),
        "UTF-32LE" => encode_utf32(contents, Endianness::Little),
        "UTF-32BE" => encode_utf32(contents, Endianness::Big),
        _ => unreachable!("an unlisted encoding has no value above"),
    };
    Ok(BuiltinResult::Value(bytes_term(&bytes)))
}

/// `B[INDEX <- VALUE]` is "`#False` if `value` is not in the range [0..255] or if `index` is not
/// a valid index (ie, less than zero or greater than or equal to the length of the `Bytes`
/// term)": the text defines "valid index" here, for the index of one byte, so both `\bottom`s
/// below are stated (`Undefinedness::Stated`). Only `replaceAtBytes` applies the phrase to an
/// end bound ([`replace_at`]).
fn update(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("BYTES.update", arguments, 3)?;
    let Some(bytes) = bytes_value(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let Some(index) = read_int(&arguments[1]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    // An index beyond every position is no valid index of any `Bytes`, whatever the value.
    if index.to_usize().is_none() {
        return Ok(BuiltinResult::Bottom(Undefinedness::Stated));
    }
    let Some(value) = read_int(&arguments[2]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    Ok(updated(&bytes, &index, &value))
}

/// `B[INDEX <- VALUE]` at the integers `index` and `value` ([`update`]).
fn updated(bytes: &[u8], index: &BigInt, value: &BigInt) -> BuiltinResult {
    let mut bytes = bytes.to_vec();
    let slot = index.to_usize().and_then(|index| bytes.get_mut(index));
    let Some((slot, value)) = slot.zip(value.to_u8()) else {
        return BuiltinResult::Bottom(Undefinedness::Stated);
    };
    *slot = value;
    BuiltinResult::Value(bytes_term(&bytes))
}

/// `B[INDEX]` is "`#False` if `index` is not a valid index (see above)", the index of one byte
/// as `B[INDEX <- VALUE]` defines it ([`update`]): its `\bottom` is stated.
fn get(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("BYTES.get", arguments, 2)?;
    let Some(bytes) = bytes_value(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let Some(index) = read_int(&arguments[1]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    Ok(
        byte_at(&bytes, &index).map_or(BuiltinResult::Bottom(Undefinedness::Stated), |value| {
            BuiltinResult::Value(int_term(BigInt::from(value)))
        }),
    )
}

/// `B[INDEX]` at the integer `index` ([`get`]): the byte there, or none where `index` is no
/// valid index.
fn byte_at(bytes: &[u8], index: &BigInt) -> Option<u8> {
    index.to_usize().and_then(|index| bytes.get(index)).copied()
}

/// `substrBytes(B, START, END)` "is `#Bottom` if `startIndex <Int 0` or `endIndex <Int
/// startIndex` or `lengthBytes(B) <Int endIndex`": the text names every argument it leaves
/// undefined, without the phrase "valid index", so its `\bottom` is stated, and the empty range
/// at the end (`START == END == lengthBytes(B)`) is the empty `Bytes`.
fn substring(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("BYTES.substr", arguments, 3)?;
    let Some(bytes) = bytes_value(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let Some((start, end)) = read_int(&arguments[1]).zip(read_int(&arguments[2])) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    Ok(substring_of(&bytes, &start, &end))
}

/// `substrBytes(B, START, END)` at the integers `start` and `end` ([`substring`]).
fn substring_of(bytes: &[u8], start: &BigInt, end: &BigInt) -> BuiltinResult {
    let Some(slice) = start
        .to_usize()
        .zip(end.to_usize())
        .and_then(|(start, end)| bytes.get(start..end))
    else {
        return BuiltinResult::Bottom(Undefinedness::Stated);
    };
    BuiltinResult::Value(bytes_term(slice))
}

/// Where an application `replaceAtBytes(DEST, INDEX, SRC)` falls, `L` the length of `DEST` and
/// `N` that of `SRC` ([`replace_at`]).
#[derive(Debug, Eq, PartialEq)]
enum Replacement {
    /// `0 <= INDEX` and `INDEX + N < L`: the replaced bytes from `INDEX`.
    Within(usize),
    /// `0 <= INDEX` and `INDEX + N = L`, `N = 0` at `INDEX = L` included: the open point
    /// replaceat-end-bound, the replacement from `INDEX` under its reading `description`.
    EndBound(usize),
    /// No value, stated by "`#False` if `index` + `N` is not a valid index" where no other
    /// sentence states one: at `N >= 1`, `INDEX + N > L` or `INDEX + N < 0`, and `INDEX < 0`
    /// with `INDEX + N = L`.
    NoValue,
    /// `N >= 1`, `INDEX < 0` and `0 <= INDEX + N < L`: the open point bytes-negative-start
    /// (kk:t447-replaceat-memset-negative-start), default `no-value`.
    NegativeStart,
    /// `N = 0` and `INDEX < 0` or `INDEX > L`: the open point replaceat-empty-off-range
    /// (kk:t448-replaceat-empty-off-range), default `description`.
    EmptyOffRange,
}

impl Replacement {
    /// The region of `INDEX` = `index` with `N` = `replaced` in a `DEST` of `length` bytes.
    fn of(length: usize, index: &BigInt, replaced: usize) -> Self {
        let length = BigInt::from(length);
        let end = index + BigInt::from(replaced);
        let start = index.to_usize();
        match (start, replaced) {
            (Some(start), _) if end < length => Self::Within(start),
            (Some(start), _) if end == length => Self::EndBound(start),
            (_, 0) => Self::EmptyOffRange,
            (Some(_), _) => Self::NoValue,
            (None, _) if end.sign() != Sign::Minus && end < length => Self::NegativeStart,
            (None, _) => Self::NoValue,
        }
    }
}

/// `replaceAtBytes(DEST, INDEX, SRC)`, `N` the length of `SRC` and `L` that of `DEST`: "equal to
/// `dest` except the `N` elements starting at `index` are replaced with the contents of `src`",
/// and "`#False` if `index` + `N` is not a valid index". A valid index of a `Bytes` of length `L`
/// is an `i` with `0 <= i < L` (kk:t177-bytes-valid-index, `domains.md`:2104-2105). By region
/// ([`Replacement`]):
/// - `0 <= INDEX` and `INDEX + N < L`: the replaced bytes, which both sentences give.
/// - `0 <= INDEX` and `INDEX + N = L`: the two sentences conflict (kk:t178-replaceat-end-bound):
///   the description names `N` valid positions and the `#False` sentence's letter excludes the
///   end `L`. That is the open point replaceat-end-bound, whose default `description` gives the
///   replacement ([`end_bound`]); at `N = 0` and `INDEX = L` that is `DEST` unchanged.
/// - At `N >= 1`, `INDEX + N > L`, `INDEX + N < 0`, or `INDEX < 0` with `INDEX + N = L`: the
///   `#False` is stated and no sentence names a value (kk:t178-replaceat-end-bound), so no value
///   (`Undefinedness::Stated`).
/// - At `N >= 1`, `INDEX < 0` with `0 <= INDEX + N < L`: `INDEX + N` is a valid index and the
///   description names no element at a negative start; no sentence rules it. That is the open
///   point bytes-negative-start (kk:t447-replaceat-memset-negative-start, whose readings are
///   `no-value` and `rest`; KCore decides `no-value`), whose default `no-value` a default-mode
///   run takes and records: the application has no value ([`negative_start`]).
/// - At `N = 0`, `INDEX < 0` or `INDEX > L`: the open point replaceat-empty-off-range
///   (kk:t448-replaceat-empty-off-range, whose readings are `letter`, `description` and `rest`;
///   KCore decides `description`, no pick of krust's is left there).
///   Its default `description` reads the `#False` sentence of the replaced positions: an empty
///   `SRC` replaces none, so none lies outside `DEST`, and the result is `DEST`. A default-mode
///   run takes it, records it, and gives `DEST` ([`empty_off_range`]); a strict run stops at a
///   step that depends on it.
fn replace_at(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("BYTES.replaceAt", arguments, 3)?;
    let Some(bytes) = bytes_value(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let Some(index) = read_int(&arguments[1]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let Some(replacement) = bytes_value(&arguments[2]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    replaced_at(&bytes, &index, &replacement, &arguments[1])
}

/// `replaceAtBytes(DEST, INDEX, SRC)` at the integer `index`, held by the argument `at`
/// ([`replace_at`]).
fn replaced_at(
    bytes: &[u8],
    index: &BigInt,
    replacement: &[u8],
    at: &Term,
) -> HookResult<BuiltinResult> {
    let region = Replacement::of(bytes.len(), index, replacement.len());
    let replaced = |start: usize| {
        let mut bytes = bytes.to_vec();
        bytes[start..start + replacement.len()].copy_from_slice(replacement);
        BuiltinResult::Value(bytes_term(&bytes))
    };
    match region {
        Replacement::Within(start) => Ok(replaced(start)),
        Replacement::EndBound(start) => end_bound(at, || replaced(start)),
        Replacement::NoValue => Ok(BuiltinResult::Bottom(Undefinedness::Stated)),
        Replacement::NegativeStart => negative_start(at),
        Replacement::EmptyOffRange => {
            empty_off_range(at, || BuiltinResult::Value(bytes_term(bytes)))
        }
    }
}

/// `replaceAtBytes` at a nonempty `SRC` with `INDEX < 0` and `0 <= INDEX + N < L` (`at` the
/// index): the open point bytes-negative-start (kk:t447-replaceat-memset-negative-start). Its
/// default `no-value` gives the application no value: the run of `N` bytes from `INDEX` names a
/// byte below 0, which `DEST` does not have, and no sentence states a value. The reading the
/// parameter's default takes is read as `super::at_open_point` says: a default-mode run takes it
/// and records it, a strict run stops; beside a one value the symbol's declaration states, the
/// no value meets it, as `super::at_open_point` says.
fn negative_start(at: &Term) -> HookResult<BuiltinResult> {
    // Its readings are `no-value` and `rest` only
    // (t447-replaceat-memset-negative-start/entry.toml:72-80): none states nothing but `rest`.
    super::absent_at_open_point(
        crate::open_point::OpenPoint::BYTES_NEGATIVE_START,
        crate::open_point::NO_VALUE,
        &[],
        at,
    )
}

/// `replaceAtBytes` at `0 <= INDEX` with `INDEX + N` the length of `DEST` (`at` the index): the
/// open point replaceat-end-bound (kk:t178-replaceat-end-bound). Under `description` the value is
/// the replacement (`replaced`); under `letter` there is none; `rest` names neither. The reading
/// the parameter's default takes is read as `super::at_open_point` says.
fn end_bound(at: &Term, replaced: impl FnOnce() -> BuiltinResult) -> HookResult<BuiltinResult> {
    let point = crate::open_point::OpenPoint::REPLACEAT_END_BOUND;
    let reading = crate::open_point::chosen_reading(point, false);
    // `letter` states that the application has no value
    // (t178-replaceat-end-bound/entry.toml:36), which krust does not compute here (`None`).
    super::at_open_point(point, &[reading], at, || {
        (reading? == crate::open_point::DESCRIPTION).then(|| super::Stated::Answer(replaced()))
    })
}

/// `replaceAtBytes` at an empty `SRC` with `INDEX < 0` or `INDEX > L` (`at` the index): the open
/// point replaceat-empty-off-range (kk:t448-replaceat-empty-off-range), whose default is
/// `description`. "Equal to `dest` except the `N` elements starting at `index` are replaced"
/// replaces no element at `N = 0`, and the `#False` sentence is read of the replaced positions
/// (as at replaceat-end-bound): there are none, so none is outside `DEST`, and the value is
/// `DEST` itself (`unchanged`), at every integer index. The reading the parameter's default takes
/// is read as `super::at_open_point` says: a default-mode run takes it and records it
/// (`kk:t448-replaceat-empty-off-range#description`), a strict run stops, and work no run answers
/// with leaves the application unevaluated, taking no reading. `letter` states that the
/// application has no value and `rest` names no value; krust computes neither here (`None`).
fn empty_off_range(
    at: &Term,
    unchanged: impl FnOnce() -> BuiltinResult,
) -> HookResult<BuiltinResult> {
    let point = crate::open_point::OpenPoint::REPLACEAT_EMPTY_OFF_RANGE;
    let reading = crate::open_point::chosen_reading(point, false);
    super::at_open_point(point, &[reading], at, || {
        (reading? == crate::open_point::DESCRIPTION).then(|| super::Stated::Answer(unchanged()))
    })
}

/// `padRightBytes` (`left` false) or `padLeftBytes` (`left` true) under the cap that `allowance`
/// sets ([`bytes_result_cap`]). "The result is `#False` if `value` is not in the range
/// `[0..255]`, or if the length is negative" names the undefined arguments, and no index, so its
/// `\bottom` is stated. The `MInt` variants of these hooks and of `replaceAtBytes`, `substrBytes`,
/// `B[I]` and `B[I <- V]` are each this operation at the integers their `MInt` arguments stand
/// for ([`mint_integers`], [`pad_mint`]). `memsetBytes` ([`memset`]) evaluates only where its
/// value is stated; its sites are catalogued apart: a count of at least 1 whose run
/// leaves `dest` (kk:t179-memset-bounds, registry parameter memset-bounds), the end bound, settled with the
/// description's value (kk:t449-memset-end-bound), and a value `v` outside `-128..127`
/// (kk:t450-memset-value-range).
fn pad(arguments: &[Term], left: bool, allowance: &Allowance) -> HookResult<BuiltinResult> {
    let hook = if left {
        "BYTES.padLeft"
    } else {
        "BYTES.padRight"
    };
    expect_arity(hook, arguments, 3)?;
    if bytes_value(&arguments[0]).is_none() {
        return Ok(BuiltinResult::NotApplicable);
    }
    let Some((length, value)) = read_int(&arguments[1]).zip(read_int(&arguments[2])) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    padded(
        hook,
        &arguments[0],
        &length,
        &value,
        left,
        allowance,
        &arguments[1],
    )
}

/// [`OpenPoint::BYTES_PAD_ADDED_LENGTH`]'s reading `fewest`, the one krust computes.
const FEWEST: crate::open_point::ParameterReading =
    crate::open_point::parameter_reading!(OpenPoint::BYTES_PAD_ADDED_LENGTH, "fewest");

/// `padRightBytes` (`left` false) or `padLeftBytes` (`left` true) of the `Bytes` value `input`
/// at the integers `length` and `value`, under the cap that `allowance` sets; `hook` names the
/// application's hook in a refusal ([`pad`]), and `at` is the argument that holds the length.
///
/// Outside `0 <= length` and `0 <= value < 256` the text states `#False`, under every reading.
/// Inside, every reading of bytes-pad-added-length (kk:t181-pad-at-least) gives a padding of
/// the input with `value` to at least `length` bytes, and they part on how many bytes it adds:
/// `fewest` adds `length` minus the input's length, none where the input already has `length`
/// bytes, while `at-least` and `rest` admit a longer padding there too. krust computes
/// `fewest`'s: a default-mode run takes the registry's choice, records it and, where it is
/// `fewest`, gives its padding; a strict run stops; work no run answers with leaves the
/// application unevaluated, defined (every reading gives a value,
/// `open_point::VALUED_IN_EVERY_READING`) (`super::at_open_point`). A refusal of the cap comes
/// first: it gives no value, so it reads no row.
fn padded(
    hook: &str,
    input: &Term,
    length: &BigInt,
    value: &BigInt,
    left: bool,
    allowance: &Allowance,
    at: &Term,
) -> HookResult<BuiltinResult> {
    let bytes = bytes_value(input).expect("the caller read a Bytes value");
    let bytes = &*bytes;
    let Some(value) = value.to_u8().filter(|_| length.sign() != Sign::Minus) else {
        return Ok(BuiltinResult::Bottom(Undefinedness::Stated));
    };
    let point = OpenPoint::BYTES_PAD_ADDED_LENGTH;
    let reading = chosen_reading(point, false);
    // Padding to a length the input already reaches adds no byte under `fewest`: the result is
    // the argument, which the run already holds, so the application allocates nothing and no
    // cap applies to it.
    if length
        .to_usize()
        .is_some_and(|length| length <= bytes.len())
    {
        return super::at_open_point(point, &[reading], at, || {
            (reading? == FEWEST.reading)
                .then(|| super::Stated::Answer(BuiltinResult::Value(input.clone())))
        });
    }
    let input = bytes;
    let length = match bounded_length(hook, length, &bytes_result_cap(allowance)) {
        Ok(length) => length,
        Err(reason) => return Ok(BuiltinResult::Unsupported(reason)),
    };
    super::at_open_point(point, &[reading], at, || {
        (reading? == FEWEST.reading).then(|| {
            // One buffer of exactly the result's length, filled in order: growing a shorter
            // one may reserve more than the result, or hold the old and the new buffer at once.
            let mut padded = Vec::with_capacity(length);
            if left {
                padded.resize(length - input.len(), value);
                padded.extend_from_slice(input);
            } else {
                padded.extend_from_slice(input);
                padded.resize(length, value);
            }
            super::Stated::Answer(BuiltinResult::Value(bytes_term(&padded)))
        })
    })
}

/// The integers that the `MInt` arguments `words` of one of the six `BYTES` `MInt` variants
/// stand for, each with the argument that holds it, in order; `Err` holds the application's
/// answer where the run takes no integers.
///
/// An `MInt{W}` is a pattern of `W` bits with no sign of its own, which an operator reads as its
/// unsigned or as its signed value (`domains.md`:2911-2915, [`super::mint`]), and the variant is
/// its Int operation at the integer so read. BYTES' sentences do not say which
/// (kk:t538-bytes-mint-signedness (5)): that is the open point bytes-mint-argument-signedness.
/// Where every argument's top bit is 0, its two values are one integer, so the integers are
/// those and nothing is read.
///
/// Where some argument's top bit is 1, the point is read only where the answer rests on it.
/// `agree(unsigned, signed)`, which the caller decides from the two tuples of integers and the
/// concrete `Bytes` lengths before any Int code runs, says whether the Int operation gives the
/// same answer at both, by the Int operation's own domain checks. Where they agree (no value at
/// both: `B200[m8(255)]`, kk:t538-bytes-mint-signedness (4)), the answer rests on no reading:
/// the unsigned integers are taken and nothing is read. Elsewhere the point is read as
/// `super::at_open_point` says, at the first top-bit argument: a default-mode run takes
/// `unsigned` and records it, a strict run stops, and work that must hold in every reading
/// leaves the application unevaluated with its definedness unknown. Every caller reads its `Bytes` arguments as values first,
/// so a length is always seen and no site falls back to the coarser top-bit read.
fn mint_integers(
    words: &[(Word, &Term)],
    agree: impl FnOnce(&[BigInt], &[BigInt]) -> bool,
) -> HookResult<Result<Vec<BigInt>, BuiltinResult>> {
    let unsigned = || -> Vec<BigInt> {
        words
            .iter()
            .map(|(word, _)| BigInt::from(word.residue.clone()))
            .collect()
    };
    let signed = || -> Vec<BigInt> { words.iter().map(|(word, _)| word.signed()).collect() };
    let Some((_, at)) = words
        .iter()
        .find(|(word, _)| word.signed().sign() == Sign::Minus)
    else {
        return Ok(Ok(unsigned()));
    };
    if agree(&unsigned(), &signed()) {
        return Ok(Ok(unsigned()));
    }
    let point = OpenPoint::BYTES_MINT_ARGUMENT_SIGNEDNESS;
    let reading = chosen_reading(point, false);
    // Each reading names the integers, at which the Int operation then answers (the caller): the
    // outcome here only marks the reading as taken.
    let taken = super::at_open_point(point, &[reading], at, || {
        matches!(reading?, UNSIGNED | SIGNED)
            .then_some(super::Stated::Answer(BuiltinResult::NotApplicable))
    })?;
    if !matches!(taken, BuiltinResult::NotApplicable) {
        return Ok(Err(taken));
    }
    Ok(Ok(if reading == Some(SIGNED) {
        signed()
    } else {
        unsigned()
    }))
}

// Where some argument's top bit is 1, `get`, `update`, `substr` and the pads give no value
// under `signed`: such an argument is negative there, and each of these Int operations states
// no value at a negative argument. An index below 0 is no valid index of `B[I]` and
// `B[I <- V]` (kk:t177-bytes-valid-index), a value below 0 is outside `[0..255]` (the update,
// and kk:t181-pad-at-least's pads), a negative length is `#False` (kk:t181-pad-at-least), and
// `startIndex <Int 0`, or an `endIndex` below a nonnegative start, is `#Bottom`
// (kk:t520-bytes-substr). So for them the two readings agree exactly where the unsigned
// integers give no value either, which each caller's `agree` checks.

/// The machine integer `term` holds, with `term`, when it is a literal of an `MInt` sort with a
/// numeral width.
fn read_word(term: &Term) -> Option<(Word, &Term)> {
    read_mint(term).map(|word| (word, term))
}

/// `B[INDEX]` at an `MInt{W}` index: [`get`]'s operation at the integer the index stands for
/// ([`mint_integers`]), the byte there given as the `MInt{W}` of its value, the sort the
/// declaration gives (`domains.md`:2119). At a width below 8, a byte of `2^W` or more is the
/// value of no element of `MInt{W}`, and no sentence names one, so the application is left
/// unevaluated there.
fn get_mint(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("BYTES.getMInt", arguments, 2)?;
    let Some(bytes) = bytes_value(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let Some(index) = read_word(&arguments[1]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let (sort, width) = (index.0.sort, index.0.width);
    // No valid index at the unsigned value (kk:t177-bytes-valid-index): no value either way.
    let agree = |unsigned: &[BigInt], _: &[BigInt]| byte_at(&bytes, &unsigned[0]).is_none();
    let integers = match mint_integers(&[index], agree)? {
        Ok(integers) => integers,
        Err(answer) => return Ok(answer),
    };
    let Some(value) = byte_at(&bytes, &integers[0]) else {
        return Ok(BuiltinResult::Bottom(Undefinedness::Stated));
    };
    let value = BigUint::from(value);
    if width.is_some_and(|width| value.bits() > width) {
        return Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::Unspecified {
                detail: format!(
                    "getMInt of the byte {value} at a width below 8, which no element of the \
                     result sort has as its value"
                ),
                defined: super::total_at_defined_arguments(),
                defined_at_defined_arguments: super::declared_total(),
                at_a_silence: false,
                point: None,
            },
        ));
    }
    Ok(BuiltinResult::Value(super::mint::word_term(&sort, &value)))
}

/// `B[INDEX <- VALUE]` at an `MInt{W}` index and value: [`update`]'s operation at the integers
/// they stand for ([`mint_integers`]).
fn update_mint(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("BYTES.updateMInt", arguments, 3)?;
    let Some(bytes) = bytes_value(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let Some((index, value)) = read_word(&arguments[1]).zip(read_word(&arguments[2])) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    // No valid index, or a value outside `[0..255]`, at the unsigned values: no value either way.
    let agree = |unsigned: &[BigInt], _: &[BigInt]| {
        byte_at(&bytes, &unsigned[0]).is_none() || unsigned[1].to_u8().is_none()
    };
    Ok(match mint_integers(&[index, value], agree)? {
        Ok(integers) => updated(&bytes, &integers[0], &integers[1]),
        Err(answer) => answer,
    })
}

/// `substrBytes(B, START, END)` at `MInt{W}` bounds: [`substring`]'s operation at the integers
/// they stand for ([`mint_integers`]).
fn substring_mint(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("BYTES.substrMInt", arguments, 3)?;
    let Some(bytes) = bytes_value(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let Some((start, end)) = read_word(&arguments[1]).zip(read_word(&arguments[2])) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    // Not `START <= END <= lengthBytes(B)` at the unsigned values (kk:t520-bytes-substr): no
    // value either way.
    let agree = |unsigned: &[BigInt], _: &[BigInt]| {
        unsigned[0]
            .to_usize()
            .zip(unsigned[1].to_usize())
            .is_none_or(|(start, end)| start > end || end > bytes.len())
    };
    Ok(match mint_integers(&[start, end], agree)? {
        Ok(integers) => substring_of(&bytes, &integers[0], &integers[1]),
        Err(answer) => answer,
    })
}

/// `replaceAtBytes(DEST, INDEX, SRC)` at an `MInt{W}` index: [`replace_at`]'s operation at the
/// integer it stands for ([`mint_integers`]), its open points read at the index's argument.
fn replace_at_mint(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("BYTES.replaceAtMInt", arguments, 3)?;
    let Some(bytes) = bytes_value(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let Some(index) = read_word(&arguments[1]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let Some(replacement) = bytes_value(&arguments[2]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    // The two readings agree where the Int operation's regions ([`Replacement`]) at the two
    // indices give one answer: no value at both (kk:t178-replaceat-end-bound's `#False`), or
    // both an empty replacement off the range, the one point replaceat-empty-off-range
    // (kk:t448-replaceat-empty-off-range), whose every reading answers alike at both. A negative
    // start under `signed` is bytes-negative-start's point (kk:t447), whose readings differ, so
    // there the answer rests on the signedness.
    let agree = |unsigned: &[BigInt], signed: &[BigInt]| {
        let region = |index: &BigInt| Replacement::of(bytes.len(), index, replacement.len());
        matches!(
            (region(&unsigned[0]), region(&signed[0])),
            (Replacement::NoValue, Replacement::NoValue)
                | (Replacement::EmptyOffRange, Replacement::EmptyOffRange)
        )
    };
    match mint_integers(&[index], agree)? {
        Ok(integers) => replaced_at(&bytes, &integers[0], &replacement, &arguments[1]),
        Err(answer) => Ok(answer),
    }
}

/// `padRightBytes` (`left` false) or `padLeftBytes` (`left` true) at an `MInt{W}` length and
/// value: [`pad`]'s operation at the integers they stand for ([`mint_integers`]), under the cap
/// that `allowance` sets.
fn pad_mint(arguments: &[Term], left: bool, allowance: &Allowance) -> HookResult<BuiltinResult> {
    let hook = if left {
        "BYTES.padLeftMInt"
    } else {
        "BYTES.padRightMInt"
    };
    expect_arity(hook, arguments, 3)?;
    if bytes_value(&arguments[0]).is_none() {
        return Ok(BuiltinResult::NotApplicable);
    }
    let Some((length, value)) = read_word(&arguments[1]).zip(read_word(&arguments[2])) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    // A pad value outside `[0..255]` at the unsigned values (kk:t181-pad-at-least; an unsigned
    // length is never negative): no value either way.
    let agree = |unsigned: &[BigInt], _: &[BigInt]| unsigned[1].to_u8().is_none();
    let words = [length, value];
    // The signedness read is asked only where the padded result is produced
    // (`super::asked_once_settled`): a length above the cap at the integers it reads refuses
    // the application, which then rests on no reading.
    super::asked_once_settled(super::gives_an_answer, || {
        match mint_integers(&words, agree)? {
            Ok(integers) => padded(
                hook,
                &arguments[0],
                &integers[0],
                &integers[1],
                left,
                allowance,
                &arguments[1],
            ),
            Err(answer) => Ok(answer),
        }
    })
}

/// `lengthBytes(B)` at `MInt{W}`, `W` the width of the application's sort `result_sort`: the
/// length as the `MInt{W}` of that value, which reads no argument as an integer. The symbol is
/// declared `total` (`domains.md`:2206), so it has a value at every `B`; where the length is
/// `2^W` or more, no element of `MInt{W}` has it as its value and no sentence names which
/// element the application is, so it is left unevaluated, defined where `total` is declared.
/// At a sort that names no width it is withheld where declared `total`, nothing claimed of its
/// definedness ([`super::mint::no_width`]; kk:t823-mint-no-width (9) leaves it to its own
/// sentence); declared without `total` it is kk:t468-rand-uuid-results' point, to which
/// kk:t405-hook-attribute (14) routes it ([`super::mint::undescribed_rest`]). Whether it is
/// declared to have one value there is the declaration's existence bases
/// ([`super::existence_basis`]), as at every declaration reading: where the one value rests on
/// `functional{}()` alone, a strict run not granted kk:t397-functional-attribute-alone's
/// `functional-axiom` stops at t397's point and asks nothing of t468. The totality `total` is
/// read here only at those two steps, where the answer depends on it (kk:t400's rule), not at
/// the dispatch. The width is the result sort's, which no literal reaches, so a
/// value rests on the reading `by-name` of kk:t800-mint-kore-width ([`super::mint::by_name`]).
fn length_mint(
    arguments: &[Term],
    result_sort: Option<&Sort>,
    total: super::Totality,
) -> HookResult<BuiltinResult> {
    expect_arity("BYTES.lengthMInt", arguments, 1)?;
    let Some(sort) = result_sort else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let width = match mint_width(sort) {
        None => return Ok(BuiltinResult::NotApplicable),
        Some(MIntWidth::NoWidth) => {
            if !super::existence_basis(total, &arguments[0])? {
                return super::mint::undescribed_rest(&arguments[0]);
            }
            return Ok(super::mint::no_width("lengthMInt"));
        }
        Some(MIntWidth::Bits(width)) => Some(width),
        Some(MIntWidth::Unrepresentable) => None,
    };
    let Some(bytes) = bytes_value(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let length = BigUint::from(bytes.len());
    if let Some(width) = width.filter(|width| length.bits() > *width) {
        let total = match total {
            super::Totality::Stated(total) => total,
            super::Totality::RestsOnFunctionalAttribute => super::declared_total(),
        };
        return Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::Unspecified {
                detail: format!(
                    "lengthMInt of a Bytes of {length} bytes at width {width}, which no element \
                     of the sort has as its value"
                ),
                defined: total && super::arguments_defined(),
                defined_at_defined_arguments: total,
                at_a_silence: false,
                point: None,
            },
        ));
    }
    super::mint::by_name(
        &arguments[0],
        BuiltinResult::Value(super::mint::word_term(sort, &length)),
    )
}

fn reverse(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("BYTES.reverse", arguments, 1)?;
    let Some(mut bytes) = read_bytes(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    bytes.reverse();
    Ok(BuiltinResult::Value(bytes_term(&bytes)))
}

fn length(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("BYTES.length", arguments, 1)?;
    let Some(bytes) = read_bytes(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    Ok(BuiltinResult::Value(int_term(BigInt::from(bytes.len()))))
}

fn concatenate(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("BYTES.concat", arguments, 2)?;
    let Some((mut left, right)) = read_bytes(&arguments[0]).zip(read_bytes(&arguments[1])) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    left.extend(right);
    Ok(BuiltinResult::Value(bytes_term(&left)))
}

/// `memsetBytes(dest, index, count, v)` is `dest` with the `count` bytes from `index` each
/// `Int2Bytes(1, v, _)` (domains.md:2158-2164): the one byte whose two's-complement value is
/// `v`, for `v` in `-128..127`. The value is stated at a count of at least 1 whose run starts at
/// 0 or after and ends at or before the length (the end at the length is the description's
/// value, kk:t449-memset-end-bound, settled), and at a count of 0 inside
/// `0 <= index < lengthBytes(dest)` with `v` in `-128..127`, where every reading of
/// kk:t478-memset-empty-in-range gives `dest`. Every other application is an open point krust
/// takes no reading of, refused as before the evaluator, the refusal naming the rows it does
/// not read (`registry_rows::refusal_rows`): a negative count (kk:t460-memset-negative-count), a
/// run that leaves `dest` (kk:t179-memset-bounds), a negative start whose end is a valid index
/// (kk:t447-replaceat-memset-negative-start), a `v` outside `-128..127`
/// (kk:t450-memset-value-range, and t478 at a count of 0), and a count of 0 off the range
/// (kk:t459-memset-empty-off-range).
fn memset(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("BYTES.memset", arguments, 4)?;
    let Some(bytes) = bytes_value(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let (Some(index), Some(count), Some(value)) = (
        read_int(&arguments[1]),
        read_int(&arguments[2]),
        read_int(&arguments[3]),
    ) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    Ok(memset_of(&bytes, &index, &count, &value))
}

/// `memsetBytes` at the integers `index`, `count` and `value` ([`memset`]), classified as
/// integers before any position is formed: a negative or huge argument converts to no `usize`
/// and is refused, never wrapped.
fn memset_of(bytes: &[u8], index: &BigInt, count: &BigInt, value: &BigInt) -> BuiltinResult {
    let refused = || BuiltinResult::Unsupported(UnsupportedHookReason::NotImplemented);
    let Some(byte) = value.to_i8() else {
        return refused();
    };
    let (Some(start), Some(count)) = (index.to_usize(), count.to_usize()) else {
        return refused();
    };
    if count == 0 {
        return if start < bytes.len() {
            BuiltinResult::Value(bytes_term(bytes))
        } else {
            refused()
        };
    }
    match start.checked_add(count) {
        Some(end) if end <= bytes.len() => {
            let mut bytes = bytes.to_vec();
            bytes[start..end].fill(u8::from_ne_bytes(byte.to_ne_bytes()));
            BuiltinResult::Value(bytes_term(&bytes))
        }
        _ => refused(),
    }
}

/// `Bytes2Hex(B)` "uses hexadecimal encoding": kk:t477-bytes2hex-letter-case (settled) gives it
/// one `String` at every `Bytes` (`total`), each byte of `B` in order as two hexadecimal digits,
/// the more significant first. No sentence names the letter case of a digit `a` to `f`, and no
/// registry row reads it, so at a `B` holding such a digit the value is one `String` no sentence
/// names (t477 (4)): left unevaluated as `Unspecified`, defined wherever `B` is (the description
/// gives a value and leaves open which), at no point. Elsewhere every digit is `0` to `9`, which
/// has no case.
fn bytes_to_hex(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("BYTES.bytes2hex", arguments, 1)?;
    let Some(bytes) = bytes_value(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let digits = || bytes.iter().flat_map(|byte| [byte >> 4, byte & 0x0f]);
    if digits().any(|digit| digit > 9) {
        return Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::Unspecified {
                detail: "Bytes2Hex of a Bytes holding a hexadecimal digit a to f, whose letter \
                         case no sentence names (kk:t477-bytes2hex-letter-case (4)) and no \
                         registry row reads"
                    .to_owned(),
                defined: super::arguments_defined(),
                defined_at_defined_arguments: true,
                at_a_silence: false,
                point: None,
            },
        ));
    }
    let hex = digits()
        .map(|digit| char::from(b'0' + digit))
        .collect::<String>();
    Ok(BuiltinResult::Value(string_term(hex)))
}

/// `Int2Bytes(LENGTH, I, E)` is the `LENGTH`-byte two's complement of `I` in byte order `E`. No
/// `Bytes` has a negative length and the hook is `total`, so for a negative `LENGTH` its value is
/// not given by the definition and the application is left unevaluated. A `LENGTH` above the cap
/// that `allowance` sets ([`bytes_result_cap`]) is refused.
fn int_to_bytes(arguments: &[Term], allowance: &Allowance) -> HookResult<BuiltinResult> {
    expect_arity("BYTES.int2bytes", arguments, 3)?;
    if let Some(length) = read_int(&arguments[0])
        && length.sign() == Sign::Minus
    {
        return Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::Unspecified {
                defined: false,
                defined_at_defined_arguments: false,
                at_a_silence: false,
                detail: format!(
                    "Int2Bytes with the negative length {}",
                    describe_int(&length)
                ),
                point: None,
            },
        ));
    }
    let Some((length, value)) = read_int(&arguments[0]).zip(read_int(&arguments[1])) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    // The byte order is recognised by its id (hook-constant-recognition's `by-id`), read as an
    // open point where its two marks part ([`by_id_where_marks_part`]).
    let endianness = read_endianness(&arguments[2]);
    by_id_where_marks_part(endianness.parts, &arguments[2], || {
        let Some(endianness) = endianness.by_id else {
            return Ok(BuiltinResult::NotApplicable);
        };
        let length = match bounded_length("BYTES.int2bytes", &length, &bytes_result_cap(allowance))
        {
            Ok(length) => length,
            Err(reason) => return Ok(BuiltinResult::Unsupported(reason)),
        };
        // The low `length` bytes of the two's complement of `value`, least significant first:
        // its shortest two's-complement bytes, truncated or extended with its sign.
        let sign = if value.sign() == Sign::Minus { 0xff } else { 0 };
        let mut bytes = value.to_signed_bytes_le();
        // The value is not needed past its bytes, and the result is exactly `length` bytes:
        // `resize` alone may reserve up to twice the length.
        drop(value);
        bytes.reserve_exact(length.saturating_sub(bytes.len()));
        bytes.resize(length, sign);
        if matches!(endianness, Endianness::Big) {
            bytes.reverse();
        }
        Ok(BuiltinResult::Value(bytes_term(&bytes)))
    })
}

/// `Bytes2Int(B, E, S)`: the integer `B` represents in two's complement (`Signed`) or unsigned,
/// in byte order `E`. At `.Bytes`, the array of no byte, the representation sentence is read
/// either way (kk:t445-bytes2int-empty): the open point bytes-to-int-empty, whose default `zero`
/// gives 0 and `rest` no named integer ([`empty_bytes_to_int`]). The point is met only at a byte
/// order and a signedness the evaluator reads (kk:t445-bytes2int-empty (5) leaves the others to
/// another entry). The byte order and the signedness are recognised by their ids
/// (hook-constant-recognition's `by-id`), read as an open point where an argument's two marks
/// part ([`by_id_where_marks_part`]; at `.Bytes` together with bytes-to-int-empty).
fn bytes_to_int(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("BYTES.bytes2int", arguments, 3)?;
    let Some(mut bytes) = read_bytes(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let endianness = read_endianness(&arguments[1]);
    let signedness = read_signedness(&arguments[2]);
    let parts = endianness.parts || signedness.parts;
    let parted_at = if endianness.parts {
        &arguments[1]
    } else {
        &arguments[2]
    };
    if bytes.is_empty()
        && let (Some(_), Some(_)) = (endianness.by_id, signedness.by_id)
    {
        return empty_bytes_to_int(&arguments[0], parts);
    }
    by_id_where_marks_part(parts, parted_at, || {
        let (Some(endianness), Some(signedness)) = (endianness.by_id, signedness.by_id) else {
            return Ok(BuiltinResult::NotApplicable);
        };
        if matches!(endianness, Endianness::Big) {
            bytes.reverse();
        }
        let mut unsigned = BigInt::zero();
        for (index, byte) in bytes.iter().rev().enumerate() {
            if index % 1024 == 0 {
                crate::stop::check()?;
            }
            unsigned = (unsigned << 8) + BigInt::from(*byte);
        }
        if matches!(signedness, Signedness::Signed)
            && bytes.last().is_some_and(|byte| byte & 0x80 != 0)
        {
            unsigned -= BigInt::from(1_u8) << (bytes.len() * 8);
        }
        Ok(BuiltinResult::Value(int_term(unsigned)))
    })
}

/// `Bytes2Int(.Bytes, E, S)` (`at` the `.Bytes` argument): the open point bytes-to-int-empty
/// (kk:t445-bytes2int-empty). `Bytes2Int` is `total`, so it has an integer there under every
/// reading; under `zero` an array of no byte represents 0, in either byte order and signedness,
/// and under `rest` the integer is not named, which leaves the application unevaluated as a
/// defined value. The reading the parameter's default takes is read as `super::at_open_points`
/// says (a default-mode run takes `zero` and records it, a strict run stops). Where a constant
/// argument's marks part (`constant_marks_part`), the point is met only because `E` and `S` are
/// recognised by id, so hook-constant-recognition's `by-id` is read and recorded with it.
fn empty_bytes_to_int(at: &Term, constant_marks_part: bool) -> HookResult<BuiltinResult> {
    let point = crate::open_point::OpenPoint::BYTES_TO_INT_EMPTY;
    let reading = crate::open_point::chosen_reading(point, false);
    let mut readings = vec![(point, reading)];
    readings.extend(constant_readings(constant_marks_part));
    super::at_open_points(point, &readings, at, || {
        let recognised = readings
            .iter()
            .all(|(of, reading)| *of == point || *reading == Some(crate::open_point::BY_ID));
        (recognised && reading? == crate::open_point::ZERO)
            .then(|| super::Stated::Answer(BuiltinResult::Value(int_term(BigInt::zero()))))
    })
}

pub(super) fn read_bytes(term: &Term) -> Option<Vec<u8>> {
    bytes_value(term).map(Cow::into_owned)
}

/// The octets of a concrete `Bytes` argument: a domain value of a sort the definition under
/// evaluation hooks `BYTES.Bytes`, whatever its name (kk:t405-hook-attribute D,
/// `super::reads_as_builtin`, as for Int, Float and String).
///
/// Its payload holds the code points its literal writes, one per octet, in the encoding of its
/// sort's name (`LiteralEncoding::of_domain_value`): at `SortBytes` one byte per code point, so
/// the octets are the payload, borrowed; at any other name the UTF-8 of those code points, each
/// at most U+00FF (a load admits no other, `k_rust_domain::validate_text`), so each code point
/// is one octet, its value. A payload holding a code point above U+00FF names no octets and is
/// no `Bytes` value these hooks read.
fn bytes_value(term: &Term) -> Option<Cow<'_, [u8]>> {
    let TermKind::DomainValue { sort, value } = term.kind() else {
        return None;
    };
    if !super::reads_as_builtin(sort, BuiltinSort::Bytes, DomainKind::Bytes) {
        return None;
    }
    match super::payload_encoding(sort) {
        // A wide value (`KoreString::wide`): the UTF-8 of a `SortBytes` literal holding a code
        // point above U+00FF, which names no octets; the load refuses it at a sort of the BYTES
        // kind (`term::domain::validate_text`), so no such payload is a `Bytes` value.
        LiteralEncoding::Bytes => (!value.is_wide()).then(|| Cow::Borrowed(value.as_bytes())),
        LiteralEncoding::Utf8 => value
            .as_utf8()
            .ok()?
            .chars()
            .map(|character| u8::try_from(u32::from(character)).ok())
            .collect::<Option<Vec<u8>>>()
            .map(Cow::Owned),
    }
}

/// A nonnegative `length` as the length of a `Bytes` result, or `ResultTooLarge` above `cap`, or
/// above the caller's result bound (`super::result_bound`): the value exists, and the backend
/// does not build it.
///
/// A refusal at the cap is noted in the run-level record as `hook`'s allowance refusal
/// (`crate::path_facts`): it holds under this allowance only, and a run that met it may differ
/// under one of more bytes, whatever became of the work that met it.
fn bounded_length(
    hook: &str,
    length: &BigInt,
    cap: &ResultCap<'_>,
) -> Result<usize, UnsupportedHookReason> {
    debug_assert!(
        length.sign() != Sign::Minus,
        "callers reject a negative length"
    );
    if let Some(bound) = super::result_bound()
        && length
            .to_u64()
            .is_none_or(|length| length.saturating_mul(8) > bound)
    {
        return Err(UnsupportedHookReason::ResultTooLarge {
            detail: format!(
                "a Bytes result of length {} is longer than the caller's bound of {bound} bits",
                describe_int(length)
            ),
        });
    }
    let limit = cap.bytes();
    length
        .to_u64()
        .filter(|length| *length <= limit)
        .and_then(|length| usize::try_from(length).ok())
        .ok_or_else(|| {
            let reason = UnsupportedHookReason::ResultTooLarge {
                detail: format!(
                    "a Bytes result of length {} is longer than its cap of {limit} bytes ({}): {}",
                    describe_int(length),
                    super::describe_bytes(limit),
                    cap.reason(),
                ),
            };
            crate::path_facts::note_unevaluated_hook(hook, &reason, true);
            reason
        })
}

/// The cap on a `Bytes` result whose length an argument's value sets (`padRightBytes`,
/// `padLeftBytes`, `Int2Bytes`): [`BYTES_RESULT_PEAK_FACTOR`] bytes held per byte of result
/// within `allowance`, and at most [`TARGET_BYTES_RESULT_LEN`], which leaves room to render the
/// result on a 32-bit target.
fn bytes_result_cap(allowance: &Allowance) -> ResultCap<'_> {
    bytes_result_cap_on(allowance, TARGET_BYTES_RESULT_LEN)
}

/// [`bytes_result_cap`] on a target where a result may take at most `target` bytes
/// ([`super::target_bytes_result_len`]); the tests use it to simulate a 32-bit target.
fn bytes_result_cap_on(allowance: &Allowance, target: u64) -> ResultCap<'_> {
    ResultCap::new(
        allowance,
        BYTES_RESULT_PEAK_FACTOR,
        target,
        "a sixteenth of the largest allocation on this target, so that the result can be rendered",
    )
}

fn read_endianness(term: &Term) -> Recognised<Endianness> {
    recognise(term, &ENDIANNESS_MARKS)
}

fn read_signedness(term: &Term) -> Recognised<Signedness> {
    recognise(term, &SIGNEDNESS_MARKS)
}

pub(super) fn bytes_term(bytes: &[u8]) -> Term {
    // One copy, straight into the shared buffer the term holds.
    Term::bytes(bytes)
}

fn string_term(value: impl Into<String>) -> Term {
    Term::string(value.into())
}

fn decode_8_bit(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| char::from(*byte)).collect()
}

fn encode_utf16(value: &str, endianness: Endianness) -> Vec<u8> {
    value
        .encode_utf16()
        .flat_map(|unit| match endianness {
            Endianness::Little => unit.to_le_bytes(),
            Endianness::Big => unit.to_be_bytes(),
        })
        .collect()
}

fn decode_utf16(bytes: &[u8], endianness: Endianness) -> Option<String> {
    let (chunks, remainder) = bytes.as_chunks::<2>();
    if !remainder.is_empty() {
        return None;
    }
    let units = chunks
        .iter()
        .map(|chunk| match endianness {
            Endianness::Little => u16::from_le_bytes(*chunk),
            Endianness::Big => u16::from_be_bytes(*chunk),
        })
        .collect::<Vec<_>>();
    String::from_utf16(&units).ok()
}

fn encode_utf32(value: &str, endianness: Endianness) -> Vec<u8> {
    value
        .chars()
        .flat_map(|character| match endianness {
            Endianness::Little => (character as u32).to_le_bytes(),
            Endianness::Big => (character as u32).to_be_bytes(),
        })
        .collect()
}

fn decode_utf32(bytes: &[u8], endianness: Endianness) -> Option<String> {
    let (chunks, remainder) = bytes.as_chunks::<4>();
    if !remainder.is_empty() {
        return None;
    }
    chunks
        .iter()
        .map(|chunk| {
            char::from_u32(match endianness {
                Endianness::Little => u32::from_le_bytes(*chunk),
                Endianness::Big => u32::from_be_bytes(*chunk),
            })
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use super::*;
    use crate::allowance::AllowanceSource;
    use crate::term::{Sort, Symbol, Variable};

    fn constructor(name: &str, sort: &str) -> Term {
        Term::application(
            Arc::new(Symbol::constructor(name, Vec::new(), Sort::simple(sort))),
            Vec::new(),
            Vec::new(),
        )
    }

    fn integer(value: i64) -> Term {
        int_term(BigInt::from(value))
    }

    /// The dispatch at an application with no declared result sort, of a symbol not declared
    /// `total`.
    fn evaluate(hook: &str, arguments: &[Term]) -> HookResult<BuiltinResult> {
        super::evaluate(
            hook,
            arguments,
            None,
            crate::builtin::Totality::Stated(false),
        )
    }

    /// `memsetBytes` writes `v`'s byte over a run inside `dest`, the end at the length included
    /// (kk:t449-memset-end-bound; control c307's `mset(i2b(3, 0, LE), 1, 2, -1)`), gives `dest`
    /// at a count of 0 inside the range (kk:t478-memset-empty-in-range, every reading), and
    /// refuses each open point it reads no row of.
    #[test]
    fn memset_writes_its_run_inside_dest_and_refuses_its_open_points() {
        let dest = bytes_term(&[0, 0, 0]);
        let at = |index: i64, count: i64, value: i64| {
            evaluate(
                "BYTES.memset",
                &[dest.clone(), integer(index), integer(count), integer(value)],
            )
            .unwrap()
        };
        let value = |bytes: &[u8]| BuiltinResult::Value(bytes_term(bytes));
        assert_eq!(at(1, 2, -1), value(&[0, 0xff, 0xff]));
        assert_eq!(at(0, 1, 127), value(&[0x7f, 0, 0]));
        assert_eq!(at(0, 3, -128), value(&[0x80, 0x80, 0x80]));
        assert_eq!(at(1, 1, 65), value(&[0, 65, 0]));
        assert_eq!(at(2, 0, 5), value(&[0, 0, 0]));
        assert_eq!(at(0, 0, -128), value(&[0, 0, 0]));
        let refused = BuiltinResult::Unsupported(UnsupportedHookReason::NotImplemented);
        for (index, count, v) in [
            (0, -1, 0),   // t460, a negative count
            (2, 2, 0),    // t179, the run leaves dest past the length
            (3, 1, 0),    // t179, the run starts at the length
            (-1, 2, 0),   // t447, a negative start whose end is a valid index
            (-3, 1, 0),   // t179, a run wholly below 0
            (0, 1, 128),  // t450, above 127
            (0, 1, 255),  // t450: a byte's unsigned value is no `v` of the range
            (0, 1, -129), // t450, below -128
            (0, 0, 200),  // t478 at a v outside the range
            (3, 0, 0),    // t459, a count of 0 at the length
            (-1, 0, 0),   // t459, a count of 0 below 0
        ] {
            assert_eq!(at(index, count, v), refused, "{index} {count} {v}");
        }
        // A count no position reaches is refused, not wrapped.
        assert_eq!(
            evaluate(
                "BYTES.memset",
                &[
                    dest.clone(),
                    integer(1),
                    int_term(BigInt::from(u64::MAX) * 4),
                    integer(0),
                ],
            )
            .unwrap(),
            refused
        );
        assert_eq!(
            evaluate(
                "BYTES.memset",
                &[bytes_term(&[]), integer(0), integer(0), integer(0)],
            )
            .unwrap(),
            refused
        );
    }

    /// `Bytes2Hex` writes each byte as two digits, the more significant first, in order
    /// (kk:t477-bytes2hex-letter-case; control c308's `bh(i2b(2, 4660, BE))` is `"1234"`), and
    /// leaves a value holding a letter digit unevaluated, its case named by no sentence.
    #[test]
    fn bytes2hex_writes_two_digits_per_byte_and_leaves_a_letter_digit_open() {
        let hex = |bytes: &[u8]| evaluate("BYTES.bytes2hex", &[bytes_term(bytes)]).unwrap();
        assert_eq!(
            hex(&[0x12, 0x34]),
            BuiltinResult::Value(string_term("1234"))
        );
        assert_eq!(hex(&[]), BuiltinResult::Value(string_term("")));
        assert_eq!(
            hex(&[0x00, 0x09, 0x90, 0x99]),
            BuiltinResult::Value(string_term("00099099"))
        );
        for letter in [[0xab], [0x0a], [0xa0], [0x1f], [0xf0]] {
            assert!(
                matches!(
                    hex(&letter),
                    BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                        defined_at_defined_arguments: true,
                        at_a_silence: false,
                        point: None,
                        ..
                    })
                ),
                "{letter:?}"
            );
        }
    }

    fn mint_sort(width: u32) -> Sort {
        Sort::application(
            k_rust_kore::names::MINT_SORT,
            vec![Sort::simple(format!("Sort{width}"))],
        )
    }

    /// The element of `MInt{width}` whose unsigned value is `residue`.
    fn word(width: u32, residue: impl Into<BigUint>) -> Term {
        Term::mint_of_residue(mint_sort(width), &residue.into())
    }

    /// The `Bytes` of `length` zero bytes.
    fn zeros(length: usize) -> Term {
        bytes_term(&vec![0; length])
    }

    /// `lengthBytes` at a sort that names no width (`MInt{SortFoo}`) asks the declaration's
    /// existence bases (`super::super::existence_basis`), as `MINT` and `LIST.sizeMInt` there
    /// do: where the one value rests on `functional{}()` alone
    /// (kk:t397-functional-attribute-alone), a strict run not granted `functional-axiom` stops
    /// at t397's point and asks nothing of kk:t468-rand-uuid-results, whose point is reached only
    /// under t397's other readings. Contrasts: declared a function and not total, the run stops
    /// at t468's point (the cause alone differs); at `MInt{Sort8}` the length 3 is a value,
    /// resting on kk:t800-mint-kore-width's `by-name`, where the run stops (the width alone
    /// differs). Re-pinned (cause: a8's one-existence-helper ruling, 2026-12-02): the dispatch
    /// read the totality as a plain boolean, so a strict run resting on `functional{}()` alone
    /// went on to t468's point and stopped there. At `MInt{Sort8}` the value `by-name` names is
    /// the answer whatever the declaration, so the run asks nothing of t397 there: the first
    /// point its scope stops at is mint-kore-width's too (a8, 2026-12-03: open exactly what the
    /// answer rests on).
    #[test]
    fn length_mint_at_no_width_stops_at_the_point_its_existence_rests_on() {
        use crate::builtin::{Application, BuiltinError, Totality};
        use crate::open_point::{OpenPoint, ReadingMode, ReadingScope};
        use crate::stop::Unwind;
        let stopped_at = |width: &str, total: Totality| {
            let sort = Sort::application(k_rust_kore::names::MINT_SORT, vec![Sort::simple(width)]);
            let arguments = [bytes_term(b"abc")];
            let scope = ReadingScope::enter(ReadingMode::Strict);
            let result = {
                let _application = Application::enter(total, &arguments);
                super::evaluate("BYTES.lengthMInt", &arguments, Some(&sort), total)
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
        let arguments = [bytes_term(b"abc")];
        let (result, readings) =
            crate::builtin::open_point_scopes::in_mode(ReadingMode::Default, || {
                let _application = Application::enter(rests, &arguments);
                super::evaluate("BYTES.lengthMInt", &arguments, Some(&sort), rests)
            })
            .expect("a default-mode run takes by-name");
        assert!(matches!(result, BuiltinResult::Value(_)), "{result:?}");
        assert_eq!(readings, vec![crate::builtin::mint::BY_NAME]);
    }

    /// At arguments whose top bit is 0, each `MInt` variant is its Int operation at the
    /// arguments' one integer value, through the same code, with the same open points: in a
    /// default-mode run both give the same result and record the same readings, none of
    /// bytes-mint-argument-signedness (`replaceAtBytes(abc, 2, Z)` is replaceat-end-bound's
    /// point under both). `getMInt` and `lengthMInt` give the `MInt` of the Int variant's value.
    #[test]
    fn mint_variants_at_low_bit_arguments_are_their_int_operations() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::ReadingMode;
        let abc = || bytes_term(b"abc");
        for width in [8, 64] {
            let m = |value: u32| word(width, value);
            let n = |value: i64| integer(value);
            let same: Vec<(&str, Vec<Term>, &str, Vec<Term>)> = vec![
                (
                    "BYTES.getMInt",
                    vec![abc(), m(3)],
                    "BYTES.get",
                    vec![abc(), n(3)],
                ),
                (
                    "BYTES.updateMInt",
                    vec![abc(), m(1), m(90)],
                    "BYTES.update",
                    vec![abc(), n(1), n(90)],
                ),
                (
                    "BYTES.updateMInt",
                    vec![abc(), m(3), m(90)],
                    "BYTES.update",
                    vec![abc(), n(3), n(90)],
                ),
                (
                    "BYTES.substrMInt",
                    vec![abc(), m(0), m(2)],
                    "BYTES.substr",
                    vec![abc(), n(0), n(2)],
                ),
                (
                    "BYTES.substrMInt",
                    vec![abc(), m(2), m(1)],
                    "BYTES.substr",
                    vec![abc(), n(2), n(1)],
                ),
                (
                    "BYTES.substrMInt",
                    vec![abc(), m(3), m(3)],
                    "BYTES.substr",
                    vec![abc(), n(3), n(3)],
                ),
                (
                    "BYTES.replaceAtMInt",
                    vec![abc(), m(1), bytes_term(b"Z")],
                    "BYTES.replaceAt",
                    vec![abc(), n(1), bytes_term(b"Z")],
                ),
                (
                    "BYTES.replaceAtMInt",
                    vec![abc(), m(2), bytes_term(b"Z")],
                    "BYTES.replaceAt",
                    vec![abc(), n(2), bytes_term(b"Z")],
                ),
                (
                    "BYTES.replaceAtMInt",
                    vec![abc(), m(3), bytes_term(b"Z")],
                    "BYTES.replaceAt",
                    vec![abc(), n(3), bytes_term(b"Z")],
                ),
                (
                    "BYTES.padLeftMInt",
                    vec![bytes_term(b"ab"), m(4), m(90)],
                    "BYTES.padLeft",
                    vec![bytes_term(b"ab"), n(4), n(90)],
                ),
                (
                    "BYTES.padRightMInt",
                    vec![bytes_term(b"ab"), m(4), m(90)],
                    "BYTES.padRight",
                    vec![bytes_term(b"ab"), n(4), n(90)],
                ),
                (
                    "BYTES.padLeftMInt",
                    vec![bytes_term(b"ab"), m(1), m(90)],
                    "BYTES.padLeft",
                    vec![bytes_term(b"ab"), n(1), n(90)],
                ),
            ];
            for (mint_hook, mint_arguments, int_hook, int_arguments) in same {
                let int = in_mode(ReadingMode::Default, || evaluate(int_hook, &int_arguments));
                assert_eq!(
                    in_mode(ReadingMode::Default, || evaluate(
                        mint_hook,
                        &mint_arguments
                    )),
                    int,
                    "{mint_hook} at width {width}"
                );
            }
            assert_eq!(
                in_mode(ReadingMode::Default, || evaluate(
                    "BYTES.getMInt",
                    &[abc(), m(1)]
                )),
                Ok((BuiltinResult::Value(m(98)), vec![]))
            );
            // The width is the result sort's, which no literal reaches: the value rests on
            // mint-kore-width's `by-name`, recorded.
            assert_eq!(
                in_mode(ReadingMode::Default, || super::evaluate(
                    "BYTES.lengthMInt",
                    &[abc()],
                    Some(&mint_sort(width)),
                    crate::builtin::Totality::Stated(true)
                )),
                Ok((
                    BuiltinResult::Value(m(3)),
                    vec![crate::builtin::mint::BY_NAME]
                ))
            );
        }
    }

    /// kk:t538-bytes-mint-signedness at width 64: `H`, the machine integer whose top bit alone is
    /// set, is `2^63` unsigned and `-2^63` signed. `b"abc"[H]` has no value under both, the
    /// index past the end and below 0 (kk:t177-bytes-valid-index), so the answer rests on no
    /// reading: it is the Int operation's at `2^63`, no value, in every mode and with no scope,
    /// recording nothing. `b"abc"[H <- 90p64]` and `substrBytes(b"abc", H, 2p64)` likewise.
    #[test]
    fn a_top_bit_mint_index_off_range_under_both_readings_reads_nothing() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::ReadingMode;
        let top = BigUint::from(1_u8) << 63_u32;
        let h = word(64, top.clone());
        let at_unsigned = evaluate(
            "BYTES.get",
            &[bytes_term(b"abc"), int_term(BigInt::from(top))],
        )
        .unwrap();
        assert_eq!(at_unsigned, BuiltinResult::Bottom(Undefinedness::Stated));
        for (hook, arguments) in [
            ("BYTES.getMInt", vec![bytes_term(b"abc"), h.clone()]),
            (
                "BYTES.updateMInt",
                vec![bytes_term(b"abc"), h.clone(), word(64, 90_u32)],
            ),
            (
                "BYTES.substrMInt",
                vec![bytes_term(b"abc"), h.clone(), word(64, 2_u32)],
            ),
        ] {
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                assert_eq!(
                    in_mode(mode, || evaluate(hook, &arguments)),
                    Ok((at_unsigned.clone(), vec![])),
                    "{hook} {mode:?}"
                );
            }
            assert_eq!(
                evaluate(hook, &arguments),
                Ok(at_unsigned.clone()),
                "{hook}"
            );
        }
    }

    /// The pads at `H = 2^63` under `unsigned`: a length above the length 2 of `b"ab"`. With the
    /// pad byte 256 there is no value under either reading (the byte is outside `[0..255]`), so
    /// nothing is read. With the byte 0, `unsigned` gives a value of `2^63` bytes, which exists
    /// and the backend does not build (the refusal of the Int pad at the same integers), and
    /// `signed` a negative length, no value. The refusal is no answer, so it rests on no
    /// reading: a default-mode run records nothing and a strict run does not stop (ruling a8).
    /// Moved: a default-mode run recorded `unsigned` and a strict run stopped before the pad
    /// refused.
    #[test]
    fn the_pads_at_a_top_bit_length_are_the_int_pads_at_its_unsigned_value() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{ParameterReading, ReadingMode};
        let top = BigUint::from(1_u8) << 63_u32;
        for (mint_hook, int_hook) in [
            ("BYTES.padLeftMInt", "BYTES.padLeft"),
            ("BYTES.padRightMInt", "BYTES.padRight"),
        ] {
            let mint = |value: u32| [bytes_term(b"ab"), word(64, top.clone()), word(64, value)];
            let int = |value: i64| {
                [
                    bytes_term(b"ab"),
                    int_term(BigInt::from(top.clone())),
                    integer(value),
                ]
            };
            // The byte 256 is outside `[0..255]` and the length `-2^63` negative: no value under
            // both readings, so nothing is read.
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                assert_eq!(
                    in_mode(mode, || evaluate(mint_hook, &mint(256))),
                    Ok((BuiltinResult::Bottom(Undefinedness::Stated), vec![])),
                    "{mint_hook} {mode:?}"
                );
            }
            let refused = evaluate(int_hook, &int(0)).unwrap();
            assert!(
                matches!(
                    refused,
                    BuiltinResult::Unsupported(UnsupportedHookReason::ResultTooLarge { .. })
                ),
                "{int_hook}: {refused:?}"
            );
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                let (result, readings) = in_mode(mode, || evaluate(mint_hook, &mint(0)))
                    .unwrap_or_else(|point| panic!("{mint_hook} {mode:?} stopped at {point:?}"));
                assert!(
                    matches!(
                        result,
                        BuiltinResult::Unsupported(UnsupportedHookReason::ResultTooLarge { .. })
                    ),
                    "{mint_hook} {mode:?}: {result:?}"
                );
                assert_eq!(
                    readings,
                    Vec::<ParameterReading>::new(),
                    "{mint_hook} {mode:?}"
                );
            }
        }
    }

    /// Under the named reading `kk:t538-bytes-mint-signedness#signed` a run takes `signed`, in
    /// either mode: `B200[150p8]` is the byte at -106, which `getMInt` states no value of, where
    /// the registry's default `unsigned` gives the byte at 150; the run records `signed`.
    #[test]
    fn a_named_signed_reading_reads_a_top_bit_index_as_negative() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{NamedReadings, ParameterReading, ReadingMode, ReadingScope};
        let point = OpenPoint::BYTES_MINT_ARGUMENT_SIGNEDNESS;
        let arguments = [zeros(200), word(8, 150_u32)];
        let named = NamedReadings::from_ids(&["kk:t538-bytes-mint-signedness#signed"]).unwrap();
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let _run = ReadingScope::enter_named(mode, named.clone());
            let (result, readings) = in_mode(mode, || evaluate("BYTES.getMInt", &arguments))
                .unwrap_or_else(|point| panic!("{mode:?} stopped at {point}"));
            assert!(
                matches!(result, BuiltinResult::Bottom(_)),
                "{mode:?}: {result:?}"
            );
            assert_eq!(readings, [ParameterReading::of(point, SIGNED)], "{mode:?}");
        }
    }

    /// At width 8 (kk:t538-bytes-mint-signedness (6), `B200` the 200 zero bytes): `B200[150p8]`
    /// is the byte at 150, `0p8`, under `unsigned` and none under `signed` (-106); the same for
    /// the update, the substrings and the replacement at 150; `B256[200p8]` is the byte at 200
    /// under `unsigned` (-56 under `signed`). A strict run stops at each, and a default-mode run
    /// records `unsigned`. `B200[255p8]` has no value under either (255 past the end, -1 below
    /// 0), and `replaceAtBytes(abc, 200p8, x)` neither (the end 201 past the length, -55 below 0), so
    /// nothing is read there, in either mode. At width 4 a byte above 15 is the value of no
    /// element, so `getMInt` is left unevaluated there; `lengthMInt` of 300 bytes at width 8
    /// likewise, defined where the symbol is declared `total`.
    #[test]
    fn mint_arguments_at_width_8_are_read_by_the_point() {
        use crate::builtin::open_point_scopes::{assert_reads, in_mode};
        use crate::open_point::{ParameterReading, ReadingMode};
        let point = OpenPoint::BYTES_MINT_ARGUMENT_SIGNEDNESS;
        let m = |value: u32| word(8, value);
        let mut updated = vec![0; 200];
        updated[150] = 9;
        let mut replaced = vec![0; 200];
        replaced[150..152].copy_from_slice(b"ab");
        let cases = [
            (
                "BYTES.getMInt",
                vec![zeros(200), m(150)],
                BuiltinResult::Value(m(0)),
            ),
            (
                "BYTES.getMInt",
                vec![zeros(256), m(200)],
                BuiltinResult::Value(m(0)),
            ),
            (
                "BYTES.updateMInt",
                vec![zeros(200), m(150), m(9)],
                BuiltinResult::Value(bytes_term(&updated)),
            ),
            (
                "BYTES.updateMInt",
                vec![bytes_term(b"abc"), m(1), m(200)],
                BuiltinResult::Value(bytes_term(&[b'a', 200, b'c'])),
            ),
            (
                "BYTES.substrMInt",
                vec![zeros(200), m(0), m(150)],
                BuiltinResult::Value(zeros(150)),
            ),
            (
                "BYTES.substrMInt",
                vec![zeros(200), m(150), m(180)],
                BuiltinResult::Value(zeros(30)),
            ),
            (
                "BYTES.replaceAtMInt",
                vec![zeros(200), m(150), bytes_term(b"ab")],
                BuiltinResult::Value(bytes_term(&replaced)),
            ),
        ];
        for (hook, arguments, unsigned) in cases {
            assert_reads(point, UNSIGNED, &unsigned, || evaluate(hook, &arguments));
        }
        // A pad at integers inside its domain is also at bytes-pad-added-length
        // (kk:t181-pad-at-least): a strict run stops at the signedness, the first point the
        // application meets, and a default-mode run records `fewest` beside `unsigned`.
        let mut left = vec![0; 198];
        left.extend_from_slice(b"ab");
        for (arguments, unsigned) in [
            (
                vec![bytes_term(b"ab"), m(4), m(200)],
                bytes_term(&[200, 200, b'a', b'b']),
            ),
            (vec![bytes_term(b"ab"), m(200), m(0)], bytes_term(&left)),
        ] {
            let pad = || evaluate("BYTES.padLeftMInt", &arguments);
            assert_eq!(in_mode(ReadingMode::Strict, pad), Err(point), "strict");
            assert_eq!(
                in_mode(ReadingMode::Default, pad),
                Ok((
                    BuiltinResult::Value(unsigned),
                    vec![ParameterReading::of(point, UNSIGNED), super::FEWEST,]
                )),
                "default"
            );
        }
        for (hook, arguments) in [
            ("BYTES.getMInt", vec![zeros(200), m(255)]),
            (
                "BYTES.replaceAtMInt",
                vec![bytes_term(b"abc"), m(200), bytes_term(b"x")],
            ),
        ] {
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                assert_eq!(
                    in_mode(mode, || evaluate(hook, &arguments)),
                    Ok((BuiltinResult::Bottom(Undefinedness::Stated), vec![])),
                    "{hook} {mode:?}"
                );
            }
        }
        assert!(matches!(
            in_mode(ReadingMode::Default, || evaluate(
                "BYTES.getMInt",
                &[bytes_term(&[200]), word(4, 0_u32)]
            )),
            Ok((
                BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                    point: None,
                    ..
                }),
                readings
            )) if readings.is_empty()
        ));
        assert!(matches!(
            super::evaluate(
                "BYTES.lengthMInt",
                &[zeros(300)],
                Some(&mint_sort(8)),
                crate::builtin::Totality::Stated(true)
            ),
            Ok(BuiltinResult::Unsupported(
                UnsupportedHookReason::Unspecified {
                    defined_at_defined_arguments: true,
                    at_a_silence: false,
                    point: None,
                    ..
                }
            ))
        ));
    }

    #[test]
    fn converts_text_in_every_pinned_unicode_encoding() {
        for encoding in ["UTF-8", "UTF-16LE", "UTF-16BE", "UTF-32LE", "UTF-32BE"] {
            let encoded = evaluate(
                "BYTES.encodeBytes",
                &[string_term(encoding), string_term("A🦀")],
            )
            .unwrap();
            let BuiltinResult::Value(encoded) = encoded else {
                panic!("encoding should evaluate")
            };
            assert_eq!(
                evaluate("BYTES.decodeBytes", &[string_term(encoding), encoded]),
                Ok(BuiltinResult::Value(string_term("A🦀")))
            );
        }
    }

    /// At a name none of the five listed, `encodeBytes` and `decodeBytes` have no value, whatever
    /// the second argument (kk:t540-bytes-encoding-unlisted-name, settled), in every reading:
    /// the no value is stated, and asked of no declaration.
    #[test]
    fn an_unlisted_encoding_name_has_no_value() {
        for totality in [
            crate::builtin::Totality::Stated(false),
            crate::builtin::Totality::Stated(true),
        ] {
            for encoding in ["UTF-16", "UTF-32", "utf-8", "UTF8", "Latin-1", ""] {
                for (hook, argument) in [
                    ("BYTES.encodeBytes", string_term("A")),
                    ("BYTES.decodeBytes", bytes_term(&[0x41])),
                    ("BYTES.decodeBytes", bytes_term(&[])),
                ] {
                    assert_eq!(
                        super::evaluate(hook, &[string_term(encoding), argument], None, totality),
                        Ok(BuiltinResult::Bottom(Undefinedness::Stated)),
                        "{hook}({encoding:?}, ..)"
                    );
                }
            }
        }
    }

    #[test]
    fn byte_operations_preserve_octets_and_bottom() {
        let bytes = bytes_term(&[0x00, 0x7f, 0xff]);

        assert_eq!(
            get(&[bytes.clone(), integer(2)]),
            Ok(BuiltinResult::Value(integer(255)))
        );
        assert_eq!(
            update(&[bytes.clone(), integer(1), integer(0x80)]),
            Ok(BuiltinResult::Value(bytes_term(&[0x00, 0x80, 0xff])))
        );
        assert_eq!(
            substring(&[bytes.clone(), integer(1), integer(3)]),
            Ok(BuiltinResult::Value(bytes_term(&[0x7f, 0xff])))
        );
        assert_eq!(
            get(&[bytes, integer(3)]),
            Ok(BuiltinResult::Bottom(Undefinedness::Stated))
        );
    }

    /// An index the hook cannot read may be valid on some instances and invalid on others, so
    /// the application is not decided; a concrete index outside the value is `\bottom`.
    #[test]
    fn symbolic_indices_leave_the_application_undecided() {
        let bytes = bytes_term(b"abc");
        let index = Term::variable(Variable::new("I", Sort::builtin(BuiltinSort::Int)));
        let cases = [
            ("BYTES.get", vec![bytes.clone(), index.clone()]),
            (
                "BYTES.update",
                vec![bytes.clone(), index.clone(), integer(0)],
            ),
            (
                "BYTES.substr",
                vec![bytes.clone(), index.clone(), integer(2)],
            ),
            (
                "BYTES.substr",
                vec![bytes.clone(), integer(0), index.clone()],
            ),
            (
                "BYTES.replaceAt",
                vec![bytes.clone(), index, bytes_term(b"x")],
            ),
        ];
        for (hook, arguments) in cases {
            assert_eq!(
                evaluate(hook, &arguments),
                Ok(BuiltinResult::NotApplicable),
                "{hook}"
            );
        }
        assert_eq!(
            evaluate("BYTES.get", &[bytes.clone(), integer(-1)]),
            Ok(BuiltinResult::Bottom(Undefinedness::Stated))
        );
        assert_eq!(
            evaluate("BYTES.substr", &[bytes, integer(2), integer(1)]),
            Ok(BuiltinResult::Bottom(Undefinedness::Stated))
        );
    }

    /// `#False` if `value` is not in `[0..255]` (update and padding) or if the padding length
    /// is negative.
    #[test]
    fn byte_values_outside_a_byte_and_negative_padding_lengths_are_bottom() {
        let bytes = bytes_term(b"ab");
        for value in [-1, 256] {
            assert_eq!(
                update(&[bytes.clone(), integer(0), integer(value)]),
                Ok(BuiltinResult::Bottom(Undefinedness::Stated))
            );
            for left in [false, true] {
                assert_eq!(
                    pad(&[bytes.clone(), integer(4), integer(value)], left),
                    Ok(BuiltinResult::Bottom(Undefinedness::Stated))
                );
            }
        }
        for left in [false, true] {
            assert_eq!(
                pad(&[bytes.clone(), integer(-1), integer(0)], left),
                Ok(BuiltinResult::Bottom(Undefinedness::Stated))
            );
            assert_eq!(
                pad(&[bytes.clone(), integer(1), integer(0)], left),
                Ok(BuiltinResult::Value(bytes.clone()))
            );
        }
        assert_eq!(
            pad(&[bytes.clone(), integer(3), integer(255)], true),
            Ok(BuiltinResult::Value(bytes_term(b"\xffab")))
        );
    }

    /// `replaceAtBytes(abc, INDEX, SRC)` by region (`Replacement`), each pin moved from AM-7's
    /// reading where the region is now ruled otherwise:
    /// - short of the end from a nonnegative index: the replaced `Bytes`;
    /// - at `N >= 1`, an end past the length or below 0, or a negative index whose end is the
    ///   length: no value, stated (`(-1, xxxx)` was `Undescribed`; kk:t178-replaceat-end-bound);
    /// - at a nonnegative index whose end is the length: the open point replaceat-end-bound
    ///   ([`replace_at_up_to_the_end_is_the_point_replaceat_end_bound`]); `(0, xyz)`, `(1, xy)`
    ///   and `(3, "")` were AM-7's value;
    /// - at `N >= 1`, a negative index whose end is an index: the open point
    ///   bytes-negative-start (`(-1, xx)`, `(-2, xx)` were `Undescribed`);
    /// - at `N = 0`, an index below 0 or past the length: the open point
    ///   replaceat-empty-off-range (`(4, "")`, `(100, "")` and `(-1, "")` were stated).
    ///
    /// Moved: the last two regions were refused as unsupported (`ArgumentOutOfRange`) while
    /// their entries had no registry row, then stopped in both modes while their parameters were
    /// undecided. KCore decided them (DECIDE4): at bytes-negative-start a default-mode run takes
    /// `no-value`, records it, and gives no value, while a strict run stops. At
    /// replaceat-empty-off-range, then decided `rest`, a default-mode run took `rest`, recorded
    /// it, and left the application unevaluated, its definedness unknown, while a strict run
    /// stopped (moved: it
    /// stopped in default mode too, taking no reading, after DECIDE4 first landed; rest:
    /// recorded). Outside a scope either application is left unevaluated, its definedness
    /// unknown. Moved: at replaceat-empty-off-range a default-mode run took `rest` and left the
    /// application unevaluated; it took krust's pick `letter` and gave `\bottom`, undescribed
    /// (cause: the owner's ruling, relayed by a8 2026-11-28, that krust picks its own value at a
    /// `rest` row in default mode). Moved again: KCore decided the row `description` (rel44a,
    /// a8's value change of 2026-11-29), so a default-mode run takes `description`, records it,
    /// and gives `abc`, an empty `SRC` replacing no position.
    #[test]
    fn replace_at_answers_by_region() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{DESCRIPTION, NO_VALUE, OpenPoint, ParameterReading, ReadingMode};
        let replace = |index: i64, source: &[u8]| {
            replace_at(&[bytes_term(b"abc"), integer(index), bytes_term(source)])
        };
        let stated = || Some(BuiltinResult::Bottom(Undefinedness::Stated));
        let value = |bytes: &[u8]| Some(BuiltinResult::Value(bytes_term(bytes)));
        let negative_start = || Err((OpenPoint::BYTES_NEGATIVE_START, NO_VALUE));
        let empty_off_range = || Err((OpenPoint::REPLACEAT_EMPTY_OFF_RANGE, DESCRIPTION));
        type Expected = Result<Option<BuiltinResult>, (OpenPoint, &'static str)>;
        let cases: [(i64, &[u8], Expected); 14] = [
            (1, b"", Ok(value(b"abc"))),
            (0, b"", Ok(value(b"abc"))),
            (0, b"xy", Ok(value(b"xyc"))),
            (2, b"xyz", Ok(stated())),
            (3, b"x", Ok(stated())),
            (-4, b"xx", Ok(stated())),
            (-1, b"xxxx", Ok(stated())),
            (-1, b"xxxxx", Ok(stated())),
            (-1, b"xx", negative_start()),
            (-2, b"xx", negative_start()),
            (-3, b"x", Ok(stated())),
            (4, b"", empty_off_range()),
            (100, b"", empty_off_range()),
            (-1, b"", empty_off_range()),
        ];
        for (index, source, expected) in cases {
            let case = format!("replaceAtBytes(abc, {index}, {source:?})");
            match expected {
                Ok(result) => assert_eq!(replace(index, source).ok(), result, "{case}"),
                Err((point, reading)) => {
                    assert_eq!(
                        in_mode(ReadingMode::Strict, || replace(index, source)),
                        Err(point),
                        "{case} strict"
                    );
                    let Ok((result, readings)) =
                        in_mode(ReadingMode::Default, || replace(index, source))
                    else {
                        panic!("{case} default: stopped");
                    };
                    assert_eq!(
                        readings,
                        [ParameterReading::of(point, reading)],
                        "{case} default"
                    );
                    let given = if reading == NO_VALUE {
                        BuiltinResult::Bottom(Undefinedness::Stated)
                    } else {
                        BuiltinResult::Value(bytes_term(b"abc"))
                    };
                    assert_eq!(result, given, "{case} default");
                    // Withheld, the application names the point it is left at, which keeps it
                    // off the run's unsupported hooks (`path_facts::note_unevaluated_hook`).
                    assert!(
                        matches!(
                            replace(index, source),
                            Ok(BuiltinResult::Unsupported(
                                UnsupportedHookReason::Unspecified {
                                    defined: false,
                                    point: Some(at),
                                    ..
                                }
                            )) if at == point
                        ),
                        "{case}"
                    );
                }
            }
        }
    }

    /// kk:t178-replaceat-end-bound: `replaceAtBytes(DEST, INDEX, SRC)` at `0 <= INDEX` with
    /// `INDEX + N` the length of `DEST` is the open point replaceat-end-bound: a strict run stops
    /// there, and a default-mode run takes `description`, records it, and gives `DEST` with its
    /// last `N` bytes replaced (`DEST` itself at `N = 0`, `INDEX = L`). Outside a run's scope the
    /// application is withheld.
    #[test]
    fn replace_at_up_to_the_end_is_the_point_replaceat_end_bound() {
        use crate::builtin::open_point_scopes::assert_reads;
        use crate::open_point::{DESCRIPTION, OpenPoint};
        for (index, source, replaced) in [
            (0, &b"xyz"[..], &b"xyz"[..]),
            (1, b"xy", b"axy"),
            (2, b"x", b"abx"),
            (3, b"", b"abc"),
        ] {
            let arguments = [bytes_term(b"abc"), integer(index), bytes_term(source)];
            assert_reads(
                OpenPoint::REPLACEAT_END_BOUND,
                DESCRIPTION,
                &BuiltinResult::Value(bytes_term(replaced)),
                || replace_at(&arguments),
            );
            assert!(
                matches!(
                    replace_at(&arguments),
                    Ok(BuiltinResult::Unsupported(
                        UnsupportedHookReason::Unspecified { defined: false, .. }
                    ))
                ),
                "replaceAtBytes(abc, {index}, {source:?})"
            );
        }
    }

    /// The allowance the hooks run under in these tests, so that whether a result is refused does
    /// not depend on the host: 16 GiB, a cap of 8 GiB on a `Bytes` result.
    static ALLOWANCE: Allowance = Allowance::given(16 << 30);

    fn pad(arguments: &[Term], left: bool) -> HookResult<BuiltinResult> {
        pad_under(arguments, left, &ALLOWANCE)
    }

    /// `super::pad` under `allowance` in a default-mode run, which takes bytes-pad-added-length's
    /// `fewest` (kk:t181-pad-at-least) inside the pad's domain and gives its padding.
    fn pad_under(
        arguments: &[Term],
        left: bool,
        allowance: &Allowance,
    ) -> HookResult<BuiltinResult> {
        let _run = crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
        super::pad(arguments, left, allowance)
    }

    /// `padLeftBytes(ab, 2, 0)` and `padRightBytes(ab, 4, 0)`: the readings of
    /// bytes-pad-added-length (kk:t181-pad-at-least) part on how many bytes the padding adds,
    /// at an input that already has the length too (`at-least` admits a longer padding there).
    /// A strict run stops at the point; a default-mode run takes `fewest`, records it, and gives
    /// `ab` and `ab\0\0`. At a value outside a byte the text states `#False` under every
    /// reading: no row is read in either mode.
    #[test]
    fn a_pad_inside_its_domain_records_fewest() {
        use crate::builtin::open_point_scopes::{assert_reads, in_mode};
        use crate::open_point::ReadingMode;
        let point = OpenPoint::BYTES_PAD_ADDED_LENGTH;
        let bytes = bytes_term(b"ab");
        assert_reads(
            point,
            "fewest",
            &BuiltinResult::Value(bytes.clone()),
            || super::pad(&[bytes.clone(), integer(2), integer(0)], true, &ALLOWANCE),
        );
        assert_reads(
            point,
            "fewest",
            &BuiltinResult::Value(bytes_term(b"ab\0\0")),
            || super::pad(&[bytes.clone(), integer(4), integer(0)], false, &ALLOWANCE),
        );
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            assert_eq!(
                in_mode(mode, || super::pad(
                    &[bytes.clone(), integer(4), integer(256)],
                    true,
                    &ALLOWANCE
                )),
                Ok((BuiltinResult::Bottom(Undefinedness::Stated), vec![])),
                "{mode:?}"
            );
        }
    }

    fn int_to_bytes(arguments: &[Term]) -> HookResult<BuiltinResult> {
        super::int_to_bytes(arguments, &ALLOWANCE)
    }

    fn refused(result: HookResult<BuiltinResult>) -> bool {
        matches!(
            result,
            Ok(BuiltinResult::Unsupported(
                UnsupportedHookReason::ResultTooLarge { .. }
            ))
        )
    }

    /// The refusal names the cap, the allowance it is a share of, where that allowance comes from,
    /// and the factor.
    #[test]
    fn allocation_lengths_above_usize_are_unsupported() {
        let large_length = BigInt::from(1_u8) << usize::BITS;
        let length = int_term(large_length.clone());
        let expected = BuiltinResult::Unsupported(UnsupportedHookReason::ResultTooLarge {
            detail: format!(
                "a Bytes result of length a {}-bit integer is longer than its cap of 8589934592 \
                 bytes (8 GiB): half of the 16 GiB this process may use (given by the caller), \
                 since one application holds 2 bytes per byte of its result",
                large_length.bits()
            ),
        });

        assert_eq!(
            pad(&[bytes_term(b"abc"), length.clone(), integer(0)], false),
            Ok(expected.clone())
        );
        assert_eq!(
            pad(&[bytes_term(b"abc"), length.clone(), integer(0)], true),
            Ok(expected.clone())
        );
        assert_eq!(
            int_to_bytes(&[
                length,
                integer(0),
                constructor("LbllittleEndianBytes", "SortEndianness"),
            ]),
            Ok(expected)
        );
    }

    /// A length an argument's value sets is computed exactly when the application fits the
    /// allowance, [`BYTES_RESULT_PEAK_FACTOR`] bytes per byte of result, and refused beyond it
    /// before anything is allocated, whatever the size of the arguments: a value already at the
    /// cap is not padded past it. Under an allowance of 1 MiB the cap is 512 KiB, which the hooks
    /// build; under the tests' 16 GiB, 8 GiB is admitted (decided without allocating here).
    #[test]
    fn bytes_lengths_are_capped_by_the_allowance() {
        let small = Allowance::given(1 << 20);
        let cap = 1_u64 << 19;
        let little = constructor("LbllittleEndianBytes", "SortEndianness");
        let at_cap = vec![7; usize::try_from(cap).unwrap()];
        for left in [false, true] {
            assert!(
                pad_under(
                    &[bytes_term(b""), int_term(cap.into()), integer(7)],
                    left,
                    &small
                ) == Ok(BuiltinResult::Value(bytes_term(&at_cap))),
                "pad (left: {left}) to the cap"
            );
            for length in [BigInt::from(cap + 1), BigInt::from(1_u64 << 40)] {
                assert!(
                    refused(super::pad(
                        &[bytes_term(b"abc"), int_term(length.clone()), integer(1)],
                        left,
                        &small
                    )),
                    "pad (left: {left}) to {length}"
                );
            }
            assert!(
                refused(super::pad(
                    &[bytes_term(&at_cap), int_term((cap + 1).into()), integer(1)],
                    left,
                    &small
                )),
                "pad (left: {left}) a value at the cap past it"
            );
        }
        assert!(
            super::int_to_bytes(&[int_term(cap.into()), integer(-1), little.clone()], &small)
                == Ok(BuiltinResult::Value(bytes_term(&vec![
                    0xff;
                    usize::try_from(cap)
                        .unwrap()
                ]))),
            "Int2Bytes to the cap"
        );
        assert!(refused(super::int_to_bytes(
            &[int_term((cap + 1).into()), integer(-1), little],
            &small
        )));
        assert_eq!(
            pad(&[bytes_term(b"abc"), integer(5), integer(1)], true),
            Ok(BuiltinResult::Value(bytes_term(b"\x01\x01abc")))
        );
        let cap = bytes_result_cap(&ALLOWANCE);
        assert_eq!(cap.bytes(), 8 << 30);
        assert_eq!(
            bounded_length("BYTES.padRight", &BigInt::from(8_u64 << 30), &cap),
            Ok(8 << 30)
        );
        assert!(bounded_length("BYTES.padRight", &(BigInt::from(8_u64 << 30) + 1), &cap).is_err());
    }

    /// Of the allowance, only its bytes decide whether one application refuses: a `padRightBytes`
    /// and an `Int2Bytes` application whose result fits an allowance of `L` bytes give the same
    /// term under `L` and `2 * L` and are refused under `L / 4`; and two allowances with equal
    /// bytes and different sources compute the same result and refuse with details that differ
    /// only in the named limit. This is a property of one application, the premise of the
    /// equal-bytes rule for runs (docs/compatibility.md, "Determinism and concurrency",
    /// "Execute"); it says nothing about a run under more bytes, where a refusal dropped with an
    /// undone attempt can have decided the result.
    #[test]
    fn only_the_allowances_bytes_decide_a_refusal() {
        const L: u64 = 64 << 10;
        // A result of half of `L`, the cap at the peak factor of 2.
        let length = L / BYTES_RESULT_PEAK_FACTOR;
        let little = constructor("LbllittleEndianBytes", "SortEndianness");
        let pad_right = |allowance: &Allowance| {
            pad_under(
                &[bytes_term(b"abc"), int_term(length.into()), integer(7)],
                false,
                allowance,
            )
        };
        let int2bytes = |allowance: &Allowance| {
            super::int_to_bytes(
                &[int_term(length.into()), integer(-2), little.clone()],
                allowance,
            )
        };
        for hook in [&pad_right as &dyn Fn(&Allowance) -> _, &int2bytes] {
            let at_l = hook(&Allowance::given(L));
            assert!(matches!(at_l, Ok(BuiltinResult::Value(_))), "{at_l:?}");
            assert!(hook(&Allowance::given(2 * L)) == at_l);
            assert!(refused(hook(&Allowance::given(L / 4))));

            let cgroup = AllowanceSource::CgroupMemoryMax {
                cgroup: "/user.slice/run-1.scope".to_owned(),
            };
            let physical = AllowanceSource::PhysicalMemory;
            assert!(
                hook(&Allowance::with_source(L, cgroup.clone())) == at_l
                    && hook(&Allowance::with_source(L, physical.clone())) == at_l
            );
            let detail = |source: &AllowanceSource| {
                let Ok(BuiltinResult::Unsupported(UnsupportedHookReason::ResultTooLarge {
                    detail,
                })) = hook(&Allowance::with_source(L / 4, source.clone()))
                else {
                    panic!("refused under a quarter of the allowance");
                };
                detail.replace(&source.to_string(), "<limit>")
            };
            assert_eq!(detail(&cgroup), detail(&physical));
            assert_ne!(
                Allowance::with_source(L, cgroup.clone()),
                Allowance::with_source(L, physical),
                "equality compares the source too, so a host compares bytes()"
            );
        }
    }

    /// Padding to a length the input already reaches yields the input, which the run already
    /// holds, so it is computed whatever the cap: under an allowance of 1 MiB (a cap of 512 KiB),
    /// a 600 KiB value padded to 1 byte or to 550 KiB is that value, on either side.
    #[test]
    fn padding_to_a_length_the_input_reaches_is_not_capped() {
        let small = Allowance::given(1 << 20);
        let input = bytes_term(&vec![7; 600 << 10]);
        for left in [false, true] {
            for length in [1_u64, 550 << 10, 600 << 10] {
                assert!(
                    pad_under(
                        &[input.clone(), int_term(length.into()), integer(1)],
                        left,
                        &small
                    ) == Ok(BuiltinResult::Value(input.clone())),
                    "pad (left: {left}) to {length}"
                );
            }
            assert!(
                refused(super::pad(
                    &[
                        input.clone(),
                        int_term(((600 << 10) + 1).into()),
                        integer(1)
                    ],
                    left,
                    &small
                )),
                "pad (left: {left}) past the input and the cap"
            );
        }
    }

    /// On a 32-bit target, whose largest allocation is 2^31 - 1 bytes and whose whole memory is at
    /// most 4 GiB, a `Bytes` result is at most a sixteenth of that allocation, 128 MiB, whatever
    /// the allowance: half the address space would let a length past `isize::MAX` reach the
    /// allocator, which panics, and a longer value could not be rendered (see
    /// `bytes_results_on_a_32_bit_target_can_be_rendered`). The refusal says so. On a 64-bit
    /// target the allowance binds first.
    #[test]
    fn bytes_lengths_are_bounded_by_what_the_target_can_allocate() {
        let thirty_two = super::super::target_bytes_result_len(u64::from(i32::MAX.unsigned_abs()));
        let address_space = Allowance::given(1 << 32);
        let cap = bytes_result_cap_on(&address_space, thirty_two);
        assert_eq!(cap.bytes(), 1 << 27);
        assert_eq!(
            cap.reason(),
            "a sixteenth of the largest allocation on this target, so that the result can be \
             rendered"
        );
        assert_eq!(
            bytes_result_cap_on(&Allowance::given(1 << 20), thirty_two).bytes(),
            1 << 19
        );
        let sixty_four = super::super::target_bytes_result_len(i64::MAX.unsigned_abs());
        assert_eq!(bytes_result_cap_on(&ALLOWANCE, sixty_four).bytes(), 8 << 30);
        assert_eq!(
            bytes_result_cap_on(&Allowance::given(u64::MAX), sixty_four).bytes(),
            1 << 59
        );
    }

    /// A `Bytes` result admitted on a 32-bit target can be written out there: KORE text spends at
    /// most four bytes on a byte (`\xhh`) and KORE JSON at most six (`\u00hh`), so the JSON of
    /// the longest admitted value is one allocation below `isize::MAX`, and the about sixteen
    /// bytes per byte that a library response holds at its peak stay within half of the address
    /// space, whatever the allowance there (at most the 4 GiB address space).
    #[test]
    fn bytes_results_on_a_32_bit_target_can_be_rendered() {
        use k_rust_kore::kore::{
            ast::{KoreString, Pattern, Sort as KoreSort},
            json, string,
        };
        let sort = KoreSort::Application {
            name: "SortBytes".into(),
            arguments: Vec::new(),
        };
        let json_length = |value: Vec<u8>| {
            json::to_string(&Pattern::DomainValue {
                sort: sort.clone(),
                value: KoreString::from(value),
            })
            .unwrap()
            .len()
        };
        let empty = json_length(Vec::new());
        for byte in 0..=u8::MAX {
            assert!(string::quote(&KoreString::from(vec![byte])).len() <= 2 + 4);
            assert!(json_length(vec![byte]) <= empty + 6, "{byte:#04x}");
        }
        let largest = u64::from(i32::MAX.unsigned_abs());
        let target = super::super::target_bytes_result_len(largest);
        for allowance in [0, 3, 1 << 20, 1 << 30, 1 << 32] {
            let length = bytes_result_cap_on(&Allowance::given(allowance), target).bytes();
            assert!(6 * length + 2 <= largest, "{allowance}: {length}");
            assert!(16 * length <= largest + 1, "{allowance}: {length}");
        }
    }

    /// The most memory one application holds, per byte of its result, is
    /// [`BYTES_RESULT_PEAK_FACTOR`]: measured with the test allocator at two result lengths, the
    /// peak grows by exactly that many bytes per byte of result, for each hook, each side of
    /// padding and padded inputs empty, one byte long, a quarter, half and all but one byte as
    /// long as the result. The difference between the two lengths leaves out the few bytes an
    /// application holds whatever its length.
    #[test]
    fn bytes_hooks_hold_twice_their_result() {
        use crate::peak_memory::peak_during;
        let (shorter, longer) = (1_u64 << 24, 1_u64 << 25);
        let growth = |name: &str, peak: &dyn Fn(u64) -> u64| {
            let growth = peak(longer) - peak(shorter);
            let lengths = longer - shorter;
            assert!(
                growth <= BYTES_RESULT_PEAK_FACTOR * lengths
                    && growth > (BYTES_RESULT_PEAK_FACTOR - 1) * lengths,
                "{name}: the peak grew by {growth} bytes over {lengths} bytes of result"
            );
        };
        let input = |length: u64| vec![7; usize::try_from(length).unwrap()];
        for left in [false, true] {
            for (shape, input_length) in [
                ("empty", &(|_| 0_u64) as &dyn Fn(u64) -> u64),
                ("one byte", &|_| 1),
                ("a quarter as long", &|length| length / 4),
                ("half as long", &|length| length / 2),
                ("one byte shorter", &|length| length - 1),
            ] {
                growth(&format!("pad (left: {left}), input {shape}"), &|length| {
                    let arguments = [
                        bytes_term(&input(input_length(length))),
                        int_term(length.into()),
                        integer(1),
                    ];
                    let (result, peak) = peak_during(|| pad(&arguments, left));
                    assert!(matches!(result, Ok(BuiltinResult::Value(_))));
                    peak
                });
            }
        }
        for endianness in ["LbllittleEndianBytes", "LblbigEndianBytes"] {
            growth(&format!("Int2Bytes, {endianness}"), &|length| {
                let arguments = [
                    int_term(length.into()),
                    integer(-1),
                    constructor(endianness, "SortEndianness"),
                ];
                let (result, peak) = peak_during(|| int_to_bytes(&arguments));
                assert!(matches!(result, Ok(BuiltinResult::Value(_))));
                peak
            });
        }
    }

    #[test]
    fn integer_conversions_match_twos_complement_and_endianness() {
        let little = constructor("LbllittleEndianBytes", "SortEndianness");
        let big = constructor("LblbigEndianBytes", "SortEndianness");
        let signed = constructor("LblsignedBytes", "SortSignedness");
        let unsigned = constructor("LblunsignedBytes", "SortSignedness");

        assert_eq!(
            int_to_bytes(&[integer(2), integer(0x1234), little.clone()]),
            Ok(BuiltinResult::Value(bytes_term(&[0x34, 0x12])))
        );
        assert_eq!(
            int_to_bytes(&[integer(2), integer(-2), big.clone()]),
            Ok(BuiltinResult::Value(bytes_term(&[0xff, 0xfe])))
        );
        // Sign extension, truncation to the low bytes, and an empty result.
        assert_eq!(
            int_to_bytes(&[integer(4), integer(-2), little.clone()]),
            Ok(BuiltinResult::Value(bytes_term(&[0xfe, 0xff, 0xff, 0xff])))
        );
        assert_eq!(
            int_to_bytes(&[integer(3), integer(255), big.clone()]),
            Ok(BuiltinResult::Value(bytes_term(&[0, 0, 0xff])))
        );
        assert_eq!(
            int_to_bytes(&[integer(1), integer(0x1234), little.clone()]),
            Ok(BuiltinResult::Value(bytes_term(&[0x34])))
        );
        assert_eq!(
            int_to_bytes(&[integer(1), integer(-129), little.clone()]),
            Ok(BuiltinResult::Value(bytes_term(&[0x7f])))
        );
        assert_eq!(
            int_to_bytes(&[integer(0), integer(-1), big.clone()]),
            Ok(BuiltinResult::Value(bytes_term(&[])))
        );
        assert_eq!(
            bytes_to_int(&[bytes_term(&[0xff, 0xfe]), big.clone(), signed]),
            Ok(BuiltinResult::Value(integer(-2)))
        );
        assert_eq!(
            bytes_to_int(&[bytes_term(&[0xff, 0xfe]), big, unsigned]),
            Ok(BuiltinResult::Value(integer(65_534)))
        );
    }

    /// kk:t445-bytes2int-empty: `Bytes2Int(.Bytes, E, S)`, in either byte order and signedness, is
    /// the open point bytes-to-int-empty: a strict run stops there, and a default-mode run takes
    /// `zero`, records it, and gives 0. Outside a run's scope the application is withheld.
    #[test]
    fn bytes_to_int_of_no_byte_is_the_point_bytes_to_int_empty() {
        use crate::builtin::open_point_scopes::assert_reads;
        use crate::open_point::{OpenPoint, ZERO};
        let orders = ["LbllittleEndianBytes", "LblbigEndianBytes"];
        let signednesses = ["LblsignedBytes", "LblunsignedBytes"];
        for order in orders {
            for signedness in signednesses {
                let arguments = [
                    bytes_term(&[]),
                    constructor(order, "SortEndianness"),
                    constructor(signedness, "SortSignedness"),
                ];
                assert_reads(
                    OpenPoint::BYTES_TO_INT_EMPTY,
                    ZERO,
                    &BuiltinResult::Value(integer(0)),
                    || bytes_to_int(&arguments),
                );
                assert!(
                    matches!(
                        bytes_to_int(&arguments),
                        Ok(BuiltinResult::Unsupported(
                            UnsupportedHookReason::Unspecified { .. }
                        ))
                    ),
                    "{order} {signedness}"
                );
            }
        }
    }

    /// `Bytes2Int(.Bytes, E, S)` left unevaluated in work outside a run's scope (withheld): at a
    /// symbol
    /// declared `total`, as domains.md declares `Bytes2Int`, the application is defined, since
    /// the declaration states a value in every model ("Bytes2Int is total, so in each
    /// interpretation Bytes2Int(.Bytes, E, S) is some integer",
    /// t445-bytes2int-empty/entry.toml:77). The contrast: without the declaration its
    /// definedness is unknown. Moved: a `total` application left so was `defined: false`.
    #[test]
    fn bytes_to_int_of_no_byte_left_unevaluated_is_defined_where_declared_total() {
        use crate::builtin::Application;
        let arguments = [
            bytes_term(&[]),
            constructor("LbllittleEndianBytes", "SortEndianness"),
            constructor("LblunsignedBytes", "SortSignedness"),
        ];
        let left_unevaluated = |defined: bool| {
            matches!(
                bytes_to_int(&arguments),
                Ok(BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                    defined: left_defined,
                    ..
                })) if left_defined == defined
            )
        };
        for total in [true, false] {
            let _application = Application::enter(total, &arguments);
            assert!(left_unevaluated(total), "withheld, total {total}");
        }
    }

    /// kk:t461-bytes-string-char-map, settled: `Bytes2String` of every `Bytes`, and `String2Bytes`
    /// of every string of code points at most 255, the empty ones and those below 128 included,
    /// are the values the text states (latin1), each byte the code point of its value and each
    /// code point the byte of its value. A stated value is no open point, so a run of either mode
    /// gives it, records no reading and does not stop, and work outside a run's scope gives it
    /// too.
    #[test]
    fn the_byte_string_conversions_are_latin1() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::ReadingMode;
        for (bytes, text) in [
            (&b""[..], ""),
            (b"a", "a"),
            (&[0xc3, 0xa9], "\u{c3}\u{a9}"),
            (&[0xff], "\u{ff}"),
            (&[b'a', 0xe9, 0xff], "aé\u{ff}"),
        ] {
            let (bytes, text) = ([bytes_term(bytes)], [string_term(text)]);
            for (result, expected) in [
                (bytes_to_string(&bytes), &text[0]),
                (string_to_bytes(&text), &bytes[0]),
            ] {
                assert_eq!(
                    result,
                    Ok(BuiltinResult::Value(expected.clone())),
                    "{text:?}"
                );
            }
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                assert_eq!(
                    in_mode(mode, || bytes_to_string(&bytes)),
                    Ok((BuiltinResult::Value(text[0].clone()), Vec::new())),
                    "Bytes2String {mode:?}"
                );
                assert_eq!(
                    in_mode(mode, || string_to_bytes(&text)),
                    Ok((BuiltinResult::Value(bytes[0].clone()), Vec::new())),
                    "String2Bytes({text:?}) {mode:?}"
                );
            }
        }
    }

    /// A string with a code point above 255 has no byte sequence `latin1` names: `String2Bytes`
    /// of it is one `Bytes` no sentence names (kk:t461-bytes-string-char-map (3)), and `rest`
    /// names none either, so the residual holds under every reading. It is left unevaluated in
    /// every mode, taking no reading, and its cause cites t461 (3). Moved: the cause was the
    /// pending row string-to-bytes-wide-char, dropped since t461 (3) decides the point; the
    /// behaviour is the same (the test was `string_to_bytes_above_255_is_unspecified`).
    #[test]
    fn string_to_bytes_above_255_is_an_unnamed_bytes_in_every_reading() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::ReadingMode;
        for text in ["\u{100}", "a🦀"] {
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                assert!(
                    matches!(
                        in_mode(mode, || string_to_bytes(&[string_term(text)])),
                        Ok((
                            BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                                point: None,
                                ref detail,
                                ..
                            }),
                            ref readings
                        )) if readings.is_empty()
                            && detail.contains("kk:t461-bytes-string-char-map (3)")
                    ),
                    "String2Bytes({text:?}) {mode:?}"
                );
            }
        }
        // A payload that is not UTF-8 is no `String` value.
        assert_eq!(
            string_to_bytes(&[Term::raw_domain_value(
                Sort::builtin(BuiltinSort::String),
                vec![b'a', 0xe9, 0xff]
            )]),
            Ok(BuiltinResult::NotApplicable)
        );
        for text in ["\u{100}", "a🦀"] {
            assert!(
                matches!(
                    string_to_bytes(&[string_term(text)]),
                    Ok(BuiltinResult::Unsupported(
                        UnsupportedHookReason::Unspecified { .. }
                    ))
                ),
                "String2Bytes({text:?})"
            );
        }
    }

    /// No `Bytes` value has a negative length, so `Int2Bytes` with one has no value the
    /// definition gives; a zero length is the empty `Bytes`.
    #[test]
    fn int_to_bytes_with_a_negative_length_is_unspecified() {
        let little = constructor("LbllittleEndianBytes", "SortEndianness");
        assert_eq!(
            int_to_bytes(&[integer(0), integer(5), little.clone()]),
            Ok(BuiltinResult::Value(bytes_term(&[])))
        );
        for length in [-1, -8] {
            assert!(
                matches!(
                    int_to_bytes(&[integer(length), integer(5), little.clone()]),
                    Ok(BuiltinResult::Unsupported(
                        UnsupportedHookReason::Unspecified { .. }
                    ))
                ),
                "Int2Bytes({length}, 5, LE)"
            );
        }
    }

    /// An ill-formed sequence of whole code units is kk:t541-decodebytes-ill-formed's point at
    /// this partial declaration too: outside a run's reading scope the application is left
    /// unevaluated at the point, taking no reading. A trailing partial code unit is outside the
    /// domain the named encodings state (kk:t542-decodebytes-partial-code-unit, settled): no
    /// value in every model, read by no row. (Moved: both were the scoped `\bottom`,
    /// `Undefinedness::Undescribed`, cause DECPART; the partial unit was then the row
    /// decodebytes-partial-code-unit's point until Q55 (a2) settled it.)
    #[test]
    fn rejects_invalid_unicode_sequences() {
        assert!(
            matches!(
                decode_bytes(&[string_term("UTF-8"), bytes_term(&[0xff])]),
                Ok(BuiltinResult::Unsupported(
                    UnsupportedHookReason::Unspecified { point: Some(at), .. }
                )) if at == OpenPoint::DECODEBYTES_ILL_FORMED_INPUT
            ),
            "UTF-8"
        );
        for (encoding, bytes) in [
            ("UTF-16LE", &[0x00][..]),
            ("UTF-16BE", &[0x00, 0x41, 0x00][..]),
            ("UTF-32LE", &[0x41, 0x00, 0x00, 0x00, 0x41][..]),
        ] {
            assert!(
                matches!(
                    decode_bytes(&[string_term(encoding), bytes_term(bytes)]),
                    Ok(BuiltinResult::Bottom(Undefinedness::Stated))
                ),
                "{encoding}"
            );
        }
    }

    /// A definition whose byte strings are the sort `SortB`, hooked `BYTES.Bytes`, and whose
    /// Strings are `SortS`, with no sort named `SortBytes` or `SortString`.
    const RENAMED_BYTES: &str = r#"[]
module MAIN
  hooked-sort SortB{} [hook{}("BYTES.Bytes"), hasDomainValues{}()]
  hooked-sort SortS{} [hook{}("STRING.String"), hasDomainValues{}()]
  hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
  hooked-symbol length{}(SortB{}) : SortInt{} [function{}(), total{}(), hook{}("BYTES.length")]
  hooked-symbol concat{}(SortB{}, SortB{}) : SortB{} [function{}(), total{}(), hook{}("BYTES.concat")]
  hooked-symbol substr{}(SortB{}, SortInt{}, SortInt{}) : SortB{} [function{}(), hook{}("BYTES.substr")]
  hooked-symbol update{}(SortB{}, SortInt{}, SortInt{}) : SortB{} [function{}(), hook{}("BYTES.update")]
  hooked-symbol get{}(SortB{}, SortInt{}) : SortInt{} [function{}(), hook{}("BYTES.get")]
  hooked-symbol token2string{}(SortB{}) : SortS{} [function{}(), total{}(), hook{}("STRING.token2string")]
endmodule []"#;

    /// kk:t405-hook-attribute D: a sort hooked `BYTES.Bytes` is the byte strings whatever it is
    /// named. A literal of `SortB` writes one code point per byte, its payload the UTF-8 of those
    /// code points (`LiteralEncoding::of_domain_value`), so `\dv{SortB{}}("\xff")` is the one
    /// byte 0xff and `"\xc3\xa9"` the two bytes 0xc3 0xa9. The hooks read those bytes, and a
    /// result placed at `SortB` is the term that writes the same bytes, so it equals the literal
    /// of them and is printed and read back as itself. Before the readers keyed on the hook each
    /// `BYTES` application here was left unevaluated (not applicable), and a result built at
    /// `SortBytes` kept its one-byte-per-code-point payload at `SortB`, equal to no literal.
    #[test]
    fn bytes_hooks_read_and_write_a_bytes_sort_of_another_name() {
        use crate::evaluation::EvaluationMode;
        use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

        let syntax = parse_definition(RENAMED_BYTES).expect("the definition parses");
        let definition = crate::definition::BackendDefinition::internalize(&syntax, "MAIN")
            .expect("the definition loads");
        let term = |pattern: &str| {
            definition
                .internalize_term(&parse_pattern(pattern).expect("the pattern parses"), &[])
                .unwrap_or_else(|error| panic!("{pattern}: {error}"))
        };
        // The argument is the literal's body as KORE writes it, escapes included.
        let b = |body: &str| term(&format!(r#"\dv{{SortB{{}}}}("{body}")"#));
        let int = |value: i64| term(&format!(r#"\dv{{SortInt{{}}}}("{value}")"#));
        let evaluate =
            |hook: &str, arguments: Vec<Term>, result: &str| match super::super::evaluate_declared(
                hook,
                &arguments,
                &Sort::simple(result),
                !matches!(hook, "BYTES.substr" | "BYTES.update" | "BYTES.get"),
                &definition,
                EvaluationMode::Execution,
                None,
            ) {
                Ok(Ok(BuiltinResult::Value(value))) => value,
                Ok(Ok(other)) => panic!("{hook}: {other:?}"),
                Ok(Err(failure)) => panic!("{hook}: {failure:?}"),
                Err(stop) => panic!("{hook}: stopped: {stop:?}"),
            };

        // A code point up to U+00FF is one byte, at a sort of another name as at `SortBytes`.
        assert_eq!(
            evaluate("BYTES.length", vec![b(r"\xff")], "SortInt"),
            int(1)
        );
        assert_eq!(
            evaluate("BYTES.length", vec![b(r"\xc3\xa9")], "SortInt"),
            int(2)
        );
        // A result is the literal of its bytes.
        let joined = evaluate("BYTES.concat", vec![b(r"\xc3"), b(r"\xa9")], "SortB");
        assert_eq!(joined, b(r"\xc3\xa9"));
        assert_eq!(
            evaluate(
                "BYTES.substr",
                vec![b(r"a\xc3\xa9\xff"), int(2), int(4)],
                "SortB"
            ),
            b(r"\xa9\xff")
        );
        assert_eq!(
            evaluate("BYTES.update", vec![b(r"a\xc3"), int(0), int(255)], "SortB"),
            b(r"\xff\xc3")
        );
        assert_eq!(
            evaluate("BYTES.get", vec![b(r"\xc3\xa9"), int(1)], "SortInt"),
            int(0xa9)
        );
        // Moved: `token2string` of a `SortB` literal gave the String of its code points; a sort
        // with a hook is outside kk:t527-token2string (4), so the declared-total application
        // is the one value no sentence names, left unevaluated and defined.
        assert!(
            matches!(
                super::super::evaluate_declared(
                    "STRING.token2string",
                    &[b(r"\xc3\xa9")],
                    &Sort::simple("SortS"),
                    true,
                    &definition,
                    EvaluationMode::Execution,
                    None,
                ),
                Ok(Ok(BuiltinResult::Unsupported(
                    UnsupportedHookReason::Unspecified {
                        defined: true,
                        point: None,
                        ..
                    }
                )))
            ),
            "token2string at a sort hooked BYTES.Bytes"
        );
        // Not declared total, it is withheld the same way in both modes: no value, no reading
        // recorded and no stop (no entry or registry row reads it), its definedness unknown,
        // where the declared-total one above is defined (the one difference, the declaration).
        for mode in [
            crate::open_point::ReadingMode::Default,
            crate::open_point::ReadingMode::Strict,
        ] {
            let scope = crate::open_point::ReadingScope::enter(mode);
            let result = super::super::evaluate_declared(
                "STRING.token2string",
                &[b(r"\xc3\xa9")],
                &Sort::simple("SortS"),
                false,
                &definition,
                EvaluationMode::Execution,
                None,
            );
            assert!(
                matches!(
                    result,
                    Ok(Ok(BuiltinResult::Unsupported(
                        UnsupportedHookReason::Unspecified {
                            defined: false,
                            defined_at_defined_arguments: false,
                            point: None,
                            ..
                        }
                    )))
                ),
                "token2string at a sort hooked BYTES.Bytes, not total, {mode:?}: {result:?}"
            );
            assert_eq!(scope.readings(), [], "{mode:?}");
        }
        // The two bytes 0xc3 0xa9 are emitted and read back as those two bytes.
        let printed = k_rust_kore::kore::printer::Printer::compact()
            .print_pattern(&crate::externalize::term(&joined));
        let reread = term(&printed);
        assert_eq!(reread, joined, "{printed}");
        assert_eq!(evaluate("BYTES.length", vec![reread], "SortInt"), int(2));
    }
}
