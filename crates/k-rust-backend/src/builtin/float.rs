//! Portable IEEE binary32/binary64 implementations of K's `FLOAT` hooks.

use num_bigint::BigInt;
use num_traits::{FromPrimitive, Signed, ToPrimitive, Zero};

use std::cmp::Ordering;

use k_rust_domain::float::{
    FloatFormat, FloatTextRefusal, FloatValue, Rounding, above_range_sign, canonical_f32,
    canonical_f64, canonical_float_text, is_float_syntax, largest_finite, least_positive,
    parse_f32, parse_f64, read_float_value, round_to_format, split_token,
    transcendental::{self, Transcendental},
};
use k_rust_kore::names::BuiltinSort;

use super::{
    BuiltinError, BuiltinResult, HookResult, UnsupportedHookReason, bool_term, expect_arity,
    int_term, read_int,
};
use crate::{
    choice_sampling,
    open_point::OpenPoint,
    term::{DomainKind, Sort, Term, TermKind},
};

mod generic;
mod root;

#[derive(Clone, Copy, Debug)]
enum KFloat {
    Binary32(f32),
    Binary64(f64),
}

/// A Float argument as the evaluator reads it.
#[derive(Clone, Debug)]
enum Operand<'a> {
    /// A binary32 or binary64 value.
    Computed(KFloat),
    /// A value of another format whose fields are both at least 2, held exactly, beside the
    /// token's body in FLOAT-SYNTAX. The backend computes its exact operations (`absFloat`,
    /// `--Float`, the comparisons, the conversions, `minFloat`, `maxFloat` and the integral
    /// roundings) and `+Float`, `-Float`, `*Float` and `/Float` at one format
    /// ([`generic_binary`]); `rootFloat` is refused under the ticket
    /// `krust-float-arbitrary-format-arithmetic` ([`arbitrary_format_arithmetic`]).
    Generic { body: &'a str, value: FloatValue },
    /// A value the backend does not read: of a format with a field of 1, or whose text is beyond
    /// `MAX_FLOAT_CANONICAL_BITS`. The token's body in FLOAT-SYNTAX (a sign and a magnitude, or
    /// `NaN`) and its format. `oversized` tells the two apart: a text beyond the bound is a value
    /// the build declines to read for its size, so a hook that needs its magnitude stops at a
    /// resource bound ([`beyond_bound`]); a format with a field of 1 is not read at any size.
    Uncomputed {
        body: &'a str,
        format: FloatFormat,
        oversized: bool,
    },
}

/// The operand of `maxFloat` or `minFloat` (`hook`) at which no sentence states the value, where
/// both are data the evaluator reads (of any format, two included): a NaN ([`nan_operand`]),
/// else an infinity. The sentences name the larger and the smaller of two values
/// (domains.md:1590-1591). A NaN is no number (1541) and compares unequal to every value
/// (1636-1638), so they have no referent there. An infinite operand, the tokens `Infinity` and
/// `-Infinity` included, is left unruled by kk:t523-float-max-min (5), whose (2) reads the
/// maximum of finite floats by their real values, and by kk:t814-float-max-min-zero (7) and
/// kk:t821-float-max-min-formats (7); no entry of the catalogue states a value there, and the
/// `smt-hook`s `fp.min` and `fp.max` state none (t523 (4); kk:t140-float-ieee-references (6)),
/// so IEEE 754's value is no text's. At one format kk:t846-float-max-min-special-operands's rows
/// read both, by the caller: a NaN is float-max-min-nan-operand ([`max_min_nan_operand`]), an
/// infinity and no NaN float-max-min-infinite-operand ([`max_min_at_an_infinity`]). No decided
/// row reads the rest, operands of two formats. The hooks are described
/// (domains.md:1590-1591), so this is a silence of their sentences, not kk:t468-rand-uuid-results's
/// point (which is that of a hook described nowhere): withheld, nothing read or recorded
/// ([`super::withheld_at_a_silence`]; KCore's ruling 2026-12-04), at two formats,
/// kk:t145-float-arith-two-formats not naming these hooks (a8's ruling (3), 2026-12-02). One
/// term twice at one format (`maxFloat(Infinity, Infinity)`) is t846's infinite-operand: t523
/// (2)'s one datum twice is said of finite floats, and t846 (5) says it of the ends. `None`
/// elsewhere, and at an arity other than 2, which [`binary`] answers.
fn max_min_unruled<'a>(hook: &str, arguments: &'a [Term]) -> HookResult<Option<&'a Term>> {
    let [left, right] = arguments else {
        return Ok(None);
    };
    let (Some(left_value), Some(right_value)) = (read_float(hook, left)?, read_float(hook, right)?)
    else {
        return Ok(None);
    };
    if matches!(left_value, Operand::Uncomputed { .. })
        || matches!(right_value, Operand::Uncomputed { .. })
    {
        return Ok(None);
    }
    let infinite = |operand: &Operand<'_>| match operand {
        Operand::Computed(value) => value.infinite(),
        Operand::Generic { value, .. } => value.infinite(),
        Operand::Uncomputed { .. } => false,
    };
    Ok(if nan_operand(&left_value) {
        Some(left)
    } else if nan_operand(&right_value) {
        Some(right)
    } else if infinite(&left_value) {
        Some(left)
    } else if infinite(&right_value) {
        Some(right)
    } else {
        None
    })
}

/// Whether `operand` is a NaN the evaluator reads (of binary32, binary64 or another format whose
/// fields are both at least 2). A NaN literal of a format with a field of 1 is not read here:
/// whether that literal names an element is kk:t141-float-thin-formats's question, and such an
/// operand stays the unsupported-hook outcome naming its format.
fn nan_operand(operand: &Operand<'_>) -> bool {
    match operand {
        Operand::Computed(value) => value.is_nan(),
        Operand::Generic { value, .. } => value.is_nan(),
        Operand::Uncomputed { .. } => false,
    }
}

/// Whether `term` is a NaN datum the evaluator reads ([`nan_operand`]).
fn nan_datum(term: &Term) -> bool {
    matches!(read_float("", term), Ok(Some(operand)) if nan_operand(&operand))
}

/// "Some NaN of F": an application left unevaluated where the reading its point takes states
/// that it is a NaN of its operands' format F and names no datum (`super::Stated::Unnamed`):
/// `absFloat` and `--Float` of a NaN under abs-nan and neg-nan ("a NaN of binary64 ... which
/// NaN datum is not said", kk:t143-float-special-operands; `--Float` with
/// nan-sign-after-negation's one reading `rest`), `%Float` at a point of
/// kk:t809-float-rem-special-operands under a `nan` reading ("a NaN of the operands' format"),
/// and `+Float`, `-Float`, `*Float`, `/Float` and `^Float` with a NaN operand under
/// kk:t837-float-arith-nan-operand's `nan-propagates` (`unit-power-one` off `^Float`'s unit
/// pairs): "a NaN of the operands' format ... Which NaN datum is not said"; and `/Float` at a
/// zero divisor where its case's reading of float-zero-divisor gives a NaN (`0.0 /Float 0.0`
/// under `nan-and-negative-zero`, kk:t143-float-special-operands: "a zero divisor ... give[s]
/// NaN", no datum named; t143 reads the sign of `--Float (0.0 /Float 0.0)` as unstated too); and
/// `rootFloat` at a NaN and N >= 1 under kk:t844-float-root-special-operands's `nan-propagates`
/// ("a NaN of the operand's format ... Which NaN datum is not said"); and `+Float`, `-Float`,
/// `*Float` and `/Float` at two infinities with no limit or a zero times an infinity under
/// kk:t849-float-arith-infinite-operand's `indeterminate-nan` ("Which NaN datum the result is
/// stays open"), read beside its premise float-infinity-token-order. At operands of two
/// formats such a one-format NaN is, under kk:t145-float-arith-two-formats's `some-value`, a NaN
/// of a format the text does not name ([`some_nan_at_two_formats`]): a NaN still, F unnamed.
/// The term stays the application; the facts the reading states are kept beside it: it is a NaN
/// (so `isNaN` of it is true, and every comparison with it false, as with any NaN,
/// kk:t144-float-comparisons (2), (3)), of format F (`evident_format`). Its sign and payload stay
/// unnamed, so `signFloat` of it is not answered. Those facts hold only under the readings taken
/// at the application's point, so a step that uses them reads `readings` at `point`
/// (`super::at_open_points`): a default-mode run records them, work in no scope withholds.
struct SomeNan {
    point: OpenPoint,
    readings: Vec<(OpenPoint, Option<&'static str>)>,
}

/// The [`SomeNan`] `term` is, if any: an application of `absFloat`, `--Float`, `%Float` or a hook
/// of [`NAN_OPERAND_HOOKS`] at a NaN point of data the evaluator reads, where the reading the
/// point's choice takes
/// ([`crate::open_point::chosen_reading`]) states a NaN of the operands' format. `None` for every
/// other term, a NaN datum included (a literal names its datum).
fn some_nan(term: &Term) -> HookResult<Option<SomeNan>> {
    use crate::open_point::{ABS_NAN, NEG_NAN, REST, chosen_reading};
    let TermKind::Application {
        symbol, arguments, ..
    } = term.kind()
    else {
        return Ok(None);
    };
    let Some(hook) = symbol.attributes.hook.as_deref() else {
        return Ok(None);
    };
    match (hook, arguments.as_slice()) {
        ("FLOAT.abs" | "FLOAT.neg", [operand]) => {
            if !read_float(hook, operand)?.is_some_and(|operand| nan_operand(&operand)) {
                return Ok(None);
            }
            let (point, stated) = if hook == "FLOAT.abs" {
                (OpenPoint::FLOAT_ABS_NAN, ABS_NAN)
            } else {
                (OpenPoint::FLOAT_NEG_NAN, NEG_NAN)
            };
            let reading = chosen_reading(point, false);
            if reading != Some(stated) {
                return Ok(None);
            }
            let mut readings = vec![(point, reading)];
            if hook == "FLOAT.neg" {
                // Which NaN it is: the one reading `rest` names none (`negation_or_absolute_value_of`).
                let negated_point = OpenPoint::FLOAT_NAN_SIGN_AFTER_NEGATION;
                let negated = chosen_reading(negated_point, false);
                if negated != Some(REST) {
                    return Ok(None);
                }
                readings.push((negated_point, negated));
            }
            Ok(Some(SomeNan { point, readings }))
        }
        (_, [_, _]) if NAN_OPERAND_HOOKS.contains(&hook) => {
            let Some((left, right)) = read_operands(hook, arguments)? else {
                return Ok(None);
            };
            if left.format() != right.format() {
                return Ok(some_nan_at_two_formats(hook, arguments, &left, &right));
            }
            let (Some(left), Some(right)) = (left.exact(), right.exact()) else {
                return Ok(None);
            };
            // A zero divisor where the reading its case takes gives a NaN, which datum not
            // named (`0.0 /Float 0.0` under `nan-and-negative-zero`; [`binary_at_point`]).
            if let Some((point, pick)) = binary_point(hook, &left, &right)
                && point == OpenPoint::FLOAT_ZERO_DIVISOR
            {
                let reading = crate::open_point::per_case_reading(point, pick);
                let nan = reading
                    .and_then(|reading| point_value(point, reading, &left, &right))
                    .is_some_and(|value| value.not_a_number());
                return Ok(nan.then(|| SomeNan {
                    point,
                    readings: vec![(point, reading)],
                }));
            }
            // Two infinities with no limit, or a zero times an infinity, where the reading its
            // row of kk:t849-float-arith-infinite-operand takes gives a NaN (`indeterminate-nan`),
            // stated under float-infinity-token-order's `ends` ([`binary_at_an_infinity`]).
            if let Some(point) = infinite_operand_point(hook, &left, &right) {
                let reading = chosen_reading(point, false);
                let nan = reading
                    .and_then(|reading| infinite_operand_value(hook, point, reading, &left, &right))
                    .is_some_and(|value| value.not_a_number());
                return Ok(nan.then(|| SomeNan {
                    point,
                    readings: beside_its_premise(point, reading).collect(),
                }));
            }
            if !at_a_nan_operand(hook, &left, &right) {
                return Ok(None);
            }
            let point = OpenPoint::FLOAT_ARITH_NAN_OPERAND;
            let reading = chosen_reading(point, false);
            Ok(reading
                .filter(|reading| nan_operand_names_a_nan(hook, reading, &left, &right))
                .map(|_| SomeNan {
                    point,
                    readings: vec![(point, reading)],
                }))
        }
        ("FLOAT.root", [radicand, degree]) => {
            let at_a_nan = read_float(hook, radicand)?.is_some_and(|operand| nan_operand(&operand));
            if !at_a_nan || !read_int(degree).is_some_and(|degree| degree.is_positive()) {
                return Ok(None);
            }
            Ok(nan_propagates(OpenPoint::FLOAT_ROOT_NAN_OPERAND))
        }
        // kk:t846-float-max-min-special-operands's nan-operand, at one format only, as
        // [`max_min_nan_operand`] guards the evaluator.
        ("FLOAT.min" | "FLOAT.max", [_, _]) => Ok(if max_min_nan_operand(hook, arguments)? {
            nan_propagates(OpenPoint::FLOAT_MAX_MIN_NAN_OPERAND)
        } else {
            None
        }),
        // kk:t847-float-round-special-operands's nan-operand, a NaN of the target format, at
        // positive fields of a format with no field of 1, as [`round`] guards it.
        ("FLOAT.round", [operand, precision, exponent_bits]) => {
            let FormatArguments::Format(format) = read_format(precision, exponent_bits) else {
                return Ok(None);
            };
            let at_a_nan = read_float(hook, operand)?.is_some_and(|operand| nan_operand(&operand));
            Ok(if at_a_nan && !format.has_a_field_of_one() {
                nan_propagates(OpenPoint::FLOAT_ROUND_NAN_OPERAND)
            } else {
                None
            })
        }
        // kk:t848-float-log-tan-asin-acos-special-operands's nan-operand, at a NaN of binary64
        // only, as [`undescribed_unary`] guards it.
        (_, [operand]) if LOG_TAN_ASIN_ACOS.contains(&hook) => {
            Ok(if binary64_nan(read_float(hook, operand)?.as_ref()) {
                nan_propagates(OpenPoint::FLOAT_TRANSCENDENTAL_NAN_OPERAND)
            } else {
                None
            })
        }
        ("FLOAT.rem", [_, _]) => {
            let Some((left, right)) = read_operands(hook, arguments)? else {
                return Ok(None);
            };
            if left.format() != right.format() {
                return Ok(some_nan_at_two_formats(hook, arguments, &left, &right));
            }
            let (Some(dividend), Some(divisor)) = (left.exact(), right.exact()) else {
                return Ok(None);
            };
            let Some(point) = remainder_special_point(&dividend, &divisor) else {
                return Ok(None);
            };
            let reading = chosen_reading(point, false);
            let nan = reading
                .and_then(|reading| special_operand_value(reading, &dividend))
                .flatten()
                .is_some_and(|value| value.not_a_number());
            Ok(nan.then(|| SomeNan {
                point,
                readings: beside_its_premise(point, reading).collect(),
            }))
        }
        _ => Ok(None),
    }
}

/// The [`SomeNan`] at a nan-operand `point` whose reading `nan-propagates` states "a NaN of
/// ... Which NaN datum is not said" (rows float-root-nan-operand, float-max-min-nan-operand,
/// float-round-nan-operand, float-transcendental-nan-operand), where the point's choice takes
/// it; `None` under another reading.
fn nan_propagates(point: OpenPoint) -> Option<SomeNan> {
    let reading = crate::open_point::chosen_reading(point, false);
    (reading == Some(crate::open_point::NAN_PROPAGATES)).then(|| SomeNan {
        point,
        readings: vec![(point, reading)],
    })
}

/// Whether `operand`, as read, is a NaN of binary64: the one format
/// kk:t848-float-log-tan-asin-acos-special-operands rules.
fn binary64_nan(operand: Option<&Operand<'_>>) -> bool {
    matches!(operand, Some(Operand::Computed(value @ KFloat::Binary64(_))) if value.is_nan())
}

/// Whether `maxFloat` or `minFloat` (`hook`) over `arguments` is at
/// kk:t846-float-max-min-special-operands's point nan-operand: two operands of one format the
/// evaluator reads, one at least a NaN. At two formats a NaN stays kk:t821-float-max-min-formats
/// (7)'s silence, which no row reads.
fn max_min_nan_operand(hook: &str, arguments: &[Term]) -> HookResult<bool> {
    let Some((left, right)) = read_operands(hook, arguments)? else {
        return Ok(false);
    };
    Ok(left.format() == right.format() && (nan_operand(&left) || nan_operand(&right)))
}

/// The end of the order `operand` is, as read, if it is an infinity of a format the evaluator
/// reads: `Some(true)` at the bottom (`-Infinity`), `Some(false)` at the top.
fn end_of_the_order(operand: &Operand<'_>) -> Option<bool> {
    match operand {
        Operand::Computed(value) if value.infinite() => Some(value.sign_negative()),
        Operand::Generic { value, .. } if value.infinite() => Some(value.sign_negative()),
        _ => None,
    }
}

/// `maxFloat` or `minFloat` (`hook`) over `arguments`, two operands of one format the evaluator
/// reads, no NaN, at least one an infinity (`at`, the first): kk:t846-float-max-min-special-operands's
/// point infinite-operand, row float-max-min-infinite-operand. Its readings are stated under
/// kk:t144-float-comparisons's `ends` ([`OpenPoint::stated_under`]), so the application reads
/// both ([`beside_its_premise`]). `order-extends`, the default, gives the operand higher
/// (`maxFloat`) or lower (`minFloat`) in the order the ends extend: Infinity above every other
/// value of the format, -Infinity below every other, and at one infinity twice that datum (t846
/// (5)); the result is the operand, no rounding and no choice of format. `unnamed-or-none`
/// states nothing. A default-mode run records both rows, a strict run stops at the premise
/// first, work in no scope withholds. `None` where the application is not at that point: two
/// formats (kk:t821-float-max-min-formats (7)'s silence, which no row reads) or a NaN (the
/// nan-operand row, read before).
fn max_min_at_an_infinity(
    hook: &str,
    arguments: &[Term],
    at: &Term,
) -> HookResult<Option<BuiltinResult>> {
    use crate::open_point::ORDER_EXTENDS;
    let Some((left, right)) = read_operands(hook, arguments)? else {
        return Ok(None);
    };
    if left.format() != right.format() || nan_operand(&left) || nan_operand(&right) {
        return Ok(None);
    }
    let (left_end, right_end) = (end_of_the_order(&left), end_of_the_order(&right));
    if left_end.is_none() && right_end.is_none() {
        return Ok(None);
    }
    // The place in the order: the bottom end, a finite value, the top end. Two operands at one
    // place are one infinity twice, one datum.
    let place = |end: Option<bool>| match end {
        Some(true) => Ordering::Less,
        None => Ordering::Equal,
        Some(false) => Ordering::Greater,
    };
    let wanted = if hook == "FLOAT.max" {
        Ordering::Greater
    } else {
        Ordering::Less
    };
    // The operand as written, which names its datum whatever reading a token's value rests on
    // (a zero token's sign, kk:t290-float-literal-neg-zero): the result is that datum.
    let chosen = if place(right_end).cmp(&place(left_end)) == wanted {
        arguments[1].clone()
    } else {
        arguments[0].clone()
    };
    let point = OpenPoint::FLOAT_MAX_MIN_INFINITE_OPERAND;
    let reading = crate::open_point::chosen_reading(point, false);
    let readings: Vec<_> = beside_its_premise(point, reading).collect();
    super::at_open_points(point, &readings, at, || match reading? {
        ORDER_EXTENDS => Some(super::Stated::Answer(BuiltinResult::Value(chosen))),
        _ => None,
    })
    .map(Some)
}

/// `hook` at a NaN operand `at`, the point `point` of a nan-operand row (float-root-nan-operand,
/// float-max-min-nan-operand, float-round-nan-operand, float-transcendental-nan-operand), read
/// as `super::at_open_point` says. `nan-propagates`, each row's decided default, states a NaN
/// of the format the row names and names no datum: the application stays, a NaN
/// ([`some_nan`]), defined; `nan-no-value` gives none; another reading (t846's
/// `number-operand`) is none krust computes. A default-mode run records the reading, a strict
/// run stops, work in no scope withholds.
fn nan_operand_row(point: OpenPoint, at: &Term) -> HookResult<BuiltinResult> {
    use crate::open_point::{NAN_NO_VALUE, NAN_PROPAGATES};
    let reading = crate::open_point::chosen_reading(point, false);
    super::at_open_point(point, &[reading], at, || match reading? {
        NAN_PROPAGATES => Some(super::Stated::Unnamed),
        NAN_NO_VALUE => Some(super::Stated::Answer(BuiltinResult::Bottom(
            super::Undefinedness::Stated,
        ))),
        _ => None,
    })
}

/// The [`SomeNan`] `hook` over `arguments` is, if any, a hook of [`NAN_OPERAND_HOOKS`] or
/// `%Float` whose operands `left` and `right` are of two formats: where row
/// float-arith-mixed-formats takes `some-value` and the same operation at one format gives a NaN
/// at the operands' values under the readings its rows take ([`OneFormatAnswer`]), the two-format
/// answer is that NaN with its format unnamed (kk:t145-float-arith-two-formats's some-value: "the
/// two-format answer is that reading's, its format unnamed where it is a value"), as
/// [`at_two_formats`] answers it. It is a NaN, so `isNaN` of it is true and a comparison with it
/// false; no format is named (`evident_format` gives none at two formats), nor a sign. Its point
/// is float-arith-mixed-formats, whose question comes first, and its readings that row's and the
/// one-format rows', in [`at_two_formats`]'s order. `None` under another reading of the
/// format's row, and where the one-format answer is no NaN, none, or one krust does not compute.
fn some_nan_at_two_formats(
    hook: &str,
    arguments: &[Term],
    left: &Operand<'_>,
    right: &Operand<'_>,
) -> Option<SomeNan> {
    use crate::open_point::{SOME_VALUE, WRITTEN_SIGN, chosen_reading};
    let point = OpenPoint::FLOAT_ARITH_MIXED_FORMATS;
    let reading = chosen_reading(point, false);
    if reading != Some(SOME_VALUE) {
        return None;
    }
    let one = if hook == "FLOAT.rem" {
        remainder_one_format_answer(&[
            (left.exact()?, &arguments[0]),
            (right.exact()?, &arguments[1]),
        ])
    } else {
        one_format_answer(hook, [(left, &arguments[0]), (right, &arguments[1])])
    }?;
    let named = one.sign.is_none_or(|sign| sign == Some(WRITTEN_SIGN));
    (one.nan && named && one.gives_a_value == Some(true)).then(|| SomeNan {
        point,
        readings: std::iter::once((point, reading))
            .chain(one.readings())
            .collect(),
    })
}

/// A comparison (`hook`) with a [`SomeNan`] operand, beside another or a Float datum the
/// evaluator reads (of any format, as [`compare`] compares): false, as every comparison with a
/// NaN is under every reading (kk:t144-float-comparisons (2), (3)), read at the readings the
/// [`SomeNan`] operands rest on. `None` where neither operand is one, or the other is no operand
/// the evaluator reads.
fn compared_with_some_nan(hook: &str, arguments: &[Term]) -> HookResult<Option<BuiltinResult>> {
    expect_arity(hook, arguments, 2)?;
    let nans = [some_nan(&arguments[0])?, some_nan(&arguments[1])?];
    let mut readings = Vec::new();
    let mut at = None;
    for (nan, argument) in nans.into_iter().zip(arguments) {
        match nan {
            Some(nan) => {
                at.get_or_insert((nan.point, argument));
                readings.extend(nan.readings);
            }
            None => {
                if !matches!(
                    read_float(hook, argument)?,
                    Some(Operand::Computed(_) | Operand::Generic { .. })
                ) {
                    return Ok(None);
                }
            }
        }
    }
    let Some((point, at)) = at else {
        return Ok(None);
    };
    super::at_open_points(point, &readings, at, || {
        Some(super::Stated::Answer(BuiltinResult::Value(bool_term(
            false,
        ))))
    })
    .map(Some)
}

impl Operand<'_> {
    fn format(&self) -> FloatFormat {
        match self {
            Self::Computed(value) => value.format(),
            Self::Generic { value, .. } => value.format.clone(),
            Self::Uncomputed { format, .. } => format.clone(),
        }
    }

    /// The value held exactly, for a value the backend reads.
    fn exact(&self) -> Option<FloatValue> {
        match self {
            Self::Computed(value) => Some(value.exact()),
            Self::Generic { value, .. } => Some(value.clone()),
            Self::Uncomputed { .. } => None,
        }
    }
}

/// The resource stop of `hook` at the first of `operands` whose text is beyond the bound, if
/// any: a hook that needs the magnitude of such an operand meets the bound. `None` where another
/// operand is of a format with a field of 1, which no build reads at any size: the application
/// is then unsupported whatever the bound.
fn oversized_operand(hook: &str, operands: &[&Operand<'_>]) -> Option<BuiltinResult> {
    let unread_format = operands.iter().any(|operand| {
        matches!(
            operand,
            Operand::Uncomputed {
                oversized: false,
                ..
            }
        )
    });
    if unread_format {
        return None;
    }
    operands.iter().find_map(|operand| match operand {
        Operand::Uncomputed {
            format,
            oversized: true,
            ..
        } => Some(beyond_bound(hook, format)),
        _ => None,
    })
}

/// A Float value the evaluator computes with: a binary32 or binary64 [`KFloat`], or a
/// [`FloatValue`] of any other format. The open points of the exact operations are read through
/// it, so both are read at the same points.
trait Datum: Clone {
    /// The canonical text of the value, which a hook writes for it.
    fn token(&self) -> String;
    fn flipped(&self) -> Self;
    fn absolute(&self) -> Self;
    fn sign_negative(&self) -> bool;
    fn zero(&self) -> bool;
    fn infinite(&self) -> bool;
    fn not_a_number(&self) -> bool;
    fn is_binary64(&self) -> bool;
    fn zero_of(&self, negative: bool) -> Self;
    fn infinity_of(&self, negative: bool) -> Self;
    fn nan_of(&self) -> Self;
    /// Whether the value is a number: neither an infinity nor a NaN.
    fn finite(&self) -> bool {
        !self.infinite() && !self.not_a_number()
    }
    fn same_format(&self, other: &Self) -> bool;
    /// Whether the two values are equal numbers (IEEE 754's equality: the zeros are equal, a NaN
    /// equals nothing).
    fn same_value(&self, other: &Self) -> bool;
    /// The order of the two values as numbers (IEEE 754's: the zeros are equal), `None` where
    /// either is a NaN.
    fn order(&self, other: &Self) -> Option<Ordering>;
    /// `operation` over this value and `other`, two values of one format, outside the points
    /// [`binary_point`] names; `None` where the backend computes no value.
    fn operate(&self, other: &Self, operation: BinaryOperation) -> Option<Self>;
}

impl Datum for KFloat {
    fn token(&self) -> String {
        KFloat::token(*self)
    }
    fn flipped(&self) -> Self {
        self.neg()
    }
    fn absolute(&self) -> Self {
        self.abs()
    }
    fn sign_negative(&self) -> bool {
        self.is_sign_negative()
    }
    fn zero(&self) -> bool {
        self.as_f64() == 0.0
    }
    fn infinite(&self) -> bool {
        self.as_f64().is_infinite()
    }
    fn not_a_number(&self) -> bool {
        self.is_nan()
    }
    fn is_binary64(&self) -> bool {
        matches!(self, Self::Binary64(_))
    }
    fn zero_of(&self, negative: bool) -> Self {
        self.signed_zero(negative)
    }
    fn infinity_of(&self, negative: bool) -> Self {
        self.signed_infinity(negative)
    }
    fn nan_of(&self) -> Self {
        self.nan()
    }
    fn same_format(&self, other: &Self) -> bool {
        self.format() == other.format()
    }
    fn same_value(&self, other: &Self) -> bool {
        self.as_f64() == other.as_f64()
    }
    fn order(&self, other: &Self) -> Option<Ordering> {
        // Every binary32 value is a binary64 value, so the widened values compare exactly.
        self.as_f64().partial_cmp(&other.as_f64())
    }
    fn operate(&self, other: &Self, operation: BinaryOperation) -> Option<Self> {
        Some(self.binary(*other, operation))
    }
}

impl Datum for FloatValue {
    fn token(&self) -> String {
        self.text()
    }
    fn flipped(&self) -> Self {
        self.negated()
    }
    fn absolute(&self) -> Self {
        FloatValue::absolute(self)
    }
    fn sign_negative(&self) -> bool {
        self.negative
    }
    fn zero(&self) -> bool {
        self.is_zero()
    }
    fn infinite(&self) -> bool {
        self.is_infinite()
    }
    fn not_a_number(&self) -> bool {
        self.is_nan()
    }
    fn is_binary64(&self) -> bool {
        self.format.is_binary64()
    }
    fn zero_of(&self, negative: bool) -> Self {
        FloatValue::zero(self.format.clone(), negative)
    }
    fn infinity_of(&self, negative: bool) -> Self {
        FloatValue::infinity(self.format.clone(), negative)
    }
    fn nan_of(&self) -> Self {
        FloatValue::nan(self.format.clone())
    }
    fn same_format(&self, other: &Self) -> bool {
        self.format == other.format
    }
    fn same_value(&self, other: &Self) -> bool {
        self.compare(other) == Some(Ordering::Equal)
    }
    fn order(&self, other: &Self) -> Option<Ordering> {
        self.compare(other)
    }
    fn operate(&self, other: &Self, operation: BinaryOperation) -> Option<Self> {
        generic::arithmetic(operation, self, other)
            .ok()
            .flatten()
            .map(|computed| computed.value)
    }
}

/// The Float term of `value`, written as its canonical text.
fn datum_term(value: &impl Datum) -> Term {
    canonical_float_term(value.token())
}

/// The unsupported-hook outcome of the inexact operation `hook` on an operand of a format other
/// than binary32 and binary64 (ticket `krust-float-arbitrary-format-arithmetic`, an owner
/// dependency decision): the definition gives it a value, the exact result rounded once to the
/// format, which this backend does not compute.
fn arbitrary_format_arithmetic(
    hook: &str,
    left: &FloatFormat,
    right: &FloatFormat,
) -> BuiltinResult {
    let named = if left == right {
        format!("a Float of the format {left}")
    } else {
        format!("Floats of the formats {left} and {right}")
    };
    out_of_range(format!(
        "this backend does not evaluate the inexact operation {hook} on {named}; it evaluates \
         {hook} on binary32 (p24x8) and binary64 (p53x11) only (ticket \
         krust-float-arbitrary-format-arithmetic)"
    ))
}

/// The outcome of `hook` at a value of `format` whose canonical text, or the exact arithmetic that
/// finds it, is beyond `MAX_FLOAT_CANONICAL_BITS`: a resource bound of the build, a memory guard
/// (ruling a8). The value exists: no catalogue entry rules a Float value invalid by its size, so
/// the application is no invalid or unsupported argument; it is a result above a size bound
/// ([`UnsupportedHookReason::ResultTooLarge`]), the outcome of every such bound.
fn beyond_bound(hook: &str, format: &FloatFormat) -> BuiltinResult {
    BuiltinResult::Unsupported(UnsupportedHookReason::ResultTooLarge {
        detail: format!(
            "{hook} at the format {format}: the value exists, and its canonical text is beyond \
             the resource bound MAX_FLOAT_CANONICAL_BITS"
        ),
    })
}

/// `value` rounded to nearest, ties to even, in `format` (IEEE 754's convertFormat under
/// roundTiesToEven, the reading `nearest-even` of float-inexact-conversion where `value` is no
/// datum of `format`): a NaN to the format's NaN, an infinity and a zero to the one of its sign,
/// and an overflow to the infinity of its sign.
fn round_value(value: &FloatValue, format: &FloatFormat) -> Result<FloatValue, FloatTextRefusal> {
    if value.is_nan() {
        return Ok(FloatValue::nan(format.clone()));
    }
    if value.is_infinite() {
        return Ok(FloatValue::infinity(format.clone(), value.negative));
    }
    let (negative, numerator, denominator) = value.ratio().expect("a finite value");
    Ok(
        match round_to_format(negative, numerator, denominator, format)? {
            Rounding::Value(value) => value,
            Rounding::Overflow { negative } => FloatValue::infinity(format.clone(), negative),
        },
    )
}

/// What a pair of format arguments (`roundFloat`, `Int2Float`, `maxValueFloat`,
/// `minValueFloat`) names.
enum FormatArguments {
    /// A field of zero or below: the open point float-format-nonpositive-field
    /// ([`nonpositive_field`]).
    NoFormat,
    /// A field is not an integer value yet, and neither known field is zero or below.
    Symbolic,
    Format(FloatFormat),
}

/// The detail of the unsupported-hook outcome of `hook` applied to Floats of `formats`, the
/// formats the backend does not compute there: a format with a field of 1, or, at `minFloat` and
/// `maxFloat` over two formats, a format other than binary32 and binary64. The definition gives
/// the application a value, which this backend does not evaluate.
fn uncomputed_operands(hook: &str, formats: &[&FloatFormat]) -> BuiltinResult {
    let named = match formats {
        [format] => format!("a Float of the format {format}"),
        _ => format!(
            "Floats of the formats {}",
            formats
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(" and ")
        ),
    };
    let evaluated = if formats.iter().all(|format| format.has_a_field_of_one()) {
        "Floats of formats whose precision and exponent fields are both at least 2 only"
    } else {
        "binary32 (p24x8) and binary64 (p53x11) Floats, and on Floats of one other format whose \
         fields are both at least 2"
    };
    out_of_range(format!(
        "this backend does not evaluate {hook} on {named}; it evaluates {hook} on {evaluated}"
    ))
}

/// The detail of the unsupported-hook outcome of `hook` rounding to `format`, a format the
/// backend does not compute (a format with a field of 1).
fn uncomputed_destination(hook: &str, format: &FloatFormat) -> BuiltinResult {
    out_of_range(format!(
        "this backend does not evaluate {hook} to the format {format}; it evaluates {hook} to \
         formats whose precision and exponent fields are both at least 2 only"
    ))
}

fn out_of_range(detail: String) -> BuiltinResult {
    BuiltinResult::Unsupported(UnsupportedHookReason::ArgumentOutOfRange { detail })
}

#[derive(Clone, Copy)]
enum BinaryOperation {
    Add,
    Sub,
    Mul,
    Div,
    Min,
    Max,
}

impl BinaryOperation {
    /// The Float-valued binary operation `hook` names, for the six the backend evaluates.
    fn of(hook: &str) -> Option<Self> {
        Some(match hook {
            "FLOAT.add" => Self::Add,
            "FLOAT.sub" => Self::Sub,
            "FLOAT.mul" => Self::Mul,
            "FLOAT.div" => Self::Div,
            "FLOAT.min" => Self::Min,
            "FLOAT.max" => Self::Max,
            _ => return None,
        })
    }

    fn binary32(self, left: f32, right: f32) -> f32 {
        match self {
            Self::Add => left + right,
            Self::Sub => left - right,
            Self::Mul => left * right,
            Self::Div => left / right,
            Self::Min => minimum_f32(left, right),
            Self::Max => maximum_f32(left, right),
        }
    }

    fn binary64(self, left: f64, right: f64) -> f64 {
        match self {
            Self::Add => left + right,
            Self::Sub => left - right,
            Self::Mul => left * right,
            Self::Div => left / right,
            Self::Min => minimum_f64(left, right),
            Self::Max => maximum_f64(left, right),
        }
    }
}

/// `minFloat` (`minimum`) or `maxFloat` over `left` and `right`, the computed values of
/// `arguments`, of two different formats (binary32 and binary64, in either order). Three cases,
/// read from the operands' values alone:
///
/// - Two finite values that differ: the operand of smaller (larger) value, that operand itself,
///   in its own format, returned as written (kk:t821-float-max-min-formats (3), settled:
///   `maxFloat(1.0, 2.0f)` is `2.0f`, and `minFloat(0.0f, 1.0)` is the datum the literal `0.0f`
///   names, whichever that is, so no zero literal's sign is read here, t821 (5)). The values are
///   compared exactly: every binary32 value is a binary64 value.
/// - Two finite values that are one value (`1.0f` and `1.0`, a zero beside a zero of the other
///   format): one of the two data, the text naming neither (t821 (4)): no open point and no
///   value to compute, so the application is left unevaluated, defined, in every mode, as
///   `maxValueFloat(1, 1)` is (kk:t525-float-bounds-no-positive-datum (5)).
///
/// A NaN or an infinite operand never reaches here: no sentence states the value there
/// (kk:t523-float-max-min (5), t821 (7)), and it takes the declaration reading first
/// ([`max_min_unruled`]), as at one format (a8's ruling (3), 2026-12-02; before, an infinity
/// here was left unevaluated reading nothing, while one format computed IEEE 754's value).
fn min_max_two_formats(
    hook: &str,
    minimum: bool,
    (left, right): (KFloat, KFloat),
    arguments: &[Term],
) -> BuiltinResult {
    let formats = || {
        format!(
            "{hook} of a Float of precision {} with {} exponent bits and one of precision {} with \
             {} exponent bits",
            left.precision(),
            left.exponent_bits(),
            right.precision(),
            right.exponent_bits(),
        )
    };
    let (low, high) = (left.as_f64(), right.as_f64());
    debug_assert!(
        low.is_finite() && high.is_finite(),
        "a NaN or an infinite operand takes the declaration reading first"
    );
    let smaller_first = if low < high {
        true
    } else if high < low {
        false
    } else {
        return BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
            detail: format!(
                "{} of one value is one of the two data, and the text names neither \
                 (kk:t821-float-max-min-formats (4))",
                formats()
            ),
            defined: true,
            defined_at_defined_arguments: true,
            at_a_silence: false,
            point: None,
        });
    };
    let index = usize::from(smaller_first != minimum);
    BuiltinResult::Value(arguments[index].clone())
}

/// `minFloat` (`minimum`) or `maxFloat` over `left` and `right`, the computed values of
/// `arguments`, of one format, where kk:t814-float-max-min-zero (settled) states the result
/// whichever zero a zero literal names (its (5): the entry holds under each reading of
/// kk:t290-float-literal-neg-zero), so no zero token's sign is read here:
///
/// - Two finite values that differ: the operand of smaller (larger) value, that operand itself,
///   returned as written (kk:t523-float-max-min (2); t814 (3): `minFloat(0.0, 1.0)` is the
///   datum the literal `0.0` names, `maxFloat(-1.0, -0.0)` the datum `-0.0` names).
/// - The format's two zeros, as the operands are read (`0.0` beside `-0.0`, in either order):
///   a zero of the format whose sign the text does not state (t814 (4)), one datum of the two,
///   no open point. No value to compute, so the application is left unevaluated, defined, in
///   every mode, as [`min_max_two_formats`] leaves two operands of one value. (Was class
///   `signed-zero`, k-rust's `-0.0` for `minFloat` and `+0.0` for `maxFloat` in an execution.)
/// - One finite term twice (`minFloat(0.0, 0.0)`): one datum under every reading of
///   kk:t290-float-literal-neg-zero, and the result is that datum (t814 (4), (5)), the operand
///   as written, so no zero literal's sign is read.
///
/// `None` for every other pair (a NaN or an infinite operand, which t523 (5) and t814 (7) leave
/// unruled, or two different terms of one value that are one datum as read), which [`binary`] and
/// [`generic_binary`] read as before. Nothing here is particular to a format, so every format
/// the backend reads exactly takes it: binary32 and binary64 from [`binary`], the others from
/// [`generic_binary`].
fn min_max_one_format<V: Datum>(
    hook: &str,
    minimum: bool,
    (left, right): (&V, &V),
    format: &FloatFormat,
    arguments: &[Term],
) -> Option<BuiltinResult> {
    if opposite_zeros(left, right) {
        return Some(BuiltinResult::Unsupported(
            UnsupportedHookReason::Unspecified {
                detail: format!(
                    "{hook} of the two zeros of the Float format {format} is a zero whose sign \
                     the text does not state (kk:t814-float-max-min-zero (4))"
                ),
                defined: true,
                defined_at_defined_arguments: true,
                at_a_silence: false,
                point: None,
            },
        ));
    }
    if !left.finite() || !right.finite() {
        return None;
    }
    let smaller_first = match left.order(right)? {
        Ordering::Less => true,
        Ordering::Greater => false,
        // One term twice names one datum under every reading of which zero a zero literal
        // names (kk:t814-float-max-min-zero (5)), and the maximum and the minimum of one datum
        // and itself is that datum (t814 (4), its first case): the operand as written, reading
        // nothing.
        Ordering::Equal if arguments[0] == arguments[1] => {
            return Some(BuiltinResult::Value(arguments[0].clone()));
        }
        Ordering::Equal => return None,
    };
    let index = usize::from(smaller_first != minimum);
    Some(BuiltinResult::Value(arguments[index].clone()))
}

/// Whether `left` and `right` are the two zeros of one format, as read: both of value 0, of
/// different signs. `minFloat` and `maxFloat` name neither there (kk:t814-float-max-min-zero
/// (4)), so no computation of them reaches such a pair ([`binary`], [`binary_value`]).
fn opposite_zeros<V: Datum>(left: &V, right: &V) -> bool {
    left.same_format(right)
        && left.zero()
        && right.zero()
        && left.sign_negative() != right.sign_negative()
}

/// The two formats of `hook` applied to `arguments` when `hook` is one of [`MIXED_FORMAT_HOOKS`]
/// (`+Float`, `-Float`, `*Float`, `/Float`, `%Float`, `^Float`, `atan2Float`) and the load reads
/// two different formats from its operands' form ([`evident_format`]; `format` gives an
/// operand's, computed once per node by the caller); `None` otherwise. No sentence names a result
/// format for those operations over two operand formats: the load names such an application
/// (`crate::ill_formed`), the open point float-arith-mixed-formats ([`mixed_formats`]).
/// `minFloat` and `maxFloat` are not named: their declaration takes every pair of floats, and
/// their value is one of the operands, in its own format (kk:t523-float-max-min (2)).
pub(crate) fn evident_mixed_formats(
    hook: &str,
    arguments: &[Term],
    format: impl Fn(&Term) -> Option<FloatFormat>,
) -> Option<(FloatFormat, FloatFormat)> {
    if !MIXED_FORMAT_HOOKS.contains(&hook) {
        return None;
    }
    let [left, right] = arguments else {
        return None;
    };
    let (left, right) = (format(left)?, format(right)?);
    (left != right).then_some((left, right))
}

/// The format of the `Float` `term` denotes where its form alone fixes it, whatever its
/// variables are bound to, given the evident formats of its immediate subterms (`format`; the
/// caller computes them bottom-up, once per node, so no call descends further than one level):
/// the suffix of a literal; the format arguments of `Int2Float`, `roundFloat`, `maxValueFloat`
/// and `minValueFloat` when both are positive integer values; for an operation whose result is
/// in its operands' format by its `smt-hook` (`--Float`, `absFloat`, `%Float`, `+Float`,
/// `-Float`, `*Float` and `/Float`), or by its sentence, as one of the operands
/// (`minFloat` and `maxFloat`, kk:t523-float-max-min), or by an amendment (`floorFloat`, `ceilFloat`, `truncFloat`,
/// AM-6), the format its `Float` operands all have; and for `rootFloat`, its radicand's format
/// where the root has a value in it (kk:t522-float-root, kk:t819-float-root-off-domain), a
/// finite radicand datum at a positive odd degree or, its sign bit clear, a positive even one
/// ([`root_described`]). `None` for a variable, for
/// every other application (a hook whose result format no text gives, such as `sinFloat`, and a
/// root the form does not show to be described: there every `Float`, of any format, is a
/// model's value), and for operands of two formats. `None` too for `floorFloat`, `ceilFloat` and
/// `truncFloat` at a NaN datum (a NaN literal the evaluator reads): no sentence states a value
/// there, and the Float it is, one no sentence names, may be of any format. `--Float`,
/// `absFloat`, `%Float` and `rootFloat` (at N >= 1) at a NaN keep their operands' format: the
/// readings taken there (abs-nan, neg-nan, kk:t809's `nan` readings, kk:t844's
/// `nan-propagates`) state a NaN of that format.
pub(crate) fn evident_format(
    term: &Term,
    format: impl Fn(&Term) -> Option<FloatFormat>,
) -> Option<FloatFormat> {
    let same = |left: &Term, right: &Term| {
        let left = format(left)?;
        (left == format(right)?).then_some(left)
    };
    match term.kind() {
        TermKind::Injection { term, .. } => format(term),
        TermKind::DomainValue { .. } => {
            let text = float_text(term)?;
            is_float_syntax(text).then(|| split_token(text).1).flatten()
        }
        TermKind::Application {
            symbol, arguments, ..
        } => match (symbol.attributes.hook.as_deref()?, arguments.as_slice()) {
            ("FLOAT.int2float" | "FLOAT.round", [_, precision, exponent_bits])
            | ("FLOAT.maxValue" | "FLOAT.minValue", [precision, exponent_bits]) => {
                match read_format(precision, exponent_bits) {
                    FormatArguments::Format(format) => Some(format),
                    FormatArguments::NoFormat | FormatArguments::Symbolic => None,
                }
            }
            ("FLOAT.neg" | "FLOAT.abs", [operand]) => format(operand),
            ("FLOAT.floor" | "FLOAT.ceil" | "FLOAT.trunc", [operand]) => {
                if nan_datum(operand) {
                    return None;
                }
                format(operand)
            }
            ("FLOAT.root", [radicand, degree]) => {
                let degree = read_int(degree)?;
                // At a NaN and N >= 1 row float-root-nan-operand's readings state a NaN of the
                // radicand's format (nan-propagates) or no value (kk:t844 (4)).
                if nan_datum(radicand) {
                    return degree.is_positive().then(|| format(radicand)).flatten();
                }
                // A radicand the form does not fix to a finite datum may be an infinity or a
                // NaN, where no entry states a root (kk:t522-float-root (6)) and the
                // application is the declaration's reading, of any format.
                let described = match read_float("FLOAT.root", radicand) {
                    Ok(Some(Operand::Computed(value))) => {
                        value.as_f64().is_finite() && root_described(value.as_f64(), &degree)
                    }
                    _ => false,
                };
                described.then(|| format(radicand)).flatten()
            }
            // At a NaN of binary64 row float-transcendental-nan-operand's readings state a NaN of
            // binary64 (nan-propagates) or no value (kk:t848 (3)).
            (hook, [operand]) if LOG_TAN_ASIN_ACOS.contains(&hook) => {
                let read = read_float(hook, operand).ok().flatten();
                binary64_nan(read.as_ref())
                    .then(|| format(operand))
                    .flatten()
            }
            ("FLOAT.rem", [left, right]) => same(left, right),
            (hook, [left, right]) if BinaryOperation::of(hook).is_some() => same(left, right),
            _ => None,
        },
        _ => None,
    }
}

/// Whether `Float2Int` applied to `arguments`, read as the evaluator reads them, has a value
/// the definition leaves open (class `float-rounding`, `super::chosen_value`): a tie.
///
/// `Float2Int` "rounds to the nearest integer" (`domains.md`, "Conversion between integer and
/// float"), which decides every argument but a tie, a value exactly halfway between two
/// integers, and names no tie rule; object languages disagree there (round half to even, half
/// away from zero, half up), so no evident intent fixes it. NaN and the infinities have no
/// nearest integer, which the evaluator leaves unevaluated on every route.
///
/// The other conversions are no chosen value: an exact `Int2Float` or `roundFloat` is its input,
/// and an inexact one is the open point float-inexact-conversion (kk:t142-float-inexact-rounding),
/// whose decided default `nearest-even` is IEEE 754's `convertFromInt` and `convertFormat` under
/// roundTiesToEven, an overflow to the infinity of the sign; `Int2Float` of 0 is `+0`
/// (`docs/amendments.md`, AM-5). That is how the evaluator computes them (`num-bigint`'s
/// round-to-odd conversion, then Rust's round-to-nearest-even `as` casts), asking the point
/// where the conversion is inexact ([`inexact_conversion`]).
pub(crate) fn float2int_tie(arguments: &[Term]) -> bool {
    let [value] = arguments else {
        return false;
    };
    match read_float("FLOAT.float2int", value) {
        Ok(Some(Operand::Computed(value))) => {
            value.as_f64().is_finite() && (value.as_f64() - value.as_f64().trunc()).abs() == 0.5
        }
        Ok(Some(Operand::Generic { value, .. })) => {
            value.nearest_integer().is_some_and(|(_, tie)| tie)
        }
        _ => false,
    }
}

/// Whether `rootFloat(F, N)` (`arguments`) is outside the domain its description covers (class
/// `outside-domain`, `super::chosen_value`).
///
/// "Compute the Nth integer root `rootFloat` of a float" (`domains.md`, "Floating-point
/// mathematics") is IEEE 754's `rootn` in a positive degree ([`root_described`]): for a positive
/// finite `F`, correctly rounded to `F`'s format under roundTiesToEven (`docs/amendments.md`,
/// AM-4; `sqrtFloat` follows by its rule `rootFloat(F, 2)`), and, by AM-11, the NaN of a NaN, a
/// zero or an infinity of a zero or an infinity, and in an odd degree the negated root of a
/// negative value's magnitude; those are the evaluator's values: determined. Elsewhere the
/// description gives no value, so every value, and `\bottom`, is a model's, and the evaluator's
/// IEEE `rootn` value is k-rust's pick: a degree of 0 or below, an even root of a negative value
/// (no real root; the hook is declared partial, as the block declares every function with a
/// restricted real domain), and an even root of `-0.0`, where `rootn` gives `+0.0` and IEEE
/// 754's squareRoot, which `sqrtFloat`'s rule ties to the degree 2, gives `-0.0`. Of these only
/// the last still reaches the class (the others are silences, withheld, `root`); there the value
/// is row float-root-zero-sign's, `-0.0` under its default, and since every model gives a zero
/// (kk:t819-float-root-off-domain (5)) a seed's other value is the other zero ([`sampled_root`]).
pub(crate) fn root_outside_domain(arguments: &[Term]) -> bool {
    let [radicand, degree] = arguments else {
        return false;
    };
    let Ok(Some(Operand::Computed(radicand))) = read_float("FLOAT.root", radicand) else {
        return false;
    };
    let Some(degree) = read_int(degree) else {
        return false;
    };
    !root_described(radicand.as_f64(), &degree)
}

/// Whether the amended description gives `rootFloat(radicand, degree)` its value
/// (`docs/amendments.md`, AM-4 and AM-11): a positive degree, odd or of a radicand whose sign bit
/// is clear (a NaN, `+0.0`, a positive value, `+Infinity`).
fn root_described(radicand: f64, degree: &BigInt) -> bool {
    degree.is_positive()
        && (degree.magnitude().bit(0) || radicand.is_nan() || radicand.is_sign_positive())
}

#[derive(Clone, Copy)]
enum Comparison {
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
    Equal,
}

impl KFloat {
    /// The Float `token` names: a binary32 or binary64 value, or the body and format of a
    /// value of another format, which is never read as binary32 or binary64. A text outside
    /// FLOAT-SYNTAX, or whose suffix has a field of 0, names no Float (`InvalidFloatToken`).
    ///
    /// `None` for a literal above range ([`above_range`]), which names no value of its format
    /// (float-literal-above-range, decided `rest`): it is no operand, finite or infinite, and
    /// [`evaluate`] withholds every hook applied to it.
    fn parse<'a>(hook: &str, token: &'a str) -> HookResult<Option<Operand<'a>>> {
        if !is_float_syntax(token) {
            return Err(invalid_token(hook, token).into());
        }
        let (body, Some(format)) = split_token(token) else {
            return Err(invalid_token(hook, token).into());
        };
        let value = if format.is_binary32() {
            parse_f32(body).map(Self::Binary32)
        } else if format.is_binary64() {
            parse_f64(body).map(Self::Binary64)
        } else {
            // Read exactly by the literal reader's own plan; a format with a field of 1, or a
            // text beyond the bound, is read by its token alone.
            return Ok(Some(match read_float_value(token) {
                Ok(Some(value)) => Operand::Generic { body, value },
                Ok(None) => return Ok(None),
                Err(refusal) => Operand::Uncomputed {
                    body,
                    format,
                    oversized: matches!(refusal, FloatTextRefusal::BeyondBound { .. }),
                },
            }));
        };
        match value {
            Some(value) => Ok(Some(Operand::Computed(value))),
            None if above_range(token) => Ok(None),
            None => Err(invalid_token(hook, token).into()),
        }
    }

    fn format(self) -> FloatFormat {
        FloatFormat::of(self.precision(), self.exponent_bits())
    }

    /// This value held exactly.
    fn exact(self) -> FloatValue {
        match self {
            Self::Binary32(value) => FloatValue::of_binary32(value),
            Self::Binary64(value) => FloatValue::of_binary64(value),
        }
    }

    fn precision(self) -> u32 {
        match self {
            Self::Binary32(_) => 24,
            Self::Binary64(_) => 53,
        }
    }

    fn exponent_bits(self) -> u32 {
        match self {
            Self::Binary32(_) => 8,
            Self::Binary64(_) => 11,
        }
    }

    fn is_sign_negative(self) -> bool {
        match self {
            Self::Binary32(value) => value.is_sign_negative(),
            Self::Binary64(value) => value.is_sign_negative(),
        }
    }

    fn is_nan(self) -> bool {
        match self {
            Self::Binary32(value) => value.is_nan(),
            Self::Binary64(value) => value.is_nan(),
        }
    }

    fn neg(self) -> Self {
        match self {
            Self::Binary32(value) => Self::Binary32(-value),
            Self::Binary64(value) => Self::Binary64(-value),
        }
    }

    fn abs(self) -> Self {
        match self {
            Self::Binary32(value) => Self::Binary32(value.abs()),
            Self::Binary64(value) => Self::Binary64(value.abs()),
        }
    }

    fn floor(self) -> Self {
        match self {
            Self::Binary32(value) => Self::Binary32(value.floor()),
            Self::Binary64(value) => Self::Binary64(value.floor()),
        }
    }

    fn ceil(self) -> Self {
        match self {
            Self::Binary32(value) => Self::Binary32(value.ceil()),
            Self::Binary64(value) => Self::Binary64(value.ceil()),
        }
    }

    fn trunc(self) -> Self {
        match self {
            Self::Binary32(value) => Self::Binary32(value.trunc()),
            Self::Binary64(value) => Self::Binary64(value.trunc()),
        }
    }

    /// `rootFloat(x, n)`, "the Nth integer root": IEEE 754 `rootn(x, n)` rounded to nearest in
    /// `x`'s format ([`root`](mod@root)). Its special cases (`n = 0`, a NaN, a zero, an infinity, a negative
    /// `x` with an even `n`) are IEEE's; degree 1 is `x`, degree -1 the IEEE division `1/x`,
    /// degree 2 IEEE `squareRoot`, and every other degree is rounded exactly. The hook does not
    /// read this at a zero: which zero is row float-root-zero-sign's question ([`root`](mod@root)).
    fn root(self, degree: &BigInt) -> Self {
        match self {
            Self::Binary32(value) => {
                Self::Binary32(match root::special_root(f64::from(value), degree) {
                    Some(special) => special as f32,
                    None => match root::native_degree(degree) {
                        Some(1) => value,
                        Some(-1) => 1.0 / value,
                        Some(_) => value.sqrt(),
                        None => f32::from_bits(
                            u32::try_from(root::positive_root_bits(
                                root::BINARY32,
                                u64::from(value.abs().to_bits()),
                                degree,
                            ))
                            .expect("a binary32 bit pattern"),
                        )
                        .copysign(value),
                    },
                })
            }
            Self::Binary64(value) => Self::Binary64(match root::special_root(value, degree) {
                Some(special) => special,
                None => match root::native_degree(degree) {
                    Some(1) => value,
                    Some(-1) => 1.0 / value,
                    Some(_) => value.sqrt(),
                    None => f64::from_bits(root::positive_root_bits(
                        root::BINARY64,
                        value.abs().to_bits(),
                        degree,
                    ))
                    .copysign(value),
                },
            }),
        }
    }

    /// The exact result of `operation` over two operands of one format, rounded once to nearest,
    /// ties to even, in that format.
    ///
    /// A value is computed only when both operands are binary32 or binary64: an operand of any
    /// other format is the unsupported-hook outcome (`binary`) before this, and is never read as
    /// binary32 or binary64. No pair of two formats reaches here: `+Float`, `-Float`, `*Float`
    /// and `/Float` there are the open point float-arith-mixed-formats ([`mixed_formats`]), and
    /// `minFloat` and `maxFloat` are [`min_max_two_formats`], both read by `binary` before any
    /// value.
    fn binary(self, other: Self, operation: BinaryOperation) -> Self {
        match (self, other) {
            (Self::Binary32(left), Self::Binary32(right)) => {
                Self::Binary32(operation.binary32(left, right))
            }
            (Self::Binary64(left), Self::Binary64(right)) => {
                Self::Binary64(operation.binary64(left, right))
            }
            // Spelled out so that a further format is a build error here rather than a pair this
            // arm would read as binary32 and binary64.
            (Self::Binary32(_), Self::Binary64(_)) | (Self::Binary64(_), Self::Binary32(_)) => {
                unreachable!(
                    "a binary operation over two formats is read by `binary` before any value \
                     (`mixed_formats`, `min_max_two_formats`)"
                )
            }
        }
    }

    /// Whether the comparison holds of the exact values. A truth value has no format, so values
    /// of two formats are compared as they are (IEEE 754-2008 5.11), in every evaluation mode:
    /// both widen exactly to binary64.
    fn compare(self, other: Self, comparison: Comparison) -> bool {
        let left = self.as_f64();
        let right = other.as_f64();
        match comparison {
            Comparison::Less => left < right,
            Comparison::LessEqual => left <= right,
            Comparison::Greater => left > right,
            Comparison::GreaterEqual => left >= right,
            Comparison::Equal => left == right,
        }
    }

    fn as_f64(self) -> f64 {
        match self {
            Self::Binary32(value) => f64::from(value),
            Self::Binary64(value) => value,
        }
    }

    /// The value rounded to `format`, binary32 or binary64.
    fn round_to(self, format: &FloatFormat) -> Self {
        if format.is_binary32() {
            Self::Binary32(match self {
                Self::Binary32(value) => value,
                Self::Binary64(value) => value as f32,
            })
        } else {
            debug_assert!(
                format.is_binary64(),
                "the requested Float format was validated"
            );
            Self::Binary64(self.as_f64())
        }
    }

    /// `+0.0` of this value's format.
    fn positive_zero(self) -> Self {
        match self {
            Self::Binary32(_) => Self::Binary32(0.0),
            Self::Binary64(_) => Self::Binary64(0.0),
        }
    }

    /// The NaN of this value's format.
    fn nan(self) -> Self {
        match self {
            Self::Binary32(_) => Self::Binary32(f32::NAN),
            Self::Binary64(_) => Self::Binary64(f64::NAN),
        }
    }

    /// The zero of this value's format whose sign is negative exactly where `negative`.
    fn signed_zero(self, negative: bool) -> Self {
        let zero = self.positive_zero();
        if negative { zero.neg() } else { zero }
    }

    /// The infinity of this value's format whose sign is negative exactly where `negative`.
    fn signed_infinity(self, negative: bool) -> Self {
        let infinity = match self {
            Self::Binary32(_) => Self::Binary32(f32::INFINITY),
            Self::Binary64(_) => Self::Binary64(f64::INFINITY),
        };
        if negative { infinity.neg() } else { infinity }
    }

    fn round_to_integer(self) -> Option<BigInt> {
        let rounded = match self {
            Self::Binary32(value) => f64::from(value.round_ties_even()),
            Self::Binary64(value) => value.round_ties_even(),
        };
        BigInt::from_f64(rounded)
    }

    fn token(self) -> String {
        match self {
            Self::Binary32(value) => canonical_f32(value),
            Self::Binary64(value) => canonical_f64(value),
        }
    }
}

/// A `FLOAT` hook applied to `arguments`.
///
/// An argument that is a Float literal above range names a value the text does not state
/// (float-literal-above-range, kk:t90-float-literal-forms `out-of-range-literal`), so what a
/// hook gives there, its format's fields and its NaN-ness included, rests on the row. The
/// registry decides its default `overflow-to-infinity` (`crate::open_point::chosen_or_picked`
/// gives it, the row's choice being no `rest`): a default-mode run takes it, records it, and
/// evaluates the hook with each such argument read as the infinity of its format and sign
/// ([`overflowed_arguments`]), whose own points are then read as at that infinity. Elsewhere the
/// open point is read as `super::at_open_point` says: work that holds in every reading leaves
/// the application unevaluated, and a strict run stops. Under the entry's `rest` such a literal
/// is no infinite operand, so float-infinity-token-order is not read at it.
pub(super) fn evaluate(hook: &str, arguments: &[Term]) -> HookResult<BuiltinResult> {
    if let Some(at) = above_range_operand(arguments) {
        use crate::open_point::{Answer, OVERFLOW_TO_INFINITY, answer_readings, chosen_or_picked};
        let point = OpenPoint::FLOAT_LITERAL_ABOVE_RANGE;
        let overflowed = overflowed_arguments(arguments);
        // The default and what the hook gives at the infinities are asked only where the hook
        // answers there (`super::asked_once_settled`). Where it gives no answer (another operand
        // symbolic, say), krust computes no answer under the default, and `rest` states nothing
        // at the literal: what krust gives, the application left so, rests on no reading of the
        // row, and no mode records or stops.
        return super::asked_once_settled(super::gives_an_answer, || {
            let reading = chosen_or_picked(point, false, OVERFLOW_TO_INFINITY);
            if reading == Some(OVERFLOW_TO_INFINITY)
                && let Some(overflowed) = &overflowed
                && answer_readings(point, &[reading]) == Answer::Read
            {
                return evaluate(hook, overflowed);
            }
            super::at_open_point(point, &[reading], at, || None)
        });
    }
    match hook {
        "FLOAT.precision" => from_token(
            hook,
            arguments,
            |value| int_term(BigInt::from(value.precision())),
            |_, format| int_term(format.precision.clone().into()),
        ),
        "FLOAT.exponentBits" => from_token(
            hook,
            arguments,
            |value| int_term(BigInt::from(value.exponent_bits())),
            |_, format| int_term(format.exponent_bits.clone().into()),
        ),
        // Rounding to nearest never changes a sign (a negative literal that underflows is -0),
        // and the only NaN literal is `NaN`, without a sign: its sign bit is the point
        // nan-literal-sign (`float_sign`).
        "FLOAT.sign" => float_sign(hook, arguments),
        "FLOAT.isNaN" => is_nan(hook, arguments),
        "FLOAT.neg" | "FLOAT.abs" => negation_or_absolute_value(hook, arguments),
        // IEEE 754's roundToIntegral in the three directions (`docs/amendments.md`, AM-6): an
        // infinity to itself; a zero result is a zero whose sign no sentence states
        // (kk:t247-float-round-integral (4)); a NaN, of which no sentence states a value, is the
        // declaration reading (`unary`).
        "FLOAT.floor" => floor(hook, arguments),
        "FLOAT.ceil" => unary(hook, arguments, KFloat::ceil, generic::Integral::Ceil),
        "FLOAT.trunc" => unary(hook, arguments, KFloat::trunc, generic::Integral::Trunc),
        // The real Nth root where it is a datum (kk:t522-float-root, kk:t819-float-root-off-domain);
        // the declaration's reading at every silence (`root`).
        "FLOAT.root" => root(hook, arguments),
        "FLOAT.min" | "FLOAT.max" => match max_min_unruled(hook, arguments)? {
            // A NaN at one format: kk:t846-float-max-min-special-operands's nan-operand
            // ([`nan_operand_row`]), read at the NaN `max_min_unruled` names first. Moved: a
            // silence, withheld (cause: FLOATROWS-5, t846's decided row).
            Some(at) if max_min_nan_operand(hook, arguments)? => {
                nan_operand_row(OpenPoint::FLOAT_MAX_MIN_NAN_OPERAND, at)
            }
            // An infinity and no NaN at one format: t846's infinite-operand
            // ([`max_min_at_an_infinity`]), read at the infinity `max_min_unruled` names first.
            // Moved: a silence, withheld (cause: FLOATROWS-6, t846's decided row).
            Some(at) => match max_min_at_an_infinity(hook, arguments, at)? {
                Some(result) => Ok(result),
                None => Ok(super::withheld_at_a_silence(
                    "maxFloat or minFloat with a NaN or an infinite operand, at which no \
                     sentence states a value (kk:t523-float-max-min (5), \
                     kk:t814-float-max-min-zero (7), kk:t821-float-max-min-formats (7))"
                        .to_owned(),
                )),
            },
            None => {
                let operation = BinaryOperation::of(hook).expect("a binary Float operation");
                binary(hook, arguments, operation)
            }
        },
        "FLOAT.add" | "FLOAT.sub" | "FLOAT.mul" | "FLOAT.div" => {
            let operation = BinaryOperation::of(hook).expect("a binary Float operation");
            binary(hook, arguments, operation)
        }
        "FLOAT.rem" => remainder(hook, arguments),
        "FLOAT.pow" => power(hook, arguments),
        // kk:t145-float-arith-two-formats at two formats; not evaluated at one.
        "FLOAT.atan2" => arctangent(hook, arguments),
        "FLOAT.exp" | "FLOAT.sin" | "FLOAT.cos" | "FLOAT.atan" | "FLOAT.log" | "FLOAT.tan"
        | "FLOAT.asin" | "FLOAT.acos" | "FLOAT.exponent" => undescribed_unary(hook, arguments),
        "FLOAT.lt" => compare(hook, arguments, Comparison::Less),
        "FLOAT.le" => compare(hook, arguments, Comparison::LessEqual),
        "FLOAT.gt" => compare(hook, arguments, Comparison::Greater),
        "FLOAT.ge" => compare(hook, arguments, Comparison::GreaterEqual),
        "FLOAT.eq" => compare(hook, arguments, Comparison::Equal),
        "FLOAT.round" => round(hook, arguments),
        "FLOAT.int2float" => int_to_float(hook, arguments),
        "FLOAT.rat2float" => rat_to_float(hook, arguments),
        "FLOAT.float2int" => float_to_int(hook, arguments),
        "FLOAT.maxValue" => maximum_value(hook, arguments),
        "FLOAT.minValue" => minimum_value(hook, arguments),
        "STRING.string2float" => string_to_float(hook, arguments),
        "STRING.float2string" => float_to_string(hook, arguments),
        _ => Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::NotImplemented,
        )),
    }
}

/// `signFloat(F)`, read from the token. Rounding to nearest never changes a sign (a negative
/// literal that underflows is -0), and the only NaN literal is `NaN`, without a sign.
///
/// `signFloat` is "the value of the sign bit" of a `Float`, a value of an IEEE-like format, in
/// which every value, a NaN included, has a sign bit. A NaN literal (`NaN`, `NaNf`, `NaNpPxE`)
/// names one element of its suffix's format (kk:t90-float-literal-forms (3)), and the description
/// does not say which sign bit it has: at a NaN literal the sign is the point nan-literal-sign
/// (kk:t90-float-literal-forms), read as `super::at_open_point` says. Its decided default
/// `one-positive-nan` gives a positive sign, so `false`: a default-mode run takes it and records
/// it, a strict run stops there, and work in no scope withholds.
///
/// That point is the literal's only. A NaN an operation gives under a row that names no datum
/// (`0.0 /Float 0.0` under float-zero-divisor's `nan-and-negative-zero`, a NaN operand under
/// float-arith-nan-operand's `nan-propagates`, `absFloat` and `--Float` of a NaN under abs-nan,
/// neg-nan and nan-sign-after-negation, [`negation_or_absolute_value`]) is no token: the
/// application stays ([`some_nan`]), so no literal's sign is read at it and `signFloat` of it is
/// left unevaluated, defined (`signFloat` is total, kk:t296-total-silent-hook), nothing recorded
/// (KCore's ruling of 2026-12-04). No hook writes the `NaN` token for such a NaN: where no row
/// gives one (`Infinity +Float -Infinity`), the application is withheld
/// ([`INFINITE_OPERANDS_SILENCE`]).
///
/// At a token of value 0 the sign bit is that of the zero the token names, which
/// kk:t290-float-literal-neg-zero leaves open: the open point float-zero-literal-sign, read as
/// `super::at_open_point` says. `written-sign` gives the written sign; `rest` names no zero, and
/// the application is left unevaluated. A hook writes the zero it computes as the same token, so
/// that zero is read in the same way.
fn float_sign(hook: &str, arguments: &[Term]) -> HookResult<BuiltinResult> {
    use crate::open_point::{ONE_POSITIVE_NAN, OpenPoint, WRITTEN_SIGN};
    let sign = from_token(
        hook,
        arguments,
        |value| bool_term(value.is_sign_negative()),
        |body, _| bool_term(body.starts_with('-')),
    )?;
    let operand = read_float(hook, &arguments[0])?;
    // A format with a field of 1 is refused by `from_token`, its NaN included.
    let nan = match &operand {
        Some(Operand::Computed(value)) => value.is_nan(),
        Some(Operand::Generic { value, .. }) => value.is_nan(),
        Some(Operand::Uncomputed { body, format, .. }) => {
            !format.has_a_field_of_one() && *body == "NaN"
        }
        None => false,
    };
    if nan {
        let point = OpenPoint::FLOAT_NAN_LITERAL_IDENTITY;
        let reading = crate::open_point::chosen_reading(point, false);
        return super::at_open_point(point, &[reading], &arguments[0], || match reading? {
            ONE_POSITIVE_NAN => Some(super::Stated::Answer(BuiltinResult::Value(bool_term(
                false,
            )))),
            _ => None,
        });
    }
    let zero = match operand {
        Some(Operand::Computed(_) | Operand::Generic { .. }) => zero_token(&arguments[0]),
        Some(Operand::Uncomputed { body, format, .. }) => {
            !format.has_a_field_of_one() && zero_body(body)
        }
        None => false,
    };
    if !zero {
        return Ok(sign);
    }
    let point = OpenPoint::FLOAT_ZERO_LITERAL_SIGN;
    let reading = crate::open_point::chosen_reading(point, false);
    super::at_open_point(point, &[reading], &arguments[0], || match reading? {
        WRITTEN_SIGN => Some(super::Stated::Answer(sign)),
        _ => None,
    })
}

/// Whether `body`, a token's body in FLOAT-SYNTAX without its suffix, is a decimal of value 0:
/// a mantissa of zero digits, whatever its sign and exponent.
fn zero_body(body: &str) -> bool {
    let unsigned = body.strip_prefix(['+', '-']).unwrap_or(body);
    let mantissa = unsigned.split(['e', 'E']).next().unwrap_or_default();
    mantissa.contains('0') && mantissa.chars().all(|digit| matches!(digit, '0' | '.'))
}

/// Whether `term`, a Float domain value, is a token of value 0 ([`zero_body`]): a literal whose
/// decimal is 0, or the token a hook writes for a zero it computes. A nonzero decimal that rounds
/// to a zero, `-1.0e-400`, is no zero token: it names the zero of its sign, which the rounding
/// determines (`docs/amendments.md`, AM-8).
fn zero_token(term: &Term) -> bool {
    let TermKind::DomainValue { value, .. } = term.kind() else {
        return false;
    };
    value
        .as_utf8()
        .is_ok_and(|token| zero_body(split_token(token).0))
}

/// An integral rounding (`direction`), whose value `operation` computes from a binary32 or
/// binary64 value and [`generic::integral`] from a value of any other format whose fields are at
/// least 2; at an operand of a format with a field of 1 the unsupported-hook outcome. Where the
/// integer lies past the format's finite range it is read as [`integer_past_range`] says.
///
/// Where the integer the sentence names is 0 (`floorFloat` at a zero or a positive operand below
/// 1, `ceilFloat` at a zero or a negative one above -1, `truncFloat` at a zero or an operand
/// strictly between -1 and 1), the value is 0, of which kk:t247-float-round-integral states no
/// sign: the sentences name "the next lowest (highest, closest) floating-point value which is an
/// integer", a value, and both zeros have the value 0 (`0.0 ==Float -0.0`, domains.md:1638), so
/// they name neither zero (t247's statement and (4)). That is a zero of the operand's format
/// whose sign no sentence states ([`zero_of_unstated_sign`]), whichever zero a zero operand is,
/// so no zero token's sign is read there and no open point is met. Every nonzero integer is the
/// value of one datum, which the application gives (t247 (4)); a nonzero result comes only from a
/// nonzero operand, which no zero token is.
fn unary(
    hook: &str,
    arguments: &[Term],
    operation: impl Fn(KFloat) -> KFloat,
    direction: generic::Integral,
) -> HookResult<BuiltinResult> {
    expect_arity(hook, arguments, 1)?;
    let Some(value) = read_float(hook, &arguments[0])? else {
        return Ok(BuiltinResult::NotApplicable);
    };
    // At a NaN the three sentences (domains.md:1583-1588) name an integer next to the operand's
    // value, and a NaN is no number (1541), so they have no referent; kk:t247-float-round-integral
    // rules integral values and kk:t143-float-special-operands's floor-infinity an infinity. A
    // silence of described hooks, withheld (KCore's ruling 2026-12-04): K declares the three
    // total (1610-1612), which makes the application defined (one Float no sentence names,
    // kk:t296-total-silent-hook); a redeclaration that is not total leaves it unknown.
    if nan_operand(&value) {
        return Ok(super::withheld_at_a_silence(
            "an integral rounding of a NaN, at which no sentence states a value \
             (kk:t247-float-round-integral)"
                .to_owned(),
        ));
    }
    fn integer<W: Datum>(hook: &str, result: W) -> BuiltinResult {
        if result.zero() {
            zero_of_unstated_sign(hook, INTEGRAL_ZERO)
        } else {
            BuiltinResult::Value(datum_term(&result))
        }
    }
    match value {
        Operand::Computed(value) => Ok(integer(hook, operation(value))),
        Operand::Generic { value, .. } => match generic::integral(&value, direction) {
            Ok(generic::Integer::Value(result)) => Ok(integer(hook, result)),
            Ok(generic::Integer::PastRange { negative }) => {
                integer_past_range(&value.format, negative, &arguments[0])
            }
            Err(_) => Ok(beyond_bound(hook, &value.format)),
        },
        Operand::Uncomputed {
            format,
            oversized: true,
            ..
        } => Ok(beyond_bound(hook, &format)),
        Operand::Uncomputed { format, .. } => Ok(uncomputed_operands(hook, &[&format])),
    }
}

/// The value `result` of a hook, computed by `compute` from `operands`, each beside the argument
/// it is read from. A token of value 0 names one of the two zeros of its format, and
/// kk:t290-float-literal-neg-zero leaves open which: `result` rests on it exactly where
/// `compute` gives another datum once the operands written as one zero token are read as the
/// other zero (each such token alone, or both), or gives none (`None`): no one datum that every
/// model gives at both readings, as where the description states a value at one zero and leaves
/// the other's open. There the application is the open point
/// float-zero-literal-sign, read as `super::at_open_point` says: `written-sign` gives `result`,
/// computed from the written signs, and `rest` names no zero, so the application is left
/// unevaluated. Operands written as one token are one term and name one datum, so
/// `0.0 -Float 0.0` and `0.0 +Float 1.0` read nothing: their results are the same datum
/// whichever zero the token names. A hook writes the zero it computes as the same token, so that
/// zero is read in the same way.
fn at_zero_operand_signs<V: Datum, W: Datum>(
    operands: &[(V, &Term)],
    result: W,
    compute: impl Fn(&[V]) -> Option<W>,
) -> HookResult<BuiltinResult> {
    use crate::open_point::{OpenPoint, WRITTEN_SIGN};
    let Some(at) = resting_zero(operands, &result, compute) else {
        return Ok(BuiltinResult::Value(datum_term(&result)));
    };
    let point = OpenPoint::FLOAT_ZERO_LITERAL_SIGN;
    let reading = crate::open_point::chosen_reading(point, false);
    super::at_open_point(point, &[reading], at, || match reading? {
        WRITTEN_SIGN => Some(super::Stated::Answer(BuiltinResult::Value(datum_term(
            &result,
        )))),
        _ => None,
    })
}

/// The first zero-token operand among `operands` ([`zero_token`]) where `result`, computed by
/// `compute` from the operands at their written signs, rests on which zero the tokens name (as
/// [`at_zero_operand_signs`] says), or `None` where it does not.
fn resting_zero<'t, V: Datum, W: Datum>(
    operands: &[(V, &'t Term)],
    result: &W,
    compute: impl Fn(&[V]) -> Option<W>,
) -> Option<&'t Term> {
    // The zero tokens among the operands, each once: an operand that is not a zero token
    // ([`zero_token`]) names one datum, a nonzero decimal that rounds to a zero among them.
    let zero_of = |(value, term): &(V, &Term)| zero_token(term).then(|| value.token());
    let mut zeros: Vec<String> = Vec::new();
    for token in operands.iter().filter_map(zero_of) {
        if !zeros.contains(&token) {
            zeros.push(token);
        }
    }
    let written = result.token();
    let rests_on_a_sign = (1..1_u32 << zeros.len()).any(|flipped| {
        let variant: Vec<V> = operands
            .iter()
            .map(|operand| {
                match zero_of(operand)
                    .and_then(|token| zeros.iter().position(|zero| *zero == token))
                {
                    Some(index) if flipped & (1 << index) != 0 => operand.0.flipped(),
                    _ => operand.0.clone(),
                }
            })
            .collect();
        compute(&variant).is_none_or(|value| value.token() != written)
    });
    if !rests_on_a_sign {
        return None;
    }
    let at = operands
        .iter()
        .find(|(_, term)| zero_token(term))
        .map(|(_, term)| *term)
        .expect("a result resting on a zero's sign has a zero operand");
    Some(at)
}

/// `--Float X` or `absFloat(X)` (`hook`). At a finite nonzero `X` the description states `-x` and
/// `|x|` (`domains.md`:1552, :1578), which the evaluator computes. At a zero of the points
/// abs-zero and neg-zero of kk:t143-float-special-operands (every zero for `absFloat`, every
/// zero but binary64's `0.0` for `--Float`, whose negation :1554 states) the value is the reading
/// the parameter's choice takes, read as `super::at_open_point` says: a default-mode run takes
/// `abs-positive-zero` (`neg-flip-zero`) and records it; a strict run stops there. An infinity
/// and a NaN are the points abs-infinity and abs-nan (neg-infinity and neg-nan), read alike:
/// `abs-infinity` gives the positive infinity of the operand's format, `neg-infinity` the
/// infinity of the other sign, and `abs-nan` and `neg-nan` a NaN of the operand's format whose
/// datum neither names: the application left unevaluated, defined (`super::Stated::Unnamed`).
/// `--Float` of a NaN also reads nan-sign-after-negation, which NaN that is, whose one reading
/// `rest` names none either.
fn negation_or_absolute_value(hook: &str, arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity(hook, arguments, 1)?;
    match read_float(hook, &arguments[0])? {
        Some(Operand::Computed(value)) => negation_or_absolute_value_of(hook, arguments, value),
        // Exact at every format: the sign alone changes.
        Some(Operand::Generic { value, .. }) => {
            negation_or_absolute_value_of(hook, arguments, value)
        }
        _ => inspect(hook, arguments, |value| {
            float_term(if hook == "FLOAT.abs" {
                value.abs()
            } else {
                value.neg()
            })
        }),
    }
}

/// [`negation_or_absolute_value`] at the operand `value` the evaluator reads.
fn negation_or_absolute_value_of<V: Datum>(
    hook: &str,
    arguments: &[Term],
    value: V,
) -> HookResult<BuiltinResult> {
    use crate::open_point::{
        ABS_INFINITY, ABS_NAN, ABS_POSITIVE_ZERO, KEEPS_ZERO, NEG_FLIP_ZERO, NEG_INFINITY,
        NEG_KEEPS_ZERO, NEG_NAN, OpenPoint, WRITTEN_SIGN,
    };
    let absolute = hook == "FLOAT.abs";
    let operation = |value: &V| {
        if absolute {
            value.absolute()
        } else {
            value.flipped()
        }
    };
    let Some(point) = special_operand_point(hook, &value) else {
        return Ok(BuiltinResult::Value(datum_term(&operation(&value))));
    };
    let reading = crate::open_point::chosen_reading(point, false);
    // Every reading but `abs-positive-zero` gives a zero that rests on the operand's: which zero
    // its token names is float-zero-literal-sign's point, read with this one. Under that point's
    // `rest` the result is a zero the text does not name: the application is left unevaluated.
    // An operand that is no zero token (`-1.0e-400`) names a zero of determined sign.
    let sign_point = OpenPoint::FLOAT_ZERO_LITERAL_SIGN;
    let sign = (zero_token(&arguments[0])
        && matches!(reading, Some(NEG_FLIP_ZERO | KEEPS_ZERO | NEG_KEEPS_ZERO)))
    .then(|| crate::open_point::chosen_reading(sign_point, false));
    // neg-nan states only that `--Float` of a NaN is a NaN of the operand's format; which one,
    // its sign and whether it is the element the format's NaN literal names, is
    // nan-sign-after-negation's point, read with it, whose one reading is `rest`
    // (kk:t143-float-special-operands (c)): one NaN datum of the format no sentence names. So
    // is abs-nan's answer ("which NaN datum is not said"). The application left unevaluated,
    // defined, is that answer ([`super::Stated::Unnamed`]); the format's NaN literal's element
    // would name a datum neither reading names.
    let negated_nan_point = OpenPoint::FLOAT_NAN_SIGN_AFTER_NEGATION;
    let negated_nan = (point == OpenPoint::FLOAT_NEG_NAN)
        .then(|| crate::open_point::chosen_reading(negated_nan_point, false));
    let mut readings = vec![(point, reading)];
    readings.extend(sign.map(|sign| (sign_point, sign)));
    readings.extend(negated_nan.map(|negated| (negated_nan_point, negated)));
    super::at_open_points(point, &readings, &arguments[0], || {
        if let Some(sign) = sign
            && sign? != WRITTEN_SIGN
        {
            return Some(super::Stated::Nothing);
        }
        if let Some(negated) = negated_nan
            && negated? != crate::open_point::REST
        {
            return None;
        }
        let answer = match reading? {
            ABS_NAN | NEG_NAN => return Some(super::Stated::Unnamed),
            ABS_POSITIVE_ZERO => value.zero_of(false),
            NEG_FLIP_ZERO => value.flipped(),
            KEEPS_ZERO | NEG_KEEPS_ZERO => value.clone(),
            ABS_INFINITY => value.infinity_of(false),
            NEG_INFINITY => value.infinity_of(!value.sign_negative()),
            _ => return None,
        };
        Some(super::Stated::Answer(BuiltinResult::Value(datum_term(
            &answer,
        ))))
    })
}

/// The point of kk:t143-float-special-operands that `value`, the operand of `absFloat`,
/// `--Float` or `floorFloat` (`hook`), is at, if any: a zero (abs-zero; neg-zero, but at
/// binary64's `0.0`, whose negation `domains.md`:1554 states), an infinity (abs-infinity,
/// neg-infinity, floor-infinity) or a NaN (abs-nan, neg-nan). The text states the absolute value
/// and the negation of a number (:1552, :1578) and the next lowest integer of one; a NaN is no
/// number and an infinity has no next lowest integer, and both zeros have the value 0 (:1638),
/// so these are where the value is the reading the parameter's choice takes. `floorFloat` of a
/// NaN or a zero is IEEE 754's roundToIntegral (`docs/amendments.md`, AM-6).
fn special_operand_point(hook: &str, value: &impl Datum) -> Option<OpenPoint> {
    let stated_negation = value.is_binary64() && !value.sign_negative();
    Some(match hook {
        "FLOAT.abs" if value.zero() => OpenPoint::FLOAT_ABS_ZERO,
        "FLOAT.abs" if value.infinite() => OpenPoint::FLOAT_ABS_INFINITY,
        "FLOAT.abs" if value.not_a_number() => OpenPoint::FLOAT_ABS_NAN,
        "FLOAT.neg" if value.zero() && !stated_negation => OpenPoint::FLOAT_NEG_ZERO,
        "FLOAT.neg" if value.infinite() => OpenPoint::FLOAT_NEG_INFINITY,
        "FLOAT.neg" if value.not_a_number() => OpenPoint::FLOAT_NEG_NAN,
        "FLOAT.floor" if value.infinite() => OpenPoint::FLOAT_FLOOR_INFINITY,
        _ => return None,
    })
}

/// `floorFloat(X)` (`hook`): IEEE 754's roundToIntegral toward negative infinity
/// (`docs/amendments.md`, AM-6), but at an infinity, the point floor-infinity of
/// kk:t143-float-special-operands, read as `super::at_open_point` says: `signed-limits`, the
/// default, gives the infinity itself, and `nan-and-negative-zero` a NaN, which datum not named
/// (the reading says "give NaN" and names no datum, so no `NaN` token is written for it and
/// `signFloat` of it reads no literal's sign): the application left unevaluated, defined
/// (`super::Stated::Unnamed`). Elsewhere it is [`unary`], whose zero result is a zero of unstated
/// sign.
fn floor(hook: &str, arguments: &[Term]) -> HookResult<BuiltinResult> {
    use crate::open_point::{NAN_AND_NEGATIVE_ZERO, SIGNED_LIMITS};
    expect_arity(hook, arguments, 1)?;
    // At the point: the point, and the infinity itself as a term.
    fn at_point<V: Datum>(hook: &str, value: &V) -> Option<(OpenPoint, Term)> {
        special_operand_point(hook, value).map(|point| (point, datum_term(value)))
    }
    let Some((point, itself)) =
        read_float(hook, &arguments[0])?.and_then(|operand| match operand {
            Operand::Computed(value) => at_point(hook, &value),
            Operand::Generic { value, .. } => at_point(hook, &value),
            Operand::Uncomputed { .. } => None,
        })
    else {
        return unary(hook, arguments, KFloat::floor, generic::Integral::Floor);
    };
    let reading = crate::open_point::chosen_reading(point, false);
    super::at_open_point(point, &[reading], &arguments[0], || match reading? {
        SIGNED_LIMITS => Some(super::Stated::Answer(BuiltinResult::Value(itself))),
        NAN_AND_NEGATIVE_ZERO => Some(super::Stated::Unnamed),
        _ => None,
    })
}

/// The point of kk:t143-float-special-operands that `hook` over `left` and `right`, two operands
/// of one format, is at, and the case's pick under the policy `per-case`:
///
/// - zero-divisor: `/Float` at a zero divisor, where the quotient sentence (:1556-1558) supplies
///   no value. A dividend with a sign and no zero value, a finite nonzero or an infinite one, has
///   a quotient sign, and its case picks `signed-limits`; a zero or NaN dividend has none, and
///   its case picks `nan-and-negative-zero`.
/// - zero-result-sign: a zero result of `+Float` or `-Float` over two finite operands, which have
///   the value 0 exactly where the addends (the subtrahend negated) cancel; the result's value is
///   0, which both zeros have (:1638), and the text gives no sign, but binary64's
///   `0.0 -Float 0.0`, whose positive zero :1553 states, which is no instance. A sum of two
///   negative zeros picks `nan-and-negative-zero`; every other such sum picks `signed-limits`.
fn binary_point<V: Datum>(hook: &str, left: &V, right: &V) -> Option<(OpenPoint, &'static str)> {
    if !left.same_format(right) {
        return None;
    }
    special_values_point(hook, left, right)
}

/// [`binary_point`] at the values of `left` and `right`, formats aside: the point the same
/// operation at one format is at those values ([`one_format_answer`] reads it at two formats).
/// Each point's argument is about values alone, a zero divisor, a NaN or zero dividend, and two
/// finite operands that cancel (equal numbers, compared by value at any two formats), but the
/// stated difference, which is binary64's `0.0 -Float 0.0`: two binary64 operands, so no pair of
/// two formats is it (`0.0f -Float 0.0` is the point).
fn special_values_point<V: Datum>(
    hook: &str,
    left: &V,
    right: &V,
) -> Option<(OpenPoint, &'static str)> {
    use crate::open_point::{NAN_AND_NEGATIVE_ZERO, SIGNED_LIMITS};
    match hook {
        "FLOAT.div" if right.zero() => Some((
            OpenPoint::FLOAT_ZERO_DIVISOR,
            if left.zero() || left.not_a_number() {
                NAN_AND_NEGATIVE_ZERO
            } else {
                SIGNED_LIMITS
            },
        )),
        "FLOAT.add" | "FLOAT.sub" => {
            let subtract = hook == "FLOAT.sub";
            // The second addend's sign: the subtrahend's, flipped.
            let right_negative = right.sign_negative() != subtract;
            let cancels = left.finite()
                && right.finite()
                && if subtract {
                    left.same_value(right)
                } else {
                    left.same_value(&right.flipped())
                };
            let stated = subtract
                && left.is_binary64()
                && right.is_binary64()
                && left.zero()
                && !left.sign_negative()
                && !right.sign_negative();
            let negative_zeros = left.zero() && left.sign_negative() && right_negative;
            (cancels && !stated).then_some((
                OpenPoint::FLOAT_ZERO_RESULT_SIGN,
                if negative_zeros {
                    NAN_AND_NEGATIVE_ZERO
                } else {
                    SIGNED_LIMITS
                },
            ))
        }
        _ => None,
    }
}

/// `hook` (`operation`) over `operands`, the left and the right operand each beside the argument
/// it is read from, at `point` ([`binary_point`], whose case picks `pick`), read as
/// `super::at_open_point` says, at the divisor or the second operand. The value is the one
/// [`point_value`] gives at the reading. Where that value rests on which zero an operand's zero
/// token names ([`resting_zero`]: `1.0 /Float 0.0` is +inf at +0 and -inf at -0), the
/// application also reads float-zero-literal-sign, as [`at_zero_operand_signs`] does, and both
/// readings are recorded, or stopped at, together: `written-sign` gives the value at the written
/// signs, and `rest` names no zero, so the application is left as `rest` leaves it.
fn binary_at_point<V: Datum>(
    hook: &str,
    operation: BinaryOperation,
    point: OpenPoint,
    pick: &'static str,
    operands: &[(V, &Term); 2],
) -> HookResult<BuiltinResult> {
    use crate::open_point::WRITTEN_SIGN;
    let [(left, _), (right, at)] = operands;
    let reading = crate::open_point::per_case_reading(point, pick);
    let answer = reading.and_then(|reading| point_value(point, reading, left, right));
    let sign_point = OpenPoint::FLOAT_ZERO_LITERAL_SIGN;
    let sign = answer
        .as_ref()
        .and_then(|answer| {
            resting_zero(operands, answer, |operands| {
                binary_value(hook, operation, &operands[0], &operands[1])
            })
        })
        .map(|_| crate::open_point::chosen_reading(sign_point, false));
    let mut readings = vec![(point, reading)];
    readings.extend(sign.map(|sign| (sign_point, sign)));
    super::at_open_points(point, &readings, at, || {
        if let Some(sign) = sign
            && sign? != WRITTEN_SIGN
        {
            return Some(super::Stated::Nothing);
        }
        let answer = answer.as_ref()?;
        // A NaN no datum of which the reading names ("a zero divisor ... gives NaN"): the
        // application stays, a NaN of the operands' format ([`some_nan`]), not the `NaN` token,
        // whose datum, and sign, would be the literal's.
        if answer.not_a_number() {
            return Some(super::Stated::Unnamed);
        }
        Some(super::Stated::Answer(BuiltinResult::Value(datum_term(
            answer,
        ))))
    })
}

/// The value `reading` gives at `point` ([`binary_point`]) over `left` and `right`. At
/// zero-divisor `signed-limits` gives the infinity of the quotient's sign, which a zero or NaN
/// dividend does not have (krust computes nothing of it there: `None`), and
/// `nan-and-negative-zero` the format's NaN; at zero-result-sign `signed-limits` gives the
/// positive zero and `nan-and-negative-zero` the negative zero of the format.
fn point_value<V: Datum>(point: OpenPoint, reading: &str, left: &V, right: &V) -> Option<V> {
    use crate::open_point::{NAN_AND_NEGATIVE_ZERO, SIGNED_LIMITS};
    let divides = point == OpenPoint::FLOAT_ZERO_DIVISOR;
    Some(match reading {
        SIGNED_LIMITS if divides => {
            if left.zero() || left.not_a_number() {
                return None;
            }
            left.infinity_of(left.sign_negative() != right.sign_negative())
        }
        SIGNED_LIMITS => left.zero_of(false),
        NAN_AND_NEGATIVE_ZERO if divides => left.nan_of(),
        NAN_AND_NEGATIVE_ZERO => left.zero_of(true),
        _ => return None,
    })
}

/// `rootFloat(F, N)` at a negative zero `F` and N >= 1, the one caller's case, under row
/// float-root-zero-sign's `operand-sign`: `F` itself. Under a `choice_sampling` seed, outside the
/// domain the description covers ([`root_outside_domain`]: an even N) the value is the one the
/// seed chooses (class `outside-domain`): that zero, or the other zero of the format. Every model
/// gives a zero there (kk:t819-float-root-off-domain (5)); the seed's other value is the seed's
/// alternative, never Default's. Moved: the seed's own value was IEEE `rootn`'s positive zero
/// (cause: FLOATROOT) and its other the format's NaN token, which no reading gives at a zero
/// (cause: FLOATROWS-5 item 0).
fn sampled_root(value: KFloat, degree: &BigInt) -> KFloat {
    let Some(seed) = choice_sampling::seed() else {
        return value;
    };
    if root_described(value.as_f64(), degree) {
        return value;
    }
    choice_sampling::taken(super::ChosenClass::OutsideDomain);
    if !choice_sampling::bit(seed) {
        return value;
    }
    debug_assert!(value.as_f64() == 0.0, "a root of a zero is a zero");
    value.neg()
}

/// Whether `root`, a nonzero finite float, raised to the positive `degree` is exactly `radicand`
/// in magnitude: whether the real Nth root of `radicand`'s magnitude is `root`'s value. Both are
/// binary64 values (a binary32 one embedded exactly). Written `m * 2^e` with `m` odd, `root^N`
/// is `m^N * 2^(e*N)` with `m^N` odd, so it equals `radicand`'s `m' * 2^e'` exactly where
/// `m^N = m'` and `e*N = e'`. At `m > 1`, `m^N` is at most `m'`, below 2^53, so `N` is below 64
/// wherever they can agree.
fn exact_root(radicand: f64, root: f64, degree: &BigInt) -> bool {
    // `value`, positive, finite and nonzero, as an odd significand and an exponent.
    fn odd_significand(value: f64) -> (u64, i64) {
        let bits = value.abs().to_bits();
        let field = i64::try_from((bits >> 52) & 0x7ff).expect("an 11-bit field");
        let fraction = bits & ((1_u64 << 52) - 1);
        let (significand, exponent) = if field == 0 {
            (fraction, -1074)
        } else {
            (fraction | (1_u64 << 52), field - 1075)
        };
        let zeros = significand.trailing_zeros();
        (significand >> zeros, exponent + i64::from(zeros))
    }
    if radicand == 0.0 || root == 0.0 || !radicand.is_finite() || !root.is_finite() {
        return false;
    }
    let (radicand_significand, radicand_exponent) = odd_significand(radicand);
    let (root_significand, root_exponent) = odd_significand(root);
    if BigInt::from(root_exponent) * degree != BigInt::from(radicand_exponent) {
        return false;
    }
    if root_significand == 1 {
        return radicand_significand == 1;
    }
    degree
        .to_u32()
        .filter(|degree| *degree < 64)
        .is_some_and(|degree| {
            BigInt::from(root_significand).pow(degree) == BigInt::from(radicand_significand)
        })
}

/// Why `rootFloat` at a negative operand and an even N is withheld.
const ROOT_OF_A_NEGATIVE: &str = "an even root of a negative value, which no real number is \
     (kk:t819-float-root-off-domain (4), kk:t844-float-root-special-operands (6))";

/// `rootFloat` at a NaN `operand` and N >= 1: kk:t844-float-root-special-operands's point
/// nan-operand, row float-root-nan-operand ([`nan_operand_row`]): `nan-propagates`, the
/// registry's default, a NaN of the operand's format.
fn root_at_a_nan(operand: &Term) -> HookResult<BuiltinResult> {
    nan_operand_row(OpenPoint::FLOAT_ROOT_NAN_OPERAND, operand)
}

/// `rootFloat` at an infinite `operand` (written `itself`) and N >= 1, `-Infinity` only at an
/// odd N: kk:t844-float-root-special-operands's point infinite-operand, row
/// float-root-infinite-operand. Its readings are stated under kk:t144-float-comparisons's `ends`
/// (row float-infinity-token-order, [`OpenPoint::stated_under`]), so the application reads both
/// ([`beside_its_premise`]): `infinity-limit`, the default, gives the operand itself (the root's
/// limit toward that end of the order); `unnamed-or-none` states nothing, the application left
/// as `rest` leaves it. A default-mode run records both rows; a strict run stops at the premise
/// first; work in no scope withholds.
fn root_at_an_infinity(itself: Term, operand: &Term) -> HookResult<BuiltinResult> {
    use crate::open_point::INFINITY_LIMIT;
    let point = OpenPoint::FLOAT_ROOT_INFINITE_OPERAND;
    let reading = crate::open_point::chosen_reading(point, false);
    let readings: Vec<_> = beside_its_premise(point, reading).collect();
    super::at_open_points(point, &readings, operand, || match reading? {
        INFINITY_LIMIT => Some(super::Stated::Answer(BuiltinResult::Value(itself))),
        _ => None,
    })
}

fn root(hook: &str, arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity(hook, arguments, 2)?;
    let Some(value) = read_float(hook, &arguments[0])? else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let Some(degree) = read_int(&arguments[1]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    // At N <= 0 "the Nth root" names no root (kk:t819-float-root-off-domain (6)), whatever the
    // operand, a NaN or an infinity included (kk:t844-float-root-special-operands (3), (7): the
    // index is taken first). The text states neither a value nor that there is none, rootFloat
    // being no total function, and no entry or registry row gives a reading there: a silence,
    // withheld, nothing read or recorded, no stop. Before, krust gave IEEE `rootn`'s value (a
    // NaN, an infinity at a zero), which no sentence states, and then t468's row, which rules
    // the world hooks' results, not this silence.
    if !degree.is_positive() {
        return Ok(super::withheld_at_a_silence(
            "rootFloat at a degree N <= 0, where the sentence names no root \
             (kk:t819-float-root-off-domain (6), kk:t844-float-root-special-operands (3))"
                .to_owned(),
        ));
    }
    // At a NaN and N >= 1, of every format the evaluator reads: kk:t844-float-root-special-operands's
    // point nan-operand ([`root_at_a_nan`]).
    if nan_operand(&value) {
        return root_at_a_nan(&arguments[0]);
    }
    // At Infinity and N >= 1, or -Infinity and an odd N, of every format the evaluator reads:
    // t844's point infinite-operand ([`root_at_an_infinity`]). -Infinity at an even N is t844
    // (6)'s silence, withheld below as every negative operand at an even N is.
    let infinity = match &value {
        Operand::Computed(value) if value.infinite() => {
            Some((datum_term(value), value.sign_negative()))
        }
        Operand::Generic { value, .. } if value.infinite() => {
            Some((datum_term(value), value.sign_negative()))
        }
        _ => None,
    };
    if let Some((itself, negative)) = infinity
        && (!negative || degree.magnitude().bit(0))
    {
        return root_at_an_infinity(itself, &arguments[0]);
    }
    let value = match value {
        Operand::Computed(value) => value,
        // A negative value of another format at an even N, -Infinity included, is the silence
        // withheld below, whatever the format: no evaluator is owed there.
        Operand::Generic { value, .. }
            if value.sign_negative() && !value.zero() && !degree.magnitude().bit(0) =>
        {
            return Ok(super::withheld_at_a_silence(ROOT_OF_A_NEGATIVE.to_owned()));
        }
        Operand::Generic { value, .. } => {
            return Ok(arbitrary_format_arithmetic(
                hook,
                &value.format,
                &value.format,
            ));
        }
        Operand::Uncomputed {
            format,
            oversized: true,
            ..
        } => return Ok(beyond_bound(hook, &format)),
        Operand::Uncomputed { format, .. } => return Ok(uncomputed_operands(hook, &[&format])),
    };
    let x = value.as_f64();
    // At a negative operand and an even N no real number is a root (t819 (4)), and at -Infinity
    // and an even N no real near that end has one (kk:t844-float-root-special-operands (6)): the
    // text states neither a value nor that there is none, rootFloat being no total function, and
    // no entry or registry row gives a reading, so the silence is withheld as at N <= 0 above.
    // `sqrtFloat(-4.0)` is `rootFloat(-4.0, 2)` by its rule (domains.md:1671). Before, krust gave
    // IEEE `rootn`'s NaN there, which no sentence states.
    if x < 0.0 && !degree.magnitude().bit(0) {
        return Ok(super::withheld_at_a_silence(ROOT_OF_A_NEGATIVE.to_owned()));
    }
    // A nonzero finite operand at N >= 1, positive or negative at an odd N: the real root r
    // (t522 (3), t819 (3)). Where r is the value of a datum of the operand's format, that datum,
    // under every reading, nothing recorded (`rootFloat(4.0, 2)` is 2.0, `rootFloat(-8.0, 3)`
    // -2.0). Where it is the value of no datum (t522 (4), t819 (3): `rootFloat(2.0, 2)`,
    // `rootFloat(-2.0, 3)`), the point of kk:t843-float-root-inexact, row
    // float-root-inexact-rounding: `nearest-even`, the registry's default, gives the datum
    // nearest the root, which `KFloat::root` computes correctly rounded; a default-mode run
    // records it, a strict run stops; `unnamed-or-none` states nothing. Before, krust gave that
    // datum silently (AM-4, AM-11), reading no row.
    if x != 0.0 {
        use crate::open_point::NEAREST_EVEN;
        let root = value.root(&degree);
        if exact_root(x, root.as_f64(), &degree) {
            return Ok(BuiltinResult::Value(datum_term(&root)));
        }
        let point = OpenPoint::FLOAT_ROOT_INEXACT_ROUNDING;
        let reading = crate::open_point::chosen_reading(point, false);
        return super::at_open_point(point, &[reading], &arguments[0], || match reading? {
            NEAREST_EVEN => Some(super::Stated::Answer(BuiltinResult::Value(datum_term(
                &root,
            )))),
            _ => None,
        });
    }
    // A zero at N >= 1 (t819 (5)). The root of 0 is 0, so the one question is which zero, row
    // float-root-zero-sign's: `operand-sign`, the default, gives the operand itself;
    // `exact-value-sign` the positive zero. At the positive zero both give it, and the row is not
    // read: the result rests only on which zero a zero token names (float-zero-literal-sign),
    // since the other zero's root is the row's question, no one datum every model gives.
    if !value.sign_negative() {
        return at_zero_operand_signs(&[(value, &arguments[0])], value, |operands| {
            (!operands[0].sign_negative()).then_some(operands[0])
        });
    }
    // At the negative zero the readings part, so the row is read, at every N >= 1. Under
    // `operand-sign` the result is the operand, so it rests on which zero a zero token names as
    // well (the other zero's root is the positive zero under every reading): that point is read
    // with this one, and its `rest` names no zero, as at `--Float` of a zero.
    use crate::open_point::{OPERAND_SIGN, WRITTEN_SIGN};
    let point = OpenPoint::FLOAT_ROOT_ZERO_SIGN;
    let reading = crate::open_point::chosen_reading(point, false);
    let sign_point = OpenPoint::FLOAT_ZERO_LITERAL_SIGN;
    let sign = (zero_token(&arguments[0]) && reading == Some(OPERAND_SIGN))
        .then(|| crate::open_point::chosen_reading(sign_point, false));
    let mut readings = vec![(point, reading)];
    readings.extend(sign.map(|sign| (sign_point, sign)));
    // A seed's choice is made before the point is answered, as every sampled value is.
    let sampled = sampled_root(value, &degree);
    super::at_open_points(point, &readings, &arguments[0], || {
        if let Some(sign) = sign
            && sign? != WRITTEN_SIGN
        {
            return Some(super::Stated::Nothing);
        }
        match reading? {
            OPERAND_SIGN => Some(super::Stated::Answer(BuiltinResult::Value(datum_term(
                &sampled,
            )))),
            _ => None,
        }
    })
}

/// `roundFloat`, `Int2Float`, `maxValueFloat` or `minValueFloat` at the format arguments
/// `precision` and `exponent_bits`, one of which is an integer that is not positive: the open
/// point float-format-nonpositive-field (kk:t442-float-nonpositive-format-field), at the first
/// such field. None of the four is `total`, and at a zero or a negative field K's text states neither
/// a value nor that there is none, whatever the other arguments are; the reading `no-value`
/// gives none, which a default-mode run takes and records (`super::absent_at_open_point`).
///
/// `prose-form` states nothing here: "The value at either is as rest leaves it"
/// (t442-float-nonpositive-format-field/entry.toml:118). `productions` states nothing where a
/// field is negative, which no literal's suffix writes, so no format is named ("The value at a
/// zero field, and at a negative field, is as rest leaves it", :112). With no field negative, a
/// zero field names a format of the literal syntax under `productions`, and the application is
/// "to be data of p0x11" (:113): a value of a format krust has no datum of, which the
/// application left unevaluated does not state, so that reading computes nothing here.
/// `some-value` states a value it does not name (:130), which krust does not compute either.
fn nonpositive_field(precision: &Term, exponent_bits: &Term) -> HookResult<BuiltinResult> {
    use crate::open_point::{PRODUCTIONS, PROSE_FORM};
    let at = if read_int(precision).is_some_and(|field| !field.is_positive()) {
        precision
    } else {
        exponent_bits
    };
    let negative = [precision, exponent_bits]
        .into_iter()
        .any(|field| read_int(field).is_some_and(|field| field.is_negative()));
    let nothing: &[&'static str] = if negative {
        &[PRODUCTIONS, PROSE_FORM]
    } else {
        &[PROSE_FORM]
    };
    super::absent_at_open_point(
        crate::open_point::OpenPoint::FLOAT_FORMAT_NONPOSITIVE_FIELD,
        crate::open_point::NO_VALUE,
        nothing,
        at,
    )
}

/// `roundFloat` at an infinite `operand`, of sign `negative`, and a target `format` of positive
/// fields with no field of 1: kk:t847-float-round-special-operands's point infinite-operand, row
/// float-round-infinite-operand. Its readings are stated under kk:t144-float-comparisons's `ends`
/// ([`OpenPoint::stated_under`]), so the application reads both ([`beside_its_premise`]):
/// `infinity-kept`, the default, gives the infinity of the operand's sign in the target format
/// (the end of that format's order on the operand's side); `unnamed-or-none` states nothing. A
/// default-mode run records both rows, a strict run stops at the premise first, work in no
/// scope withholds.
fn round_at_an_infinity(
    format: &FloatFormat,
    negative: bool,
    operand: &Term,
) -> HookResult<BuiltinResult> {
    use crate::open_point::INFINITY_KEPT;
    let point = OpenPoint::FLOAT_ROUND_INFINITE_OPERAND;
    let reading = crate::open_point::chosen_reading(point, false);
    let readings: Vec<_> = beside_its_premise(point, reading).collect();
    let kept = datum_term(&FloatValue::infinity(format.clone(), negative));
    super::at_open_points(point, &readings, operand, || match reading? {
        INFINITY_KEPT => Some(super::Stated::Answer(BuiltinResult::Value(kept))),
        _ => None,
    })
}

/// `roundFloat(F, P, E)`. The format arguments are read first: where one is not positive the
/// application is the open point [`nonpositive_field`] whatever `F` is.
fn round(hook: &str, arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity(hook, arguments, 3)?;
    let format = match read_format(&arguments[1], &arguments[2]) {
        FormatArguments::NoFormat => return nonpositive_field(&arguments[1], &arguments[2]),
        FormatArguments::Symbolic => None,
        FormatArguments::Format(format) => Some(format),
    };
    let Some(value) = read_float(hook, &arguments[0])? else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let Some(format) = format else {
        return Ok(BuiltinResult::NotApplicable);
    };
    // At a NaN and positive fields: kk:t847-float-round-special-operands's point nan-operand,
    // row float-round-nan-operand ([`nan_operand_row`]), whose default `nan-propagates` states a
    // NaN of the target format, which datum not named. Moved: a silence, withheld (cause:
    // FLOATROWS-5, t847's decided row). At a target with a field of 1 whether the format has a
    // NaN datum at all is kk:t141-float-thin-formats's question, which krust does not read:
    // withheld as before, nothing read or recorded.
    if nan_operand(&value) && !format.has_a_field_of_one() {
        return nan_operand_row(OpenPoint::FLOAT_ROUND_NAN_OPERAND, &arguments[0]);
    }
    if nan_operand(&value) {
        return Ok(super::withheld_at_a_silence(
            "roundFloat of a NaN, at which no sentence states a value \
             (kk:t142-float-inexact-rounding, kk:t143-float-special-operands)"
                .to_owned(),
        ));
    }
    // At an infinity and positive fields: kk:t847-float-round-special-operands's point
    // infinite-operand ([`round_at_an_infinity`]). Moved: the hook gave the infinity of the
    // operand's sign in the target format reading nothing, a value resting on t847's
    // infinity-kept and t144's ends that no run recorded and a strict run did not stop at
    // (cause: FLOATROWS-6). A target with a field of 1 stays as below, unsupported (no datum of
    // such a format is computed, t141's question).
    if let Some(negative) = end_of_the_order(&value)
        && !format.has_a_field_of_one()
    {
        return round_at_an_infinity(&format, negative, &arguments[0]);
    }
    // IEEE 754's convertFormat under roundTiesToEven, which is the input itself where the input is
    // a datum of the format and float-inexact-conversion's `nearest-even` elsewhere.
    if let Operand::Computed(value) = value
        && format.is_computed()
    {
        let rounded = value.round_to(&format);
        if !same_number(&value.exact(), &rounded.exact()) {
            return inexact_conversion(datum_term(&rounded), &arguments[0]);
        }
        return at_zero_operand_signs(
            &[(value, &arguments[0])],
            value.round_to(&format),
            |operands| Some(operands[0].round_to(&format)),
        );
    }
    let Some(exact) = value.exact() else {
        if let Some(stop) = oversized_operand(hook, &[&value]) {
            return Ok(stop);
        }
        return Ok(uncomputed_operands(hook, &[&value.format()]));
    };
    if format.has_a_field_of_one() {
        return Ok(uncomputed_destination(hook, &format));
    }
    // Every other pair of formats rounds the value held exactly, once ([`round_value`]).
    let Ok(rounded) = round_value(&exact, &format) else {
        return Ok(beyond_bound(hook, &format));
    };
    if !same_number(&exact, &rounded) {
        return inexact_conversion(datum_term(&rounded), &arguments[0]);
    }
    at_zero_operand_signs(&[(exact, &arguments[0])], rounded, |operands| {
        round_value(&operands[0], &format).ok()
    })
}

/// `Int2Float(I, P, E)`. The format arguments are read first: where one is not positive the
/// application is the open point [`nonpositive_field`] whatever `I` is.
fn int_to_float(hook: &str, arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity(hook, arguments, 3)?;
    let format = match read_format(&arguments[1], &arguments[2]) {
        FormatArguments::NoFormat => return nonpositive_field(&arguments[1], &arguments[2]),
        FormatArguments::Symbolic => return Ok(BuiltinResult::NotApplicable),
        FormatArguments::Format(format) => format,
    };
    let Some(integer) = read_int(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    // IEEE 754's convertFromInt under roundTiesToEven: rounded once, an overflow to the infinity
    // of the sign, 0 to `+0` (`docs/amendments.md`, AM-5). Where the integer is a datum of the
    // format that is the integer itself; elsewhere it is float-inexact-conversion's
    // `nearest-even`, asked once the value is computed.
    let (value, exact) = if format.is_binary32() || format.is_binary64() {
        let value = if format.is_binary32() {
            KFloat::Binary32(
                integer
                    .to_f32()
                    .expect("num-bigint defines binary32 conversion for every BigInt"),
            )
        } else {
            KFloat::Binary64(
                integer
                    .to_f64()
                    .expect("num-bigint defines binary64 conversion for every BigInt"),
            )
        };
        (float_term(value), is_integer(&value.exact(), &integer))
    } else if format.has_a_field_of_one() {
        return Ok(uncomputed_destination(hook, &format));
    } else {
        let negative = integer.is_negative();
        let magnitude = integer.magnitude().clone();
        let value = match round_to_format(negative, magnitude, 1_u8.into(), &format) {
            Ok(Rounding::Value(value)) => value,
            Ok(Rounding::Overflow { negative }) => FloatValue::infinity(format.clone(), negative),
            Err(_) => return Ok(beyond_bound(hook, &format)),
        };
        (datum_term(&value), is_integer(&value, &integer))
    };
    if exact {
        return Ok(BuiltinResult::Value(value));
    }
    inexact_conversion(value, &arguments[0])
}

/// The registry row of `Rat2Float` above range: a rational at or past the overflow threshold of
/// its format (rounded with an unbounded exponent, beyond the largest finite value, so `|r|` at
/// or above max + ½ulp). The owner's ruling of kk:t537-rat2float-nearest (4) leaves it open with
/// the decided default `overflow-to-infinity`, as float-literal-above-range at a literal: the
/// infinity of the sign, or, by least distance over the finite values, the largest finite one.
/// That is the row rat2float-above-range, whose readings are `overflow-to-infinity` and
/// `nearest-finite`; [`rat_to_float`] computes both and takes the one it is given.
const RAT2FLOAT_ABOVE_RANGE: OpenPoint = OpenPoint::at("rat2float-above-range");
/// The two readings [`rat_to_float`] gives an answer of past the threshold, checked at compile
/// time against the row and its entry.
const _: [crate::open_point::ParameterReading; 2] = [
    crate::open_point::ParameterReading::at(
        RAT2FLOAT_ABOVE_RANGE,
        crate::open_point::OVERFLOW_TO_INFINITY,
    ),
    crate::open_point::ParameterReading::at(
        RAT2FLOAT_ABOVE_RANGE,
        crate::open_point::NEAREST_FINITE,
    ),
];

/// `#Rat2Float(Num, Dem, P, E)` (hook `FLOAT.rat2float`, rat.md:226), which `Rat2Float`'s two
/// equations apply at an Int (`Dem` 1) and at `< Num, Dem >Rat` (rat.md:227-228): "the nearest
/// floating point number that is representable in a `Float` of a specified number of precision
/// and exponent bits" (rat.md:73-75) to the rational `Num / Dem`
/// (kk:t537-rat2float-nearest). The format is one "represented like an IEEE754 floating-point
/// type" (domains.md:1478-1483), where nearest is IEEE 754's rounding to nearest (the owner's
/// ruling of t537 (4)): the exact rational rounded once, a tie to the even significand,
/// subnormals and below them the zeros (half the least subnormal is a tie, to 0), and a zero of
/// the exact value's sign (`Num` 0 is `+0`: a rational has no `-0`). That is
/// [`round_to_format`], exact on big integers, at every format whose fields are at least 2.
/// These are settled and read no open point. Above range the value is the point
/// [`RAT2FLOAT_ABOVE_RANGE`], whose default gives the infinity of the sign.
///
/// The format arguments are read first, as `Int2Float`'s: a field that is not positive is the
/// open point [`nonpositive_field`] whatever `Num` and `Dem` are. A pair stands for its
/// quotient, "a quotient between two integers" (rat.md:8-9), whatever the denominator's sign and
/// whether or not it is in lowest terms (kk:t827-rat2float-nonpositive-denominator, settled), so
/// at any nonzero `Dem` the value is the float nearest `Num / Dem`: its sign is the quotient's,
/// and `Num` 0 is the rational 0, `+0` at a negative `Dem` too. A zero denominator names no
/// rational and no entry rules the hook there (t827 (7); no registry row names the point
/// either), so the application is the unsupported-hook outcome, claiming no value and no
/// undefinedness.
fn rat_to_float(hook: &str, arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity(hook, arguments, 4)?;
    let format = match read_format(&arguments[2], &arguments[3]) {
        FormatArguments::NoFormat => return nonpositive_field(&arguments[2], &arguments[3]),
        FormatArguments::Symbolic => return Ok(BuiltinResult::NotApplicable),
        FormatArguments::Format(format) => format,
    };
    let (Some(numerator), Some(denominator)) = (read_int(&arguments[0]), read_int(&arguments[1]))
    else {
        return Ok(BuiltinResult::NotApplicable);
    };
    if denominator.is_zero() {
        return Ok(out_of_range(format!(
            "this backend does not evaluate {hook} at a zero denominator: no entry rules the \
             hook there"
        )));
    }
    if format.has_a_field_of_one() {
        return Ok(uncomputed_destination(hook, &format));
    }
    // The quotient's sign; the rational 0 has none, so its float is `+0`.
    let negative = !numerator.is_zero() && numerator.is_negative() != denominator.is_negative();
    let rounding = round_to_format(
        negative,
        numerator.magnitude().clone(),
        denominator.magnitude().clone(),
        &format,
    );
    match rounding {
        Ok(Rounding::Value(value)) => Ok(BuiltinResult::Value(datum_term(&value))),
        Ok(Rounding::Overflow { negative }) => {
            use crate::open_point::{NEAREST_FINITE, OVERFLOW_TO_INFINITY};
            let point = RAT2FLOAT_ABOVE_RANGE;
            let reading = crate::open_point::chosen_reading(point, false);
            super::at_open_point(point, &[reading], &arguments[0], || {
                let value = match reading? {
                    OVERFLOW_TO_INFINITY => FloatValue::infinity(format, negative),
                    NEAREST_FINITE => {
                        let max = largest_finite(&format).ok()?;
                        if negative { max.negated() } else { max }
                    }
                    _ => return None,
                };
                Some(super::Stated::Answer(BuiltinResult::Value(datum_term(
                    &value,
                ))))
            })
        }
        Err(_) => Ok(beyond_bound(hook, &format)),
    }
}

/// Whether `result`, `input` put into a format by `roundFloat`, is the number `input` is: a NaN
/// gives the format's NaN and an infinity the infinity of its sign, data of every format, and a
/// finite value is kept exactly where it is a datum of the format, a zero with its sign. Where it
/// is not, the result is another number, rounded, overflowed to an infinity or underflowed to a
/// zero.
fn same_number(input: &FloatValue, result: &FloatValue) -> bool {
    if input.is_nan() || input.is_infinite() {
        return true;
    }
    let (
        Some((negative, numerator, denominator)),
        Some((kept, result_numerator, result_denominator)),
    ) = (input.ratio(), result.ratio())
    else {
        return false;
    };
    negative == kept && &numerator * &result_denominator == &result_numerator * &denominator
}

/// Whether `result`, `integer` put into a format by `Int2Float`, is that integer: finite, of its
/// magnitude and, but at 0, of its sign. `Int2Float` of 0 is `+0` (`docs/amendments.md`, AM-5),
/// a datum of every format.
fn is_integer(result: &FloatValue, integer: &BigInt) -> bool {
    let Some((negative, numerator, denominator)) = result.ratio() else {
        return false;
    };
    (integer.is_zero() || negative == integer.is_negative())
        && numerator == integer.magnitude() * &denominator
}

/// An `Int2Float` or `roundFloat` whose input is no datum of the target format, so that the
/// conversion gives another number: the open point float-inexact-conversion
/// (kk:t142-float-inexact-rounding), read as `super::at_open_point` says. `rounded`, the input
/// rounded to nearest, ties to even, with an overflow to the infinity and an underflow to the
/// zero of its sign, is what the reading `nearest-even` states, the registry's decided default:
/// a default-mode run takes it, records it and gives `rounded`, a strict run stops at the
/// application, and work that holds in every reading withholds. krust computes no other reading
/// (`down`, `up`), and `rest` states nothing: the application is left unevaluated there. The
/// caller computes `rounded` first, so the point is asked only where the hook answers.
fn inexact_conversion(rounded: Term, at: &Term) -> HookResult<BuiltinResult> {
    use crate::open_point::NEAREST_EVEN;
    let point = OpenPoint::FLOAT_INEXACT_CONVERSION;
    let reading = crate::open_point::chosen_reading(point, false);
    super::at_open_point(point, &[reading], at, || match reading? {
        NEAREST_EVEN => Some(super::Stated::Answer(BuiltinResult::Value(rounded))),
        _ => None,
    })
}

/// `ceilFloat` of a positive float or `floorFloat` of a negative one, at `at`, whose integer
/// (sign `negative`) lies past the finite range of `format`, the operand's format. The sentences
/// name that integer (domains.md:1583-1586), and domains.md:1655-1658 says the two operations
/// round twice where it is not representable in the format: the integer is put into the format
/// as Rat2Float puts an exact value, so the value is kk:t537-rat2float-nearest's point
/// `above-range` (row rat2float-above-range), read as `super::at_open_point` says. Its default
/// `overflow-to-infinity` states the infinity of the integer's sign: a default-mode run takes it,
/// records it and gives that infinity, a strict run stops at the application, and work that
/// holds in every reading withholds. krust computes no other reading (`nearest-finite`), and the
/// application is left unevaluated there.
fn integer_past_range(
    format: &FloatFormat,
    negative: bool,
    at: &Term,
) -> HookResult<BuiltinResult> {
    use crate::open_point::OVERFLOW_TO_INFINITY;
    let point = OpenPoint::RAT2FLOAT_ABOVE_RANGE;
    let reading = crate::open_point::chosen_reading(point, false);
    super::at_open_point(point, &[reading], at, || match reading? {
        OVERFLOW_TO_INFINITY => Some(super::Stated::Answer(BuiltinResult::Value(datum_term(
            &FloatValue::infinity(format.clone(), negative),
        )))),
        _ => None,
    })
}

fn float_to_int(hook: &str, arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity(hook, arguments, 1)?;
    let Some(value) = read_float(hook, &arguments[0])? else {
        return Ok(BuiltinResult::NotApplicable);
    };
    // `Float2Int` is total; NaN and the infinities have no nearest integer, in any format, so
    // the definition does not give its value there: the open point float-to-int-non-finite,
    // decided `rest`. In a format the backend does not compute they are named by the token's
    // body alone, as `isNaN` reads it.
    let no_nearest_integer = || non_finite_to_int(&arguments[0]);
    let value = match value {
        Operand::Computed(value) => value,
        Operand::Uncomputed { body, .. }
            if body == "NaN" || body.strip_prefix(['+', '-']).unwrap_or(body) == "Infinity" =>
        {
            return no_nearest_integer();
        }
        Operand::Generic { value, .. } => return generic_to_int(&value, &arguments[0]),
        Operand::Uncomputed {
            format,
            oversized: true,
            ..
        } => return Ok(beyond_bound(hook, &format)),
        Operand::Uncomputed { format, .. } => return Ok(uncomputed_operands(hook, &[&format])),
    };
    let Some(integer) = value.round_to_integer() else {
        return no_nearest_integer();
    };
    // Under a `choice_sampling` seed, a tie rounds to the integer the seed chooses (class
    // `float-rounding`): k-rust's even one, or the other.
    let exact = value.as_f64();
    if let Some(seed) = choice_sampling::seed()
        && (exact - exact.trunc()).abs() == 0.5
    {
        choice_sampling::taken(super::ChosenClass::FloatRounding);
        if choice_sampling::bit(seed) {
            // A tie is below 2^52 in magnitude, so its nearest integers are exact.
            let above = integer.to_f64().is_some_and(|rounded| rounded > exact);
            return Ok(BuiltinResult::Value(int_term(if above {
                integer - 1
            } else {
                integer + 1
            })));
        }
    }
    Ok(BuiltinResult::Value(int_term(integer)))
}

/// `Float2Int(F)` at a value `F` of a format other than binary32 and binary64, read as the
/// binary path reads one: the nearest integer, a tie to the even one (k-rust's, class
/// `float-rounding`, [`float2int_tie`]) or under a `choice_sampling` seed the one it chooses, and
/// at a NaN or an infinity [`non_finite_to_int`].
fn generic_to_int(value: &FloatValue, at: &Term) -> HookResult<BuiltinResult> {
    let Some((integer, tie)) = value.nearest_integer() else {
        return non_finite_to_int(at);
    };
    if tie && let Some(seed) = choice_sampling::seed() {
        choice_sampling::taken(super::ChosenClass::FloatRounding);
        if choice_sampling::bit(seed) {
            // The other neighbour: below the even one where the even one is above the value.
            let (negative, numerator, denominator) = value.ratio().expect("a finite value");
            let exact = BigInt::from_biguint(
                if negative {
                    num_bigint::Sign::Minus
                } else {
                    num_bigint::Sign::Plus
                },
                numerator,
            );
            let above = &integer * BigInt::from(denominator) > exact;
            return Ok(BuiltinResult::Value(int_term(if above {
                integer - 1
            } else {
                integer + 1
            })));
        }
    }
    Ok(BuiltinResult::Value(int_term(integer)))
}

/// `Float2Int(F)` at a NaN or an infinity `F` (held by `at`): the open point
/// float-to-int-non-finite, decided `rest`. The hook is `total`, so the application is an
/// integer, which no reading names, and krust computes none: its answer is the application left
/// unevaluated, defined at a defined operand where the symbol is declared `total`, naming the
/// point. A default-mode run takes that answer as krust's own pick `unspecified`
/// (`crate::open_point::UNSPECIFIED`, not the registry's `rest`) and records it; a strict run
/// stops there; work that must hold in every reading leaves the application so, taking no
/// reading (`super::at_open_point`).
fn non_finite_to_int(at: &Term) -> HookResult<BuiltinResult> {
    use crate::open_point::{OpenPoint, UNSPECIFIED, chosen_or_picked, is_krust_pick};
    let point = OpenPoint::FLOAT_TO_INT_NON_FINITE;
    let reading = chosen_or_picked(point, false, UNSPECIFIED);
    super::at_open_point(point, &[reading], at, || {
        is_krust_pick(point, reading).then_some(super::Stated::Nothing)
    })
}

fn maximum_value(hook: &str, arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity(hook, arguments, 2)?;
    let format = match read_format(&arguments[0], &arguments[1]) {
        FormatArguments::NoFormat => return nonpositive_field(&arguments[0], &arguments[1]),
        FormatArguments::Symbolic => return Ok(BuiltinResult::NotApplicable),
        FormatArguments::Format(format) => format,
    };
    let value = if format.is_binary32() {
        KFloat::Binary32(f32::MAX)
    } else if format.is_binary64() {
        KFloat::Binary64(f64::MAX)
    } else if format == FloatFormat::of(1, 1) {
        // kk:t525-float-bounds-no-positive-datum (5): under (3)'s reading `ieee-encoding` of
        // the point thin-format-finite-data (row float-thin-format-finite-data) the finite data
        // of p1x1 are its two zeros, so the largest finite value is 0, which both meet, and no
        // sentence names either: one datum stated, none named, and no value to compute. The
        // application is left unevaluated, defined wherever its arguments are
        // (`super::Stated::Unnamed`). Under `rest` the data of p1x1, and so the value, are
        // unstated (t525 (7)). So the answer rests on the row: a default-mode run records it, a
        // strict run stops there, and work in no scope withholds ([`thin_format_data`]).
        let thin = thin_format_data();
        let encoded = thin.1 == Some(crate::open_point::IEEE_ENCODING);
        return super::at_open_points(thin.0, &[thin], &arguments[0], || {
            encoded.then_some(super::Stated::Unnamed)
        });
    } else {
        return Ok(format_bound(hook, &format, largest_finite(&format)));
    };
    Ok(BuiltinResult::Value(float_term(value)))
}

/// `maxValueFloat` or `minValueFloat` (`hook`) at a format other than binary32, binary64 and
/// `p1x1`: the bound `bound` computes, refused at another format with a field of 1 and beyond
/// the text bound.
fn format_bound(
    hook: &str,
    format: &FloatFormat,
    bound: Result<FloatValue, FloatTextRefusal>,
) -> BuiltinResult {
    match bound {
        Ok(value) => BuiltinResult::Value(datum_term(&value)),
        Err(FloatTextRefusal::UncomputedFormat) => uncomputed_destination(hook, format),
        Err(_) => beyond_bound(hook, format),
    }
}

/// `minValueFloat(P, E)`: "the smallest positive finite value expressible in a specified
/// precision and exponent range" (`domains.md`:1603-1604), in a format "represented like an
/// IEEE754 floating-point type" (:1482). The subnormal values are values of such a format, so the
/// smallest positive one is the least subnormal, `2^(emin - P + 1)`: `2^-149` in binary32 and
/// `2^-1074` in binary64, the encodings whose bits are all clear but the lowest (not
/// `MIN_POSITIVE`, the smallest normal value). The format arguments are read as `maxValueFloat`
/// reads them: a field that is not positive is the open point [`nonpositive_field`].
///
/// One format with positive fields has no positive finite value: `p1x1`. On IEEE 754's binary
/// encoding at those widths one exponent bit leaves no code for a normal value (the all-zeros
/// code holds the zeros and the subnormal values, the all-ones code the infinities and NaN), and
/// a precision of 1 leaves no trailing significand bit for a subnormal one, so its finite data
/// are its two zeros, neither positive (kk:t525-float-bounds-no-positive-datum (3)). The
/// sentence then describes a value no Float meets, which does not state that `minValueFloat`,
/// not `total`, has no value there: the text is silent, the open point
/// float-min-value-off-domain (point min-no-positive-datum, (4)). The reading `no-value` gives
/// the application none; `some-value` states a Float it does not name and `rest` names none, so
/// both leave the application unevaluated. Those readings are said under (3)'s `ieee-encoding`
/// of row float-thin-format-finite-data ([`thin_format_data`]), under whose `rest` the data of
/// p1x1 are unstated and the application is left so too. So the answer rests on both rows (a8's
/// ruling, 2026-12-03): a default-mode run takes and records each, a strict run stops at the
/// first it lacks, the thin row before the other, and work in no scope withholds. Every other
/// format the backend does not compute has a value, and its refusal names no row.
fn minimum_value(hook: &str, arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity(hook, arguments, 2)?;
    let format = match read_format(&arguments[0], &arguments[1]) {
        FormatArguments::NoFormat => return nonpositive_field(&arguments[0], &arguments[1]),
        FormatArguments::Symbolic => return Ok(BuiltinResult::NotApplicable),
        FormatArguments::Format(format) => format,
    };
    let value = if format.is_binary32() {
        KFloat::Binary32(f32::from_bits(1))
    } else if format.is_binary64() {
        KFloat::Binary64(f64::from_bits(1))
    } else if format == FloatFormat::of(1, 1) {
        // Both rows are read, the premise first: (4)'s readings are said under (3)'s
        // `ieee-encoding`, so a strict run granted neither stops at the thin row.
        let thin = thin_format_data();
        let encoded = thin.1 == Some(crate::open_point::IEEE_ENCODING);
        let off_domain = OpenPoint::FLOAT_MIN_VALUE_OFF_DOMAIN;
        let reading = crate::open_point::chosen_reading(off_domain, false);
        return super::at_open_points(
            thin.0,
            &[thin, (off_domain, reading)],
            &arguments[0],
            || {
                (encoded && reading? == crate::open_point::NO_VALUE).then_some(
                    super::Stated::Answer(BuiltinResult::Bottom(super::Undefinedness::Stated)),
                )
            },
        );
    } else {
        return Ok(format_bound(hook, &format, least_positive(&format)));
    };
    Ok(BuiltinResult::Value(float_term(value)))
}

/// The format a precision and an exponent-bits argument name. A field of zero or below is the
/// open point [`nonpositive_field`], whatever the other field is; any two positive fields name
/// one, however large.
fn read_format(precision: &Term, exponent_bits: &Term) -> FormatArguments {
    let (precision, exponent_bits) = (read_int(precision), read_int(exponent_bits));
    if [&precision, &exponent_bits]
        .into_iter()
        .flatten()
        .any(|field| !field.is_positive())
    {
        return FormatArguments::NoFormat;
    }
    let (Some(precision), Some(exponent_bits)) = (precision, exponent_bits) else {
        return FormatArguments::Symbolic;
    };
    FormatArguments::Format(FloatFormat {
        precision: precision.magnitude().clone(),
        exponent_bits: exponent_bits.magnitude().clone(),
    })
}

/// The two Float operands of a binary hook, as every binary Float evaluator reads them; `None`
/// while either is not a Float domain value.
fn read_operands<'a>(
    hook: &str,
    arguments: &'a [Term],
) -> HookResult<Option<(Operand<'a>, Operand<'a>)>> {
    expect_arity(hook, arguments, 2)?;
    let Some(left) = read_float(hook, &arguments[0])? else {
        return Ok(None);
    };
    let Some(right) = read_float(hook, &arguments[1])? else {
        return Ok(None);
    };
    Ok(Some((left, right)))
}

/// [`uncomputed_operands`] naming those of `left` and `right` the backend does not compute: the
/// unsupported-hook outcome of a binary operation over them, at least one of a format the
/// backend does not compute. Over one format that format is the result's; over two (only
/// `minFloat` and `maxFloat` reach here so, the other binary hooks being the open point
/// float-arith-mixed-formats there), the result is one of the operands, in its own format
/// (kk:t523-float-max-min (2)), and the backend reads neither value to select it.
fn uncomputed_operands_of(hook: &str, left: &FloatFormat, right: &FloatFormat) -> BuiltinResult {
    let mut formats = vec![left];
    if right != left {
        formats.push(right);
    }
    formats.retain(|format| !format.is_computed());
    uncomputed_operands(hook, &formats)
}

fn binary(hook: &str, arguments: &[Term], operation: BinaryOperation) -> HookResult<BuiltinResult> {
    let Some((left, right)) = read_operands(hook, arguments)? else {
        return Ok(BuiltinResult::NotApplicable);
    };
    if MIXED_FORMAT_HOOKS.contains(&hook) && left.format() != right.format() {
        return binary_at_two_formats(hook, arguments, &left, &right);
    }
    let (Operand::Computed(left), Operand::Computed(right)) = (&left, &right) else {
        // Two values of one format other than binary32 and binary64, held exactly.
        if let (Operand::Generic { value: left, .. }, Operand::Generic { value: right, .. }) =
            (&left, &right)
            && left.format == right.format
        {
            return generic_binary(hook, arguments, operation, left, right);
        }
        // At two formats the result is one of the operands in its own format
        // (kk:t523-float-max-min (2)), so an operand beyond the bound is the resource stop there
        // as at one format.
        if let Some(stop) = oversized_operand(hook, &[&left, &right]) {
            return Ok(stop);
        }
        return Ok(uncomputed_operands_of(
            hook,
            &left.format(),
            &right.format(),
        ));
    };
    let (left, right) = (*left, *right);
    if left.format() != right.format() {
        // Only `minFloat` and `maxFloat` reach here at two formats; the hooks of
        // `MIXED_FORMAT_HOOKS` are read above. No zero literal's sign and no open point of one
        // format is read for them (kk:t821-float-max-min-formats (3), (5)).
        let minimum = matches!(operation, BinaryOperation::Min);
        return Ok(min_max_two_formats(hook, minimum, (left, right), arguments));
    }
    if matches!(operation, BinaryOperation::Min | BinaryOperation::Max) {
        let minimum = matches!(operation, BinaryOperation::Min);
        let format = left.format();
        if let Some(result) = min_max_one_format(hook, minimum, (&left, &right), &format, arguments)
        {
            return Ok(result);
        }
    }
    let operands = [(left, &arguments[0]), (right, &arguments[1])];
    if let Some((point, pick)) = binary_point(hook, &left, &right) {
        return binary_at_point(hook, operation, point, pick, &operands);
    }
    if at_a_nan_operand(hook, &left, &right) {
        return nan_operand_at_one_format(&operands, None);
    }
    if let Some(point) = infinite_operand_point(hook, &left, &right) {
        return binary_at_an_infinity(hook, point, &operands);
    }
    let result = left.binary(right, operation);
    // At one format the result is the exact one where that is a datum of the format, and
    // float-inexact-arithmetic-rounding's `nearest-even` elsewhere, asked once the value is
    // computed. An inexact result has no zero operand (a zero addend leaves the other operand,
    // a zero factor or dividend gives an exact zero, a zero divisor is [`binary_point`]'s), so
    // no zero token's sign is read there.
    if left.format() == right.format() && !keeps_the_exact_result(operation, left, right, result) {
        return inexact_arithmetic(float_term(result), &arguments[1]);
    }
    at_zero_operand_signs(&operands, result, |operands| {
        binary_value(hook, operation, &operands[0], &operands[1])
    })
}

/// `hook` (`operation`) over `left` and `right`, two values of one format other than binary32 and
/// binary64 whose fields are at least 2, read at the same points as at binary32 and binary64
/// ([`binary`]): the sentences state these operations at the data of every format
/// (kk:t141-float-thin-formats (3)). A zero divisor and an exact zero sum are [`binary_point`]'s;
/// elsewhere the value is [`generic::arithmetic`]'s, the exact result where it is a datum, read
/// at the zero tokens' signs, and else the exact result rounded once to nearest, ties to even,
/// which float-inexact-arithmetic-rounding's `nearest-even` states ([`inexact_arithmetic`]).
/// `minFloat` and `maxFloat` of the two zeros, where k-rust marks its pick only at binary32 and
/// binary64, and a computation beyond `MAX_FLOAT_CANONICAL_BITS` are not evaluated.
fn generic_binary(
    hook: &str,
    arguments: &[Term],
    operation: BinaryOperation,
    left: &FloatValue,
    right: &FloatValue,
) -> HookResult<BuiltinResult> {
    if matches!(operation, BinaryOperation::Min | BinaryOperation::Max) {
        let minimum = matches!(operation, BinaryOperation::Min);
        if let Some(result) =
            min_max_one_format(hook, minimum, (left, right), &left.format, arguments)
        {
            return Ok(result);
        }
    }
    let operands = [
        (left.clone(), &arguments[0]),
        (right.clone(), &arguments[1]),
    ];
    if let Some((point, pick)) = binary_point(hook, left, right) {
        return binary_at_point(hook, operation, point, pick, &operands);
    }
    if at_a_nan_operand(hook, left, right) {
        return nan_operand_at_one_format(&operands, None);
    }
    if let Some(point) = infinite_operand_point(hook, left, right) {
        return binary_at_an_infinity(hook, point, &operands);
    }
    let computed = match generic::arithmetic(operation, left, right) {
        Ok(Some(computed)) => computed,
        Ok(None) => unreachable!(
            "minFloat and maxFloat of the two zeros of a format are read by min_max_one_format"
        ),
        Err(_) => return Ok(beyond_bound(hook, &left.format)),
    };
    if !computed.exact {
        return inexact_arithmetic(datum_term(&computed.value), &arguments[1]);
    }
    at_zero_operand_signs(&operands, computed.value, |operands| {
        binary_value(hook, operation, &operands[0], &operands[1])
    })
}

/// `hook`, `+Float`, `-Float`, `*Float` or `/Float`, over `operands` (each beside the argument
/// it is read from), two operands of one format at `point`, a point of
/// kk:t849-float-arith-infinite-operand ([`infinite_operand_point`]). No sentence states the
/// four at an end of the order (the entry's (2): "as unstated as Infinity +Float 1.0"), so the
/// value is the reading the point's row takes ([`infinite_operand_value`]), and every reading of
/// the four rows is stated under kk:t144-float-comparisons's `ends` ([`OpenPoint::stated_under`]),
/// so the application reads both ([`beside_its_premise`]): a default-mode run records row
/// float-infinity-token-order and the point's row, a strict run stops at the premise first, work
/// in no scope withholds. `infinity-limit` gives the infinity of the limit's sign
/// (`Infinity +Float 1.0` is `Infinity`), `limit-signed-zero` the zero of the operands' sign
/// product (`-2.0 /Float Infinity` is `-0.0`), and `indeterminate-nan` a NaN of the format whose
/// datum it does not name: the application stays, a NaN ([`some_nan`]), never the token `NaN`,
/// whose datum and sign would be the literal's. Where the value rests on which zero a zero token
/// names (`0.0 /Float -Infinity`, the zero of the sign product), float-zero-literal-sign is read
/// beside them, as [`binary_at_point`] reads it. A stop at the premise names the infinite operand
/// the premise asks about, as [`remainder_at_point`]'s does; a stop at the row is renamed to the
/// application (`super::answered_at_the_application`).
fn binary_at_an_infinity<V: Datum>(
    hook: &str,
    point: OpenPoint,
    operands: &[(V, &Term); 2],
) -> HookResult<BuiltinResult> {
    use crate::open_point::WRITTEN_SIGN;
    let [(left, left_term), (right, right_term)] = operands;
    let reading = crate::open_point::chosen_reading(point, false);
    let answer =
        reading.and_then(|reading| infinite_operand_value(hook, point, reading, left, right));
    let sign_point = OpenPoint::FLOAT_ZERO_LITERAL_SIGN;
    let sign = answer
        .as_ref()
        .and_then(|answer| {
            resting_zero(operands, answer, |operands| {
                infinite_operand_value(hook, point, reading?, &operands[0], &operands[1])
            })
        })
        .map(|_| crate::open_point::chosen_reading(sign_point, false));
    let mut readings: Vec<_> = beside_its_premise(point, reading).collect();
    readings.extend(sign.map(|sign| (sign_point, sign)));
    let at = if left.infinite() {
        left_term
    } else {
        right_term
    };
    super::at_open_points(point, &readings, at, || {
        if let Some(sign) = sign
            && sign? != WRITTEN_SIGN
        {
            return Some(super::Stated::Nothing);
        }
        let answer = answer.as_ref()?;
        if answer.not_a_number() {
            return Some(super::Stated::Unnamed);
        }
        Some(super::Stated::Answer(BuiltinResult::Value(datum_term(
            answer,
        ))))
    })
}

/// The hooks whose application to operands of two different formats is the open point
/// float-arith-mixed-formats ([`mixed_formats`]): exactly those kk:t145-float-arith-two-formats'
/// ruling names (its `hook` list: `+Float`, `-Float`, `*Float`, `/Float`, `%Float`, `^Float` and
/// `atan2Float`). Every site that asks whether a hook is at that point reads this list: the
/// evaluator ([`binary`], [`remainder`], [`power`], [`arctangent`]; [`binary`] reads `minFloat`
/// and `maxFloat` at two formats by [`min_max_two_formats`] instead), and the load's warning
/// ([`evident_mixed_formats`]). A hook the entry adds is added here, and
/// evaluated where its operands are read: one the evaluator already reads through [`binary`]
/// needs nothing more; another asks [`mixed_formats`] after reading its two operands.
pub const MIXED_FORMAT_HOOKS: &[&str] = &[
    "FLOAT.add",
    "FLOAT.sub",
    "FLOAT.mul",
    "FLOAT.div",
    "FLOAT.rem",
    "FLOAT.pow",
    "FLOAT.atan2",
];

/// `F ^Float G` (`FLOAT.pow`) applied to `arguments`. "Compute the exponentation `^Float` of two
/// floats" (`domains.md`, "Floating-point arithmetic"), declared `function` and not `total`, with
/// no smt-hook: kk:t535-float-pow-exact (settled) reads it as the power with the left operand as
/// the base, and states its value where both operands are of one format, their values f and g
/// are both positive (so finite and nonzero), and the real power f^g is the value of a datum D
/// of that format: the application is D ([`exact_power`]). So `2.0 ^Float 3.0` is `8.0` and
/// `3.0 ^Float 2.0` is `9.0`, in every format the backend reads exactly.
/// kk:t826-float-pow-negative-base (settled) states it, by the same reading, at a negative base
/// and an exponent whose value is a positive integer, f^g the product of g factors f, where that
/// is the value of a datum: `-2.0 ^Float 3.0` is `-8.0` and `-2.0 ^Float 2.0` is `4.0`.
///
/// Two operands of different formats are the open point float-arith-mixed-formats
/// (kk:t145-float-arith-two-formats names `^Float`), read as [`mixed_formats`] says where the
/// power is ruled at one format at every format of which both values are data, the formats the
/// unnamed result format ranges over ([`exact_power_at_two_formats`]; `9.0f ^Float 0.5`); with
/// a NaN operand they read float-arith-nan-operand after it ([`at_two_formats`]), which needs no
/// power computed; where the power is unruled at some format holding both (`2.0f ^Float 3.0`, 8
/// no datum of p2x2; `3.0f ^Float 20.0`; an irrational power; no rounding row decides a power:
/// kk:t804-float-inexact-arithmetic's covers `+Float`, `-Float`, `*Float` and `/Float` only), the
/// declaration's reading after it ([`declaration_reading_at_two_formats`]). Where a format with
/// a field of 1 decides whether the power is a datum of every format holding both, it lacking
/// the power or holding it (`4.0f ^Float 0.5`, 2 a datum of p1x3), the answer rests on
/// kk:t525-float-bounds-no-positive-datum (3)'s point thin-format-finite-data
/// ([`thin_format_data`]; a8's rulings (1) and (2), 2026-12-02). At one format a NaN operand is that row's point too
/// (kk:t837-float-arith-nan-operand), read as [`nan_operand_at_one_format`] says: under the
/// default `nan-propagates` the power is a NaN of the format, its datum unnamed, at the unit
/// pairs `NaN ^Float 0.0`,
/// `NaN ^Float -0.0` and `1.0 ^Float NaN` too (the row's reason). A zero or negative exponent, a
/// zero base, a negative base at an exponent that is no integer (`-4.0 ^Float 0.5`) and an
/// infinite operand are silences no entry reads ([`power_silence`]): withheld, nothing read or
/// recorded, at one format and at two alike, float-arith-mixed-formats not read where its
/// readings all agree (KCore's ruling 2026-12-04 and its answer 1c). Every other application t535 and
/// t826 rule nothing of (their reasons (5)) is a power that is the value of no datum of the
/// format (irrational, as `2.0 ^Float 0.5`; with more significant bits than the format holds, as
/// `3.0 ^Float 40.0`; beyond the format's range, as `2.0 ^Float 2000.0`). There only the
/// declaration constrains the application, function and not total (domains.md:1563): the
/// declaration's reading (`super::declaration_reading`, kk:t405-hook-attribute (14), then
/// kk:t468-rand-uuid-results's `rest`), which a default-mode run records, the application left
/// unevaluated with its definedness unknown, and at which a strict run stops (a8's ruling,
/// 2026-12-02; before, the unsupported hook). An operand the backend does not read (a format
/// with a field of 1, a text beyond its bound), and a power whose being a datum the backend's
/// arithmetic does not decide ([`PowerRuling::Undecided`]), is left unevaluated as an unsupported
/// hook, `NotImplemented`, its definedness unknown.
// TODO(kk:t845): read an inexact power at t845's rounding row once it is on main; until then
// it is the declaration's reading above, no value given.
fn power(hook: &str, arguments: &[Term]) -> HookResult<BuiltinResult> {
    let Some((base, exponent)) = read_operands(hook, arguments)? else {
        return Ok(BuiltinResult::NotApplicable);
    };
    if base.format() != exponent.format() {
        let (Some(base_value), Some(exponent_value)) = (base.exact(), exponent.exact()) else {
            // Values the backend does not read: whether the one-format application is ruled
            // there is not known, so no reading is asked and no value claimed.
            return Ok(BuiltinResult::Unsupported(
                UnsupportedHookReason::NotImplemented,
            ));
        };
        let nan = at_a_nan_operand(hook, &base_value, &exponent_value);
        if !nan && power_silence(&base_value, &exponent_value) {
            // A silence at one format, whatever the format: the same silence at two, the format's
            // row not read (its readings all agree there; KCore's answer 1c, 2026-12-04).
            return Ok(super::withheld_at_a_silence(POWER_SILENCE.to_owned()));
        }
        if !nan {
            match exact_power_at_two_formats(&base_value, &exponent_value) {
                // Ruled at every format holding both (kk:t535-float-pow-exact,
                // kk:t826-float-pow-negative-base): that value with its format unnamed.
                Some(EveryHoldingFormat::Every) => {}
                // Ruled at every format holding both, a thin one among the least deciding it
                // (t525 (3)): that value, resting on thin-format-finite-data.
                Some(EveryHoldingFormat::EveryThroughAThinFormat) => {
                    return at_two_formats(
                        hook,
                        &base.format(),
                        &exponent.format(),
                        &arguments[1],
                        Some(OneFormatAnswer::stated_through_a_thin_format()),
                    );
                }
                // Unruled at some format holding both: there the declaration allows some value
                // or none, so the readings part (a8's ruling, 2026-12-02).
                Some(verdict) => {
                    return declaration_reading_at_two_formats(
                        hook,
                        &base.format(),
                        &exponent.format(),
                        &arguments[1],
                        verdict.through_a_thin_format(),
                    );
                }
                None => {
                    return Ok(BuiltinResult::Unsupported(
                        UnsupportedHookReason::NotImplemented,
                    ));
                }
            }
        }
        return binary_at_two_formats(hook, arguments, &base, &exponent);
    }
    let (Some(base_value), Some(exponent_value)) = (base.exact(), exponent.exact()) else {
        return Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::NotImplemented,
        ));
    };
    if at_a_nan_operand(hook, &base_value, &exponent_value) {
        let unit = unit_pair_power(&base_value, &exponent_value);
        return nan_operand_at_one_format(
            &[(base_value, &arguments[0]), (exponent_value, &arguments[1])],
            unit,
        );
    }
    if power_silence(&base_value, &exponent_value) {
        return Ok(super::withheld_at_a_silence(POWER_SILENCE.to_owned()));
    }
    match exact_power(&base_value, &exponent_value) {
        PowerRuling::Datum(power) => Ok(BuiltinResult::Value(datum_term(&power))),
        PowerRuling::Unruled => super::declaration_reading(
            &arguments[1],
            "^Float at operands of one format where neither kk:t535-float-pow-exact nor \
             kk:t826-float-pow-negative-base states a value",
        ),
        PowerRuling::Undecided => Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::NotImplemented,
        )),
    }
}

/// Why `^Float` at a silence of its sentences ([`power_silence`]) is withheld.
const POWER_SILENCE: &str = "^Float at a zero or negative exponent, a zero base, a negative base \
     at an exponent that is no integer, or an infinite operand, where no sentence states a value \
     (kk:t535-float-pow-exact (5), kk:t826-float-pow-negative-base (5), \
     kk:t845-float-pow-inexact (7))";

/// The datum of the operands' format whose value is the real power f^g of `base`'s value f to
/// `exponent`'s value g, where both are of one format, g > 0, such a datum exists, and either
/// f > 0 (kk:t535-float-pow-exact (3)) or f < 0 and g is an integer, f^g then the product of g
/// factors f (kk:t826-float-pow-negative-base (2), (3)): [`PowerRuling::Datum`].
/// [`PowerRuling::Unruled`] at the cases those entries leave open (their reasons (5)): a zero
/// operand, a negative exponent, a negative base at an exponent that is no integer, an infinite
/// or NaN operand, and a power that is the value of no datum of the format (irrational, with
/// more significant bits than the format holds, beyond its range, or rounded away below it).
/// [`PowerRuling::Undecided`] where the arithmetic below would need a quantity past what it
/// builds, so that whether f^g is a datum is not decided here. Decided by exact
/// arithmetic on the two values, never by a rounded power: a rounded power is a datum near f^g
/// at every operand, and the text names a datum only where f^g is its value.
///
/// Write f = u * 2^a and g = m * 2^b, u and m odd (a datum's value is a dyadic rational). Where
/// b >= 0, g is the integer n = m * 2^b, and f^g = u^n * 2^(a*n). Where b < 0, g = m / 2^k with
/// k = -b, and a datum D = v * 2^d (v odd) has the value f^g only where D^(2^k) = f^m, that is
/// v^(2^k) = u^m and d * 2^k = a * m; m is odd, so prime to 2^k, and this holds only where u is
/// the 2^k-th power of an odd w and 2^k divides a, so that f^g = r^m with r = w * 2^(a / 2^k),
/// the exact 2^k-th root of f. Elsewhere f^g is no dyadic rational, so the value of no datum.
/// Either way f^g = w^n * 2^(c*n) for an odd w and an integer n >= 1, and it is a datum exactly
/// where rounding it to the format keeps it. Before that number is built: w^n has at least
/// n * (bits(w) - 1) + 1 significant bits, more than the format's precision holds once that
/// bound exceeds it; and a scale 2^(c*n) beyond `MAX_FLOAT_CANONICAL_BITS` is no datum of a
/// format whose data all lie within that bound ([`data_within_bound`]; binary32 and binary64
/// data lie within 2^-1074 and 2^1024), and undecided at a wider one.
fn exact_power(base: &FloatValue, exponent: &FloatValue) -> PowerRuling {
    use PowerRuling::{Undecided, Unruled};
    use k_rust_domain::float::{FloatMagnitude, MAX_FLOAT_CANONICAL_BITS};
    use num_bigint::BigUint;
    use num_traits::One;
    if base.format != exponent.format {
        // No one-format application: the callers ask at one format only.
        return Undecided;
    }
    let (negative, significand, scale) =
        match power_value(base, exponent, base.format.precision.to_u64()) {
            ExactPower::Value {
                negative,
                significand,
                quantum,
            } => (negative, significand, quantum),
            ExactPower::Unruled => return Unruled,
            ExactPower::Undecided => return Undecided,
        };
    let Some(scale) = scale
        .to_i64()
        .filter(|scale| scale.unsigned_abs() <= MAX_FLOAT_CANONICAL_BITS)
    else {
        return if data_within_bound(&base.format) {
            Unruled
        } else {
            Undecided
        };
    };
    let one = BigUint::one();
    let (numerator, denominator) = if scale >= 0 {
        (&significand << scale.unsigned_abs(), one)
    } else {
        (significand.clone(), one << scale.unsigned_abs())
    };
    let datum = match round_to_format(negative, numerator, denominator, &base.format) {
        Ok(Rounding::Value(datum)) => datum,
        // Beyond the format's range: the value of no datum.
        Ok(Rounding::Overflow { .. }) => return Unruled,
        Err(_) => return Undecided,
    };
    let power = FloatValue {
        format: base.format.clone(),
        negative,
        magnitude: FloatMagnitude::Finite {
            significand,
            quantum: BigInt::from(scale),
        },
    };
    if same_number(&power, &datum) {
        PowerRuling::Datum(datum)
    } else {
        Unruled
    }
}

/// The real power f^g of `base`'s value f to `exponent`'s value g as `w^n * 2^(c*n)`, the sign
/// aside, built as [`exact_power`] says, formats aside: [`ExactPower::Value`] where f^g is a
/// dyadic rational t535 or t826 could state (g > 0, and f > 0 or f < 0 at an integer g) with at
/// most `precision` significant bits; [`ExactPower::Unruled`] where the entries leave it open
/// whatever the format (a zero, infinite or NaN operand, a negative exponent, a negative base at
/// an exponent that is no integer, a power that is no dyadic rational) or where it has more
/// significant bits than `precision`, so that it is no datum of a format of that precision;
/// [`ExactPower::Undecided`] where a quantity is past what the arithmetic builds, `precision`
/// `None` among them.
fn power_value(base: &FloatValue, exponent: &FloatValue, precision: Option<u64>) -> ExactPower {
    use ExactPower::{Undecided, Unruled};
    use k_rust_domain::float::FloatMagnitude;
    use num_bigint::BigUint;
    use num_traits::One;
    let (
        FloatMagnitude::Finite {
            significand: u,
            quantum: a,
        },
        FloatMagnitude::Finite {
            significand: m,
            quantum: b,
        },
    ) = (&base.magnitude, &exponent.magnitude)
    else {
        // A zero, infinite or NaN operand (t535 (5), t826 (5)).
        return Unruled;
    };
    if exponent.negative {
        return Unruled;
    }
    // A negative base is ruled only at an integer exponent (kk:t826-float-pow-negative-base); at
    // b < 0 the exponent is no integer, which t826 (5) leaves unruled.
    if base.negative && b.is_negative() {
        return Unruled;
    }
    let (w, c, n) = if b.is_negative() {
        let Some(k) = b.magnitude().to_u64().and_then(|k| usize::try_from(k).ok()) else {
            return Undecided;
        };
        // u is a 2^k-th power exactly where k exact square roots of it are taken; each halves
        // its bits, so a u above 1 ends this within its bit length's logarithm.
        let mut w = u.clone();
        for _ in 0..k {
            if w.is_one() {
                break;
            }
            let root = w.sqrt();
            if &root * &root != w {
                return Unruled;
            }
            w = root;
        }
        let c: BigInt = a >> k;
        if &(&c << k) != a {
            return Unruled;
        }
        (w, c, m.clone())
    } else {
        let Some(shift) = b.to_u64().and_then(|shift| usize::try_from(shift).ok()) else {
            return Undecided;
        };
        (u.clone(), a.clone(), m << shift)
    };
    let Some(precision) = precision else {
        return Undecided;
    };
    let significand = if w.is_one() {
        BigUint::one()
    } else {
        // w^n has at least n * (bits(w) - 1) + 1 significant bits: past u64, past the precision.
        let bits = n
            .to_u64()
            .and_then(|n| n.checked_mul(w.bits() - 1)?.checked_add(1));
        if bits.is_none_or(|bits| bits > precision) {
            return Unruled;
        }
        let Some(n) = n.to_u32() else {
            return Undecided;
        };
        w.pow(n)
    };
    // The product of n factors f is negative exactly where f is and n is odd.
    let negative = base.negative && n.bit(0);
    ExactPower::Value {
        negative,
        significand,
        quantum: c * BigInt::from(n),
    }
}

/// Whether `base ^Float exponent`, two values with no NaN among them, is at a silence of the
/// sentence that no entry gives a reading at, whatever the format: a zero or negative exponent,
/// a zero base, a negative base at an exponent whose value is no integer (kk:t535-float-pow-exact
/// (5), kk:t826-float-pow-negative-base (5), kk:t845-float-pow-inexact (7)), or an infinite
/// operand, which no entry rules and the described hook's sentence, a power of numbers, names
/// nothing at. Every other such pair is a positive base, or a negative one at an integer
/// exponent, to a positive finite exponent: a real power t535 or t826 states where it is a datum
/// and kk:t845-float-pow-inexact's row reads where it is none.
fn power_silence(base: &FloatValue, exponent: &FloatValue) -> bool {
    use k_rust_domain::float::FloatMagnitude;
    let integer = match &exponent.magnitude {
        // A datum's significand is odd, so its value is an integer exactly where its quantum is
        // not negative ([`power_value`]).
        FloatMagnitude::Finite { quantum, .. } => !quantum.is_negative(),
        _ => false,
    };
    base.zero()
        || exponent.zero()
        || base.infinite()
        || exponent.infinite()
        || exponent.sign_negative()
        || (base.sign_negative() && !integer)
}

/// [`power_value`]'s answer.
enum ExactPower {
    /// f^g = ±`significand` * 2^`quantum`, `significand` odd, negative where `negative`.
    Value {
        negative: bool,
        significand: num_bigint::BigUint,
        quantum: BigInt,
    },
    /// No value t535 or t826 states at a format of the precision asked.
    Unruled,
    /// Past what the arithmetic builds.
    Undecided,
}

/// What kk:t535-float-pow-exact and kk:t826-float-pow-negative-base rule of a power at one
/// format ([`exact_power`]).
enum PowerRuling {
    /// The real power is the value of this datum, which the sentence names.
    Datum(FloatValue),
    /// Neither entry states a value (their reasons (5)), and no other sentence or decided row
    /// does: kk:t804-float-inexact-arithmetic's rounding row covers `+Float`, `-Float`, `*Float`
    /// and `/Float` only, and kk:t837-float-arith-nan-operand's NaN operand is asked first.
    Unruled,
    /// Whether the power is a datum is past what the backend's arithmetic builds.
    Undecided,
}

/// Whether every finite datum of `format` lies within `2^MAX_FLOAT_CANONICAL_BITS` of 1 both
/// ways: its largest exponent, `2^(M - 1) - 1`, and the quantum of its least subnormal,
/// `2 - 2^(M - 1) - N`, are both within that bound where `M <= 20` and `N <= 2^19`.
fn data_within_bound(format: &FloatFormat) -> bool {
    format.exponent_bits <= num_bigint::BigUint::from(20u32)
        && format.precision <= num_bigint::BigUint::from(1u32 << 19)
}

/// What kk:t535-float-pow-exact and kk:t826-float-pow-negative-base rule of `base ^Float
/// exponent`, two values of different formats with no NaN among them, at every format of which
/// both values are data, the formats over which the unnamed result format ranges
/// (kk:t145-float-arith-two-formats, [`at_every_format_holding`]): `Some(Every)` where the power
/// is the value of a datum of each, so that each states it; `Some(NotAtAWideFormat)` where it is
/// the value of no datum of some such format with both fields at least 2, or where the entries
/// leave it open whatever the format (their reasons (5), [`power_value`]'s
/// [`ExactPower::Unruled`]); `Some(NotAtAThinFormat)` where only a format with a field of 1
/// lacks it, which rests on kk:t525-float-bounds-no-positive-datum's premise (3); `None` where
/// the power is past what the arithmetic builds. So `4.0f ^Float 0.5`, 2, is stated at every
/// format holding 4 and 0.5; `2.0f ^Float 3.0`, 8, is no datum of p2x2, which holds 2 and 3 and
/// whose largest exponent is 1; `3.0f ^Float 20.0`, 3^20, has 32 significant bits, and p3x4
/// holds 3 and 20. The power is built on the values' significands,
/// never rounded: one with more significant bits than the most the operands have (and 2) is no
/// datum of the format of that precision holding both, decided before it is built.
fn exact_power_at_two_formats(
    base: &FloatValue,
    exponent: &FloatValue,
) -> Option<EveryHoldingFormat> {
    let precision = [base, exponent]
        .into_iter()
        .filter_map(Dyadic::of)
        .map(|value| value.bits())
        .fold(2, u64::max);
    match power_value(base, exponent, Some(precision)) {
        ExactPower::Value {
            negative,
            significand,
            quantum,
        } => Some(at_every_format_holding(
            Some((
                negative,
                &Dyadic {
                    significand,
                    quantum,
                },
            )),
            [base, exponent],
        )),
        ExactPower::Unruled => Some(EveryHoldingFormat::NotAtAWideFormat),
        ExactPower::Undecided => None,
    }
}

/// `hook`, `^Float` or `atan2Float`, over operands of the two formats `left` and `right`, at the
/// second operand `at`, where the same operation at one format is unruled at the operands'
/// values: no sentence and no decided row states a value there, so only the declaration
/// constrains it (`super::declaration_reading`), and both symbols are declared function and not
/// total (domains.md:1563, 1621): kk:t468-rand-uuid-results's `rest`, some value or none per
/// interpretation. At two formats row float-arith-mixed-formats is read first
/// (kk:t145-float-arith-two-formats), then that reading, as [`at_two_formats`] reads every
/// one-format row: under `some-value` the answer is `rest`'s, a value's format unnamed, so the
/// application is left unevaluated with its definedness unknown and both readings recorded; a
/// strict run stops at float-arith-mixed-formats. Two formats create no value where one format
/// states none (a8's ruling, 2026-12-02). Where the definition declares the symbol `total`, its
/// one value (kk:t296-total-silent-hook) is a value at one format, which two formats keep with
/// its format unnamed ([`mixed_formats`]). `thin` where a format with a field of 1 holding both
/// operands takes part in the verdict, which rests on kk:t525-float-bounds-no-positive-datum
/// (3)'s point thin-format-finite-data, read after the declaration's ([`thin_format_data`]).
fn declaration_reading_at_two_formats(
    hook: &str,
    left: &FloatFormat,
    right: &FloatFormat,
    at: &Term,
    thin: bool,
) -> HookResult<BuiltinResult> {
    // The declaration's existence bases, as the one-format declaration reading asks them.
    if super::declared_existence(at)? {
        return mixed_formats(hook, left, right, at);
    }
    let point = OpenPoint::RANDOM_AND_UUID_RESULTS;
    let reading = crate::open_point::chosen_reading(point, false);
    at_two_formats(
        hook,
        left,
        right,
        at,
        Some(OneFormatAnswer {
            point: Some((point, reading)),
            sign: None,
            order: None,
            thin,
            gives_a_value: None,
            nan: false,
        }),
    )
}

/// A hook krust computes no real function for (`expFloat`, `sinFloat`, `cosFloat`, `atanFloat`,
/// `logFloat`, `tanFloat`, `asinFloat`, `acosFloat`, `exponentFloat`; `hook`) applied to
/// `arguments`: where the catalogue states the value exactly, that value; the declaration's
/// reading where no sentence and no decided row states a value ([`super::declaration_reading`]);
/// a rounding row where the value is its point ([`irrational_value`]); `NotImplemented`
/// everywhere else, where no entry rules the operand, and at an arity other than 1.
///
/// A NaN of binary64 at `logFloat`, `tanFloat`, `asinFloat` and `acosFloat` is
/// kk:t848-float-log-tan-asin-acos-special-operands's point nan-operand ([`nan_operand_row`]).
/// Every other NaN operand, at all nine, is a silence of their sentences: a NaN is no number
/// (domains.md:1541), so "the exponential", "the logarithm" and the rest name nothing there, and
/// no decided row reads it (kk:t725-float-exp-sin-cos-atan (5), kk:t531-float-log-tan-asin-acos
/// (6), kk:t824-float-log-tan-asin-acos-operands (9)); `exponentFloat`'s sentence retrieves an
/// exponent no NaN has (kk:t728-float-exponent (6)). The hooks are described, so it is withheld,
/// nothing read or recorded ([`super::withheld_at_a_silence`]; KCore's ruling 2026-12-04). The other operands of the eight transcendental hooks are
/// [`exp_sin_cos_atan`]'s and [`log_tan_asin_acos`]'s. An operand of a format with a field of 1
/// (`Operand::Uncomputed`: the domain reads no such token) is `NotImplemented` at all nine,
/// reading nothing, but at a zero token of such a format for `expFloat` and `cosFloat`, where
/// a8's thin-format answer (kk:t725-float-exp-sin-cos-atan (3a)) is read at its row
/// ([`one_at_a_zero_of_a_thin_format`]).
///
/// `expFloat`, `sinFloat`, `cosFloat` and `atanFloat` take steps at Float domain values (1.0 of
/// the operand's format at a zero for exp and cos, t725 (3), (3a); the correctly rounded datum
/// at a finite nonzero operand, t725 (4), (6), [`nearest_datum`]), so they are evaluated hooks:
/// at an operand that is no Float domain value (a variable, an application) they answer
/// `NotApplicable`, as every hook with a step does (`evaluated::NOT_EVALUATED` does not list
/// them; a8's ruling 2026-12-02). `logFloat`, `tanFloat`, `asinFloat` and `acosFloat` take steps
/// too, the correctly rounded datum at a finite binary64 operand where the value is irrational
/// (kk:t824-float-log-tan-asin-acos-operands, its default `nearest-even`; [`nearest_datum`]), and
/// are evaluated hooks the same way. `exponentFloat` takes no step at any operand.
fn undescribed_unary(hook: &str, arguments: &[Term]) -> HookResult<BuiltinResult> {
    let not_implemented = || {
        Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::NotImplemented,
        ))
    };
    let evaluated = EXP_SIN_COS_ATAN.contains(&hook) || LOG_TAN_ASIN_ACOS.contains(&hook);
    let [operand] = arguments else {
        // The hooks with an evaluator report a wrong arity, as every evaluated hook does; the
        // other has none to reach.
        return if evaluated {
            expect_arity(hook, arguments, 1).map(|()| BuiltinResult::NotApplicable)
        } else {
            not_implemented()
        };
    };
    if evaluated && float_text(operand).is_none() {
        return Ok(BuiltinResult::NotApplicable);
    }
    let Ok(Some(value)) = read_float(hook, operand) else {
        return not_implemented();
    };
    if let Operand::Uncomputed {
        body,
        format,
        oversized: false,
    } = &value
        && matches!(hook, "FLOAT.exp" | "FLOAT.cos")
        && format.has_a_field_of_one()
        && zero_body(body)
    {
        return one_at_a_zero_of_a_thin_format(hook, operand, format);
    }
    // logFloat, tanFloat, asinFloat and acosFloat at a NaN of binary64:
    // kk:t848-float-log-tan-asin-acos-special-operands's point nan-operand, row
    // float-transcendental-nan-operand ([`nan_operand_row`]), a NaN of binary64 under its
    // default `nan-propagates`. Moved: a silence, withheld (cause: FLOATROWS-5, t848's decided
    // row). A NaN of another format, and the other five hooks at a NaN, stay silences.
    if LOG_TAN_ASIN_ACOS.contains(&hook) && binary64_nan(Some(&value)) {
        return nan_operand_row(OpenPoint::FLOAT_TRANSCENDENTAL_NAN_OPERAND, operand);
    }
    if nan_operand(&value) {
        return Ok(super::withheld_at_a_silence(format!(
            "{hook} of a NaN, which is no number, at which no sentence states a value"
        )));
    }
    let Some(exact) = value.exact() else {
        return not_implemented();
    };
    if EXP_SIN_COS_ATAN.contains(&hook) {
        return exp_sin_cos_atan(hook, operand, &exact);
    }
    if LOG_TAN_ASIN_ACOS.contains(&hook) {
        return log_tan_asin_acos(hook, operand, &exact);
    }
    not_implemented()
}

/// The hooks of kk:t725-float-exp-sin-cos-atan, whose value at a finite nonzero operand is row
/// float-exp-sin-cos-atan-rounding's point.
const EXP_SIN_COS_ATAN: &[&str] = &["FLOAT.exp", "FLOAT.sin", "FLOAT.cos", "FLOAT.atan"];

/// The hooks of kk:t531-float-log-tan-asin-acos and kk:t824-float-log-tan-asin-acos-operands,
/// whose value at a finite binary64 operand where it is irrational is row
/// float-transcendental-rounding's point.
const LOG_TAN_ASIN_ACOS: &[&str] = &["FLOAT.log", "FLOAT.tan", "FLOAT.asin", "FLOAT.acos"];

/// Where kk:t531-float-log-tan-asin-acos and kk:t824-float-log-tan-asin-acos-operands state the
/// real 0 of `logFloat`, `tanFloat`, `asinFloat` and `acosFloat`.
const LOG_TAN_ASIN_ACOS_ZERO: &str =
    "kk:t531-float-log-tan-asin-acos (3), kk:t824-float-log-tan-asin-acos-operands (3)";

/// Where kk:t247-float-round-integral states the integral value 0 of `floorFloat`, `ceilFloat`
/// and `truncFloat`, naming neither zero ([`unary`]).
const INTEGRAL_ZERO: &str = "kk:t247-float-round-integral (4)";

/// The integral rounding `hook` names, if it is one of the three of
/// kk:t247-float-round-integral.
fn integral_direction(hook: &str) -> Option<generic::Integral> {
    match hook {
        "FLOAT.floor" => Some(generic::Integral::Floor),
        "FLOAT.ceil" => Some(generic::Integral::Ceil),
        "FLOAT.trunc" => Some(generic::Integral::Trunc),
        _ => None,
    }
}

/// Where `hook`, a transcendental hook of one operand, names the real 0 at `value`, an exact
/// value of its operand that is no NaN, its value then a zero of the operand's format whose sign
/// no sentence states ([`zero_of_unstated_sign`], kept as a [`SomeZero`]): the entry that states
/// it, `None` elsewhere.
///
/// - `sinFloat` and `atanFloat` at a zero of any format the evaluator reads: sin 0 and arctan 0
///   are the real 0, the value of both zeros of every format (kk:t725-float-exp-sin-cos-atan (3),
///   and (3a) at every format, a8's ruling 2026-12-02), whichever zero the operand is, so no row
///   is read. (An operand of a format with a field of 1 is never read: [`undescribed_unary`].)
/// - `logFloat` and `acosFloat` at 1.0, `tanFloat` and `asinFloat` at either zero, of binary64,
///   the one format those entries rule (t531 (3), t824 (3), (9)).
fn real_zero_at(hook: &str, value: &FloatValue) -> Option<&'static str> {
    if matches!(hook, "FLOAT.sin" | "FLOAT.atan") && value.zero() {
        return Some("kk:t725-float-exp-sin-cos-atan (3), (3a)");
    }
    let x = value.binary64().filter(|x| x.is_finite())?;
    let zero = match hook {
        "FLOAT.log" | "FLOAT.acos" => x == 1.0,
        "FLOAT.tan" | "FLOAT.asin" => x == 0.0,
        _ => false,
    };
    zero.then_some(LOG_TAN_ASIN_ACOS_ZERO)
}

/// `expFloat`, `sinFloat`, `cosFloat` or `atanFloat` (`hook`) at `value`, a value of `operand`
/// that is no NaN, by kk:t725-float-exp-sin-cos-atan:
///
/// - A zero of binary64: the sentences name the real 1 for `expFloat` and `cosFloat`, the real 0
///   for `sinFloat` and `atanFloat` (t725 (2)), whichever zero the token names, so no row is
///   read (t725 (2): nothing depends on which zero a literal names). 1 is the value of one datum
///   of binary64, 1.0, which is the application's value, reading nothing, in every mode (t725
///   (3)). 0 is the value of two data, 0.0 and -0.0, and no sentence names either: a zero of
///   binary64 whose sign the text does not state ([`zero_of_unstated_sign`]), no open point.
/// - A zero of another format the evaluator reads (both fields at least 2): for `sinFloat` and
///   `atanFloat` the same, a zero of that format whose sign the text does not state (t725 (3a);
///   [`real_zero_at`]). For `expFloat` and `cosFloat`, 1.0 of the operand's format, a normal
///   datum of it, reading nothing (t725 (3a); a8's ruling, 2026-12-02; [`one_at_a_zero`]). An
///   operand of a format with a field of 1 is never read here: a zero token of one is
///   [`one_at_a_zero_of_a_thin_format`]'s, every other its `NotImplemented`
///   ([`undescribed_unary`]).
/// - An infinity, of every format the evaluator reads: the sentences compute a function of a real number and an
///   infinite value is none (domains.md:1541), so no sentence names a value there, under both
///   readings of t725's point (t725 (5), (4a)): a silence of described hooks, withheld
///   ([`super::withheld_at_a_silence`]; KCore's ruling 2026-12-04). Which token names the
///   infinity does not change it (t725 (5)).
/// - A finite nonzero operand, of a format krust reads: t725 (4)'s point, row
///   float-exp-sin-cos-atan-rounding. The real value is irrational, the value of no datum, and
///   the row's default `nearest-even` states the datum nearest it (t725's reading: "the datum of
///   the operand's format nearest the real value, its subnormals included", an overflow the
///   infinity and a rounding to zero the zero of the value's sign), which the correctly rounded
///   evaluator computes ([`nearest_datum`]). A default-mode run records the reading and gives
///   that datum; past the evaluator's ceiling it leaves the application unevaluated, its value
///   existing by that reading and uncomputed (`ValueUncomputed`). A strict run stops at the row.
///   `unnamed`, the other reading, gives the
///   one value a `total` declaration gives, which no text names (t725 (6) derives it from that
///   declaration), and states nothing at a symbol declared a function alone.
fn exp_sin_cos_atan(hook: &str, operand: &Term, value: &FloatValue) -> HookResult<BuiltinResult> {
    if value.infinite() {
        return Ok(super::withheld_at_a_silence(format!(
            "{hook} of an infinity, which is no real number (kk:t725-float-exp-sin-cos-atan (5))"
        )));
    }
    if let Some(source) = real_zero_at(hook, value) {
        return Ok(zero_of_unstated_sign(hook, source));
    }
    if value.zero() {
        return Ok(one_at_a_zero(&value.format));
    }
    let point = OpenPoint::FLOAT_EXP_SIN_COS_ATAN_ROUNDING;
    let reading = crate::open_point::chosen_reading(point, false);
    irrational_value(
        point,
        &[(point, reading)],
        operand,
        &format!(
            "{hook} at a finite nonzero operand, whose real value is irrational, is the datum of \
             the operand's format nearest it under {point}'s reading nearest-even"
        ),
        || nearest_datum(hook, std::slice::from_ref(value)),
    )
}

/// `expFloat` or `cosFloat` at a zero of `format`, a format the evaluator reads: the real 1
/// (kk:t725-float-exp-sin-cos-atan (2)), whose datum of `format` is the value (t725 (3), (3a);
/// a8's ruling, 2026-12-02), reading nothing.
///
/// The evaluator reads operands of formats whose fields are both at least 2 only (a token of a
/// format with a field of 1 is `Operand::Uncomputed`, which [`undescribed_unary`] sends to
/// [`one_at_a_zero_of_a_thin_format`] before this is reached). At such a format the binary
/// encoding K's text names (domains.md:1478-1490) holds 1 as a normal datum (exponent 0, within
/// `[2 - 2^(M-1), 2^(M-1) - 1]`), so the value exists at every format this sees.
fn one_at_a_zero(format: &FloatFormat) -> BuiltinResult {
    match round_to_format(false, 1_u8.into(), 1_u8.into(), format) {
        Ok(Rounding::Value(one)) => BuiltinResult::Value(datum_term(&one)),
        _ => BuiltinResult::Unsupported(UnsupportedHookReason::NotImplemented),
    }
}

/// `expFloat` or `cosFloat` (`hook`) at a zero token, held by `at`, of `format`, a format with a
/// field of 1. The sentences name the real 1 at a zero of every format
/// (kk:t725-float-exp-sin-cos-atan (2), (3a)), and where 1 is a datum of the operand's format that
/// datum is the value, no rounding involved (t725 (3a); a8's ruling, 2026-12-02). Which finite
/// data a format with a field of 1 has, the zero the token names among them, is
/// kk:t525-float-bounds-no-positive-datum (3)'s point thin-format-finite-data, row
/// float-thin-format-finite-data, decided `ieee-encoding` ([`thin_format_data`]); under `rest` the
/// thin format's data, and so the answer, are unstated.
///
/// - At every thin format but p1x1 `ieee-encoding` makes 1 a datum: a subnormal one at `p2x1`
///   and the like (exponent field 1, the all-zeros code at exponent 1 holding `2^(2 - N)` times
///   the trailing significand), a normal one at `p1xM`, `M >= 2` (exponent 0 within
///   `[2 - 2^(M-1), 2^(M-1) - 1]`) (t725 (3a); t525's reading `ieee-encoding`). A default-mode
///   run records the row and the value exists, 1.0 of the operand's format, which krust does not
///   write: the domain admits no datum of a format with a field of 1, so the application is left
///   unevaluated with its value existing by that reading (`ValueUncomputed`). A strict run stops
///   at the row.
/// - At p1x1, whose finite data under `ieee-encoding` are its two zeros, 1 is no datum, and the
///   sentence names a value no datum has and no sentence names a rounding of it (t725 (3a)): a
///   silence of a described hook. Under `rest` the format's data are unstated, which states no
///   value either, so the outcome is the same under both readings and no row is read: withheld,
///   nothing recorded ([`super::withheld_at_a_silence`]; KCore's ruling 2026-12-04).
fn one_at_a_zero_of_a_thin_format(
    hook: &str,
    at: &Term,
    format: &FloatFormat,
) -> HookResult<BuiltinResult> {
    use crate::open_point::IEEE_ENCODING;
    let thin = thin_format_data();
    let encoded = thin.1 == Some(IEEE_ENCODING);
    if *format != FloatFormat::of(1, 1) {
        let detail = format!(
            "{hook} at a zero of p{}x{} is 1.0 of that format under \
             float-thin-format-finite-data's reading ieee-encoding \
             (kk:t725-float-exp-sin-cos-atan (3a)), a datum the domain does not write",
            format.precision, format.exponent_bits
        );
        return super::at_open_points(thin.0, &[thin], at, || {
            encoded.then(|| {
                super::Stated::Answer(BuiltinResult::Unsupported(
                    UnsupportedHookReason::ValueUncomputed { detail },
                ))
            })
        });
    }
    let detail = format!(
        "{hook} at a zero of p1x1, whose finite data are its two zeros, names the real 1, the \
         value of no datum (kk:t725-float-exp-sin-cos-atan (3a))"
    );
    // Under `ieee-encoding` p1x1 holds no 1, so its sentence names a value no datum has; under
    // `rest` its data are unstated: no reading of the row states a value, so the row is not read
    // and the silence is withheld, nothing recorded.
    Ok(super::withheld_at_a_silence(detail))
}

/// What the real function of `logFloat`, `tanFloat`, `asinFloat` or `acosFloat` gives at a
/// finite operand of binary64, by kk:t824-float-log-tan-asin-acos-operands (2): the value of a
/// datum only where it is 0.
enum RealValue {
    /// The real value 0.
    Zero,
    /// A real value that is irrational, so the value of no datum.
    Irrational,
    /// No real value: the operand is outside the function's domain.
    None,
}

/// `logFloat` at `value`, Infinity of binary64, written `operand`:
/// kk:t848-float-log-tan-asin-acos-special-operands's point log-infinity, row
/// float-log-infinity. Its readings are stated under kk:t144-float-comparisons's `ends`
/// ([`OpenPoint::stated_under`]), so the application reads both ([`beside_its_premise`]):
/// `infinity-limit`, the default, gives Infinity (the logarithm's limit toward the top of the
/// order); `unnamed-or-none` states nothing. A default-mode run records both rows, a strict run
/// stops at the premise first, work in no scope withholds.
fn log_at_infinity(value: &FloatValue, operand: &Term) -> HookResult<BuiltinResult> {
    use crate::open_point::INFINITY_LIMIT;
    let point = OpenPoint::FLOAT_LOG_INFINITY;
    let reading = crate::open_point::chosen_reading(point, false);
    let readings: Vec<_> = beside_its_premise(point, reading).collect();
    let itself = datum_term(value);
    super::at_open_points(point, &readings, operand, || match reading? {
        INFINITY_LIMIT => Some(super::Stated::Answer(BuiltinResult::Value(itself))),
        _ => None,
    })
}

/// `logFloat`, `tanFloat`, `asinFloat` or `acosFloat` (`hook`) at `value`, a value of `operand`
/// that is no NaN. Every entry that rules them rules binary64 operands only
/// (kk:t531-float-log-tan-asin-acos (6), kk:t824-float-log-tan-asin-acos-operands (9),
/// kk:t820-float-log-zero (7), kk:t848-float-log-tan-asin-acos-special-operands (8)).
///
/// - `logFloat` at Infinity of binary64: t848's point log-infinity ([`log_at_infinity`]).
/// - Every other infinity, of every format the evaluator reads: each sentence names a
///   mathematical function of a real value (t531 (2)) and an infinite value is none
///   (domains.md:1541), so no sentence names a value there (t820 (3), (6);
///   kk:t725-float-exp-sin-cos-atan (5)), and t848 (5) records `logFloat(-Infinity)` and the
///   other three at either infinity as silences with no reading, no limit giving a candidate.
///   So, as at a NaN and as for `expFloat` at an infinity, a silence of described hooks,
///   withheld ([`super::withheld_at_a_silence`]; KCore's ruling 2026-12-04). Which token names
///   the infinity does not change it.
/// - A finite operand of another format than binary64: the ticket, reading nothing.
///
/// At a finite binary64 operand, split by the real value the sentence names (t824 (2)):
///
/// - 0: `logFloat(1.0)`, `tanFloat` and `asinFloat` at either zero, `acosFloat(1.0)` (t531 (3);
///   t824 (3) at `-0.0`, which has the value 0). A zero of binary64 whose sign the text does not
///   state ([`zero_of_unstated_sign`]), no open point, in every mode.
/// - None: `logFloat` at a value not above 0, either zero included (t820), `asinFloat` and
///   `acosFloat` at a value of absolute value above 1 (t531 (4), t824 (5)). No sentence says the
///   application has a value or has none, and the declaration is not `total`: a silence,
///   withheld ([`super::withheld_at_a_silence`]).
/// - Irrational: every other operand (t824 (4)), t531 (4)'s listed ones included
///   (`logFloat(2.0)`, `tanFloat(1.0)`, `asinFloat(0.5)`, `acosFloat(0.5)`), which t531 (4) and
///   t824 (9) now place under t824's point (a8's ruling, 2026-12-02; landed in the catalogue at
///   223ac71756). Row float-transcendental-rounding's point: the default `nearest-even` states the
///   datum nearest the real value (t824's reading `nearest-even`), which the correctly rounded
///   evaluator computes ([`nearest_datum`]). A default-mode run records the reading and the
///   application is that datum (`ValueUncomputed` only past the evaluator's ceiling); a strict
///   run stops at the row. `unnamed-or-none`, the other reading, states nothing
///   ([`irrational_value`]).
fn log_tan_asin_acos(hook: &str, operand: &Term, value: &FloatValue) -> HookResult<BuiltinResult> {
    // logFloat at Infinity of binary64: kk:t848-float-log-tan-asin-acos-special-operands's point
    // log-infinity ([`log_at_infinity`]). Moved: a silence, withheld (cause: FLOATROWS-6, t848's
    // decided row). logFloat(-Infinity), tanFloat, asinFloat and acosFloat at either infinity
    // (t848 (5)), and an infinity of another format (t848 (8)), stay silences.
    if hook == "FLOAT.log"
        && value.infinite()
        && !value.sign_negative()
        && value.binary64().is_some()
    {
        return log_at_infinity(value, operand);
    }
    if value.infinite() {
        return Ok(super::withheld_at_a_silence(format!(
            "{hook} of an infinity, which is no real number (kk:t531-float-log-tan-asin-acos \
             (2), kk:t820-float-log-zero (3))"
        )));
    }
    let Some(x) = value.binary64().filter(|x| x.is_finite()) else {
        return Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::NotImplemented,
        ));
    };
    // `x == 0.0` holds at both zeros, each of value 0.
    let real = match hook {
        _ if real_zero_at(hook, value).is_some() => RealValue::Zero,
        "FLOAT.log" if x <= 0.0 => RealValue::None,
        "FLOAT.asin" | "FLOAT.acos" if x.abs() > 1.0 => RealValue::None,
        _ => RealValue::Irrational,
    };
    match real {
        RealValue::Zero => Ok(zero_of_unstated_sign(hook, LOG_TAN_ASIN_ACOS_ZERO)),
        RealValue::None => Ok(super::withheld_at_a_silence(format!(
            "{hook} at an operand outside the function's domain, where no sentence says the \
             application has a value or has none (kk:t824-float-log-tan-asin-acos-operands (5), \
             kk:t820-float-log-zero)"
        ))),
        RealValue::Irrational => {
            let point = OpenPoint::FLOAT_TRANSCENDENTAL_ROUNDING;
            let reading = crate::open_point::chosen_reading(point, false);
            irrational_value(
                point,
                &[(point, reading)],
                operand,
                &format!(
                    "{hook} at a finite binary64 operand whose real value is irrational is the \
                     datum of binary64 nearest it under {point}'s reading nearest-even"
                ),
                || nearest_datum(hook, std::slice::from_ref(value)),
            )
        }
    }
}

/// The datum of the operands' format nearest the real value `hook` names at `operands`, which
/// `k_rust_domain`'s correctly rounded evaluator ([`transcendental::nearest_datum`]) computes:
/// the operand of `expFloat`, `sinFloat`, `cosFloat`, `atanFloat`, `logFloat`, `tanFloat`,
/// `asinFloat` and `acosFloat`, and for `atan2Float` the ordinate and then the abscissa, as row
/// atan2-argument-order assigns them. `None` at another hook, at operands the evaluator does not
/// compute (where the value is 0 or there is none among them), and past its ceiling. The one
/// route from a hook to the evaluator, which a rounding row's `nearest-even`
/// ([`irrational_value`]) reads.
fn nearest_datum(hook: &str, operands: &[FloatValue]) -> Option<FloatValue> {
    let function = match hook {
        "FLOAT.exp" => Transcendental::Exp,
        "FLOAT.sin" => Transcendental::Sin,
        "FLOAT.cos" => Transcendental::Cos,
        "FLOAT.atan" => Transcendental::Atan,
        "FLOAT.atan2" => Transcendental::Angle,
        "FLOAT.log" => Transcendental::Log,
        "FLOAT.tan" => Transcendental::Tan,
        "FLOAT.asin" => Transcendental::Asin,
        "FLOAT.acos" => Transcendental::Acos,
        _ => return None,
    };
    transcendental::nearest_datum(function, operands)
}

/// The application, held by the argument `at`, at `point`, a rounding row's point where the real
/// value is irrational, so the value of no datum: `readings` pairs each row the answer rests on
/// with the reading its choice takes there, `point`'s own among them, and every one is recorded,
/// or stopped at, together (`super::at_open_points`). `point`'s reading `nearest-even` states the
/// datum nearest the real value, which `nearest` computes (`k_rust_domain`'s correctly rounded
/// evaluator, [`transcendental`]), and the application is that datum. Where `nearest` gives none
/// (its work past the evaluator's precision ceiling, or the datum's text past
/// `MAX_FLOAT_CANONICAL_BITS`), the application is left unevaluated with its value existing by
/// that reading, `ValueUncomputed` (`detail` says which), the unsupported hook where a run uses
/// its value. `unnamed` gives the value a `total` declaration gives, which no text names
/// (`super::Stated::Unnamed`), and nothing at a symbol declared a function alone; `rest` states
/// nothing, the application left unevaluated with its definedness unknown. `nearest` runs only
/// under `nearest-even`.
fn irrational_value(
    point: OpenPoint,
    readings: &[(OpenPoint, Option<&'static str>)],
    at: &Term,
    detail: &str,
    nearest: impl FnOnce() -> Option<FloatValue>,
) -> HookResult<BuiltinResult> {
    use crate::open_point::{NEAREST_EVEN, UNNAMED};
    let reading = readings
        .iter()
        .find(|(of, _)| *of == point)
        .and_then(|(_, reading)| *reading);
    super::at_open_points(point, readings, at, || match reading? {
        NEAREST_EVEN => Some(super::Stated::Answer(match nearest() {
            Some(datum) => BuiltinResult::Value(datum_term(&datum)),
            None => BuiltinResult::Unsupported(UnsupportedHookReason::ValueUncomputed {
                detail: format!(
                    "{detail}, which this evaluator does not compute here: past its precision \
                     ceiling, or a datum whose text is past MAX_FLOAT_CANONICAL_BITS"
                ),
            }),
        })),
        UNNAMED if super::declared_total() => Some(super::Stated::Unnamed),
        _ => None,
    })
}

/// The rows `atan2Float` at two positive finite values `left` and `right` rests on, read at one
/// format, each with the reading its parameter's choice takes there: row
/// float-atan2-irrational-rounding, the angle being irrational under both orders
/// (kk:t532-float-atan2 (3a)), and, where the values differ, row atan2-argument-order before it,
/// the two orders then naming two angles. Equal values name one angle under both orders
/// (pi/4), and the order is not read.
fn irrational_angle_rows(
    left: &FloatValue,
    right: &FloatValue,
) -> Vec<(OpenPoint, Option<&'static str>)> {
    let rounding = OpenPoint::FLOAT_ATAN2_IRRATIONAL_ROUNDING;
    let mut rows = Vec::new();
    if (left.negative, &left.magnitude) != (right.negative, &right.magnitude) {
        let order = OpenPoint::ATAN2_ARGUMENT_ORDER;
        rows.push((order, crate::open_point::chosen_reading(order, false)));
    }
    rows.push((rounding, crate::open_point::chosen_reading(rounding, false)));
    rows
}

/// Why the declaration alone constrains `atan2Float` at a zero of negative sign beside a
/// positive operand.
const UNRULED_ZERO: &str = "atan2Float at a zero of negative sign beside a positive operand, which \
                            kk:t532-float-atan2 (6) leaves unruled";

/// Rows an answer rests on, each with the reading its parameter's choice takes, in the order
/// they are read.
type Rows = Vec<(OpenPoint, Option<&'static str>)>;

/// Where [`beside_a_zero`] puts `atan2Float` at a zero beside a positive finite operand of one
/// format, under the readings its rows take.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BesideAZero {
    /// The zero is the ordinate: the angle is 0, a zero of the format whose sign no sentence
    /// states (kk:t532-float-atan2 (4), its reading's answer; kk:t247-float-round-integral (4)).
    Zero,
    /// The zero is the abscissa: the angle is pi/2, irrational, point irrational-angle's (t532
    /// (3a)).
    RightAngle,
    /// The zero is of negative sign, which t532 (6) leaves unruled: the declaration's reading.
    Unruled,
    /// A row the answer rests on takes no reading that names it (`rest` of
    /// float-zero-literal-sign, or none in a strict run): nothing is stated.
    Unstated,
}

/// `atan2Float` at `left` and `right`, the values of `arguments`, where one is a zero and the
/// other a positive finite value of the same format: where it is, beside the rows it rests on,
/// each with the reading its parameter's choice takes, in the order they are read. `None` at
/// every other pair.
///
/// - The zero's sign. kk:t532-float-atan2 (6) rules no zero operand of negative sign. A token of
///   value 0 names one of its format's zeros, and kk:t290-float-literal-neg-zero leaves open
///   which (float-zero-literal-sign): `written-sign` names the zero of the written sign, `rest`
///   names neither, and then nothing is stated. A zero no token writes is the datum read.
/// - At a zero of negative sign the described hook's sentence is silent (t532 (6)): withheld,
///   no row of its own read ([`super::withheld_at_a_silence`]; KCore's ruling 2026-12-04).
/// - At the positive zero the coordinates are as atan2-argument-order assigns them (t532 (4)):
///   the zero the ordinate gives the angle 0, the zero the abscissa pi/2, whose value is row
///   float-atan2-irrational-rounding's (read last).
fn beside_a_zero(
    left: &FloatValue,
    right: &FloatValue,
    arguments: &[Term],
) -> Option<(BesideAZero, Rows)> {
    use crate::open_point::{ABSCISSA_FIRST, ORDINATE_FIRST, WRITTEN_SIGN, chosen_reading};
    let positive = |value: &FloatValue| {
        !value.zero() && !value.sign_negative() && !value.infinite() && !value.not_a_number()
    };
    let at = match (left.zero(), right.zero()) {
        (true, false) if positive(right) => 0,
        (false, true) if positive(left) => 1,
        _ => return None,
    };
    if !left.same_format(right) {
        return None;
    }
    let zero = if at == 0 { left } else { right };
    let mut rows = Vec::new();
    let negative = if zero_token(&arguments[at]) {
        let point = OpenPoint::FLOAT_ZERO_LITERAL_SIGN;
        let reading = chosen_reading(point, false);
        rows.push((point, reading));
        (reading == Some(WRITTEN_SIGN)).then(|| zero.sign_negative())
    } else {
        Some(zero.sign_negative())
    };
    let Some(negative) = negative else {
        return Some((BesideAZero::Unstated, rows));
    };
    if negative {
        return Some((BesideAZero::Unruled, rows));
    }
    let order = OpenPoint::ATAN2_ARGUMENT_ORDER;
    let reading = chosen_reading(order, false);
    rows.push((order, reading));
    let zero_is_ordinate = match reading {
        Some(ORDINATE_FIRST) => at == 0,
        Some(ABSCISSA_FIRST) => at == 1,
        _ => return Some((BesideAZero::Unstated, rows)),
    };
    if zero_is_ordinate {
        return Some((BesideAZero::Zero, rows));
    }
    let rounding = OpenPoint::FLOAT_ATAN2_IRRATIONAL_ROUNDING;
    rows.push((rounding, chosen_reading(rounding, false)));
    Some((BesideAZero::RightAngle, rows))
}

/// The outcome of `hook` where its value is a zero of its operands' format whose sign no
/// sentence states (`source` says which sentence names the real 0): one datum of the two, which
/// the text names neither of, as kk:t247-float-round-integral (4) records a zero result, and no
/// open point, no reading carrying a sense of either sign (SCHEMA.md 2.3, "A value the text
/// names none of"). The application is left unevaluated as that value, defined, its arguments
/// being data the evaluator read (as at [`min_max_one_format`]), and [`some_zero`] keeps the
/// facts the text states of it.
fn zero_of_unstated_sign(hook: &str, source: &str) -> BuiltinResult {
    BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
        detail: format!(
            "{hook} is here a zero of its operands' Float format whose sign no sentence states \
             ({source})"
        ),
        defined: true,
        defined_at_defined_arguments: true,
        at_a_silence: false,
        point: None,
    })
}

/// A zero some sentence states an application to be while naming not every fact of it: the term
/// stays the application (SCHEMA.md 2.3, "A value the text names none of"), and the facts stated
/// are kept beside it, as [`SomeNan`] keeps a NaN's. Its value is 0, so every comparison with it
/// is decided as with either zero (`0.0 ==Float -0.0`, domains.md:1636-1638;
/// kk:t144-float-comparisons), and `isNaN` of it is false; its sign is stated by no sentence, so
/// `signFloat` of it is not answered, and nothing else reads it. Where the facts hold only
/// under the readings taken at a point, a step that uses them reads `readings` at `point`
/// (`super::at_open_points`); where a settled entry states them (`point` `None`), it reads
/// nothing.
///
/// - `minFloat` and `maxFloat` of a format's two zeros: a zero of that format, sign unstated
///   (kk:t814-float-max-min-zero (4)), reading nothing.
/// - `atan2Float` at the positive zero, the ordinate, beside a positive finite operand of one
///   format: a zero of that format, sign unstated, under the readings [`beside_a_zero`] takes.
/// - `sinFloat` and `atanFloat` at a zero of any format (kk:t725-float-exp-sin-cos-atan (3),
///   (3a)), and `logFloat(1.0)`, `tanFloat` and `asinFloat` at either zero and `acosFloat(1.0)`
///   of binary64 (kk:t531-float-log-tan-asin-acos (3), kk:t824-float-log-tan-asin-acos-operands
///   (3)): a zero of the operand's format, sign unstated ([`real_zero_at`]), reading nothing.
/// - `floorFloat`, `ceilFloat` and `truncFloat` where the integer their sentence names is 0: a
///   zero of the operand's format, sign unstated (kk:t247-float-round-integral (4); [`unary`]),
///   reading nothing.
struct SomeZero {
    point: Option<OpenPoint>,
    readings: Vec<(OpenPoint, Option<&'static str>)>,
}

impl SomeZero {
    /// `answer`, a fact of this zero, at the readings it rests on, held by `at`.
    fn read(&self, at: &Term, answer: BuiltinResult) -> HookResult<BuiltinResult> {
        match self.point {
            None => Ok(answer),
            Some(point) => super::at_open_points(point, &self.readings, at, || {
                Some(super::Stated::Answer(answer))
            }),
        }
    }
}

/// The [`SomeZero`] `term` is, if any. `None` for every other term, a zero datum included (a
/// token names its datum, as float-zero-literal-sign reads it).
fn some_zero(term: &Term) -> HookResult<Option<SomeZero>> {
    let TermKind::Application {
        symbol, arguments, ..
    } = term.kind()
    else {
        return Ok(None);
    };
    let Some(hook) = symbol.attributes.hook.as_deref() else {
        return Ok(None);
    };
    if let [operand] = arguments.as_slice()
        && (EXP_SIN_COS_ATAN.contains(&hook) || LOG_TAN_ASIN_ACOS.contains(&hook))
    {
        let Ok(Some(operand)) = read_float(hook, operand) else {
            return Ok(None);
        };
        let Some(value) = operand.exact().filter(|value| !value.not_a_number()) else {
            return Ok(None);
        };
        return Ok(real_zero_at(hook, &value).map(|_| SomeZero {
            point: None,
            readings: Vec::new(),
        }));
    }
    if let ([operand], Some(direction)) = (arguments.as_slice(), integral_direction(hook)) {
        let Ok(Some(operand)) = read_float(hook, operand) else {
            return Ok(None);
        };
        let Some(value) = operand.exact().filter(|value| !value.not_a_number()) else {
            return Ok(None);
        };
        let zero = matches!(
            generic::integral(&value, direction),
            Ok(generic::Integer::Value(result)) if result.zero()
        );
        return Ok(zero.then(|| SomeZero {
            point: None,
            readings: Vec::new(),
        }));
    }
    if !matches!(hook, "FLOAT.min" | "FLOAT.max" | "FLOAT.atan2") || arguments.len() != 2 {
        return Ok(None);
    }
    let Some((left, right)) = read_operands(hook, arguments)? else {
        return Ok(None);
    };
    let (Some(left), Some(right)) = (left.exact(), right.exact()) else {
        return Ok(None);
    };
    if hook != "FLOAT.atan2" {
        return Ok(opposite_zeros(&left, &right).then(|| SomeZero {
            point: None,
            readings: Vec::new(),
        }));
    }
    Ok(match beside_a_zero(&left, &right, arguments) {
        Some((BesideAZero::Zero, readings)) => Some(SomeZero {
            point: Some(OpenPoint::ATAN2_ARGUMENT_ORDER),
            readings,
        }),
        _ => None,
    })
}

/// A comparison (`hook`, `comparison`) with a [`SomeZero`] operand, beside another or a Float
/// datum the evaluator reads exactly: the comparison of 0 with the other value, which holds
/// whichever zero the operand is, both being of value 0 (domains.md:1636-1638), read at the
/// readings the zeros rest on, and at float-infinity-token-order beside an infinity token
/// ([`compared`]). `None` where neither operand is one, or the other is no datum read exactly.
fn compared_with_some_zero(
    hook: &str,
    arguments: &[Term],
    comparison: Comparison,
) -> HookResult<Option<BuiltinResult>> {
    expect_arity(hook, arguments, 2)?;
    let zeros = [some_zero(&arguments[0])?, some_zero(&arguments[1])?];
    let datum = |at: usize| -> HookResult<Option<FloatValue>> {
        Ok(read_float(hook, &arguments[at])?.and_then(|operand| operand.exact()))
    };
    let answer = match &zeros {
        [None, None] => return Ok(None),
        [Some(_), Some(_)] => {
            BuiltinResult::Value(bool_term(holds(Some(Ordering::Equal), comparison)))
        }
        [Some(_), None] => {
            let Some(right) = datum(1)? else {
                return Ok(None);
            };
            let left = right.zero_of(false);
            compared(
                arguments,
                &left,
                &right,
                holds(left.order(&right), comparison),
                comparison,
            )?
        }
        [None, Some(_)] => {
            let Some(left) = datum(0)? else {
                return Ok(None);
            };
            let right = left.zero_of(false);
            compared(
                arguments,
                &left,
                &right,
                holds(left.order(&right), comparison),
                comparison,
            )?
        }
    };
    let mut readings = Vec::new();
    let mut at = None;
    for (zero, argument) in zeros.iter().zip(arguments) {
        if let Some(zero) = zero {
            readings.extend(zero.readings.iter().copied());
            if let Some(point) = zero.point {
                at.get_or_insert((point, argument));
            }
        }
    }
    match at {
        None => Ok(Some(answer)),
        Some((point, at)) => SomeZero {
            point: Some(point),
            readings,
        }
        .read(at, answer)
        .map(Some),
    }
}

/// Whether `comparison` holds of two values in the order `order`, `None` where they are
/// unordered (a NaN among them).
fn holds(order: Option<Ordering>, comparison: Comparison) -> bool {
    order.is_some_and(|order| match comparison {
        Comparison::Less => order == Ordering::Less,
        Comparison::LessEqual => order != Ordering::Greater,
        Comparison::Greater => order == Ordering::Greater,
        Comparison::GreaterEqual => order != Ordering::Less,
        Comparison::Equal => order == Ordering::Equal,
    })
}

/// `atan2Float` (`hook`) applied to `arguments`: where kk:t532-float-atan2 and its rows put the
/// application, and at an irrational angle under `nearest-even` the datum nearest it, which the
/// correctly rounded evaluator [`transcendental::angle_correctly_rounded`] computes.
///
/// - A NaN operand, an infinite or negative one, and the origin, two zeros: t532 (3) and (6)
///   rule nothing there: a silence of the described hook, withheld, nothing read or recorded
///   ([`super::withheld_at_a_silence`]; KCore's ruling 2026-12-04).
/// - Two positive finite operands of one format: the angle is irrational under both orders
///   (t532 (3a)), and row float-atan2-irrational-rounding's `nearest-even` states the datum
///   nearest it ([`irrational_value`]). Where the two values are equal both orders name one
///   angle, pi/4, and that row alone is read; elsewhere the orders name two, and row
///   atan2-argument-order is read beside it ([`irrational_angle_rows`]), its reading saying
///   which operand is the ordinate. A default-mode run records them and gives the datum; a
///   strict run stops.
/// - A zero operand beside a positive one, at one format: the rows [`beside_a_zero`] names.
///   Where the angle is 0 (the zero the ordinate), the value is a zero of the operands' format
///   whose sign no sentence states (t532 (4); kk:t247-float-round-integral (4)): one datum of
///   the two, no open point of its own, so the application is left unevaluated, defined, and
///   kept as a [`SomeZero`]. Where it is pi/2 (the positive zero the abscissa), row
///   float-atan2-irrational-rounding's value, the datum nearest pi/2 ([`irrational_value`]); at
///   a zero of negative sign, which t532 (6) leaves unruled, withheld as a silence.
///
/// At two operands of different formats (kk:t145-float-arith-two-formats names the hook) the
/// application reads float-arith-mixed-formats first and then the same rows at their values
/// ([`at_two_formats`]): unruled at one format, the same silence, withheld, that row not read
/// (its readings all agree there; KCore's answer 1c, 2026-12-04); at two positive operands the rounding rows, under
/// `nearest-even` a value of a format the text does not name, which needs no arctangent
/// computed; beside a zero operand, nothing is claimed (the unsupported hook).
fn arctangent(hook: &str, arguments: &[Term]) -> HookResult<BuiltinResult> {
    let not_implemented = || {
        Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::NotImplemented,
        ))
    };
    let [left, right] = arguments else {
        return expect_arity(hook, arguments, 2).map(|()| BuiltinResult::NotApplicable);
    };
    // A hook with a step at Float domain values (the datum nearest an irrational angle): at an
    // operand that is none, `NotApplicable`, as every such hook answers.
    if float_text(left).is_none() || float_text(right).is_none() {
        return Ok(BuiltinResult::NotApplicable);
    }
    let (Ok(Some(left)), Ok(Some(right))) = (read_float(hook, left), read_float(hook, right))
    else {
        return not_implemented();
    };
    let two_formats = MIXED_FORMAT_HOOKS.contains(&hook) && left.format() != right.format();
    // A NaN operand, beside another the evaluator reads, of its format or another: "the
    // arctangent of two floats" (domains.md:1597) names no angle at what is no number (1541), and
    // kk:t532-float-atan2 (6) leaves a NaN operand unruled: a silence of a described hook,
    // withheld (KCore's ruling 2026-12-04). At two formats it is the same silence: every reading
    // of row float-arith-mixed-formats agrees with the one-format answer there, so that row is
    // not read (KCore's answer 1c, 2026-12-04).
    let (Some(left_value), Some(right_value)) = (left.exact(), right.exact()) else {
        // Values the backend does not read: whether the one-format application is ruled there is
        // not known, so no reading is asked and no value claimed.
        return not_implemented();
    };
    let nan = if left_value.not_a_number() {
        Some(&arguments[0])
    } else if right_value.not_a_number() {
        Some(&arguments[1])
    } else {
        None
    };
    if nan.is_some() {
        return Ok(super::withheld_at_a_silence(
            "atan2Float with a NaN operand, which kk:t532-float-atan2 (6) leaves unruled"
                .to_owned(),
        ));
    }
    // kk:t532-float-atan2 (6) leaves unruled an infinite operand (the tokens `Infinity` and
    // `-Infinity` among them), a negative one and a zero of negative sign, and (3) the origin,
    // two zeros: at those values, whichever zero a zero token names, a silence of the described
    // hook, withheld at one format and at two alike (KCore's ruling 2026-12-04 and its answer
    // 1c; before, t468's `rest`). Elsewhere, at finite operands not negative and
    // not both zero, the one-format value rests on t532's points irrational-angle and
    // argument-order, or on which zero a zero token names.
    let unruled = left_value.infinite()
        || right_value.infinite()
        || (left_value.zero() && right_value.zero())
        || [&left_value, &right_value]
            .iter()
            .any(|value| !value.zero() && value.sign_negative());
    if unruled {
        return Ok(super::withheld_at_a_silence(
            "atan2Float at an infinite or negative operand, or at the origin, which \
             kk:t532-float-atan2 (3) and (6) leave unruled"
                .to_owned(),
        ));
    }
    if left_value.zero() || right_value.zero() {
        // A zero beside a positive operand. At two formats nothing is claimed.
        if two_formats {
            return not_implemented();
        }
        let Some((angle, rows)) = beside_a_zero(&left_value, &right_value, arguments) else {
            return not_implemented();
        };
        let at = &arguments[usize::from(!left_value.zero())];
        let last = rows.last().map(|(point, _)| *point);
        return match (angle, last) {
            (BesideAZero::Zero, _) => {
                super::at_open_points(OpenPoint::ATAN2_ARGUMENT_ORDER, &rows, at, || {
                    Some(super::Stated::Answer(zero_of_unstated_sign(
                        hook,
                        "kk:t532-float-atan2 (4)",
                    )))
                })
            }
            (BesideAZero::RightAngle, _) => {
                // The positive zero is the abscissa, the positive operand the ordinate.
                let (ordinate, abscissa) = if left_value.zero() {
                    (&right_value, &left_value)
                } else {
                    (&left_value, &right_value)
                };
                irrational_value(
                    OpenPoint::FLOAT_ATAN2_IRRATIONAL_ROUNDING,
                    &rows,
                    at,
                    "atan2Float at a positive zero and a positive finite operand of one format, \
                     whose angle is pi/2 under the order taken, is the datum of the operands' \
                     format nearest it under float-atan2-irrational-rounding's reading \
                     nearest-even",
                    || nearest_datum(hook, &[ordinate.clone(), abscissa.zero_of(false)]),
                )
            }
            // The zero is of negative sign, as computed or as its token reads under
            // `written-sign` (that row read to reach it): a silence of the described hook,
            // withheld, no row of its own read (KCore's ruling 2026-12-04).
            (BesideAZero::Unruled, None) => {
                Ok(super::withheld_at_a_silence(UNRULED_ZERO.to_owned()))
            }
            (BesideAZero::Unruled, Some(_)) => {
                let answer = super::withheld_at_a_silence(UNRULED_ZERO.to_owned());
                super::at_open_points(OpenPoint::FLOAT_ZERO_LITERAL_SIGN, &rows, at, || {
                    Some(super::Stated::Answer(answer))
                })
            }
            (BesideAZero::Unstated, Some(point)) => {
                super::at_open_points(point, &rows, at, || None)
            }
            (BesideAZero::Unstated, None) => not_implemented(),
        };
    }
    // Two positive finite operands: an irrational angle under both orders (t532 (3a)).
    let rows = irrational_angle_rows(&left_value, &right_value);
    if two_formats {
        let rounding = OpenPoint::FLOAT_ATAN2_IRRATIONAL_ROUNDING;
        let reading = rows
            .iter()
            .find(|(of, _)| *of == rounding)
            .and_then(|(_, reading)| *reading);
        let order = rows
            .iter()
            .find(|(of, _)| *of == OpenPoint::ATAN2_ARGUMENT_ORDER)
            .map(|(_, reading)| *reading);
        return at_two_formats(
            hook,
            &left.format(),
            &right.format(),
            &arguments[1],
            Some(OneFormatAnswer {
                point: Some((rounding, reading)),
                sign: None,
                order,
                thin: false,
                // `nearest-even` gives a value; `rest` states none at one format, which
                // two formats keep.
                gives_a_value: reading
                    .filter(|reading| *reading == crate::open_point::NEAREST_EVEN)
                    .map(|_| true),
                nan: false,
            }),
        );
    }
    // The ordinate and the abscissa: as atan2-argument-order's reading assigns them, and at two
    // equal values either way (one angle, pi/4, under both orders).
    let coordinates = match rows
        .iter()
        .find(|(of, _)| *of == OpenPoint::ATAN2_ARGUMENT_ORDER)
        .map(|(_, reading)| *reading)
    {
        None | Some(Some(crate::open_point::ORDINATE_FIRST)) => Some((left_value, right_value)),
        Some(Some(crate::open_point::ABSCISSA_FIRST)) => Some((right_value, left_value)),
        Some(_) => None,
    };
    irrational_value(
        OpenPoint::FLOAT_ATAN2_IRRATIONAL_ROUNDING,
        &rows,
        &arguments[1],
        "atan2Float at two positive finite operands of one format, whose angle is irrational, \
         is the datum of the operands' format nearest it under \
         float-atan2-irrational-rounding's reading nearest-even",
        || {
            let (ordinate, abscissa) = coordinates?;
            nearest_datum(hook, &[ordinate, abscissa])
        },
    )
}

/// A hook of [`MIXED_FORMAT_HOOKS`] (`hook`) over operands of the two different formats
/// `left` and `right`: the open point float-arith-mixed-formats
/// (kk:t145-float-arith-two-formats), read as `super::at_open_point` says, at the second operand
/// `at`. No sentence names the format of such a result, nor says there is none. The registry's
/// decided reading `some-value` states that the application has a value, a Float of a format
/// the text does not name: one value, which no text names, so krust leaves the application
/// unevaluated, defined wherever its arguments are (a default-mode run takes the reading and
/// records it); a strict run stops at the application, and work that holds in every reading
/// withholds. `rest` states nothing (some Float or none, as each interpretation gives), so the
/// application is left unevaluated with its definedness unknown there. Whether either format is
/// one the backend computes is not read: no reading needs a value computed. Operands whose
/// values put the same operation at one format at an open point are [`at_two_formats`]'s.
fn mixed_formats(
    hook: &str,
    left: &FloatFormat,
    right: &FloatFormat,
    at: &Term,
) -> HookResult<BuiltinResult> {
    at_two_formats(hook, left, right, at, None)
}

/// What the same operation at one format answers at the values of two operands of different
/// formats, the format aside: every row that decides the one-format value, each with the reading
/// its parameter's choice takes there, read exactly as at one format, and whether those readings
/// give a value (`Some(true)`), none (`Some(false)`, "denote nothing"), or one krust does not
/// compute (`None`). The rows are the open point of the one-format operation those values are
/// at, if any, and float-zero-literal-sign where the value rests on which zero a zero-token
/// operand names ([`resting_zero`]): a literal's sign is a fact about the operand, whatever the
/// result's format (a8's ruling, 2026-12-01). A rounding row is read only where its readings
/// part on whether there is a value (a8's ruling, 2026-12-02): the datum it names is one of a
/// format, which is unnamed here under every rounding reading. So `+Float`, `-Float`, `*Float`
/// and `/Float` whose exact result is not a datum of every format holding both operands read
/// float-inexact-arithmetic-rounding ([`exact_result_at_every_format`]), whose `rest` gives some
/// Float or none, with kk:t525-float-bounds-no-positive-datum (3)'s point thin-format-finite-data
/// beside it where only a format with a field of 1 lacks the result (`thin`), and that point
/// alone where such a format takes part in finding the result a datum of every one (a8's
/// ruling (2), 2026-12-02); and `atan2Float` at two positive values reads kk:t532-float-atan2's rows,
/// float-atan2-irrational-rounding and, where the values differ, atan2-argument-order, as at one
/// format: there the rounding row decides whether the one-format application has a value at
/// all, an irrational angle having none the sentence names. No datum is built either: the
/// value's format is unnamed, so its other facts (a zero's sign, an infinity's) are written by
/// no term krust has.
struct OneFormatAnswer {
    /// The one-format point and its reading; `None` where the value is at none and rests on a
    /// zero token's sign alone (`-0.0f *Float 2.0`).
    point: Option<(OpenPoint, Option<&'static str>)>,
    /// float-zero-literal-sign's reading where the value rests on a zero token's sign.
    sign: Option<Option<&'static str>>,
    /// atan2-argument-order's reading where the value rests on which operand is the ordinate
    /// (`atan2Float` at two positive values that differ, [`irrational_angle_rows`]).
    order: Option<Option<&'static str>>,
    /// Whether the answer rests on the data of a format with a field of 1
    /// ([`EveryHoldingFormat::through_a_thin_format`]): t525 (3)'s point thin-format-finite-data,
    /// read as [`thin_format_data`] says.
    thin: bool,
    gives_a_value: Option<bool>,
    /// Whether the value those readings give is a NaN: at two formats a NaN of a format the text
    /// does not name ([`some_nan`]).
    nan: bool,
}

impl OneFormatAnswer {
    /// `point`, whose parameter's choice takes `reading`, where `answer` is the value that
    /// reading gives over `operands` (each beside the argument it is read from; `None` where
    /// krust computes none), which `compute` gives at every other choice of the zero tokens'
    /// signs: the answer at `point` read as at one format.
    fn at_point(
        point: OpenPoint,
        reading: Option<&'static str>,
        operands: &[(FloatValue, &Term); 2],
        answer: Option<Option<FloatValue>>,
        compute: impl Fn(&[FloatValue]) -> Option<FloatValue>,
    ) -> Self {
        let sign = answer
            .clone()
            .flatten()
            .and_then(|value| resting_zero(operands, &value, compute))
            .map(|_| crate::open_point::chosen_reading(OpenPoint::FLOAT_ZERO_LITERAL_SIGN, false));
        let nan = answer
            .as_ref()
            .and_then(Option::as_ref)
            .is_some_and(FloatValue::not_a_number);
        Self {
            point: Some((point, reading)),
            sign,
            order: None,
            thin: false,
            gives_a_value: answer.map(|value| value.is_some()),
            nan,
        }
    }

    /// A value the one-format sentences state at every format holding both operands, a format
    /// with a field of 1 among the least deciding it
    /// ([`EveryHoldingFormat::EveryThroughAThinFormat`]): at no open point of the one-format
    /// operation, resting on t525 (3)'s point thin-format-finite-data alone.
    fn stated_through_a_thin_format() -> Self {
        Self {
            point: None,
            sign: None,
            order: None,
            thin: true,
            gives_a_value: Some(true),
            nan: false,
        }
    }

    /// The rows the answer rests on, the one-format point's first, after the row it is stated
    /// under, if any ([`beside_its_premise`]).
    fn readings(&self) -> impl Iterator<Item = (OpenPoint, Option<&'static str>)> + '_ {
        self.point
            .into_iter()
            .flat_map(|(point, reading)| beside_its_premise(point, reading))
            .chain(
                self.sign
                    .map(|sign| (OpenPoint::FLOAT_ZERO_LITERAL_SIGN, sign)),
            )
            .chain(
                self.order
                    .map(|order| (OpenPoint::ATAN2_ARGUMENT_ORDER, order)),
            )
            .chain(self.thin.then(thin_format_data))
    }
}

/// A hook of [`MIXED_FORMAT_HOOKS`] (`hook`) over operands of the two different formats `left`
/// and `right`, at the second operand `at`, where `one` is what the same operation at one format
/// answers at the operands' values ([`OneFormatAnswer`]; `None` where those values are at no
/// open point of it). Row float-arith-mixed-formats (kk:t145-float-arith-two-formats) decides
/// only the result's format: whether there is a value, and which, is the one-format answer, the
/// format left unnamed where there is one (the entry's "What the point decides", a8's ruling
/// 2026-12-01). The format's question comes first (kk:t837-float-arith-nan-operand (5): "Operands
/// of two formats are kk:t145-float-arith-two-formats's, whose question, the result's format,
/// comes first"), so the application reads float-arith-mixed-formats, and under `some-value` the
/// one-format rows: a value there is a Float of a format the text does not name, no term krust
/// writes, so the application is left unevaluated, defined wherever its arguments are (a fact
/// of the value besides, a zero's sign, is lost with it); no value there is none here (two
/// formats create no value); where float-zero-literal-sign's reading names no zero, the
/// application is as `rest` leaves it, as at one format. A default-mode run records every
/// reading; a strict run stops at float-arith-mixed-formats, the point a stop names being one;
/// work in no scope withholds. Under another reading of the format's row the one-format rows
/// are not read, and the application is left as [`mixed_formats`] leaves it.
fn at_two_formats(
    hook: &str,
    left: &FloatFormat,
    right: &FloatFormat,
    at: &Term,
    one: Option<OneFormatAnswer>,
) -> HookResult<BuiltinResult> {
    use crate::open_point::{SOME_VALUE, WRITTEN_SIGN};
    let point = OpenPoint::FLOAT_ARITH_MIXED_FORMATS;
    let reading = crate::open_point::chosen_reading(point, false);
    let one = one.filter(|_| reading == Some(SOME_VALUE));
    let mut readings = vec![(point, reading)];
    readings.extend(one.iter().flat_map(OneFormatAnswer::readings));
    super::at_open_points(point, &readings, at, || {
        if reading? != SOME_VALUE {
            return None;
        }
        let detail = match &one {
            None => format!(
                "{hook} of a Float of the format {left} and one of the format {right} is at the \
                 open point {point}, whose reading some-value gives it a value of a format the \
                 text does not name (kk:t145-float-arith-two-formats)"
            ),
            Some(one) => {
                if let Some(sign) = one.sign
                    && sign? != WRITTEN_SIGN
                {
                    return Some(super::Stated::Nothing);
                }
                if !one.gives_a_value? {
                    return Some(super::Stated::Answer(BuiltinResult::Bottom(
                        super::Undefinedness::Stated,
                    )));
                }
                let rows: Vec<String> = one.readings().map(|(row, _)| row.to_string()).collect();
                format!(
                    "{hook} of a Float of the format {left} and one of the format {right} is at \
                     the open point {point}, whose reading some-value gives it the value the \
                     operation gives at one format, read at {}, with a format the text does not \
                     name (kk:t145-float-arith-two-formats)",
                    rows.join(" and ")
                )
            }
        };
        Some(super::Stated::Answer(BuiltinResult::Unsupported(
            UnsupportedHookReason::Unspecified {
                detail,
                defined: super::arguments_defined(),
                defined_at_defined_arguments: true,
                at_a_silence: false,
                point: Some(point),
            },
        )))
    })
}

/// The hooks whose application at a NaN operand is the point float-arith-nan-operand
/// (kk:t837-float-arith-nan-operand): `+Float`, `-Float`, `*Float`, `/Float` and `^Float`, the
/// entry's `hook` list. `%Float`, `--Float`, `absFloat`, `minFloat` and `maxFloat` at a NaN are
/// other entries' points.
const NAN_OPERAND_HOOKS: &[&str] = &[
    "FLOAT.add",
    "FLOAT.sub",
    "FLOAT.mul",
    "FLOAT.div",
    "FLOAT.pow",
];

/// Whether `hook` over `left` and `right` is at the point of kk:t837-float-arith-nan-operand,
/// formats aside: a hook of [`NAN_OPERAND_HOOKS`] with a NaN operand, whatever the other operand
/// is (the entry's (5): no sentence names a value with a NaN operand, whatever the other), but a
/// quotient by a zero, `NaN /Float 0.0` and `NaN /Float -0.0`, which stays
/// kk:t143-float-special-operands's point zero-divisor ([`binary_point`]; the entry's (5)).
/// An infinite operand with no NaN reads nothing here (the entry's (6)): `Infinity -Float
/// Infinity` is no NaN operand.
fn at_a_nan_operand<V: Datum>(hook: &str, left: &V, right: &V) -> bool {
    NAN_OPERAND_HOOKS.contains(&hook)
        && (left.not_a_number() || right.not_a_number())
        && !(hook == "FLOAT.div" && right.zero())
}

/// `hook`, `+Float`, `-Float`, `*Float`, `/Float` or `^Float`, over `operands`, two operands of
/// different formats each beside the argument it is read from, at [`at_two_formats`]: what the
/// same operation at one format answers at those values ([`OneFormatAnswer`]), read as
/// [`binary`] reads it at one format, by value alone:
///
/// - a quotient by a zero, or a zero sum of two finite operands, is the point
///   [`special_values_point`] names, read by its case's pick ([`point_value`]);
/// - else a NaN operand is float-arith-nan-operand's (kk:t837-float-arith-nan-operand), whose
///   NaN rests on no zero's sign, which is not read, as at one format
///   ([`nan_operand_at_one_format`]);
/// - else an infinite operand is a point of kk:t849-float-arith-infinite-operand
///   ([`infinite_operand_point`]), read by its row beside its premise
///   float-infinity-token-order ([`infinite_operand_value`]; `Infinityf +Float 1.0`, an
///   infinity; `1.0f /Float Infinity`, a zero; `0.0f *Float Infinity`, a NaN);
/// - else a zero product or quotient ([`zero_factor_value`]) is at no point, but its sign rests
///   on a zero token's (`-0.0f *Float 2.0` is a negative zero);
/// - else an exact result that is no datum of some format holding both operands, a nonzero
///   number, is float-inexact-arithmetic-rounding's ([`exact_result_at_every_format`]):
///   `nearest-even` gives a value, of a format unnamed here, `rest` some value or none, so the
///   readings part on existence and the row is read (`0.1f +Float 0.2`, `1.0f /Float 3.0`),
///   with kk:t525-float-bounds-no-positive-datum (3)'s point thin-format-finite-data after it
///   where that format has a field of 1 (`1.0f +Float 1.0`, 2 no datum of p2x1);
/// - else an exact result found a datum of every format holding both operands at a least one
///   with a field of 1 (`2.0f /Float 2.0`, 1 a datum of p2x1 and of p1x2; `-1.0f *Float 2.0`)
///   is stated, resting on that point alone ([`OneFormatAnswer::stated_through_a_thin_format`];
///   a8's ruling (2), 2026-12-02).
///
/// `None` elsewhere: an exact result that is a datum of every format holding both operands,
/// found so without a thin format's data (`1.0f *Float 2.0` and `0.1f +Float 0.0`, an operand's
/// own value; `6.0f /Float 3.0`). An operand the backend does not
/// read (a format with a field of 1, a text beyond the bound) leaves the application to
/// [`mixed_formats`] alone.
fn one_format_answer(hook: &str, operands: [(&Operand<'_>, &Term); 2]) -> Option<OneFormatAnswer> {
    let [(left, left_term), (right, right_term)] = operands;
    let (left, right) = (left.exact()?, right.exact()?);
    let values = [(left.clone(), left_term), (right.clone(), right_term)];
    if let Some((point, pick)) = special_values_point(hook, &left, &right) {
        let reading = crate::open_point::per_case_reading(point, pick);
        // A reading krust does not compute (point_value's None) is no answer, not "no value".
        let answer = reading
            .and_then(|reading| point_value(point, reading, &left, &right))
            .map(Some);
        return Some(OneFormatAnswer::at_point(
            point,
            reading,
            &values,
            answer,
            |values| special_values_value(hook, &values[0], &values[1]),
        ));
    }
    if at_a_nan_operand(hook, &left, &right) {
        let point = OpenPoint::FLOAT_ARITH_NAN_OPERAND;
        let reading = crate::open_point::chosen_reading(point, false);
        return Some(OneFormatAnswer {
            point: Some((point, reading)),
            sign: None,
            order: None,
            thin: false,
            gives_a_value: reading.and_then(nan_operand_gives_a_nan),
            nan: reading
                .is_some_and(|reading| nan_operand_names_a_nan(hook, reading, &left, &right)),
        });
    }
    if let Some(point) = infinite_operand_point(hook, &left, &right) {
        let reading = crate::open_point::chosen_reading(point, false);
        // A reading krust does not compute (`unnamed-or-none`) is no answer, not "no value".
        let answer = reading
            .and_then(|reading| infinite_operand_value(hook, point, reading, &left, &right))
            .map(Some);
        return Some(OneFormatAnswer::at_point(
            point,
            reading,
            &values,
            answer,
            |values| infinite_operand_value(hook, point, reading?, &values[0], &values[1]),
        ));
    }
    if let Some(zero) = zero_factor_value(hook, &left, &right) {
        resting_zero(&values, &zero, |values| {
            zero_factor_value(hook, &values[0], &values[1])
        })?;
        return Some(OneFormatAnswer {
            point: None,
            sign: Some(crate::open_point::chosen_reading(
                OpenPoint::FLOAT_ZERO_LITERAL_SIGN,
                false,
            )),
            order: None,
            thin: false,
            gives_a_value: Some(true),
            nan: zero.not_a_number(),
        });
    }
    let thin = match exact_result_at_every_format(hook, &left, &right)? {
        EveryHoldingFormat::Every => return None,
        EveryHoldingFormat::EveryThroughAThinFormat => {
            return Some(OneFormatAnswer::stated_through_a_thin_format());
        }
        EveryHoldingFormat::NotAtAWideFormat => false,
        EveryHoldingFormat::NotAtAThinFormat => true,
    };
    let point = OpenPoint::FLOAT_INEXACT_ARITHMETIC_ROUNDING;
    let reading = crate::open_point::chosen_reading(point, false);
    Some(OneFormatAnswer {
        point: Some((point, reading)),
        sign: None,
        order: None,
        thin,
        gives_a_value: (reading == Some(crate::open_point::NEAREST_EVEN)).then_some(true),
        nan: false,
    })
}

/// A nonzero dyadic rational `±significand * 2^quantum`, `significand` odd, its sign aside: the
/// value of every nonzero finite datum of every format, and the exact result the two-format
/// predicate ([`at_every_format_holding`]) asks about.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Dyadic {
    significand: num_bigint::BigUint,
    quantum: BigInt,
}

impl Dyadic {
    /// The magnitude of `value`, a nonzero finite value; `None` at a zero, an infinity and a
    /// NaN.
    fn of(value: &FloatValue) -> Option<Self> {
        match &value.magnitude {
            k_rust_domain::float::FloatMagnitude::Finite {
                significand,
                quantum,
            } => Some(Self {
                significand: significand.clone(),
                quantum: quantum.clone(),
            }),
            _ => None,
        }
    }

    /// The magnitude of the nonzero integer `numerator` over `2^shift` times the odd integer
    /// `odd_denominator`; `None` where it is no dyadic rational (the odd part of the
    /// denominator does not divide the numerator) or is zero.
    fn of_ratio(
        numerator: &num_bigint::BigUint,
        odd_denominator: &num_bigint::BigUint,
        shift: BigInt,
    ) -> Option<Self> {
        let twos = numerator.trailing_zeros()?;
        let odd = numerator >> twos;
        if !(&odd % odd_denominator).is_zero() {
            return None;
        }
        Some(Self {
            significand: odd / odd_denominator,
            quantum: BigInt::from(twos) - shift,
        })
    }

    /// The number of significant bits.
    fn bits(&self) -> u64 {
        self.significand.bits()
    }

    /// The exponent of the leading bit: the value lies in `[2^top, 2^(top + 1))`.
    fn top(&self) -> BigInt {
        &self.quantum + BigInt::from(self.bits()) - 1
    }

    /// Whether this is the value of a datum of the format whose fields are `precision` (N) and
    /// `exponent_bits` (M), both at least 1, on IEEE 754's binary encoding at those widths (a
    /// sign bit, an exponent field of M bits and a trailing significand of N - 1 bits, the
    /// exponent field's all-ones code kept for the infinities and the NaN, its all-zeros code for
    /// the zeros and the subnormals; domains.md:1478-1490, read so by
    /// kk:t525-float-bounds-no-positive-datum (3)). The normal data have exponents from
    /// `emin = 2 - 2^(M - 1)` to `emax = 2^(M - 1) - 1` and at most N significant bits; the
    /// subnormals are the multiples of `2^(emin - (N - 1))` below `2^emin`. So a nonzero dyadic
    /// is one exactly where it has at most N significant bits, its leading bit is at most
    /// `emax`, and its quantum at least `3 - 2^(M - 1) - N`. At M = 1 the range is empty
    /// (`emin = 1 > emax = 0`), every datum of a format pNx1 a subnormal one, and at N = 1 there
    /// is no subnormal: p1x1's finite data are its two zeros (t525 (3)).
    fn datum_of(&self, precision: &BigInt, exponent_bits: u64) -> bool {
        let half = BigInt::from(1) << (exponent_bits - 1);
        BigInt::from(self.bits()) <= *precision
            && self.top() < half
            && self.quantum >= BigInt::from(3) - &half - precision
    }
}

/// The least formats, as `(N, M)`, with both fields at least `least_field`, of which every value
/// of `held` is a datum ([`Dyadic::datum_of`]): `[(least_field, least_field)]` where `held` is
/// empty. A datum of a format stays one at a larger precision and at a wider exponent range (the
/// conditions of [`Dyadic::datum_of`] only loosen as N or M grows), so the formats holding every
/// value of `held` are those above one of these, and a value is a datum of every such format
/// exactly where it is one of each of these. They are several, not one: the precision a value
/// needs is its significant bits as a normal datum, more as a subnormal one at a narrower
/// exponent range (1 is a normal datum of p1x2 and a subnormal one of p2x1, and of no format
/// below both). So at each M from the least whose range reaches the largest leading bit, the
/// least N is the most significant bits of `held`, or more where the least quantum is below the
/// least subnormal's; that N falls as M grows, and each M where it falls gives one.
fn least_formats_holding(held: &[Dyadic], least_field: u64) -> Vec<(BigInt, u64)> {
    let least = BigInt::from(least_field);
    let (Some(top), Some(bottom)) = (
        held.iter().map(Dyadic::top).max(),
        held.iter().map(|value| value.quantum.clone()).min(),
    ) else {
        return vec![(least, least_field)];
    };
    let bits = held
        .iter()
        .map(|value| BigInt::from(value.bits()))
        .fold(least, BigInt::max);
    let mut formats: Vec<(BigInt, u64)> = Vec::new();
    let mut exponent_bits = least_field;
    loop {
        let half = BigInt::from(1) << (exponent_bits - 1);
        if top < half {
            let precision = (BigInt::from(3) - &half - &bottom).max(bits.clone());
            if formats.last().is_none_or(|(last, _)| precision < *last) {
                formats.push((precision.clone(), exponent_bits));
            }
            if precision == bits {
                return formats;
            }
        }
        exponent_bits += 1;
    }
}

/// Where an exact result of a two-format application, a nonzero number, is a datum of the
/// formats that hold both operands ([`at_every_format_holding`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum EveryHoldingFormat {
    /// A datum of every format holding both operands, decided without the data of a thin format:
    /// no least format holding both has a field of 1, or the result is an operand's own value
    /// (the same signed datum), a datum of every format holding that operand whatever its data.
    Every,
    /// A datum of every format holding both operands, decided at a least format holding both
    /// with a field of 1 (`2.0f /Float 2.0`: 1 a datum of p2x1 and of p1x2): the verdict rests
    /// on the data of a thin format, kk:t525-float-bounds-no-positive-datum (3)'s point
    /// thin-format-finite-data ([`thin_format_data`]; a8's ruling (2), 2026-12-02).
    EveryThroughAThinFormat,
    /// No datum of some format with both fields at least 2 holding both: decided by formats
    /// whose data K's text gives (domains.md:1478-1490), thin formats aside.
    NotAtAWideFormat,
    /// A datum of every format with both fields at least 2 holding both, and no datum of some
    /// format with a field of 1 holding both: decided by the data of a thin format, t525 (3)'s
    /// point thin-format-finite-data ([`thin_format_data`]).
    NotAtAThinFormat,
}

impl EveryHoldingFormat {
    /// Whether the verdict rests on the data of a thin format (t525 (3)).
    fn through_a_thin_format(self) -> bool {
        matches!(self, Self::EveryThroughAThinFormat | Self::NotAtAThinFormat)
    }
}

/// kk:t525-float-bounds-no-positive-datum (3)'s point thin-format-finite-data, which finite data
/// a format with a field of 1 has, and the reading its row's choice takes, for
/// [`OneFormatAnswer`]'s readings: row float-thin-format-finite-data, decided `ieee-encoding`
/// (the binary encoding at the format's widths, which [`Dyadic::datum_of`] computes). A
/// default-mode run records it, beside t804's float-inexact-arithmetic-rounding where rounding
/// decides whether there is a value; a strict run not granted it stops there (a8's rulings (1)
/// and (2), 2026-12-02). It is not float-min-value-off-domain, whose point is
/// `minValueFloat(1, 1)` alone.
fn thin_format_data() -> (OpenPoint, Option<&'static str>) {
    let point = OpenPoint::FLOAT_THIN_FORMAT_FINITE_DATA;
    (point, crate::open_point::chosen_reading(point, false))
}

/// Whether `result` (`None` where the exact result is no dyadic rational, so no datum of any
/// format) is a datum of every format of which both `operands`' values are data.
///
/// At two formats the answer is what the same operation at one format answers, its format
/// unnamed (kk:t145-float-arith-two-formats: "Whether the operation has a value at the operands,
/// and which, is what the same operation at ONE format answers"; under `some-value` "the
/// two-format answer is that reading's one-format answer, its format unnamed"). The same
/// operation at one format F takes both operands as data of F, so the unnamed format ranges over
/// the formats of which both values are data (a8's ruling, 2026-12-02, corrected): every `pNxM`
/// "where `N` and `M` are positive integers" (domains.md:1474-1476), thin ones included
/// (kk:t141-float-thin-formats), that holds both. A zero, an infinity and a NaN are data of
/// every format (t141 (2)), so only the nonzero finite operands bound those formats.
///
/// The formats with both fields at least 2 are asked first ([`least_formats_holding`]), their
/// data the binary encoding's at those widths, as for every format the backend reads. Where the
/// result is a datum of every one of those, the thin formats among those holding both decide,
/// and their data are the step that rests on kk:t525-float-bounds-no-positive-datum's premise
/// (3), "represented like an IEEE754 floating-point type" read as the binary encoding at one
/// bit of precision or one bit of exponent, the step t525 (7) calls most open to reversal and
/// its (8) leaves unruled at p1x2, p2x1 and the like: the point thin-format-finite-data. Every
/// verdict a least format with a field of 1 takes part in rests on that point (a8's ruling (2),
/// 2026-12-02): [`EveryHoldingFormat::NotAtAThinFormat`] where such a format lacks the result,
/// [`EveryHoldingFormat::EveryThroughAThinFormat`] where each holds it (`2.0f /Float 2.0`, 1 a
/// datum of p2x1 and of p1x2 on the encoding). A result that is an operand's own value, sign
/// included (`1.0f *Float 1.0`, `0.1f +Float 0.0`), is a datum of every format holding both
/// whatever data a thin format has, so its verdict reads no format's data and is `Every`; the
/// negated value of an operand is not (that a thin format's data are closed under negation is
/// the encoding's sign bit, part of the point). `result` is the exact result's sign (`true`
/// negative) and magnitude.
fn at_every_format_holding(
    result: Option<(bool, &Dyadic)>,
    operands: [&FloatValue; 2],
) -> EveryHoldingFormat {
    let Some((negative, result)) = result else {
        return EveryHoldingFormat::NotAtAWideFormat;
    };
    if operands
        .iter()
        .any(|operand| operand.negative == negative && Dyadic::of(operand).as_ref() == Some(result))
    {
        return EveryHoldingFormat::Every;
    }
    let held: Vec<Dyadic> = operands.into_iter().filter_map(Dyadic::of).collect();
    let at_every = |least_field| {
        least_formats_holding(&held, least_field)
            .iter()
            .all(|(precision, exponent_bits)| result.datum_of(precision, *exponent_bits))
    };
    if !at_every(2) {
        EveryHoldingFormat::NotAtAWideFormat
    } else if !at_every(1) {
        EveryHoldingFormat::NotAtAThinFormat
    } else if least_formats_holding(&held, 1)
        .iter()
        .any(|(precision, exponent_bits)| *precision == BigInt::from(1) || *exponent_bits == 1)
    {
        EveryHoldingFormat::EveryThroughAThinFormat
    } else {
        EveryHoldingFormat::Every
    }
}

/// Where the exact result of `hook` (`+Float`, `-Float`, `*Float` or `/Float`) over `left` and
/// `right`, values of two formats, a nonzero number, is a datum of the formats holding both
/// ([`at_every_format_holding`]); `None` at another hook, at an infinite or NaN operand (whose
/// result is an infinity or a NaN, a datum of every format: kk:t141-float-thin-formats (2)),
/// and at a zero result, a datum of every format.
///
/// Where it is no datum of some format holding both, the same operation at that format is
/// kk:t804-float-inexact-arithmetic's point, row float-inexact-arithmetic-rounding, whose
/// readings part on whether the application has a value at all (`nearest-even` gives one,
/// krs/semantics/kore/texts/t804-float-inexact-arithmetic/entry.toml:47-50; `rest` some Float or
/// none, the four not being total, :54-57), and the result's format is one the text does not
/// name (kk:t145-float-arith-two-formats, every reading), so the two-format application reads
/// that row: `0.1f +Float 0.2`, whose exact sum has more significant bits than the least
/// precision holding both; `1.0f /Float 3.0`, no dyadic rational. Where it is a datum of every one,
/// every such format states it and the row is not read: `1.0f *Float 2.0`, `2.0f -Float 1.0`,
/// `0.1f +Float 0.0`. `1.0f +Float 1.0` is a thin case: 1 is a datum of p1x2 and of p2x1, and 2
/// of p1x2 and of every format with both fields at least 2 holding 1, but of no datum of p2x1,
/// whose data on the binary encoding are its zeros and ±1 (one exponent bit leaves only the
/// subnormal code, one trailing bit the value 1): it reads the row on t525's premise.
///
/// The exact result is built on the values' significands, never rounded, so no size bound
/// stops it: a sum whose operands' quanta lie further apart than the most significant bits of
/// the operands (and 2) has more significant bits than that, so it is no datum of the format of
/// that precision holding both, decided before the sum is built.
fn exact_result_at_every_format(
    hook: &str,
    left: &FloatValue,
    right: &FloatValue,
) -> Option<EveryHoldingFormat> {
    if !left.finite() || !right.finite() {
        return None;
    }
    let (left_dyadic, right_dyadic) = (Dyadic::of(left), Dyadic::of(right));
    let quotient_sign = left.negative != right.negative;
    let result = match hook {
        "FLOAT.mul" => {
            let (left_dyadic, right_dyadic) = (left_dyadic?, right_dyadic?);
            Some((
                quotient_sign,
                Dyadic {
                    significand: &left_dyadic.significand * &right_dyadic.significand,
                    quantum: &left_dyadic.quantum + &right_dyadic.quantum,
                },
            ))
        }
        "FLOAT.div" => {
            let (left_dyadic, right_dyadic) = (left_dyadic?, right_dyadic?);
            Dyadic::of_ratio(
                &left_dyadic.significand,
                &right_dyadic.significand,
                right_dyadic.quantum - left_dyadic.quantum,
            )
            .map(|quotient| (quotient_sign, quotient))
        }
        "FLOAT.add" | "FLOAT.sub" => {
            let negate_right = (hook == "FLOAT.sub") != right.negative;
            let terms: Vec<(bool, Dyadic)> =
                [(left.negative, left_dyadic), (negate_right, right_dyadic)]
                    .into_iter()
                    .filter_map(|(negative, value)| Some((negative, value?)))
                    .collect();
            let low = terms.iter().map(|(_, value)| value.quantum.clone()).min()?;
            let high = terms.iter().map(|(_, value)| value.quantum.clone()).max()?;
            let precision = terms
                .iter()
                .map(|(_, value)| value.bits())
                .fold(2, u64::max);
            if (high - &low).to_u64().is_none_or(|gap| gap > precision) {
                return Some(EveryHoldingFormat::NotAtAWideFormat);
            }
            let sum: BigInt = terms
                .iter()
                .map(|(negative, value)| {
                    let shift = (&value.quantum - &low).to_u64().expect("within the gap");
                    let magnitude = BigInt::from(&value.significand << shift);
                    if *negative { -magnitude } else { magnitude }
                })
                .sum();
            let twos = sum.trailing_zeros()?;
            Some((
                sum.is_negative(),
                Dyadic {
                    significand: sum.magnitude() >> twos,
                    quantum: low + BigInt::from(twos),
                },
            ))
        }
        _ => return None,
    };
    Some(at_every_format_holding(
        result.as_ref().map(|(negative, value)| (*negative, value)),
        [left, right],
    ))
}

/// The value the reading of [`special_values_point`]'s case gives at `left` and `right`, values
/// of any formats, written in `left`'s format ([`point_value`]); `None` off its points or where
/// krust computes none. At two formats only the facts the readings name are compared (a zero's
/// sign, an infinity's, a NaN), each written in one format at every choice of the zero tokens'
/// signs.
fn special_values_value(hook: &str, left: &FloatValue, right: &FloatValue) -> Option<FloatValue> {
    let (point, pick) = special_values_point(hook, left, right)?;
    point_value(
        point,
        crate::open_point::per_case_reading(point, pick)?,
        left,
        right,
    )
}

/// The zero that `*Float` or `/Float` (`hook`) gives at one format over `left` and `right`,
/// values of any formats, where an operand is a zero and no operand a NaN, off
/// [`special_values_point`]'s points (a zero divisor is its point): IEEE 754's product and
/// quotient, which `binary` computes there at one format with no row, by value alone: a zero
/// whose sign is the exclusive or of the operands' signs (`-0.0 *Float 2.0` is `-0.0`,
/// `0.0 /Float -2.0` is `-0.0`). Written in `left`'s format; `None` elsewhere, an infinite
/// operand among them, which is a point of kk:t849-float-arith-infinite-operand
/// ([`infinite_operand_point`]: a zero times an infinity, a zero over an infinity).
fn zero_factor_value(hook: &str, left: &FloatValue, right: &FloatValue) -> Option<FloatValue> {
    let at_a_zero = match hook {
        "FLOAT.mul" => left.zero() || right.zero(),
        "FLOAT.div" => left.zero() && !right.zero(),
        _ => false,
    };
    if !at_a_zero
        || left.not_a_number()
        || right.not_a_number()
        || infinite_operand_point(hook, left, right).is_some()
    {
        return None;
    }
    Some(left.zero_of(left.sign_negative() != right.sign_negative()))
}

/// The point of kk:t849-float-arith-infinite-operand that `hook` over `left` and `right`, formats
/// aside, is at, if any: `+Float`, `-Float`, `*Float` or `/Float` with an infinite operand and
/// no NaN operand (a NaN is kk:t837-float-arith-nan-operand's, [`at_a_nan_operand`]), the
/// divisor no zero (kk:t143-float-special-operands's zero-divisor, [`binary_point`]), taken in
/// the entry's (3) order: two infinities whose sum (the subtrahend negated) has no limit, or two
/// infinities as dividend and divisor, are indeterminate; a zero and an infinity as factors
/// zero-times-infinity; a finite dividend, a zero included, over an infinity infinite-divisor;
/// every other pair infinite-operand (an infinity plus or minus a finite value or an infinity of
/// the limit's end, times a nonzero value or an infinity, over a nonzero finite value). Operands
/// of two formats are kk:t145-float-arith-two-formats's, which reads this point's answer at their
/// values ([`one_format_answer`]).
fn infinite_operand_point<V: Datum>(hook: &str, left: &V, right: &V) -> Option<OpenPoint> {
    if !(left.infinite() || right.infinite())
        || left.not_a_number()
        || right.not_a_number()
        || (hook == "FLOAT.div" && right.zero())
    {
        return None;
    }
    let infinities = left.infinite() && right.infinite();
    let opposite = left.sign_negative() != right.sign_negative();
    Some(match hook {
        "FLOAT.add" if infinities && opposite => OpenPoint::FLOAT_ARITH_INDETERMINATE,
        "FLOAT.sub" if infinities && !opposite => OpenPoint::FLOAT_ARITH_INDETERMINATE,
        "FLOAT.div" if infinities => OpenPoint::FLOAT_ARITH_INDETERMINATE,
        "FLOAT.mul" if left.zero() || right.zero() => OpenPoint::FLOAT_ZERO_TIMES_INFINITY,
        "FLOAT.div" if right.infinite() => OpenPoint::FLOAT_ARITH_INFINITE_DIVISOR,
        "FLOAT.add" | "FLOAT.sub" | "FLOAT.mul" | "FLOAT.div" => {
            OpenPoint::FLOAT_ARITH_INFINITE_OPERAND
        }
        _ => return None,
    })
}

/// The value `reading` gives `hook` over `left` and `right` at `point`
/// ([`infinite_operand_point`]), written in `left`'s format; `None` for a reading krust does not
/// compute (`unnamed-or-none`, which states some value or none) or one of another point:
///
/// - `infinity-limit` at infinite-operand: the end the real operation tends to (the entry's (4)).
///   A sum tends to the infinite addend's end, a difference to the minuend's end or to the end
///   opposite an infinite subtrahend, and a product or quotient to the end of the product of the
///   operands' signs.
/// - `limit-signed-zero` at infinite-divisor: the zero of the product of the operands' signs
///   (the entry's (5)).
/// - `indeterminate-nan` at zero-times-infinity and indeterminate: a NaN of the format (the
///   entry's (6), (7)), which [`binary_at_an_infinity`] does not write as a datum.
fn infinite_operand_value<V: Datum>(
    hook: &str,
    point: OpenPoint,
    reading: &str,
    left: &V,
    right: &V,
) -> Option<V> {
    use crate::open_point::{INDETERMINATE_NAN, INFINITY_LIMIT, LIMIT_SIGNED_ZERO};
    let product_negative = left.sign_negative() != right.sign_negative();
    match reading {
        INFINITY_LIMIT if point == OpenPoint::FLOAT_ARITH_INFINITE_OPERAND => {
            let negative = match hook {
                "FLOAT.add" if left.infinite() => left.sign_negative(),
                "FLOAT.add" => right.sign_negative(),
                "FLOAT.sub" if left.infinite() => left.sign_negative(),
                "FLOAT.sub" => !right.sign_negative(),
                _ => product_negative,
            };
            Some(left.infinity_of(negative))
        }
        LIMIT_SIGNED_ZERO if point == OpenPoint::FLOAT_ARITH_INFINITE_DIVISOR => {
            Some(left.zero_of(product_negative))
        }
        INDETERMINATE_NAN
            if point == OpenPoint::FLOAT_ZERO_TIMES_INFINITY
                || point == OpenPoint::FLOAT_ARITH_INDETERMINATE =>
        {
            Some(left.nan_of())
        }
        _ => None,
    }
}

/// [`at_two_formats`] at `hook` over `arguments`, whose operands `left` and `right` are of two
/// formats, at the rows [`one_format_answer`] finds: at an infinite operand, the row of
/// kk:t849-float-arith-infinite-operand the same operation at one format reads, beside its
/// premise, after float-arith-mixed-formats (a8's ruling, 2026-12-01: every row that decides the
/// one-format answer is read at two formats).
fn binary_at_two_formats(
    hook: &str,
    arguments: &[Term],
    left: &Operand<'_>,
    right: &Operand<'_>,
) -> HookResult<BuiltinResult> {
    at_two_formats(
        hook,
        &left.format(),
        &right.format(),
        &arguments[1],
        one_format_answer(hook, [(left, &arguments[0]), (right, &arguments[1])]),
    )
}

/// Whether `reading`, a reading of kk:t837-float-arith-nan-operand, gives a value at a hook of
/// [`NAN_OPERAND_HOOKS`] with a NaN operand: `Some(true)` a value, a NaN of the operands' format
/// (`nan-propagates`; `unit-power-one` too, but at `^Float`'s unit pairs, where it gives 1.0 of
/// the format, [`unit_pair_power`]), `Some(false)` no value (`nan-no-value`, "denote nothing");
/// `None` for a reading krust does not compute.
fn nan_operand_gives_a_nan(reading: &str) -> Option<bool> {
    use crate::open_point::{NAN_NO_VALUE, NAN_PROPAGATES, UNIT_POWER_ONE};
    match reading {
        NAN_PROPAGATES | UNIT_POWER_ONE => Some(true),
        NAN_NO_VALUE => Some(false),
        _ => None,
    }
}

/// Whether `reading`, a reading of kk:t837-float-arith-nan-operand, gives a NaN at `hook` (one of
/// [`NAN_OPERAND_HOOKS`]) over `left` and `right`, of any formats, with a NaN among them
/// ([`at_a_nan_operand`]): `nan-propagates` everywhere, and `unit-power-one` but at `^Float`'s
/// unit pairs, where it gives 1.0 ([`unit_pair_power`]). Not where the reading gives no value or
/// is one krust does not compute.
fn nan_operand_names_a_nan(
    hook: &str,
    reading: &str,
    left: &FloatValue,
    right: &FloatValue,
) -> bool {
    use crate::open_point::UNIT_POWER_ONE;
    nan_operand_gives_a_nan(reading) == Some(true)
        && !(reading == UNIT_POWER_ONE
            && hook == "FLOAT.pow"
            && unit_pair_power(left, right).is_some())
}

/// A hook of [`NAN_OPERAND_HOOKS`] over `operands` (each beside the argument it is read from),
/// two operands of one format with a NaN among them ([`at_a_nan_operand`]): the point
/// float-arith-nan-operand, read as `super::at_open_point` says. A default-mode run takes the
/// registry's default `nan-propagates`, records it, and gives a NaN of the operands' format
/// whose datum the reading does not name ("Which NaN datum is not said",
/// kk:t837-float-arith-nan-operand's `nan-propagates`). The canonical NaN token names one
/// datum, a pick no row makes, so krust writes no term: the application is left unevaluated,
/// defined wherever its arguments are (a8's ruling on NaN data, 2026-12-01). A strict run stops
/// at the application; work in no scope withholds. `unit` is 1.0 of the format at a unit pair
/// of `^Float` ([`unit_pair_power`]), which `unit-power-one` gives there in place of the NaN, a
/// datum it names. Neither answer rests on which zero a zero-token operand names (some NaN at
/// both, and 1.0 is the power at both zero exponents), so no zero's sign is read.
fn nan_operand_at_one_format<V: Datum>(
    operands: &[(V, &Term); 2],
    unit: Option<V>,
) -> HookResult<BuiltinResult> {
    use crate::open_point::UNIT_POWER_ONE;
    let point = OpenPoint::FLOAT_ARITH_NAN_OPERAND;
    let reading = crate::open_point::chosen_reading(point, false);
    super::at_open_point(point, &[reading], operands[1].1, || {
        let reading = reading?;
        Some(super::Stated::Answer(
            if reading == UNIT_POWER_ONE
                && let Some(one) = &unit
            {
                BuiltinResult::Value(datum_term(one))
            } else if nan_operand_gives_a_nan(reading)? {
                BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                    detail: format!(
                        "the application has a NaN operand, the open point {point}, whose \
                         reading {reading} gives a NaN of the operands' format and names no \
                         datum (kk:t837-float-arith-nan-operand)"
                    ),
                    defined: super::arguments_defined(),
                    defined_at_defined_arguments: true,
                    at_a_silence: false,
                    point: Some(point),
                })
            } else {
                BuiltinResult::Bottom(super::Undefinedness::Stated)
            },
        ))
    })
}

/// 1.0 of the operands' format where `base ^Float exponent`, two operands of one format with a
/// NaN among them, is a unit pair of kk:t837-float-arith-nan-operand (4): `NaN ^Float 0.0`,
/// `NaN ^Float -0.0` (an exponent of value 0, the product of no factors, 1 at every base) and
/// `1.0 ^Float NaN` (1 to every power is 1); `None` elsewhere, `-1.0 ^Float NaN` and
/// `NaN ^Float NaN` among them. The reading `unit-power-one` gives this value there.
fn unit_pair_power(base: &FloatValue, exponent: &FloatValue) -> Option<FloatValue> {
    let format = &base.format;
    let Ok(Rounding::Value(one)) = round_to_format(false, 1_u8.into(), 1_u8.into(), format) else {
        return None;
    };
    let unit_pair = (base.not_a_number() && exponent.zero())
        || (exponent.not_a_number() && base.same_value(&one));
    unit_pair.then_some(one)
}

/// Whether `result`, `operation` of `left` and `right`, two values of one format, is the exact
/// sum, difference, product or quotient the sentences compute (`domains.md`:1556-1559): true
/// where an operand is a NaN or an infinity (kk:t143-float-special-operands, no rounding of a
/// finite exact result), at a zero divisor (float-zero-divisor), at `minFloat` and `maxFloat`
/// (one operand), and where the exact result is a datum of the format, an exact zero of either
/// sign included (its sign is float-zero-result-sign's, or IEEE 754's sign of a product or
/// quotient). False where the exact result is nonzero and no datum: rounded to another value,
/// overflowed to an infinity, or underflowed to a zero.
fn keeps_the_exact_result(
    operation: BinaryOperation,
    left: KFloat,
    right: KFloat,
    result: KFloat,
) -> bool {
    let signed = |negative: bool, magnitude: num_bigint::BigUint| {
        let magnitude = BigInt::from(magnitude);
        if negative { -magnitude } else { magnitude }
    };
    let (Some((left_negative, left_numerator, left_denominator)), Some(right_ratio)) =
        (left.exact().ratio(), right.exact().ratio())
    else {
        return true;
    };
    let (right_negative, right_numerator, right_denominator) = right_ratio;
    let (left, left_denominator) = (
        signed(left_negative, left_numerator),
        BigInt::from(left_denominator),
    );
    let (right, right_denominator) = (
        signed(right_negative, right_numerator),
        BigInt::from(right_denominator),
    );
    let (numerator, denominator) = match operation {
        BinaryOperation::Add => (
            &left * &right_denominator + &right * &left_denominator,
            &left_denominator * &right_denominator,
        ),
        BinaryOperation::Sub => (
            &left * &right_denominator - &right * &left_denominator,
            &left_denominator * &right_denominator,
        ),
        BinaryOperation::Mul => (&left * &right, &left_denominator * &right_denominator),
        BinaryOperation::Div if right.is_zero() => return true,
        BinaryOperation::Div => (&left * &right_denominator, &left_denominator * &right),
        BinaryOperation::Min | BinaryOperation::Max => return true,
    };
    // A finite exact result that the format does not hold as a finite value overflowed.
    let Some((negative, result_numerator, result_denominator)) = result.exact().ratio() else {
        return false;
    };
    signed(negative, result_numerator) * denominator == numerator * BigInt::from(result_denominator)
}

/// A `+Float`, `-Float`, `*Float` or `/Float` of two finite operands of one format whose exact
/// result is nonzero and no datum of the format: the open point float-inexact-arithmetic-rounding
/// (kk:t804-float-inexact-arithmetic), read as `super::at_open_point` says. `rounded`, the exact
/// result rounded to nearest, ties to even, with an overflow to the infinity and an underflow to
/// the zero of its sign (IEEE 754's operation under roundTiesToEven, which Rust's `f32` and `f64`
/// arithmetic is), is what the reading `nearest-even` states, the registry's decided default: a
/// default-mode run takes it, records it and gives `rounded`, a strict run stops at the
/// application, and work that holds in every reading withholds. `rest` states nothing, so the
/// application is left unevaluated there. The caller computes `rounded` first, after every
/// refusal, so the point is asked only where the hook answers.
fn inexact_arithmetic(rounded: Term, at: &Term) -> HookResult<BuiltinResult> {
    use crate::open_point::NEAREST_EVEN;
    let point = OpenPoint::FLOAT_INEXACT_ARITHMETIC_ROUNDING;
    let reading = crate::open_point::chosen_reading(point, false);
    super::at_open_point(point, &[reading], at, || match reading? {
        NEAREST_EVEN => Some(super::Stated::Answer(BuiltinResult::Value(rounded))),
        _ => None,
    })
}

/// `F %Float G`, the remainder "computed based on rounding the quotient of the two floats to the
/// nearest integer" (`domains.md`:1556-1558): for finite `F` and finite nonzero `G` of one
/// format, of values `f` and `g`, `f - n*g` with `n` the integer nearest the real quotient `f/g`
/// (kk:t536-float-rem-non-tie, settled), computed on the operands' exact rationals in every
/// format the backend reads exactly, binary32 and binary64 and every other format whose fields
/// are at least 2 alike.
///
/// The remainder is a datum of the operands' format, so no rounding is read. Every finite datum
/// of a format of precision `p` is `m * 2^e` with `|m| < 2^p` and `e` in the format's quantum
/// range `[qmin, qmax]` (subnormals included, `qmin` the least subnormal's), and every such
/// product is a datum. Write `f = mf * 2^ef`, `g = mg * 2^eg` so, and let `e = min(ef, eg)`, the
/// exponent of the operand `x` with the finer quantum. `f - n*g` is an integer multiple of `2^e`.
/// Since `n` is nearest `f/g`, `|f/g - n| <= 1/2`, so `|f - n*g| <= |g|/2`; and where `n = 0`
/// the remainder is `f`, while `n != 0` needs `|f/g| >= 1/2`, so `|g|/2 <= |f|`: in both
/// `|f - n*g| <= min(|f|, |g|/2) <= |x| < 2^(p + e)`. So `f - n*g = M * 2^e` with `|M| < 2^p`
/// and `e` in `[qmin, qmax]`: a datum, whichever of the two integers a tie takes, whatever the
/// width of the exponent range. The result is still checked to be the exact remainder, and is
/// never a rounded one.
///
/// At a quotient halfway between two integers `n` is the even one (kk:t146-float-rem-tie,
/// settled): `5.0 %Float 2.0` is `1.0`, `7.0 %Float 2.0` and `-5.0 %Float 2.0` are `-1.0`. That
/// is the settled value, read from no row.
///
/// A zero remainder (`6.0 %Float 3.0`, `0.0 %Float 3.0`) is the point zero-result-sign of
/// kk:t809-float-rem-special-operands, and a zero divisor, an infinite dividend, a finite
/// dividend by an infinite divisor and a NaN operand its other four points, an application at
/// most one of them, by the entry's order (8) ([`remainder_special_point`]). Each is read as
/// [`remainder_at_point`] says: a default-mode run takes the row's reading and records it (with
/// float-zero-literal-sign's where the answer rests on a zero token's sign), a strict run
/// stops, and work in no scope withholds.
///
/// Operands of two formats are the open point float-arith-mixed-formats
/// (kk:t145-float-arith-two-formats names `%Float`), read first, and then the point of
/// kk:t809-float-rem-special-operands the values are at ([`remainder_one_format_answer`]), as
/// [`at_two_formats`] says. Left unevaluated ([`remainder_undecided`]): a remainder that is no
/// datum of the format, which the argument above shows cannot be. An operand whose text is beyond `MAX_FLOAT_CANONICAL_BITS` is
/// the resource stop ([`beyond_bound`]) where the other operand puts the application at none of
/// kk:t809-float-rem-special-operands's points; an operand of a format with a field of 1 is not
/// read at any size ([`uncomputed_operands`]).
fn remainder(hook: &str, arguments: &[Term]) -> HookResult<BuiltinResult> {
    let Some((left, right)) = read_operands(hook, arguments)? else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let format = left.format();
    if MIXED_FORMAT_HOOKS.contains(&hook) && format != right.format() {
        let one = match (left.exact(), right.exact()) {
            (Some(dividend), Some(divisor)) => {
                let mut thin = false;
                if remainder_special_point(&dividend, &divisor).is_none() {
                    let (numerator, denominator) = exact_remainder(&dividend, &divisor);
                    let negative = numerator.is_negative() != denominator.is_negative();
                    let remainder = (!numerator.is_zero()).then(|| {
                        let twos = denominator.trailing_zeros().unwrap_or(0);
                        Dyadic::of_ratio(
                            numerator.magnitude(),
                            &(denominator.magnitude() >> twos),
                            BigInt::from(twos),
                        )
                    });
                    if let Some(remainder) = remainder {
                        match at_every_format_holding(
                            remainder.as_ref().map(|value| (negative, value)),
                            [&dividend, &divisor],
                        ) {
                            EveryHoldingFormat::Every => {}
                            // A datum of every format holding both, a thin one among the least
                            // deciding it: the stated remainder rests on t525 (3)'s point
                            // thin-format-finite-data (a8's ruling (2), 2026-12-02).
                            EveryHoldingFormat::EveryThroughAThinFormat => thin = true,
                            // No datum of some format holding both: kk:t536-float-rem-non-tie
                            // states a value there only where one is, as at one format.
                            EveryHoldingFormat::NotAtAWideFormat
                            | EveryHoldingFormat::NotAtAThinFormat => {
                                return Ok(remainder_undecided(format!(
                                    "{hook}: the remainder is no datum of some format holding \
                                     both operands"
                                )));
                            }
                        }
                    }
                }
                let one = remainder_one_format_answer(&[
                    (dividend, &arguments[0]),
                    (divisor, &arguments[1]),
                ]);
                // A nonzero remainder at no point of t809 has no one-format row of its own.
                if thin {
                    Some(
                        one.map_or_else(OneFormatAnswer::stated_through_a_thin_format, |one| {
                            OneFormatAnswer { thin: true, ..one }
                        }),
                    )
                } else {
                    one
                }
            }
            _ => None,
        };
        return at_two_formats(hook, &format, &right.format(), &arguments[1], one);
    }
    let (Some(dividend), Some(divisor)) = (left.exact(), right.exact()) else {
        // An operand whose text is beyond the bound is a value the build declines to read for
        // its size, and the remainder needs its magnitude: the resource stop ([`beyond_bound`]),
        // which states the application defined. kk:t809-float-rem-special-operands has readings
        // of no value at a NaN operand, an infinite operand and a zero divisor, so the stop is
        // taken only where the operand read is finite and, as the divisor, nonzero; at those
        // points the application stays an operand the backend does not read.
        let off_the_points = |operand: &Operand<'_>, divisor: bool| {
            operand.exact().is_none_or(|value| {
                !value.not_a_number() && !value.infinite() && !(divisor && value.zero())
            })
        };
        if off_the_points(&left, false)
            && off_the_points(&right, true)
            && let Some(stop) = oversized_operand(hook, &[&left, &right])
        {
            return Ok(stop);
        }
        return Ok(uncomputed_operands(hook, &[&format]));
    };
    let operands = [
        (dividend.clone(), &arguments[0]),
        (divisor.clone(), &arguments[1]),
    ];
    if let Some(point) = remainder_special_point(&dividend, &divisor) {
        return remainder_at_point(point, &operands, special_operand_value);
    }
    // Both operands are finite and the divisor is nonzero.
    let (numerator, denominator) = exact_remainder(&dividend, &divisor);
    if numerator.is_zero() {
        // A zero remainder (6.0 %Float 3.0, 0.0 %Float 3.0), never at a tie, whose remainder is
        // half the divisor: its value is 0, which both zeros have, and which zero it is is the
        // point zero-result-sign (kk:t809-float-rem-special-operands), where every reading gives
        // a zero.
        return remainder_at_point(
            OpenPoint::FLOAT_REM_ZERO_RESULT_SIGN,
            &operands,
            zero_remainder_value,
        );
    }
    let negative = numerator.is_negative();
    let (magnitude, denominator) = (numerator.magnitude(), denominator.magnitude());
    Ok(
        match round_to_format(negative, magnitude.clone(), denominator.clone(), &format) {
            Ok(Rounding::Value(value))
                if value.ratio().is_some_and(|(sign, held, over)| {
                    sign == negative && held * denominator == magnitude * over
                }) =>
            {
                BuiltinResult::Value(datum_term(&value))
            }
            // No datum is the remainder: the argument above shows this cannot be, and
            // kk:t536-float-rem-non-tie states a value only where one is, so no rounded value is
            // given.
            Ok(_) => remainder_undecided(format!(
                "{hook}: the remainder is no datum of the format {format}"
            )),
            Err(_) => beyond_bound(hook, &format),
        },
    )
}

/// The point of kk:t809-float-rem-special-operands, other than zero-result-sign, that
/// `dividend %Float divisor`, two operands of one format, is at: the one point whose argument
/// holds at the operands, in the order the entry's (8) gives. nan-operand where either operand
/// is a NaN (`NaN %Float 0.0` and `Infinity %Float NaN` among them: a quotient with a NaN in it
/// is no number whatever the other operand); else infinite-dividend where the dividend is
/// infinite, whatever the divisor (`Infinity %Float 0.0`, `Infinity %Float -Infinity`); else
/// infinite-divisor where the divisor is; else zero-divisor where the divisor is a zero. `None`
/// where both are finite and the divisor nonzero.
fn remainder_special_point(dividend: &FloatValue, divisor: &FloatValue) -> Option<OpenPoint> {
    if dividend.not_a_number() || divisor.not_a_number() {
        Some(OpenPoint::FLOAT_REM_NAN_OPERAND)
    } else if dividend.infinite() {
        Some(OpenPoint::FLOAT_REM_INFINITE_DIVIDEND)
    } else if divisor.infinite() {
        Some(OpenPoint::FLOAT_REM_INFINITE_DIVISOR)
    } else if divisor.zero() {
        Some(OpenPoint::FLOAT_REM_ZERO_DIVISOR)
    } else {
        None
    }
}

/// `f - n*g` for `dividend`'s value `f` and `divisor`'s value `g`, both finite and `g` nonzero,
/// of any formats, with `n` the integer nearest `f/g`, the even one at a tie
/// (kk:t536-float-rem-non-tie, kk:t146-float-rem-tie): exactly, as a numerator and a positive
/// denominator. It is computed on the values' rationals, so it reads no format.
fn exact_remainder(dividend: &FloatValue, divisor: &FloatValue) -> (BigInt, BigInt) {
    let (Some(f), Some(g)) = (dividend.ratio(), divisor.ratio()) else {
        unreachable!("a finite Float has a ratio");
    };
    let signed = |(negative, numerator, denominator): (bool, num_bigint::BigUint, _)| {
        let numerator = BigInt::from(numerator);
        (
            if negative { -numerator } else { numerator },
            BigInt::from(denominator),
        )
    };
    // f = a/b and g = c/d, b and d positive.
    let ((a, b), (c, d)) = (signed(f), signed(g));
    // The quotient f/g = (a*d) / (b*c), its denominator made positive.
    let (mut numerator, mut denominator) = (&a * &d, &b * &c);
    if denominator.is_negative() {
        numerator = -numerator;
        denominator = -denominator;
    }
    let mut floor = &numerator / &denominator;
    let mut excess = &numerator - &floor * &denominator;
    if excess.is_negative() {
        floor -= 1;
        excess += &denominator;
    }
    let twice: BigInt = excess * 2;
    let above = &floor + 1;
    let nearest = match twice.cmp(&denominator) {
        Ordering::Less => floor,
        Ordering::Greater => above,
        // A tie: the even one of the two nearest integers (kk:t146-float-rem-tie, settled).
        Ordering::Equal if floor.bit(0) => above,
        Ordering::Equal => floor,
    };
    // f - n*g = (a*d - n*c*b) / (b*d), exactly.
    (&a * &d - nearest * &c * &b, &b * &d)
}

/// The zero `reading`, a reading of kk:t809-float-rem-special-operands' zero-result-sign, gives
/// as `%Float`'s zero remainder of `dividend`: every reading gives a zero, and only the
/// dividend's sign enters it, under `dividend-sign`; `None` for a reading krust does not
/// compute.
fn zero_remainder_value(reading: &str, dividend: &FloatValue) -> Option<Option<FloatValue>> {
    use crate::open_point::{DIVIDEND_SIGN, POSITIVE_ZERO};
    let negative = match reading {
        POSITIVE_ZERO => false,
        DIVIDEND_SIGN => dividend.sign_negative(),
        _ => return None,
    };
    Some(Some(dividend.zero_of(negative)))
}

/// `%Float` of `operands` (the dividend and the divisor, each beside the argument it is read
/// from, of two formats) at [`at_two_formats`]: what `%Float` at one format answers at those
/// values, by value alone. The point of kk:t809-float-rem-special-operands
/// [`remainder_special_point`] names, or zero-result-sign where both are finite, the divisor
/// nonzero and the remainder 0 ([`exact_remainder`]), read as [`remainder_at_point`] reads it,
/// float-zero-literal-sign's reading beside it where the answer rests on a zero token's sign.
/// `None` at a nonzero remainder of finite operands, which no row decides: a Float of a format
/// the text does not name.
fn remainder_one_format_answer(operands: &[(FloatValue, &Term); 2]) -> Option<OneFormatAnswer> {
    /// The answer a reading of a point of t809 gives at a dividend ([`special_operand_value`],
    /// [`zero_remainder_value`]).
    type RemainderValue = fn(&str, &FloatValue) -> Option<Option<FloatValue>>;
    let [(dividend, _), (divisor, _)] = operands;
    let (point, value): (_, RemainderValue) = match remainder_special_point(dividend, divisor) {
        Some(point) => (point, special_operand_value),
        None if exact_remainder(dividend, divisor).0.is_zero() => {
            (OpenPoint::FLOAT_REM_ZERO_RESULT_SIGN, zero_remainder_value)
        }
        None => return None,
    };
    let reading = crate::open_point::chosen_reading(point, false);
    let answer = reading.and_then(|reading| value(reading, dividend));
    Some(OneFormatAnswer::at_point(
        point,
        reading,
        operands,
        answer,
        |operands| value(reading?, &operands[0]).flatten(),
    ))
}

/// `%Float` of `operands` (the dividend and the divisor, each beside the argument it is read
/// from) at `point`, one point of kk:t809-float-rem-special-operands, read as
/// `super::at_open_points` says, at the divisor: a default-mode run takes the reading the
/// parameter's choice takes, records it and gives its answer, a strict run stops at `point`.
/// `value` gives a reading's answer at a dividend (`Some(None)` no value, `\bottom`; `None` a
/// reading krust does not compute); at every point of the entry that answer rests on the
/// dividend alone, the divisor deciding only which point it is.
///
/// Where the answer is a datum that rests on which zero a zero token among the operands names
/// ([`resting_zero`]: `-0.0 %Float 3.0` is `-0.0` under dividend-sign and `0.0` once the token
/// names the positive zero, and so is `-0.0 %Float Infinity` under infinite-divisor-dividend),
/// the application also reads float-zero-literal-sign, as `/Float` does (`binary_at_point`),
/// and both readings are recorded, or stopped at, together: `written-sign` gives the answer at
/// the written signs, and `rest` names no zero, so the application is left as `rest` leaves it.
/// An answer that is no value, or a datum the same at both zeros (a NaN, the positive zero of
/// positive-zero), reads no zero sign.
fn remainder_at_point(
    point: OpenPoint,
    operands: &[(FloatValue, &Term); 2],
    value: impl Fn(&str, &FloatValue) -> Option<Option<FloatValue>>,
) -> HookResult<BuiltinResult> {
    use crate::open_point::WRITTEN_SIGN;
    let reading = crate::open_point::chosen_reading(point, false);
    let answer = reading.and_then(|reading| value(reading, &operands[0].0));
    let sign_point = OpenPoint::FLOAT_ZERO_LITERAL_SIGN;
    let sign = answer
        .clone()
        .flatten()
        .and_then(|datum| {
            resting_zero(operands, &datum, |operands| {
                value(reading?, &operands[0]).flatten()
            })
        })
        .map(|_| crate::open_point::chosen_reading(sign_point, false));
    let mut readings: Vec<_> = beside_its_premise(point, reading).collect();
    readings.extend(sign.map(|sign| (sign_point, sign)));
    // A stop at float-infinity-token-order, the premise, names the infinity token it asks about,
    // as the comparisons' stop there does (`compared`); every other stop here is renamed to the
    // application (`super::answered_at_the_application`).
    let at = if point.stated_under().is_some() && operands[0].0.infinite() {
        operands[0].1
    } else {
        operands[1].1
    };
    super::at_open_points(point, &readings, at, || {
        if let Some(sign) = sign
            && sign? != WRITTEN_SIGN
        {
            return Some(super::Stated::Nothing);
        }
        Some(super::Stated::Answer(match answer? {
            // Every reading of kk:t809-float-rem-special-operands that gives a NaN
            // (zero-divisor-nan, infinite-dividend-nan, nan-operand-nan) gives "a NaN of the
            // operands' format, which NaN datum not named": the application left unevaluated,
            // defined, not the format's NaN literal's element.
            Some(datum) if datum.not_a_number() => return Some(super::Stated::Unnamed),
            Some(datum) => BuiltinResult::Value(datum_term(&datum)),
            None => BuiltinResult::Bottom(super::Undefinedness::Stated),
        }))
    })
}

/// `point` and the reading `reading` its choice takes, after the row, and its reading, that
/// `point`'s readings are stated under ([`OpenPoint::stated_under`]), where there is one: at
/// kk:t809-float-rem-special-operands's infinite-dividend and infinite-divisor, row
/// float-infinity-token-order's `ends`. An answer at such a point rests on both, so a default-mode
/// run records both; recording the point's own reading alone would leave out a reading the answer
/// rests on. The premise comes first, so a run that lacks both stops at it, whether the site's
/// own point is this one (`open_point::halt_point`) or one read before both, as
/// float-arith-mixed-formats is at two formats.
fn beside_its_premise(
    point: OpenPoint,
    reading: Option<&'static str>,
) -> impl Iterator<Item = (OpenPoint, Option<&'static str>)> {
    point
        .stated_under()
        .map(|(premise, stated)| (premise, Some(stated)))
        .into_iter()
        .chain(std::iter::once((point, reading)))
}

/// The answer `reading`, a reading of kk:t809-float-rem-special-operands other than
/// zero-result-sign's, gives `%Float` of `dividend` at its point: no value (`Some(None)`) for
/// each `no-value` reading ("denote nothing"), a NaN of the operands' format for each `nan`
/// reading (which datum the reading leaves unnamed, as [`remainder_at_point`] answers it), and
/// the dividend itself for `infinite-divisor-dividend`; `None` for a reading krust
/// does not compute.
fn special_operand_value(reading: &str, dividend: &FloatValue) -> Option<Option<FloatValue>> {
    use crate::open_point::{
        INFINITE_DIVIDEND_NAN, INFINITE_DIVIDEND_NO_VALUE, INFINITE_DIVISOR_DIVIDEND,
        INFINITE_DIVISOR_NO_VALUE, NAN_OPERAND_NAN, NAN_OPERAND_NO_VALUE, ZERO_DIVISOR_NAN,
        ZERO_DIVISOR_NO_VALUE,
    };
    Some(match reading {
        ZERO_DIVISOR_NO_VALUE
        | INFINITE_DIVIDEND_NO_VALUE
        | INFINITE_DIVISOR_NO_VALUE
        | NAN_OPERAND_NO_VALUE => None,
        ZERO_DIVISOR_NAN | INFINITE_DIVIDEND_NAN | NAN_OPERAND_NAN => Some(dividend.nan_of()),
        INFINITE_DIVISOR_DIVIDEND => Some(dividend.clone()),
        _ => return None,
    })
}

/// `%Float` where no reading decides the application: a remainder that is no datum of the
/// format. Left unevaluated, its definedness unknown, resting
/// on no reading (so nothing is recorded and no mode stops); it computes no value no row gives.
///
/// A fallback, kept rather than a panic (a8's ruling, 2026-12-02), which no application is
/// expected to reach: the remainder of two data of one binary format is itself a datum of that
/// format. Its magnitude is at most half the divisor's (|r| <= |y|/2), it is exact (an integer
/// multiple of the smaller operand quantum, needing no more significant bits than the divisor
/// has), and gradual underflow keeps every such multiple below the least normal a subnormal
/// datum. So at one format, and at two formats at each format holding both operands, the
/// remainder is a datum, and [`at_every_format_holding`] answers `Every` for it.
fn remainder_undecided(detail: String) -> BuiltinResult {
    BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
        detail,
        defined: false,
        defined_at_defined_arguments: false,
        at_a_silence: false,
        point: None,
    })
}

/// The value of `hook` (`operation`) over `left` and `right` that the readings the choices take
/// give: at a point of [`binary_point`], the reading the case's pick names ([`point_value`]),
/// and elsewhere the IEEE 754 operation. `None` for `minFloat` and `maxFloat` of the format's
/// two zeros, of which the text names neither (kk:t814-float-max-min-zero (4),
/// [`opposite_zeros`]): a zero token read as the other zero can bring the operands there.
fn binary_value<V: Datum>(
    hook: &str,
    operation: BinaryOperation,
    left: &V,
    right: &V,
) -> Option<V> {
    if matches!(operation, BinaryOperation::Min | BinaryOperation::Max)
        && opposite_zeros(left, right)
    {
        return None;
    }
    match binary_point(hook, left, right) {
        Some((point, pick)) => point_value(
            point,
            crate::open_point::per_case_reading(point, pick)?,
            left,
            right,
        ),
        None => left.operate(right, operation),
    }
}

/// A comparison has a value over any two formats, so an operand of a format the backend does not
/// compute is the unsupported-hook outcome naming it.
///
/// An infinite operand is written as the token `Infinity` or `-Infinity`, whether a literal or a
/// hook wrote it, and no sentence states which value the token names (kk:t144-float-comparisons
/// (6)): a comparison at it ([`at_an_infinity_token`]) is the open point
/// float-infinity-token-order, read as `super::at_open_point` says. The reading `ends` names the
/// values above and below every other value, of every format, so the comparison is that of the
/// extended order, IEEE 754's (5.11), which [`KFloat::compare`] computes; `rest` names no value,
/// and the application is left unevaluated. `isInfinite`'s equation reaches the point through
/// these comparisons alone.
fn compare(hook: &str, arguments: &[Term], comparison: Comparison) -> HookResult<BuiltinResult> {
    if let Some(answer) = compared_with_some_nan(hook, arguments)? {
        return Ok(answer);
    }
    if let Some(answer) = compared_with_some_zero(hook, arguments, comparison)? {
        return Ok(answer);
    }
    let Some((left, right)) = read_operands(hook, arguments)? else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let (Operand::Computed(left), Operand::Computed(right)) = (&left, &right) else {
        // A value of any other format is compared exactly, as a real number.
        let (Some(left), Some(right)) = (left.exact(), right.exact()) else {
            if let Some(stop) = oversized_operand(hook, &[&left, &right]) {
                return Ok(stop);
            }
            return Ok(uncomputed_operands_of(
                hook,
                &left.format(),
                &right.format(),
            ));
        };
        let holds = holds(left.compare(&right), comparison);
        return compared(arguments, &left, &right, holds, comparison);
    };
    let (left, right) = (*left, *right);
    compared(
        arguments,
        &left,
        &right,
        left.compare(right, comparison),
        comparison,
    )
}

/// The comparison of `left` and `right` (`arguments`), which holds exactly where `holds`, read at
/// float-infinity-token-order where it is at an infinity token ([`at_an_infinity_token`]).
fn compared<V: Datum>(
    arguments: &[Term],
    left: &V,
    right: &V,
    holds: bool,
    comparison: Comparison,
) -> HookResult<BuiltinResult> {
    use crate::open_point::{ENDS, OpenPoint};
    if !at_an_infinity_token(left, right, comparison) {
        return Ok(BuiltinResult::Value(bool_term(holds)));
    }
    let at = if left.infinite() {
        &arguments[0]
    } else {
        &arguments[1]
    };
    let point = OpenPoint::FLOAT_INFINITY_TOKEN_ORDER;
    let reading = crate::open_point::chosen_reading(point, false);
    super::at_open_point(point, &[reading], at, || match reading? {
        ENDS => Some(super::Stated::Answer(BuiltinResult::Value(bool_term(
            holds,
        )))),
        _ => None,
    })
}

/// `isNaN(F)`, read from the token. At the token `Infinity` or `-Infinity` (of any format whose
/// fields are at least 2) it is the value the token names that is or is not a NaN, which
/// kk:t144-float-comparisons leaves open ("nor are isInfinite and isNaN at the tokens", its
/// reading `rest`): the open point float-infinity-token-order, whose `ends` names an infinite
/// value, no NaN, and `rest` none.
fn is_nan(hook: &str, arguments: &[Term]) -> HookResult<BuiltinResult> {
    use crate::open_point::{ENDS, OpenPoint};
    expect_arity(hook, arguments, 1)?;
    // Some NaN of a format: the reading taken at its point states that it is a NaN.
    if let Some(nan) = some_nan(&arguments[0])? {
        return super::at_open_points(nan.point, &nan.readings, &arguments[0], || {
            Some(super::Stated::Answer(BuiltinResult::Value(bool_term(true))))
        });
    }
    // A zero whose other facts are unnamed is no NaN.
    if let Some(zero) = some_zero(&arguments[0])? {
        return zero.read(&arguments[0], BuiltinResult::Value(bool_term(false)));
    }
    let infinite = match read_float(hook, &arguments[0])? {
        Some(Operand::Computed(value)) => value.as_f64().is_infinite(),
        Some(Operand::Generic { value, .. }) => value.is_infinite(),
        Some(Operand::Uncomputed { body, format, .. }) => {
            !format.has_a_field_of_one()
                && body.strip_prefix(['+', '-']).unwrap_or(body) == "Infinity"
        }
        None => false,
    };
    if !infinite {
        return from_token(
            hook,
            arguments,
            |value| bool_term(value.is_nan()),
            |body, _| bool_term(body == "NaN"),
        );
    }
    let point = OpenPoint::FLOAT_INFINITY_TOKEN_ORDER;
    let reading = crate::open_point::chosen_reading(point, false);
    super::at_open_point(point, &[reading], &arguments[0], || match reading? {
        ENDS => Some(super::Stated::Answer(BuiltinResult::Value(bool_term(
            false,
        )))),
        _ => None,
    })
}

/// Whether a comparison of `left` and `right` is at a point of kk:t144-float-comparisons where
/// its readings part: an operand is infinite and neither is a NaN, but `<Float` and `>Float` of
/// one token with itself (the same infinity of one format), false whatever value the token names
/// ((4)). A comparison with a NaN is false, or `=/=Float`'s true, under every reading ((2), (3)).
fn at_an_infinity_token(left: &impl Datum, right: &impl Datum, comparison: Comparison) -> bool {
    if left.not_a_number() || right.not_a_number() {
        return false;
    }
    if !left.infinite() && !right.infinite() {
        return false;
    }
    // One infinity of one format: its canonical text names the format and the sign.
    let one_token = left.token() == right.token();
    !(one_token && matches!(comparison, Comparison::Less | Comparison::Greater))
}

fn inspect(
    hook: &str,
    arguments: &[Term],
    operation: impl FnOnce(KFloat) -> Term,
) -> HookResult<BuiltinResult> {
    expect_arity(hook, arguments, 1)?;
    let Some(value) = read_float(hook, &arguments[0])? else {
        return Ok(BuiltinResult::NotApplicable);
    };
    match value {
        Operand::Computed(value) => Ok(BuiltinResult::Value(operation(value))),
        Operand::Generic { value, .. } => Ok(uncomputed_operands(hook, &[&value.format])),
        Operand::Uncomputed {
            format,
            oversized: true,
            ..
        } => Ok(beyond_bound(hook, &format)),
        Operand::Uncomputed { format, .. } => Ok(uncomputed_operands(hook, &[&format])),
    }
}

/// A hook whose value is read from the token alone, on every format: from a binary32 or binary64
/// value by `computed`, and from the body and format of a value of another format by
/// `uncomputed`, without reading its magnitude. A format with a field of 1 is not computed even
/// here (`FloatFormat::has_a_field_of_one`).
fn from_token(
    hook: &str,
    arguments: &[Term],
    computed: impl FnOnce(KFloat) -> Term,
    uncomputed: impl FnOnce(&str, &FloatFormat) -> Term,
) -> HookResult<BuiltinResult> {
    expect_arity(hook, arguments, 1)?;
    let Some(value) = read_float(hook, &arguments[0])? else {
        return Ok(BuiltinResult::NotApplicable);
    };
    Ok(match value {
        Operand::Computed(value) => BuiltinResult::Value(computed(value)),
        Operand::Uncomputed { format, .. } if format.has_a_field_of_one() => out_of_range(format!(
            "this backend does not evaluate {hook} on a Float of the format {format}, whose \
                 precision or exponent-bits field is 1; it evaluates {hook} on every format whose \
                 fields are at least 2"
        )),
        Operand::Generic { body, value } => BuiltinResult::Value(uncomputed(body, &value.format)),
        Operand::Uncomputed { body, format, .. } => BuiltinResult::Value(uncomputed(body, &format)),
    })
}

/// `String2Float(S)`: the Float the string `S` names in the syntax of the `Float` sort
/// (`domains.md`, "The String will be represented in the syntax of the `Float` sort"), in its
/// format, whatever the format: the value a literal of that text names, written as the literal
/// reader writes it, rounded to nearest with ties to even (kk:t90-float-literal-forms; AM-8).
/// A string above range names what the literal of that text names, which the row
/// float-literal-above-range decides: its above-range text, the term the literal itself loads as,
/// so a hook applied to it reads that row as at the literal.
///
/// A string of Float's syntax under neither the productions nor the prose's form (`inf`, ` 1.0`,
/// `1.0p24`, `+NaN`, `abc`) has no value: "The String will be represented in the syntax of the
/// `Float` sort" (`domains.md`:1799-1801) states the strings the conversion converts, these fall
/// outside them, and there the function is "not defined" (`domains.md`:14-15), so the
/// application is `\bottom` in every model, in every reading mode, recording nothing
/// (kk:t470-string2float-off-syntax, settled). A signed point-led mantissa (`+.5`, `-.5`) is the
/// prose's form only, row float-literal-forms's point, whose policy this build has no rule for
/// (`open_point::KNOWN_POLICIES`), so it is refused, as is a string whose suffix has a field of 0
/// (the productions' form only, the same row), a field of 1, or a text beyond the bound: the
/// unsupported-hook outcome.
fn string_to_float(hook: &str, arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity(hook, arguments, 1)?;
    let Some(text) = super::string::read_string(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    if !is_float_syntax(text) {
        let prose_form_only = text
            .strip_prefix(['+', '-'])
            .is_some_and(|unsigned| unsigned.starts_with('.') && is_float_syntax(unsigned));
        if prose_form_only {
            return Ok(out_of_range(format!(
                "this backend does not evaluate String2Float at {text:?}: a signed point-led \
                 mantissa is the prose's form only, row float-literal-forms, whose policy this \
                 build has no rule for"
            )));
        }
        return Ok(BuiltinResult::Bottom(super::Undefinedness::Stated));
    }
    Ok(match canonical_float_text(text) {
        Ok(canonical) => BuiltinResult::Value(canonical_float_term(canonical)),
        // The text names a value; only the build's memory guard declines to write it.
        Err(FloatTextRefusal::BeyondBound { .. }) => {
            BuiltinResult::Unsupported(UnsupportedHookReason::ResultTooLarge {
                detail: format!(
                    "String2Float at {text:?}: the value exists, and its canonical text is beyond \
                     the resource bound MAX_FLOAT_CANONICAL_BITS"
                ),
            })
        }
        Err(refusal) => out_of_range(format!(
            "this backend does not evaluate String2Float at {text:?}: {}",
            if refusal.names_no_element() {
                "a field of its suffix is 0, which names no format"
            } else {
                "its format has a field of 1"
            }
        )),
    })
}

/// `Float2String(F)`: the canonical text of `F`, the text the literal reader writes for it, which
/// reads back as `F` by `String2Float` (kk:t471-float2string-spelling). Its NaN is the format's
/// one NaN, written `NaN` with the suffix. At a zero token the string rests on which zero the
/// token names: float-zero-literal-sign, read as at `signFloat` (`written-sign` gives the written
/// zero's text). An above-range operand is read as `evaluate` reads every one.
fn float_to_string(hook: &str, arguments: &[Term]) -> HookResult<BuiltinResult> {
    use crate::open_point::{OpenPoint, WRITTEN_SIGN};
    expect_arity(hook, arguments, 1)?;
    let Some(operand) = read_float(hook, &arguments[0])? else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let text = match operand {
        Operand::Computed(value) => value.token(),
        Operand::Generic { value, .. } => value.text(),
        Operand::Uncomputed {
            format,
            oversized: true,
            ..
        } => return Ok(beyond_bound(hook, &format)),
        Operand::Uncomputed { format, .. } => return Ok(uncomputed_operands(hook, &[&format])),
    };
    let answer = BuiltinResult::Value(Term::string(text));
    if !zero_token(&arguments[0]) {
        return Ok(answer);
    }
    let point = OpenPoint::FLOAT_ZERO_LITERAL_SIGN;
    let reading = crate::open_point::chosen_reading(point, false);
    super::at_open_point(point, &[reading], &arguments[0], || match reading? {
        WRITTEN_SIGN => Some(super::Stated::Answer(answer)),
        _ => None,
    })
}

/// Whether `Float2String` applied to `arguments` is written by [`float_to_string`]: its operand
/// a Float of binary32, binary64 or another format whose fields are at least 2. Its value there is
/// the class `float-spelling` (`super::chosen_value`): kk:t471-float2string-spelling rules that
/// `Float2String(F)` is exactly one string of Float's syntax that `String2Float` reads back as
/// `F`, and that the text names none of the candidates, so the canonical text written is krust's
/// pick. Read on the argument alone, as `float_to_string` reads it; a literal above range is read
/// first as `evaluate` reads every one (row float-literal-above-range), and where that gives a
/// value its string is one too.
pub(crate) fn spells_a_float(arguments: &[Term]) -> bool {
    let [value] = arguments else {
        return false;
    };
    match read_float("STRING.float2string", value) {
        Ok(Some(Operand::Computed(_) | Operand::Generic { .. })) => true,
        Ok(None) => float_text(value).is_some_and(above_range),
        _ => false,
    }
}

/// The number `JSON2String` writes for `term`, a finite Float of any format the backend reads
/// (`super::json`): the body of the string [`float_to_string`] writes for it, the canonical text
/// that reads back as `term`'s value in its format, without its `pNxM` format suffix, which
/// JSON's numbers have no syntax for. The body is a decimal with an exponent, a number of JSON's
/// syntax. `None` at an infinite or NaN Float, a literal above range, a format the backend does
/// not read, and every other term.
pub(super) fn json_number_of(term: &Term) -> Option<String> {
    let text = match read_float("JSON.json2string", term).ok()?? {
        Operand::Computed(value) if !value.infinite() && !value.not_a_number() => value.token(),
        Operand::Generic { value, .. } if !value.is_infinite() && !value.is_nan() => value.text(),
        _ => return None,
    };
    Some(split_token(&text).0.to_owned())
}

/// The Float operand `term` is, `None` where it is no Float domain value or a literal above
/// range, which names no value ([`KFloat::parse`]).
fn read_float<'a>(hook: &str, term: &'a Term) -> HookResult<Option<Operand<'a>>> {
    let Some(value) = float_text(term) else {
        return Ok(None);
    };
    KFloat::parse(hook, value)
}

/// The text of `term` when it is a domain value of a sort whose elements are the Floats: the
/// sort of the builtin's KORE name, or any sort the definition of the hook application under
/// evaluation hooks `FLOAT.Float` ([`super::reads_as_builtin`]). A sort's elements are its
/// hook's, whatever it is named (kk:t405-hook-attribute D), so `\dv{SortF{}}("0.1")` at a sort
/// `SortF` hooked `FLOAT.Float` is the binary64 datum nearest 0.1, as `\dv{SortFloat{}}("0.1")`
/// is where `SortFloat` carries that hook. Every `FLOAT` reader reads through here.
fn float_text(term: &Term) -> Option<&str> {
    let TermKind::DomainValue { sort, value } = term.kind() else {
        return None;
    };
    if !super::reads_as_builtin(sort, BuiltinSort::Float, DomainKind::Float) {
        return None;
    }
    value.as_utf8().ok()
}

/// Whether the Float literal `token` is above range: its exact value, rounded at its format's
/// precision with an unbounded exponent, exceeds the format's largest finite value
/// (`k_rust_domain::float`), decided by the canonicalizer on its exact rational: the shape of the
/// above-range text alone is not trusted here, since a text built without the canonicalizer may
/// spell an in-range value so (`5.e1`). binary32 and binary64 ask it only of a literal their
/// parse reads as no value.
fn above_range(token: &str) -> bool {
    canonical_float_text(token).is_ok_and(|text| above_range_sign(&text).is_some())
}

/// The first argument of `arguments` that is a Float literal above range, if any.
fn above_range_operand(arguments: &[Term]) -> Option<&Term> {
    arguments
        .iter()
        .find(|argument| is_above_range_operand(argument))
}

fn is_above_range_operand(argument: &Term) -> bool {
    float_text(argument).is_some_and(|text| matches!(KFloat::parse("", text), Ok(None)))
}

/// `arguments` with each Float literal above range read as the infinity of its format and sign
/// (krust's pick `overflow-to-infinity` at float-literal-above-range), at the literal's sort;
/// `None` where some such literal has no infinity text, which the canonicalizer always gives.
fn overflowed_arguments(arguments: &[Term]) -> Option<Vec<Term>> {
    arguments
        .iter()
        .map(|argument| {
            if !is_above_range_operand(argument) {
                return Some(argument.clone());
            }
            // The infinity, of any format, is an element of the literal's own sort, a sort whose
            // elements are the Floats (`float_text`), built by the hooks' one route: an operand
            // the hook reads, not its result, so the evaluation entry places nothing here.
            let TermKind::DomainValue { sort, .. } = argument.kind() else {
                return None;
            };
            let text = canonical_float_text(float_text(argument)?).ok()?;
            let infinity = k_rust_domain::float::above_range_overflow_text(&text)?;
            Some(canonical_float_term_at(*sort, infinity))
        })
        .collect()
}

/// A `Float` value of the hooks, at `SortFloat`, with the `Float` kind of the `FLOAT` hooks'
/// builtin. The evaluation entry places it at the application's declared result sort where the
/// definition hooks that sort `FLOAT.Float` under another name (`super::at_declared_domain`),
/// and elsewhere compares it with the kind the definition gives `SortFloat`, so that it is a
/// value only at a sort whose elements are the Floats. Its text, `canonical_f32` or
/// `canonical_f64`, is the canonical text of its value by construction, so the canonicalizer is
/// not run again.
fn float_term(value: KFloat) -> Term {
    canonical_float_term(value.token())
}

/// The binary64 `Float` value `value`, at `SortFloat`, as [`float_term`] builds it.
pub(super) fn binary64_term(value: f64) -> Term {
    float_term(KFloat::Binary64(value))
}

/// What `term` is as a Float literal: `None` where it is no Float domain value, `Some(None)`
/// where it is one of a format other than binary64 (or a literal above range), and
/// `Some(Some(value))` at a binary64 value.
pub(super) fn binary64_of(term: &Term) -> Option<Option<f64>> {
    let text = float_text(term)?;
    Some(match KFloat::parse("", text) {
        Ok(Some(Operand::Computed(KFloat::Binary64(value)))) => Some(value),
        _ => None,
    })
}

/// The value `term` names where it is a Float literal of an infinite or NaN value, of any format
/// (FLOAT-SYNTAX's `[+-]?Infinity` and `NaN` tokens, whatever their precision suffix):
/// `"Infinity"`, `"-Infinity"` or `"NaN"`. `None` at every other term, a finite literal above its
/// format's range included: that one names a finite literal's rounding, not an infinite token.
pub(super) fn non_finite_of(term: &Term) -> Option<&'static str> {
    let text = float_text(term)?;
    if !is_float_syntax(text) {
        return None;
    }
    let (body, Some(_)) = split_token(text) else {
        return None;
    };
    match body {
        "Infinity" | "+Infinity" => Some("Infinity"),
        "-Infinity" => Some("-Infinity"),
        "NaN" => Some("NaN"),
        _ => None,
    }
}

/// The `Float` value of the hooks whose text `canonical` is canonical already (a `KFloat`'s
/// token, or the canonicalizer's infinity of an above-range literal of any format), at
/// `SortFloat` with the `Float` kind, as at [`float_term`].
///
/// A result is built here at `SortFloat` and placed by the evaluation entry at the
/// application's declared result sort where that is another sort hooked `FLOAT.Float`
/// (`super::at_declared_domain`): the hook's value is an element of its declared sort.
fn canonical_float_term(canonical: String) -> Term {
    canonical_float_term_at(Sort::builtin(BuiltinSort::Float), canonical)
}

/// [`canonical_float_term`] at `sort`, a sort whose elements are the Floats (`float_text`): the
/// one construction route of the `FLOAT` hooks' domain values.
fn canonical_float_term_at(sort: Sort, canonical: String) -> Term {
    Term::domain_value_of_canonical(DomainKind::Float, sort, canonical)
}

fn invalid_token(hook: &str, token: &str) -> BuiltinError {
    BuiltinError::InvalidFloatToken {
        hook: hook.into(),
        token: token.into(),
    }
}

/// `minFloat` over two values of binary32: the operand of smaller value, or the other operand
/// beside a NaN (never reached so from `minFloat`, whose NaN operand takes the declaration
/// reading first, [`max_min_unruled`]), or `left` where the two are one value. Never reached at the format's two zeros
/// ([`opposite_zeros`]), of which the text names neither (kk:t814-float-max-min-zero (4)); at
/// any other pair of one value the two operands are one datum.
fn minimum_f32(left: f32, right: f32) -> f32 {
    if left.is_nan() || right < left {
        right
    } else {
        left
    }
}

/// `maxFloat` over two values of binary32, as [`minimum_f32`].
fn maximum_f32(left: f32, right: f32) -> f32 {
    if left.is_nan() || right > left {
        right
    } else {
        left
    }
}

/// `minFloat` over two values of binary64, as [`minimum_f32`].
fn minimum_f64(left: f64, right: f64) -> f64 {
    if left.is_nan() || right < left {
        right
    } else {
        left
    }
}

/// `maxFloat` over two values of binary64, as [`minimum_f32`].
fn maximum_f64(left: f64, right: f64) -> f64 {
    if left.is_nan() || right > left {
        right
    } else {
        left
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn float(token: &str) -> Term {
        Term::raw_domain_value(Sort::builtin(BuiltinSort::Float), token)
    }

    /// The value of a Float term as the evaluator reads it.
    fn computed(term: &Term) -> KFloat {
        match read_float("test", term) {
            Ok(Some(Operand::Computed(value))) => value,
            other => panic!("a computed Float: {term:?}: {other:?}"),
        }
    }

    /// An application of a function symbol hooked `hook`, of result sort `SortFloat`.
    fn float_application(hook: &str, arguments: Vec<Term>) -> Term {
        use crate::term::{FunctionType, Symbol, SymbolAttributes, SymbolType};
        let argument_sorts = arguments.iter().map(Term::sort).collect();
        let mut attributes = SymbolAttributes::constructor().with_declared_function(true);
        attributes.set_symbol_type(SymbolType::Function(FunctionType::Total));
        attributes.hook = Some(hook.into());
        Term::application(
            std::sync::Arc::new(Symbol {
                name: format!("hook-{hook}").into(),
                sort_variables: Vec::new(),
                argument_sorts,
                result_sort: Sort::builtin(BuiltinSort::Float),
                attributes,
            }),
            Vec::new(),
            arguments,
        )
    }

    /// The evident format of `term`, computed bottom-up as `ill_formed` computes it.
    fn evident(term: &Term) -> Option<FloatFormat> {
        evident_format(term, evident)
    }

    /// `floorFloat`, `ceilFloat`, `truncFloat` and `rootFloat` at a NaN datum have no evident
    /// format: no sentence states a value there, so the declaration alone constrains the
    /// application, a Float no sentence names, of any format (a8's ruling of 2026-12-01). The
    /// contrast differs only in the operand: at a finite operand the amendments (AM-6, AM-4)
    /// give the operand's format. `--Float`, `absFloat` and `%Float` at a NaN keep it: the
    /// readings there (neg-nan, abs-nan, kk:t809's `nan` readings) state a NaN of the operands'
    /// format.
    #[test]
    fn a_nan_operand_leaves_the_format_of_a_declaration_reading_unstated() {
        let binary64 = Some(FloatFormat::of(53, 11));
        let binary32 = Some(FloatFormat::of(24, 8));
        let three = int_term(BigInt::from(3));
        for hook in ["FLOAT.floor", "FLOAT.ceil", "FLOAT.trunc"] {
            for (nan, finite, format) in [("NaN", "1.5", &binary64), ("NaNf", "1.5f", &binary32)] {
                let at = |token: &str| evident(&float_application(hook, vec![float(token)]));
                assert_eq!(at(nan), None, "{hook}({nan})");
                assert_eq!(&at(finite), format, "{hook}({finite})");
            }
        }
        let root = |radicand: &str| {
            evident(&float_application(
                "FLOAT.root",
                vec![float(radicand), three.clone()],
            ))
        };
        // kk:t844's nan-propagates: a NaN of the radicand's format (moved: was None, the
        // declaration reading); at N <= 0 a silence of any format.
        assert_eq!(root("NaN"), binary64);
        assert_eq!(root("NaNf"), binary32);
        assert_eq!(
            evident(&float_application(
                "FLOAT.root",
                vec![float("NaN"), int_term(BigInt::from(0))]
            )),
            None
        );
        assert_eq!(root("8.0"), binary64);
        assert_eq!(root("8.0f"), binary32);
        for hook in ["FLOAT.neg", "FLOAT.abs"] {
            let at = |token: &str| evident(&float_application(hook, vec![float(token)]));
            assert_eq!(at("NaN"), binary64, "{hook}(NaN)");
            assert_eq!(at("NaNf"), binary32, "{hook}(NaNf)");
        }
        let rem = |left: &str, right: &str| {
            evident(&float_application(
                "FLOAT.rem",
                vec![float(left), float(right)],
            ))
        };
        assert_eq!(rem("NaN", "3.0"), binary64);
        assert_eq!(rem("NaNf", "3.0f"), binary32);
    }

    /// A NaN literal names its datum, whose sign is the point nan-literal-sign
    /// (kk:t90-float-literal-forms): `signFloat` of `NaN`, `NaNf` and `NaNp30x8` is `false` under
    /// `one-positive-nan` in a default-mode run, which records it, and a strict run stops there.
    /// No hook writes that token for a NaN no row names: `+Float`, `-Float`, `*Float` and `/Float`
    /// at two infinities with no limit, or a zero times an infinity, are the points indeterminate
    /// and zero-times-infinity of kk:t849-float-arith-infinite-operand, whose default
    /// `indeterminate-nan` gives a NaN of the format and names no datum ("Which NaN datum the
    /// result is stays open"): the application stays, defined, a NaN (`isNaN` true at the rows),
    /// stated under float-infinity-token-order's `ends`, so a default-mode run records both rows,
    /// a strict run stops at the premise first, at one format and at a generic one. At two formats
    /// float-arith-mixed-formats is read first, then the same rows (a8's ruling, 2026-12-01).
    /// Moved: they were withheld at a silence, nothing read (FLOATROWS-4 item 0); before that,
    /// IEEE 754's NaN as the token `NaN`, so `signFloat` of `Infinity +Float -Infinity` was
    /// `false` (a wrong value). The literals, differing only in being written, are the contrast.
    #[test]
    fn a_nan_literal_has_a_read_sign_and_no_hook_writes_one_at_t849s_nan_rows() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{
            ENDS, INDETERMINATE_NAN, ONE_POSITIVE_NAN, ParameterReading, ReadingMode, SOME_VALUE,
        };
        for nan in ["NaN", "NaNf", "NaNp30x8"] {
            let arguments = [float(nan)];
            let sign = || evaluate("FLOAT.sign", &arguments);
            assert_eq!(
                in_mode(ReadingMode::Default, sign),
                Ok((
                    BuiltinResult::Value(bool_term(false)),
                    vec![ParameterReading::of(
                        OpenPoint::FLOAT_NAN_LITERAL_IDENTITY,
                        ONE_POSITIVE_NAN
                    )]
                )),
                "signFloat({nan})"
            );
            assert_eq!(
                in_mode(ReadingMode::Strict, sign),
                Err(OpenPoint::FLOAT_NAN_LITERAL_IDENTITY),
                "signFloat({nan})"
            );
        }
        let indeterminate = OpenPoint::FLOAT_ARITH_INDETERMINATE;
        let zero_times = OpenPoint::FLOAT_ZERO_TIMES_INFINITY;
        let mixed = OpenPoint::FLOAT_ARITH_MIXED_FORMATS;
        for (hook, left, right, row, two_formats) in [
            ("FLOAT.add", "Infinity", "-Infinity", indeterminate, false),
            ("FLOAT.sub", "Infinityf", "Infinityf", indeterminate, false),
            ("FLOAT.sub", "-Infinity", "-Infinity", indeterminate, false),
            ("FLOAT.mul", "0.0", "Infinity", zero_times, false),
            ("FLOAT.mul", "-Infinityf", "-0.0f", zero_times, false),
            ("FLOAT.div", "Infinity", "-Infinity", indeterminate, false),
            (
                "FLOAT.add",
                "Infinityp30x8",
                "-Infinityp30x8",
                indeterminate,
                false,
            ),
            ("FLOAT.mul", "0.0p30x8", "Infinityp30x8", zero_times, false),
            ("FLOAT.add", "Infinityf", "-Infinity", indeterminate, true),
            ("FLOAT.mul", "0.0f", "Infinity", zero_times, true),
        ] {
            let arguments = [float(left), float(right)];
            let label = format!("{hook}({left}, {right})");
            let mut rows = vec![
                ParameterReading::of(OpenPoint::FLOAT_INFINITY_TOKEN_ORDER, ENDS),
                ParameterReading::of(row, INDETERMINATE_NAN),
            ];
            if two_formats {
                rows.push(ParameterReading::of(mixed, SOME_VALUE));
            }
            rows.sort_by_key(|reading| reading.parameter);
            let named = if two_formats { mixed } else { row };
            let evaluation = || evaluate(hook, &arguments);
            let result = in_mode(ReadingMode::Default, evaluation);
            assert!(
                matches!(
                    &result,
                    Ok((
                        BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                            point: Some(at),
                            at_a_silence: false,
                            defined_at_defined_arguments: true,
                            ..
                        }),
                        read,
                    )) if *at == named && *read == rows
                ),
                "{label}: {result:?}"
            );
            assert_eq!(
                in_mode(ReadingMode::Strict, evaluation).err(),
                Some(if two_formats {
                    mixed
                } else {
                    OpenPoint::FLOAT_INFINITY_TOKEN_ORDER
                }),
                "{label}"
            );
            let application = float_application(hook, vec![float(left), float(right)]);
            assert!(some_nan(&application).unwrap().is_some(), "{label}");
            assert_eq!(
                in_mode(ReadingMode::Default, || evaluate(
                    "FLOAT.isNaN",
                    std::slice::from_ref(&application)
                )),
                Ok((BuiltinResult::Value(bool_term(true)), rows.clone())),
                "isNaN({label})"
            );
        }
    }

    /// kk:t849-float-arith-infinite-operand's value rows, every format the evaluator reads. At
    /// infinite-operand, `infinity-limit` gives the infinity of the limit's sign; at
    /// infinite-divisor, `limit-signed-zero` the zero of the operands' sign product; each stated
    /// under float-infinity-token-order's `ends`, so a default-mode run records both rows and a
    /// strict run stops at the premise first. `0.0 /Float -Infinity` rests on which zero `0.0`
    /// names, so float-zero-literal-sign is read too; `Infinity +Float -0.0` does not. At two
    /// formats float-arith-mixed-formats comes first and the value, of an unnamed format, stays
    /// the application. Moved: each was IEEE 754's value with nothing read, in strict mode too, a
    /// silent value (`Infinityf +Float 1.0` read float-arith-mixed-formats alone). Contrast:
    /// `Infinity /Float 0.0`, a zero divisor, stays kk:t143-float-special-operands's.
    #[test]
    fn arithmetic_at_an_infinite_operand_reads_t849s_value_rows() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{
            ENDS, INFINITY_LIMIT, LIMIT_SIGNED_ZERO, ParameterReading, ReadingMode, SIGNED_LIMITS,
            SOME_VALUE, WRITTEN_SIGN,
        };
        let operand = OpenPoint::FLOAT_ARITH_INFINITE_OPERAND;
        let divisor = OpenPoint::FLOAT_ARITH_INFINITE_DIVISOR;
        let ends = ParameterReading::of(OpenPoint::FLOAT_INFINITY_TOKEN_ORDER, ENDS);
        let sign = ParameterReading::of(OpenPoint::FLOAT_ZERO_LITERAL_SIGN, WRITTEN_SIGN);
        for (hook, left, right, value, row, zero_sign) in [
            ("FLOAT.add", "Infinity", "1.0", "Infinity", operand, false),
            ("FLOAT.add", "Infinity", "-0.0", "Infinity", operand, false),
            (
                "FLOAT.add",
                "-Infinity",
                "-Infinity",
                "-Infinity",
                operand,
                false,
            ),
            ("FLOAT.sub", "1.0", "Infinity", "-Infinity", operand, false),
            (
                "FLOAT.sub",
                "Infinity",
                "-Infinity",
                "Infinity",
                operand,
                false,
            ),
            ("FLOAT.mul", "Infinity", "-2.0", "-Infinity", operand, false),
            (
                "FLOAT.mul",
                "-Infinity",
                "-Infinity",
                "Infinity",
                operand,
                false,
            ),
            ("FLOAT.div", "Infinity", "2.0", "Infinity", operand, false),
            (
                "FLOAT.div",
                "-Infinityf",
                "2.0f",
                "-Infinityf",
                operand,
                false,
            ),
            (
                "FLOAT.add",
                "Infinityp30x8",
                "1.0p30x8",
                "Infinityp30x8",
                operand,
                false,
            ),
            ("FLOAT.div", "2.0", "Infinity", "0.0", divisor, false),
            ("FLOAT.div", "-2.0", "Infinity", "-0.0", divisor, false),
            ("FLOAT.div", "2.0f", "-Infinityf", "-0.0f", divisor, false),
            (
                "FLOAT.div",
                "-2.0p30x8",
                "Infinityp30x8",
                "-0.0p30x8",
                divisor,
                false,
            ),
            ("FLOAT.div", "0.0", "-Infinity", "-0.0", divisor, true),
        ] {
            let arguments = [float(left), float(right)];
            let label = format!("{hook}({left}, {right})");
            let reading = if row == operand {
                INFINITY_LIMIT
            } else {
                LIMIT_SIGNED_ZERO
            };
            let mut rows = vec![ends, ParameterReading::of(row, reading)];
            if zero_sign {
                rows.push(sign);
            }
            rows.sort_by_key(|reading| reading.parameter);
            let evaluation = || evaluate(hook, &arguments);
            assert_eq!(
                in_mode(ReadingMode::Default, evaluation),
                Ok((datum(value), rows)),
                "{label}"
            );
            assert_eq!(
                in_mode(ReadingMode::Strict, evaluation).err(),
                Some(OpenPoint::FLOAT_INFINITY_TOKEN_ORDER),
                "{label}"
            );
        }
        // Two formats: float-arith-mixed-formats, then the one-format rows.
        let mixed = OpenPoint::FLOAT_ARITH_MIXED_FORMATS;
        for (hook, left, right, row, reading) in [
            ("FLOAT.add", "Infinityf", "1.0", operand, INFINITY_LIMIT),
            ("FLOAT.div", "1.0f", "Infinity", divisor, LIMIT_SIGNED_ZERO),
        ] {
            let arguments = [float(left), float(right)];
            let evaluation = || evaluate(hook, &arguments);
            let mut rows = vec![
                ParameterReading::of(mixed, SOME_VALUE),
                ends,
                ParameterReading::of(row, reading),
            ];
            rows.sort_by_key(|reading| reading.parameter);
            let result = in_mode(ReadingMode::Default, evaluation);
            assert!(
                matches!(
                    &result,
                    Ok((
                        BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                            point: Some(at),
                            defined_at_defined_arguments: true,
                            at_a_silence: false,
                            ..
                        }),
                        read,
                    )) if *at == mixed && *read == rows
                ),
                "{hook}({left}, {right}): {result:?}"
            );
            assert_eq!(in_mode(ReadingMode::Strict, evaluation).err(), Some(mixed));
        }
        // A zero divisor stays float-zero-divisor's, the dividend infinite.
        let mut rows = vec![
            ParameterReading::of(OpenPoint::FLOAT_ZERO_DIVISOR, SIGNED_LIMITS),
            sign,
        ];
        rows.sort_by_key(|reading| reading.parameter);
        assert_eq!(
            in_mode(ReadingMode::Default, || evaluate(
                "FLOAT.div",
                &[float("Infinity"), float("-0.0")]
            )),
            Ok((datum("-Infinity"), rows))
        );
    }

    /// Some NaN of a format (a8's ruling of 2026-12-01): `NaN %Float 3.0` under
    /// kk:t809-float-rem-special-operands' `nan-operand-nan` ("a NaN of the operands' format,
    /// which NaN datum not named"), `absFloat(NaN)` under abs-nan and `--Float NaN` under neg-nan
    /// and nan-sign-after-negation's `rest` stay the application, and keep what the reading
    /// states: `isNaN` of it is true and decided, and a comparison with it false (with a datum,
    /// with a NaN literal, with another such NaN), each recording the readings it rests on. Its
    /// sign is unnamed: `signFloat` of it is unanswered, where `signFloat(NaN)` of the literal is
    /// answered at float-nan-literal-identity, the contrast differing only in the named datum.
    /// The facts rest on the readings: a strict run stops at the point, and work in no scope
    /// withholds, leaving `isNaN` undecided. A remainder at no point (`5.0 %Float 3.0`) is no
    /// such NaN.
    #[test]
    fn some_nan_of_a_format_is_a_nan_whose_datum_stays_unnamed() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{
            ABS_NAN, NAN_OPERAND_NAN, NAN_PROPAGATES, NEG_NAN, ONE_POSITIVE_NAN, ParameterReading,
            REST, ReadingMode, SOME_VALUE, chosen_reading,
        };
        let remainder = OpenPoint::FLOAT_REM_NAN_OPERAND;
        assert_eq!(chosen_reading(remainder, false), Some(NAN_OPERAND_NAN));
        let rem = |left: &str, right: &str| {
            float_application("FLOAT.rem", vec![float(left), float(right)])
        };
        let at_remainder = vec![ParameterReading::of(remainder, NAN_OPERAND_NAN)];
        let mut at_negation = vec![
            ParameterReading::of(OpenPoint::FLOAT_NEG_NAN, NEG_NAN),
            ParameterReading::of(OpenPoint::FLOAT_NAN_SIGN_AFTER_NEGATION, REST),
        ];
        at_negation.sort_by_key(|reading| reading.parameter);
        let nans = [
            (rem("NaN", "3.0"), remainder, at_remainder.clone()),
            (rem("NaNf", "0.0f"), remainder, at_remainder.clone()),
            (
                float_application("FLOAT.abs", vec![float("NaN")]),
                OpenPoint::FLOAT_ABS_NAN,
                vec![ParameterReading::of(OpenPoint::FLOAT_ABS_NAN, ABS_NAN)],
            ),
            (
                float_application("FLOAT.neg", vec![float("NaNf")]),
                OpenPoint::FLOAT_NEG_NAN,
                at_negation,
            ),
        ];
        // kk:t837-float-arith-nan-operand's nan-propagates: a NaN of the operands' format, its
        // datum unnamed; at two formats, under kk:t145-float-arith-two-formats's some-value, that
        // NaN with its format unnamed, the format's row first.
        let nan_operand = OpenPoint::FLOAT_ARITH_NAN_OPERAND;
        let mixed = OpenPoint::FLOAT_ARITH_MIXED_FORMATS;
        assert_eq!(chosen_reading(nan_operand, false), Some(NAN_PROPAGATES));
        assert_eq!(chosen_reading(mixed, false), Some(SOME_VALUE));
        let at_nan_operand = vec![ParameterReading::of(nan_operand, NAN_PROPAGATES)];
        let mut at_two_formats = vec![
            ParameterReading::of(mixed, SOME_VALUE),
            ParameterReading::of(nan_operand, NAN_PROPAGATES),
        ];
        at_two_formats.sort_by_key(|reading| reading.parameter);
        let mut remainder_at_two_formats = vec![
            ParameterReading::of(mixed, SOME_VALUE),
            ParameterReading::of(remainder, NAN_OPERAND_NAN),
        ];
        remainder_at_two_formats.sort_by_key(|reading| reading.parameter);
        let arithmetic = |hook: &str, left: &str, right: &str| {
            float_application(hook, vec![float(left), float(right)])
        };
        // float-zero-divisor's `nan-and-negative-zero`, the pick at a zero or NaN dividend: "a
        // zero divisor ... give[s] NaN", which datum not named (KCore's ruling 2026-12-04; before,
        // the token `NaN`, so `signFloat(0.0 /Float 0.0)` read the literal's sign, a wrong value).
        let zero_divisor = OpenPoint::FLOAT_ZERO_DIVISOR;
        let at_zero_divisor = vec![ParameterReading::of(
            zero_divisor,
            crate::open_point::NAN_AND_NEGATIVE_ZERO,
        )];
        let nans = nans.into_iter().chain([
            (
                arithmetic("FLOAT.div", "0.0", "0.0"),
                zero_divisor,
                at_zero_divisor.clone(),
            ),
            (
                arithmetic("FLOAT.div", "NaNf", "-0.0f"),
                zero_divisor,
                at_zero_divisor.clone(),
            ),
            (
                arithmetic("FLOAT.add", "NaN", "1.0"),
                nan_operand,
                at_nan_operand.clone(),
            ),
            (
                arithmetic("FLOAT.div", "1.0f", "NaNf"),
                nan_operand,
                at_nan_operand.clone(),
            ),
            (
                arithmetic("FLOAT.pow", "2.0", "NaN"),
                nan_operand,
                at_nan_operand.clone(),
            ),
            (
                arithmetic("FLOAT.add", "1.0f", "NaN"),
                mixed,
                at_two_formats.clone(),
            ),
            (
                arithmetic("FLOAT.pow", "NaNf", "2.0"),
                mixed,
                at_two_formats.clone(),
            ),
            (rem("NaNf", "3.0"), mixed, remainder_at_two_formats),
        ]);
        let nans: Vec<_> = nans.collect();
        let truth = |value: bool| BuiltinResult::Value(bool_term(value));
        for (nan, point, readings) in &nans {
            let arguments = [nan.clone()];
            let is_nan = || evaluate("FLOAT.isNaN", &arguments);
            assert_eq!(
                in_mode(ReadingMode::Default, is_nan),
                Ok((truth(true), readings.clone())),
                "isNaN({nan:?})"
            );
            assert_eq!(in_mode(ReadingMode::Strict, is_nan), Err(*point), "{nan:?}");
            // In no scope: withheld, the point left undecided.
            assert!(
                matches!(
                    is_nan(),
                    Ok(BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                        point: Some(at),
                        ..
                    })) if at == *point
                ),
                "isNaN({nan:?}) in no scope"
            );
            for other in ["1.0", "NaN", "Infinity", "1.0f"] {
                for hook in ["FLOAT.eq", "FLOAT.lt", "FLOAT.le", "FLOAT.gt", "FLOAT.ge"] {
                    for arguments in [[nan.clone(), float(other)], [float(other), nan.clone()]] {
                        assert_eq!(
                            in_mode(ReadingMode::Default, || evaluate(hook, &arguments)),
                            Ok((truth(false), readings.clone())),
                            "{hook}{arguments:?}"
                        );
                    }
                }
            }
            let mut both = readings.clone();
            both.sort_by_key(|reading| reading.parameter);
            assert_eq!(
                in_mode(ReadingMode::Default, || evaluate(
                    "FLOAT.eq",
                    &[nan.clone(), nan.clone()]
                )),
                Ok((truth(false), both)),
                "{nan:?} ==Float itself"
            );
            // Its sign is unnamed: unanswered, nothing read.
            let sign = in_mode(ReadingMode::Default, || evaluate("FLOAT.sign", &arguments));
            assert!(
                matches!(&sign, Ok((result, read)) if !matches!(result, BuiltinResult::Value(_)) && read.is_empty()),
                "signFloat({nan:?}): {sign:?}"
            );
        }
        // The contrast: the NaN literal names its datum, whose sign one-positive-nan gives.
        assert_eq!(
            in_mode(ReadingMode::Default, || evaluate(
                "FLOAT.sign",
                &[float("NaN")]
            )),
            Ok((
                truth(false),
                vec![ParameterReading::of(
                    OpenPoint::FLOAT_NAN_LITERAL_IDENTITY,
                    ONE_POSITIVE_NAN
                )]
            ))
        );
        // No point, no NaN: the remainder of two finite operands is a datum.
        assert!(some_nan(&rem("5.0", "3.0")).unwrap().is_none());
        assert!(some_nan(&float("NaN")).unwrap().is_none());
        // No NaN operand, at one format or two: a datum, or a Float of an unnamed format that is
        // no NaN; a zero divisor whose case's reading gives an infinity (`signed-limits` at
        // `1.0 /Float 0.0`) is no NaN either.
        for (hook, left, right) in [
            ("FLOAT.add", "1.0", "2.0"),
            ("FLOAT.add", "1.0f", "2.0"),
            ("FLOAT.pow", "2.0f", "3.0"),
            ("FLOAT.div", "1.0", "0.0"),
        ] {
            assert!(
                some_nan(&arithmetic(hook, left, right)).unwrap().is_none(),
                "{hook}({left}, {right})"
            );
        }
    }

    /// kk:t804-float-inexact-arithmetic: `+Float`, `-Float`, `*Float` and `/Float` at two finite
    /// operands of one format whose exact result is nonzero and no datum of the format are the
    /// open point float-inexact-arithmetic-rounding. A default-mode run takes the registry's
    /// default `nearest-even`, records it and gives the exact result rounded to nearest, ties to
    /// even (a tie to the lower and to the upper even neighbour, an inexact value off a tie, an
    /// overflow to the infinity and an underflow to the zero of the exact result's sign); a
    /// strict run stops there; a strict run granted `nearest-even` takes it; work in no scope
    /// withholds. An exact result is that datum in every mode and in no scope, reading nothing;
    /// an exact zero difference, a zero divisor and a zero factor read their own points, never
    /// this one.
    #[test]
    fn inexact_arithmetic_reads_float_inexact_arithmetic_rounding() {
        use crate::builtin::open_point_scopes::{assert_reads, in_mode};
        use crate::open_point::{
            NEAREST_EVEN, NamedReadings, ParameterReading, ReadingMode, ReadingScope,
        };
        let point = OpenPoint::FLOAT_INEXACT_ARITHMETIC_ROUNDING;
        let binary32 = |value: f32| BuiltinResult::Value(float_term(KFloat::Binary32(value)));
        let binary64 = |value: f64| BuiltinResult::Value(float_term(KFloat::Binary64(value)));
        // The smallest positive subnormal of binary64, 2^-1074.
        let u = f64::from_bits(1);
        let inexact: Vec<(&str, [&str; 2], BuiltinResult)> = vec![
            // 0.1 + 0.2: midway between 5404319552844595 * 2^-54 and the even
            // 5404319552844596 * 2^-54 (c505).
            (
                "FLOAT.add",
                ["0.1", "0.2"],
                binary64(f64::from_bits(0x3FD3_3333_3333_3334)),
            ),
            // 2^24 + 1 in binary32: a tie to the even lower neighbour 2^24.
            ("FLOAT.add", ["16777216.0f", "1.0f"], binary32(16_777_216.0)),
            // (2^24 + 2) - (-1) = 2^24 + 3: a tie to the even upper neighbour 2^24 + 4.
            (
                "FLOAT.sub",
                ["16777218.0f", "-1.0f"],
                binary32(16_777_220.0),
            ),
            // 1/3 is no binary64 datum: off a tie, the nearest.
            (
                "FLOAT.div",
                ["1.0", "3.0"],
                binary64(f64::from_bits(0x3FD5_5555_5555_5555)),
            ),
            // An overflow to the infinity of the exact product's sign.
            ("FLOAT.mul", ["1.0e308", "10.0"], binary64(f64::INFINITY)),
            (
                "FLOAT.mul",
                ["-1.0e308", "10.0"],
                binary64(f64::NEG_INFINITY),
            ),
            // An underflow: u / 2 is midway between 0 and u, the even 0 of the quotient's sign.
            ("FLOAT.div", ["5.0e-324", "2.0"], binary64(0.0)),
            ("FLOAT.div", ["-5.0e-324", "2.0"], binary64(-0.0)),
            // (3u) / 2 is midway between u and the even 2u.
            ("FLOAT.div", ["1.5e-323", "2.0"], binary64(2.0 * u)),
        ];
        let granted =
            NamedReadings::from_ids(&["kk:t804-float-inexact-arithmetic#nearest-even"]).unwrap();
        for (hook, [left, right], expected) in &inexact {
            let arguments = [float(left), float(right)];
            let evaluation = || evaluate(hook, &arguments);
            assert_reads(point, NEAREST_EVEN, expected, evaluation);
            let run = ReadingScope::enter_named(ReadingMode::Strict, granted.clone());
            assert_eq!(
                in_mode(ReadingMode::Strict, evaluation),
                Ok((
                    expected.clone(),
                    vec![ParameterReading::of(point, NEAREST_EVEN)]
                )),
                "{hook}({left}, {right}) granted"
            );
            drop(run);
            let result = evaluation().expect("work in no scope");
            assert!(
                matches!(
                    result,
                    BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified { .. })
                ),
                "{hook}({left}, {right}) in no scope: {result:?}"
            );
        }
        // Exact: the datum itself, in every mode and in no scope, reading nothing.
        let exact: Vec<(&str, [&str; 2], BuiltinResult)> = vec![
            ("FLOAT.add", ["1.5", "2.25"], binary64(3.75)),
            ("FLOAT.sub", ["1.0", "3.5"], binary64(-2.5)),
            ("FLOAT.mul", ["3.0f", "0.5f"], binary32(1.5)),
            ("FLOAT.div", ["1.0", "4.0"], binary64(0.25)),
            ("FLOAT.add", ["16777216.0f", "2.0f"], binary32(16_777_218.0)),
            // 2u / 2 = u, a subnormal datum: no underflow to a zero.
            ("FLOAT.div", ["1.0e-323", "2.0"], binary64(u)),
            ("FLOAT.mul", ["1.0e308", "1.0"], binary64(1.0e308)),
            // Moved (FLOATINF): `Infinity +Float 1.0` was here, reading nothing; it is
            // kk:t849-float-arith-infinite-operand's infinite-operand now, read under t144's
            // `ends` (arithmetic_at_an_infinite_operand_reads_t849s_value_rows).
            // The selected operand itself, as written (kk:t523-float-max-min (2)).
            (
                "FLOAT.min",
                ["0.1", "0.2"],
                BuiltinResult::Value(float("0.1")),
            ),
        ];
        for (hook, [left, right], expected) in &exact {
            let arguments = [float(left), float(right)];
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                assert_eq!(
                    in_mode(mode, || evaluate(hook, &arguments)),
                    Ok((expected.clone(), Vec::new())),
                    "{hook}({left}, {right}) {mode:?}"
                );
            }
            assert_eq!(
                evaluate(hook, &arguments).expect("work in no scope"),
                *expected,
                "{hook}({left}, {right}) in no scope"
            );
        }
        // Exact zero results and a zero divisor read their own points, not this one.
        for (hook, [left, right], own) in [
            (
                "FLOAT.sub",
                ["1.0", "1.0"],
                OpenPoint::FLOAT_ZERO_RESULT_SIGN,
            ),
            (
                "FLOAT.add",
                ["0.1", "-0.1"],
                OpenPoint::FLOAT_ZERO_RESULT_SIGN,
            ),
            ("FLOAT.div", ["1.0", "0.0"], OpenPoint::FLOAT_ZERO_DIVISOR),
            (
                "FLOAT.mul",
                ["0.0", "2.0"],
                OpenPoint::FLOAT_ZERO_LITERAL_SIGN,
            ),
        ] {
            let arguments = [float(left), float(right)];
            let (_, readings) = in_mode(ReadingMode::Default, || evaluate(hook, &arguments))
                .unwrap_or_else(|stop| panic!("{hook}({left}, {right}) stopped at {stop}"));
            assert!(
                readings
                    .iter()
                    .all(|reading| reading.parameter != point.parameter_name())
                    && readings
                        .iter()
                        .any(|reading| reading.parameter == own.parameter_name()),
                "{hook}({left}, {right}): {readings:?}"
            );
            assert_eq!(
                in_mode(ReadingMode::Strict, || evaluate(hook, &arguments)),
                Err(own),
                "{hook}({left}, {right}) strict"
            );
        }
    }

    /// The value of the Float literal `token`, of any format, as a hook writes it.
    fn datum(token: &str) -> BuiltinResult {
        let value = read_float_value(token)
            .expect("a Float literal")
            .expect("in range");
        BuiltinResult::Value(datum_term(&value))
    }

    /// kk:t146-float-rem-tie (settled): at a quotient halfway between two integers `%Float` is
    /// `f - n*g` with `n` the even one, in every mode and in no scope, reading nothing. The
    /// entry's three points (`5.0 %Float 2.0 = 1.0`, `7.0 %Float 2.0 = -1.0`,
    /// `-5.0 %Float 2.0 = -1.0`; the odd integer would give -1.0, 1.0 and 1.0), and binary32,
    /// subnormal ties, p113x15 and the thin format p2x2, whose quantum range is [-1, 0].
    #[test]
    fn rem_at_a_tie_takes_the_even_quotient_reading_nothing() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::ReadingMode;
        let binary64 = |value: f64| BuiltinResult::Value(float_term(KFloat::Binary64(value)));
        let u = |count: u64| float_term(KFloat::Binary64(f64::from_bits(count)));
        // (dividend, divisor, the remainder at the even integer).
        let ties: Vec<([Term; 2], BuiltinResult)> = vec![
            // 5/2 = 2.5: 5 - 2*2 = 1.
            ([float("5.0"), float("2.0")], binary64(1.0)),
            // 7/2 = 3.5: 7 - 4*2 = -1.
            ([float("7.0"), float("2.0")], binary64(-1.0)),
            // -5/2 = -2.5: -5 - (-2)*2 = -1.
            ([float("-5.0"), float("2.0")], binary64(-1.0)),
            // 5/(-2) = -2.5: 5 - (-2)(-2) = 1.
            ([float("5.0"), float("-2.0")], binary64(1.0)),
            ([float("5.0f"), float("2.0f")], datum("1.0f")),
            ([float("7.0f"), float("2.0f")], datum("-1.0f")),
            // u the least subnormal. 3u/2u = 1.5: 3u - 4u = -u; 5u/2u = 2.5: 5u - 4u = u.
            ([u(3), u(2)], binary64(-f64::from_bits(1))),
            ([u(5), u(2)], BuiltinResult::Value(u(1))),
            (
                [float("5.0p113x15"), float("2.0p113x15")],
                datum("1.0p113x15"),
            ),
            (
                [float("-5.0p113x15"), float("2.0p113x15")],
                datum("-1.0p113x15"),
            ),
            // p2x2: 3/2 = 1.5: 3 - 2*2 = -1.
            ([float("3.0p2x2"), float("2.0p2x2")], datum("-1.0p2x2")),
        ];
        for (arguments, expected) in &ties {
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                assert_eq!(
                    in_mode(mode, || evaluate("FLOAT.rem", arguments)),
                    Ok((expected.clone(), Vec::new())),
                    "{arguments:?} {mode:?}"
                );
            }
            assert_eq!(
                evaluate("FLOAT.rem", arguments).expect("work in no scope"),
                *expected,
                "{arguments:?} in no scope"
            );
        }
    }

    /// kk:t536-float-rem-non-tie (settled): away from a tie `%Float` is `f - n*g`, `n` the one
    /// integer nearest `f/g`, a datum of the operands' format, in every mode and in no scope,
    /// reading nothing: the entry's five points, binary32, subnormals, p113x15 and p2x2.
    #[test]
    fn rem_away_from_a_tie_is_the_exact_remainder_reading_nothing() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::ReadingMode;
        let binary64 = |value: f64| BuiltinResult::Value(float_term(KFloat::Binary64(value)));
        let u = |count: u64| float_term(KFloat::Binary64(f64::from_bits(count)));
        let cases: Vec<([Term; 2], BuiltinResult)> = vec![
            ([float("5.0"), float("3.0")], binary64(-1.0)),
            ([float("7.0"), float("3.0")], binary64(1.0)),
            ([float("5.0"), float("4.0")], binary64(1.0)),
            ([float("1.0"), float("3.0")], binary64(1.0)),
            ([float("-5.0"), float("3.0")], binary64(1.0)),
            ([float("5.0"), float("-3.0")], binary64(-1.0)),
            // 0.1 / 0.3 is nearest 0, so the remainder is the dividend itself.
            ([float("0.1"), float("0.3")], datum("0.1")),
            ([float("5.0f"), float("3.0f")], datum("-1.0f")),
            ([float("0.1f"), float("0.03f")], {
                // n = 3; the binary32 data of 0.1f and 0.03f, exactly.
                let (left, right) = (0.1_f32 as f64, 0.03_f32 as f64);
                let exact = left - 3.0 * right;
                BuiltinResult::Value(float_term(KFloat::Binary32(exact as f32)))
            }),
            // 7u / 3u is nearest 2: 7u - 6u = u.
            ([u(7), u(3)], BuiltinResult::Value(u(1))),
            // 2^1023 / 3 is nearest an integer of 1022 bits; the remainder is 2^1023 mod 3 at
            // the nearest quotient: 2^1023 = 3 * (2^1023 - 2)/3 + 2, so n = (2^1023 + 1)/3 and
            // the remainder is -1.
            (
                [
                    float_term(KFloat::Binary64(2.0_f64.powi(1023))),
                    float("3.0"),
                ],
                binary64(-1.0),
            ),
            (
                [float("5.0p113x15"), float("3.0p113x15")],
                datum("-1.0p113x15"),
            ),
            // p2x2: 2/1.5 is nearest 1: 2 - 1.5 = 0.5.
            ([float("2.0p2x2"), float("1.5p2x2")], datum("0.5p2x2")),
        ];
        for (arguments, expected) in &cases {
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                assert_eq!(
                    in_mode(mode, || evaluate("FLOAT.rem", arguments)),
                    Ok((expected.clone(), Vec::new())),
                    "{arguments:?} {mode:?}"
                );
            }
            assert_eq!(
                evaluate("FLOAT.rem", arguments).expect("work in no scope"),
                *expected,
                "{arguments:?} in no scope"
            );
        }
    }

    /// kk:t809-float-rem-special-operands, point zero-result-sign: a zero remainder, at a zero
    /// dividend or an exact quotient, is the open point float-rem-zero-result-sign. A strict run
    /// stops there; a default-mode run takes the row's reading, records it, and gives its zero:
    /// `positive-zero` the positive one, `dividend-sign` the one of the dividend's sign. Under
    /// `dividend-sign` the zero at a zero-token dividend (`0.0 %Float 3.0`,
    /// `-0.0 %Float 3.0`) rests on which zero the token names, so the run also reads
    /// float-zero-literal-sign, records both and a strict run stops at the application; at a
    /// nonzero dividend (`-6.0 %Float 3.0`) no zero-sign reading is recorded.
    #[test]
    fn rem_at_a_zero_remainder_reads_float_rem_zero_result_sign() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{
            DIVIDEND_SIGN, POSITIVE_ZERO, ParameterReading, ReadingMode, WRITTEN_SIGN,
            chosen_reading,
        };
        let point = OpenPoint::FLOAT_REM_ZERO_RESULT_SIGN;
        let reading = chosen_reading(point, false).expect("the row is decided");
        let sign_point = OpenPoint::FLOAT_ZERO_LITERAL_SIGN;
        let sign = chosen_reading(sign_point, false).expect("the row is decided");
        assert_eq!(sign, WRITTEN_SIGN, "the test's zeros are the written ones");
        // (dividend, divisor, the positive zero, the zero of the dividend's sign, whether the
        // dividend is a zero token).
        for (left, right, positive, signed, zero_dividend) in [
            ("6.0", "3.0", "0.0", "0.0", false),
            ("-6.0", "3.0", "0.0", "-0.0", false),
            ("0.0", "3.0", "0.0", "0.0", true),
            ("-0.0", "3.0", "0.0", "-0.0", true),
            ("-0.0", "-3.0", "0.0", "-0.0", true),
            ("6.0", "-3.0", "0.0", "0.0", false),
            ("2.0f", "2.0f", "0.0f", "0.0f", false),
            ("-2.0f", "2.0f", "0.0f", "-0.0f", false),
            (
                "6.0p113x15",
                "3.0p113x15",
                "0.0p113x15",
                "0.0p113x15",
                false,
            ),
            (
                "-6.0p113x15",
                "3.0p113x15",
                "0.0p113x15",
                "-0.0p113x15",
                false,
            ),
            ("2.0p2x2", "1.0p2x2", "0.0p2x2", "0.0p2x2", false),
        ] {
            let arguments = [float(left), float(right)];
            let evaluation = || evaluate("FLOAT.rem", &arguments);
            let expected = match reading {
                POSITIVE_ZERO => datum(positive),
                DIVIDEND_SIGN => datum(signed),
                other => panic!("a reading of zero-result-sign the test does not know: {other}"),
            };
            let mut readings = vec![ParameterReading::of(point, reading)];
            if reading == DIVIDEND_SIGN && zero_dividend {
                readings.push(ParameterReading::of(sign_point, sign));
            }
            assert_eq!(
                in_mode(ReadingMode::Strict, evaluation),
                Err(point),
                "{left} % {right} strict"
            );
            let (result, mut recorded) = in_mode(ReadingMode::Default, evaluation)
                .unwrap_or_else(|stop| panic!("{left} % {right} default: stopped at {stop}"));
            recorded.sort();
            readings.sort();
            assert_eq!(
                (result, recorded),
                (expected, readings),
                "{left} % {right} default"
            );
        }
    }

    /// A named reading of each point of kk:t809-float-rem-special-operands, the one the
    /// registry does not decide, is granted (`open_point::ALTERNATIVE_READINGS`): in either
    /// mode a run takes it, records it alone, and gives its answer. Each `no-value` reading's
    /// application "denote[s] nothing" (`\bottom`), so the run answers it with no value rather
    /// than leaving it unevaluated; `positive-zero` gives the positive zero at a negative
    /// dividend. None of these answers rests on a zero token's sign (`-0.0 %Float 3.0` is `0.0`
    /// under `positive-zero`, and `-0.0 %Float Infinity` has no value under
    /// `infinite-divisor-no-value`), so float-zero-literal-sign is read nowhere here. At the
    /// pairs the entry's (8) gives one point, the governing point's grant decides.
    #[test]
    fn rem_takes_a_named_reading_of_each_t809_point() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{
            INFINITE_DIVIDEND_NO_VALUE, INFINITE_DIVISOR_NO_VALUE, NAN_OPERAND_NO_VALUE,
            NamedReadings, POSITIVE_ZERO, ParameterReading, ReadingMode, ReadingScope,
            ZERO_DIVISOR_NO_VALUE,
        };
        let none = BuiltinResult::Bottom(super::super::Undefinedness::Stated);
        let cases = [
            (
                OpenPoint::FLOAT_REM_ZERO_RESULT_SIGN,
                POSITIVE_ZERO,
                "-6.0",
                "3.0",
                datum("0.0"),
            ),
            (
                OpenPoint::FLOAT_REM_ZERO_RESULT_SIGN,
                POSITIVE_ZERO,
                "-0.0",
                "3.0",
                datum("0.0"),
            ),
            (
                OpenPoint::FLOAT_REM_ZERO_DIVISOR,
                ZERO_DIVISOR_NO_VALUE,
                "5.0",
                "0.0",
                none.clone(),
            ),
            (
                OpenPoint::FLOAT_REM_ZERO_DIVISOR,
                ZERO_DIVISOR_NO_VALUE,
                "-0.0",
                "0.0",
                none.clone(),
            ),
            (
                OpenPoint::FLOAT_REM_INFINITE_DIVIDEND,
                INFINITE_DIVIDEND_NO_VALUE,
                "Infinity",
                "3.0",
                none.clone(),
            ),
            (
                OpenPoint::FLOAT_REM_INFINITE_DIVIDEND,
                INFINITE_DIVIDEND_NO_VALUE,
                "-Infinity",
                "0.0",
                none.clone(),
            ),
            (
                OpenPoint::FLOAT_REM_INFINITE_DIVISOR,
                INFINITE_DIVISOR_NO_VALUE,
                "5.0",
                "Infinity",
                none.clone(),
            ),
            (
                OpenPoint::FLOAT_REM_INFINITE_DIVISOR,
                INFINITE_DIVISOR_NO_VALUE,
                "-0.0",
                "Infinity",
                none.clone(),
            ),
            (
                OpenPoint::FLOAT_REM_NAN_OPERAND,
                NAN_OPERAND_NO_VALUE,
                "NaN",
                "3.0",
                none.clone(),
            ),
            (
                OpenPoint::FLOAT_REM_NAN_OPERAND,
                NAN_OPERAND_NO_VALUE,
                "NaN",
                "-0.0",
                none.clone(),
            ),
            (
                OpenPoint::FLOAT_REM_NAN_OPERAND,
                NAN_OPERAND_NO_VALUE,
                "Infinity",
                "NaN",
                none.clone(),
            ),
        ];
        for (point, reading, left, right, expected) in cases {
            // The entry has five points, so the id names the point. An infinite operand's
            // points are stated under row float-infinity-token-order's `ends`
            // (`OpenPoint::stated_under`), which is named beside them and recorded too.
            let premise = point.stated_under();
            let mut ids = vec![point.parameter().reading_id(reading)];
            ids.extend(premise.map(|(row, stated)| row.parameter().reading_id(stated)));
            let ids: Vec<&str> = ids.iter().map(String::as_str).collect();
            let named =
                NamedReadings::from_ids(&ids).unwrap_or_else(|error| panic!("{ids:?}: {error}"));
            let arguments = [float(left), float(right)];
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                let _run = ReadingScope::enter_named(mode, named.clone());
                // Built in the scope, which names the reading.
                let mut taken = vec![ParameterReading::of(point, reading)];
                taken.extend(premise.map(|(row, stated)| ParameterReading::of(row, stated)));
                taken.sort();
                let (result, mut readings) = in_mode(mode, || evaluate("FLOAT.rem", &arguments))
                    .unwrap_or_else(|stop| panic!("{left} % {right} {mode:?}: stopped at {stop}"));
                readings.sort();
                assert_eq!(
                    (result, readings),
                    (expected.clone(), taken),
                    "{left} % {right} under {reading}, {mode:?}"
                );
            }
            // Contrast, the point's own reading granted alone: a strict run lacks the premise
            // and stops at it.
            if premise.is_some() {
                let id = point.parameter().reading_id(reading);
                let named = NamedReadings::from_ids(&[id.as_str()]).unwrap();
                let _run = ReadingScope::enter_named(ReadingMode::Strict, named);
                assert_eq!(
                    in_mode(ReadingMode::Strict, || evaluate("FLOAT.rem", &arguments)).err(),
                    Some(OpenPoint::FLOAT_INFINITY_TOKEN_ORDER),
                    "{left} % {right} under {reading} alone, strict"
                );
            }
        }
    }

    /// kk:t809-float-rem-special-operands' points zero-divisor, infinite-dividend,
    /// infinite-divisor and nan-operand, as the entry's subject places each instance. An
    /// application is at one point, the one the entry's (8) orders first among those whose
    /// description holds: `NaN %Float ±0.0` and `±Infinity %Float NaN` are nan-operand's,
    /// `±Infinity %Float ±0.0` infinite-dividend's. A strict run stops at that point, or at
    /// infinite-dividend and infinite-divisor at row float-infinity-token-order they are stated
    /// under; a default-mode run takes its reading (beside `ends` there), records it, and gives
    /// the value it states:
    /// `no-value` readings none, `nan` readings a NaN of the format whose datum they leave
    /// unnamed (the application left unevaluated and defined; moved: it was the format's NaN
    /// literal's element, a datum no reading names), `infinite-divisor-dividend` the dividend. Where that value is a zero-token dividend
    /// (`0.0 %Float Infinity`, `-0.0 %Float Infinity`) it rests on which zero the token names,
    /// and float-zero-literal-sign's reading is recorded beside it; a NaN, or a nonzero
    /// dividend, rests on no zero sign. Work in no scope withholds.
    #[test]
    fn rem_at_special_operands_reads_t809_points() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{
            ENDS, INFINITE_DIVIDEND_NAN, INFINITE_DIVIDEND_NO_VALUE, INFINITE_DIVISOR_DIVIDEND,
            INFINITE_DIVISOR_NO_VALUE, NAN_OPERAND_NAN, NAN_OPERAND_NO_VALUE, ParameterReading,
            ReadingMode, WRITTEN_SIGN, ZERO_DIVISOR_NAN, ZERO_DIVISOR_NO_VALUE, chosen_reading,
        };
        let zero = OpenPoint::FLOAT_REM_ZERO_DIVISOR;
        let infinite_dividend = OpenPoint::FLOAT_REM_INFINITE_DIVIDEND;
        let infinite_divisor = OpenPoint::FLOAT_REM_INFINITE_DIVISOR;
        let nan = OpenPoint::FLOAT_REM_NAN_OPERAND;
        let sign_point = OpenPoint::FLOAT_ZERO_LITERAL_SIGN;
        let sign = chosen_reading(sign_point, false).expect("the row is decided");
        assert_eq!(sign, WRITTEN_SIGN, "the test's zeros are the written ones");
        // (dividend, divisor, the governing point, the format's NaN, whether the dividend is a
        // zero token).
        let cases: &[(&str, &str, OpenPoint, &str, bool)] = &[
            ("5.0", "0.0", zero, "NaN", false),
            ("5.0", "-0.0", zero, "NaN", false),
            ("0.0", "0.0", zero, "NaN", true),
            ("-0.0", "0.0", zero, "NaN", true),
            ("5.0f", "0.0f", zero, "NaNf", false),
            ("Infinity", "3.0", infinite_dividend, "NaN", false),
            ("-Infinity", "3.0", infinite_dividend, "NaN", false),
            ("Infinity", "-Infinity", infinite_dividend, "NaN", false),
            ("-Infinityf", "3.0f", infinite_dividend, "NaNf", false),
            ("5.0", "Infinity", infinite_divisor, "NaN", false),
            ("-5.0", "-Infinity", infinite_divisor, "NaN", false),
            ("-0.0", "Infinity", infinite_divisor, "NaN", true),
            ("0.0", "Infinity", infinite_divisor, "NaN", true),
            ("-0.0", "-Infinity", infinite_divisor, "NaN", true),
            (
                "5.0p113x15",
                "Infinityp113x15",
                infinite_divisor,
                "NaNp113x15",
                false,
            ),
            ("NaN", "3.0", nan, "NaN", false),
            ("5.0", "NaN", nan, "NaN", false),
            ("-0.0", "NaN", nan, "NaN", true),
            ("NaN", "Infinity", nan, "NaN", false),
            ("NaNp113x15", "3.0p113x15", nan, "NaNp113x15", false),
            // The pairs of two kinds (8): one point each.
            ("NaN", "0.0", nan, "NaN", false),
            ("NaN", "-0.0", nan, "NaN", false),
            ("Infinity", "0.0", infinite_dividend, "NaN", false),
            ("-Infinity", "-0.0", infinite_dividend, "NaN", false),
            ("Infinity", "NaN", nan, "NaN", false),
            ("-Infinity", "NaN", nan, "NaN", false),
        ];
        // `None` for a NaN whose datum the reading leaves unnamed.
        let value = |reading: &str, dividend: &str| match reading {
            ZERO_DIVISOR_NO_VALUE
            | INFINITE_DIVIDEND_NO_VALUE
            | INFINITE_DIVISOR_NO_VALUE
            | NAN_OPERAND_NO_VALUE => {
                Some(BuiltinResult::Bottom(super::super::Undefinedness::Stated))
            }
            ZERO_DIVISOR_NAN | INFINITE_DIVIDEND_NAN | NAN_OPERAND_NAN => None,
            INFINITE_DIVISOR_DIVIDEND => Some(datum(dividend)),
            other => panic!("a reading of kk:t809 the test does not know: {other}"),
        };
        for &(left, right, point, _, zero_dividend) in cases {
            let arguments = [float(left), float(right)];
            let evaluation = || evaluate("FLOAT.rem", &arguments);
            let reading = chosen_reading(point, false).expect("the row is decided");
            let mut expected = vec![ParameterReading::of(point, reading)];
            // Only the dividend itself, as a value, can rest on a zero token's sign.
            if zero_dividend && reading == INFINITE_DIVISOR_DIVIDEND {
                expected.push(ParameterReading::of(sign_point, sign));
            }
            // An infinite operand's points rest on row float-infinity-token-order's `ends`
            // (the rows' "Under row float-infinity-token-order"; KCore's answer 1a, 2026-12-04):
            // recorded beside the point's reading, and the strict stop is at it, the premise.
            // Moved: the point's reading alone was recorded, and the stop was at the point.
            let premise = (point == infinite_dividend || point == infinite_divisor)
                .then_some(OpenPoint::FLOAT_INFINITY_TOKEN_ORDER);
            expected.extend(premise.map(|row| ParameterReading::of(row, ENDS)));
            assert_eq!(
                in_mode(ReadingMode::Strict, evaluation),
                Err(premise.unwrap_or(point)),
                "{left} % {right} strict"
            );
            let (result, mut recorded) = in_mode(ReadingMode::Default, evaluation)
                .unwrap_or_else(|stop| panic!("{left} % {right} default: stopped at {stop}"));
            // The scope keeps its readings as a set, in its own order.
            recorded.sort();
            expected.sort();
            assert_eq!(recorded, expected, "{left} % {right} default");
            match value(reading, left) {
                Some(value) => assert_eq!(result, value, "{left} % {right} default"),
                // A NaN of the operands' format, which datum not named: the application stays,
                // defined at defined arguments, at the point. (`defined` is `false` here: the
                // evaluator is called outside an application under evaluation, so no argument
                // is read as defined, `super::super::arguments_defined`.)
                None => assert!(
                    matches!(
                                            &result,
                                            BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                                                defined: false,
                                                defined_at_defined_arguments: true,
                    at_a_silence: false,
                                                point: Some(at),
                                                ..
                                            }) if *at == point
                                        ),
                    "{left} % {right} default: {result:?}"
                ),
            }
            let result = evaluation().expect("work in no scope");
            assert!(
                matches!(
                    result,
                    BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified { .. })
                ),
                "{left} % {right} in no scope: {result:?}"
            );
        }
    }

    /// `Infinityf %Float 3.0`, operands of two formats (KCore's answer 1a, 2026-12-04): the
    /// one-format answer is infinite-dividend's, stated under row float-infinity-token-order's
    /// `ends`, so a default-mode run records float-arith-mixed-formats's `some-value`, `ends` and
    /// the point's reading; a strict run stops at float-arith-mixed-formats, and one granted
    /// `some-value` at float-infinity-token-order, the premise, before infinite-dividend. The
    /// contrast differing only in the operand, `NaNf %Float 3.0` (nan-operand's), reads no
    /// `ends` and a strict run granted `some-value` stops at its own point.
    #[test]
    fn remainder_of_an_infinity_at_two_formats_records_the_infinity_token_order() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{
            ENDS, NamedReadings, ParameterReading, ReadingMode, ReadingScope, SOME_VALUE,
            chosen_reading,
        };
        let mixed = OpenPoint::FLOAT_ARITH_MIXED_FORMATS;
        let order = OpenPoint::FLOAT_INFINITY_TOKEN_ORDER;
        for (dividend, point, premise) in [
            ("Infinityf", OpenPoint::FLOAT_REM_INFINITE_DIVIDEND, true),
            ("NaNf", OpenPoint::FLOAT_REM_NAN_OPERAND, false),
        ] {
            let arguments = [float(dividend), float("3.0")];
            let evaluation = || evaluate("FLOAT.rem", &arguments);
            let reading = chosen_reading(point, false).expect("the row is decided");
            let mut expected = vec![
                ParameterReading::of(mixed, SOME_VALUE),
                ParameterReading::of(point, reading),
            ];
            if premise {
                expected.push(ParameterReading::of(order, ENDS));
            }
            expected.sort();
            let (_, mut readings) = in_mode(ReadingMode::Default, evaluation)
                .unwrap_or_else(|stop| panic!("{dividend} default: stopped at {stop}"));
            readings.sort();
            assert_eq!(readings, expected, "{dividend} default");
            assert_eq!(
                in_mode(ReadingMode::Strict, evaluation).err(),
                Some(mixed),
                "{dividend} strict"
            );
            let granted =
                NamedReadings::from_ids(&["kk:t145-float-arith-two-formats#some-value"]).unwrap();
            let _run = ReadingScope::enter_named(ReadingMode::Strict, granted);
            assert_eq!(
                in_mode(ReadingMode::Strict, evaluation).err(),
                Some(if premise { order } else { point }),
                "{dividend} granted some-value"
            );
        }
    }

    /// `%Float` at a format with a field of 1 is not read. (Moved: operands of two formats were
    /// left unevaluated here with no reading; kk:t145-float-arith-two-formats names `%Float`, so
    /// they are the point float-arith-mixed-formats,
    /// `remainder_at_two_formats_reads_float_arith_mixed_formats`.)
    #[test]
    fn rem_at_a_format_with_a_field_of_one_is_not_read() {
        let thin = [float("1.0p2x1"), float("3.0p2x1")];
        assert!(matches!(
            evaluate("FLOAT.rem", &thin),
            Ok(BuiltinResult::Unsupported(
                UnsupportedHookReason::ArgumentOutOfRange { .. }
            ))
        ));
    }

    /// `%Float` at an operand whose canonical text is beyond `MAX_FLOAT_CANONICAL_BITS`, in
    /// either place, needs a magnitude the build declines to read for its size: the resource
    /// stop, a result above a size bound, whose `\ceil` holds. The same pair at a dividend the
    /// build reads (`1e3`) has its value, so the stop is the operand's size. Where the operand
    /// read puts the application at a point of kk:t809-float-rem-special-operands with a reading
    /// of no value (a zero divisor, a NaN, an infinite dividend), the stop, which states the
    /// application defined, is not taken: the operand stays one the backend does not read.
    #[test]
    fn rem_at_an_operand_beyond_the_canonical_text_bound_is_the_resource_stop() {
        let big = "1e1000000p53x32";
        for pair in [[big, "3.0p53x32"], ["3.0p53x32", big], [big, big]] {
            match evaluate("FLOAT.rem", &pair.map(float)) {
                Ok(BuiltinResult::Unsupported(UnsupportedHookReason::ResultTooLarge {
                    detail,
                })) => assert!(
                    detail.contains("MAX_FLOAT_CANONICAL_BITS"),
                    "{pair:?}: {detail}"
                ),
                other => panic!("{pair:?}: the resource stop, got {other:?}"),
            }
        }
        assert_eq!(
            evaluate("FLOAT.rem", &[float("1e3p53x32"), float("3.0p53x32")]),
            Ok(BuiltinResult::Value(float("1e0p53x32")))
        );
        for pair in [
            [big, "0.0p53x32"],
            ["NaNp53x32", big],
            ["Infinityp53x32", big],
            [big, "NaNp53x32"],
        ] {
            assert!(
                matches!(
                    evaluate("FLOAT.rem", &pair.map(float)),
                    Ok(BuiltinResult::Unsupported(
                        UnsupportedHookReason::ArgumentOutOfRange { .. }
                    ))
                ),
                "{pair:?}"
            );
        }
    }

    /// The rows the same operation at one format reads at `left` and `right`, operands of two
    /// formats, beside float-arith-mixed-formats, each with its default-mode reading, in the
    /// order they are read ([`one_format_answer`], [`remainder_one_format_answer`]): a zero sum
    /// (`1.0f -Float 1.0`, whose values cancel) is zero-result-sign's, and a zero remainder
    /// (`1.0f %Float 1.0`) kk:t809-float-rem-special-operands's zero-result-sign; a zero
    /// divisor is zero-divisor's (`/Float`, the quotient an infinity whose sign rests on the
    /// zero token's, so float-zero-literal-sign's too) and t809's (`%Float`, a NaN); a zero
    /// product rests on the zero token's sign alone; a NaN operand is
    /// kk:t837-float-arith-nan-operand's (`+Float`, `-Float`, `*Float`, `/Float`, `^Float`) and
    /// t809's (`%Float`); a sum of the pairs of 1s here, 2, is a datum of every format with both
    /// fields at least 2 holding 1 and of no datum of p2x1, which holds 1, so it reads
    /// float-inexact-arithmetic-rounding and, the thin format deciding,
    /// kk:t525-float-bounds-no-positive-datum (3)'s float-thin-format-finite-data
    /// ([`exact_result_at_every_format`]). Every other pair here, `0.1f +Float 0.0`,
    /// `0.1f -Float 0.0`, the products and quotients of 1s and `atan2Float`, reads none: its
    /// result is an operand's value, a datum of every format holding both whatever a thin
    /// format's data are.
    fn one_format_rows(
        hook: &str,
        left: &str,
        right: &str,
    ) -> Vec<crate::open_point::ParameterReading> {
        use crate::open_point::{
            DIVIDEND_SIGN, IEEE_ENCODING, NAN_OPERAND_NAN, NAN_PROPAGATES, NEAREST_EVEN,
            SIGNED_LIMITS, WRITTEN_SIGN, ZERO_DIVISOR_NAN,
        };
        let of = crate::open_point::ParameterReading::of;
        let sign = of(OpenPoint::FLOAT_ZERO_LITERAL_SIGN, WRITTEN_SIGN);
        match (hook, left, right) {
            ("FLOAT.atan2", ..) => vec![],
            ("FLOAT.rem", "NaNf", _) => vec![of(OpenPoint::FLOAT_REM_NAN_OPERAND, NAN_OPERAND_NAN)],
            (_, "NaNf", _) => vec![of(OpenPoint::FLOAT_ARITH_NAN_OPERAND, NAN_PROPAGATES)],
            ("FLOAT.rem", _, "0.0") => {
                vec![of(OpenPoint::FLOAT_REM_ZERO_DIVISOR, ZERO_DIVISOR_NAN)]
            }
            ("FLOAT.div", _, "0.0") => vec![of(OpenPoint::FLOAT_ZERO_DIVISOR, SIGNED_LIMITS), sign],
            ("FLOAT.mul", _, "0.0") => vec![sign],
            ("FLOAT.sub", _, right) if right != "0.0" => {
                vec![of(OpenPoint::FLOAT_ZERO_RESULT_SIGN, SIGNED_LIMITS)]
            }
            ("FLOAT.rem", _, right) if right != "0.0" => {
                vec![of(OpenPoint::FLOAT_REM_ZERO_RESULT_SIGN, DIVIDEND_SIGN)]
            }
            // 1 + 1: 2 is a datum of every format with both fields at least 2 holding 1, and of
            // p1x2, but not of p2x1, whose finite data are its zeros and ±1.
            ("FLOAT.add", _, right) if right != "0.0" => vec![
                of(OpenPoint::FLOAT_INEXACT_ARITHMETIC_ROUNDING, NEAREST_EVEN),
                of(OpenPoint::FLOAT_THIN_FORMAT_FINITE_DATA, IEEE_ENCODING),
            ],
            _ => vec![],
        }
    }

    /// A hook of `MIXED_FORMAT_HOOKS` (the hooks kk:t145-float-arith-two-formats names) at
    /// operands of two different formats, of formats the backend computes or not, in either
    /// order, is the open point float-arith-mixed-formats. A default-mode run takes the
    /// registry's default `some-value`, records it and leaves the application unevaluated, a
    /// value of a format no text names, defined at defined arguments; a strict run stops there;
    /// a strict run granted `some-value` takes it, and then stops at the first row the same
    /// operation at one format reads at those values ([`one_format_rows`]), the row it was not
    /// granted, or, where there is none, goes on; work in no scope withholds, recording nothing.
    /// `minFloat` and `maxFloat` at two formats, and `+Float` at one format, read no part of
    /// this point.
    ///
    /// Re-pinned (cause: a8's ruling 2026-12-01, the answer at two formats is the one-format
    /// answer with the format unnamed, every row that decides it read as at one format): `-Float`
    /// and `%Float` at the cancelling pairs (`1.0f -Float 1.0`, `1.0p2x2 %Float 1.0p3x2`) read
    /// their zero-result-sign rows, `/Float`, `*Float` and `%Float` at `(0.1f, 0.0)` their zero
    /// divisor's and zero sign's, `%Float` at `(NaNf, Infinity)` t809's nan-operand; before,
    /// each read float-arith-mixed-formats alone. Re-pinned again (cause: a8's corrected ruling
    /// 2026-12-02, float-inexact-arithmetic-rounding read unless the exact result is a datum of
    /// every format holding both operands, [`exact_result_at_every_format`]): the sums of 1s
    /// (`1.0f +Float 1.0`, `1.0p2x2 +Float 1.0p3x2`), 2 being no datum of p2x1, read that row
    /// and t525 (3)'s float-thin-format-finite-data after the format's (re-pinned, cause: a8's
    /// ruling (1), 2026-12-02, and the row's landing at 806129a38a; it read
    /// float-min-value-off-domain, a mislabel); the other pairs with a nonzero
    /// result (`0.1f +Float 0.0`, `1.0p2x2 *Float 1.0p3x2`), an operand's value, read the
    /// format's row alone, as before the ruling's first form (which read the rounding row at
    /// every nonzero result, no nonzero number being a datum of p1x1). The contrasts in the
    /// cause alone are
    /// `two_formats_read_the_zero_literal_sign_and_a_rounding_row_that_parts_existence`'s.
    #[test]
    fn arithmetic_at_two_formats_reads_float_arith_mixed_formats() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{
            NamedReadings, ParameterReading, ReadingMode, ReadingScope, SOME_VALUE,
        };
        let point = OpenPoint::FLOAT_ARITH_MIXED_FORMATS;
        let some_value = |result: &BuiltinResult| {
            matches!(
                            result,
                            BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                                point: Some(found),
                                defined_at_defined_arguments: true,
            at_a_silence: false,
                                ..
                            }) if *found == point
                        )
        };
        let granted =
            NamedReadings::from_ids(&["kk:t145-float-arith-two-formats#some-value"]).unwrap();
        for hook in MIXED_FORMAT_HOOKS {
            for (left, right) in [
                ("1.0f", "1.0"),
                ("1.0", "1.0f"),
                ("0.1f", "0.0"),
                // `atan2Float` here is skipped below, so the NaN pair of t837 and t809 stays.
                ("NaNf", "Infinity"),
                ("1.0p113x15", "1.0"),
                ("1.0p2x2", "1.0p3x2"),
            ] {
                // Moved (cause: a8's ruling 2026-12-02, two formats give a value only where one
                // format has one): `atan2Float` at every pair here, and `^Float` at a zero
                // exponent, are unruled at one format or rest on rows krust does not read
                // (`power_and_arctangent_at_two_formats_keep_the_one_format_ruling`).
                let unruled = match *hook {
                    "FLOAT.atan2" => true,
                    "FLOAT.pow" => left == "0.1f",
                    _ => false,
                };
                if unruled {
                    continue;
                }
                let rows = one_format_rows(hook, left, right);
                let mut expected = vec![ParameterReading::of(point, SOME_VALUE)];
                expected.extend(rows.iter().copied());
                expected.sort();
                let arguments = [float(left), float(right)];
                let evaluation = || evaluate(hook, &arguments);
                match in_mode(ReadingMode::Default, evaluation) {
                    Ok((result, mut readings)) => {
                        assert!(some_value(&result), "{hook}({left}, {right}): {result:?}");
                        readings.sort();
                        assert_eq!(readings, expected, "{hook}({left}, {right})");
                    }
                    Err(stopped) => panic!("{hook}({left}, {right}): default stopped at {stopped}"),
                }
                assert_eq!(
                    in_mode(ReadingMode::Strict, evaluation).err(),
                    Some(point),
                    "{hook}({left}, {right}) strict"
                );
                let run = ReadingScope::enter_named(ReadingMode::Strict, granted.clone());
                match (in_mode(ReadingMode::Strict, evaluation), rows.first()) {
                    (Ok((result, readings)), None) => {
                        assert!(some_value(&result), "{hook}({left}, {right}) granted");
                        assert_eq!(readings, [ParameterReading::of(point, SOME_VALUE)]);
                    }
                    (Err(stopped), Some(first)) => assert_eq!(
                        stopped,
                        OpenPoint::listed(first),
                        "{hook}({left}, {right}) granted"
                    ),
                    (other, _) => panic!("{hook}({left}, {right}) granted: {other:?}"),
                }
                drop(run);
                let result = evaluation().expect("work in no scope");
                assert!(
                    matches!(
                        result,
                        BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                            point: Some(found),
                            defined: false,
                            ..
                        }) if found == point
                    ),
                    "{hook}({left}, {right}) in no scope: {result:?}"
                );
            }
        }
        // `minFloat` and `maxFloat` at two formats (kk:t523-float-max-min's), and `+Float` at
        // one, read nothing of it.
        for (hook, left, right) in [
            ("FLOAT.min", "0.1f", "2.0"),
            ("FLOAT.max", "2.0", "0.1f"),
            ("FLOAT.add", "1.0f", "1.0f"),
        ] {
            assert_reads_no_mixed_formats(hook, left, right);
        }
    }

    /// `^Float` and `atan2Float` at operands of two formats (a8's ruling, 2026-12-02): two
    /// formats give a value only where the same operation at one format has one
    /// (kk:t145-float-arith-two-formats's scope). Where the one-format application is unruled,
    /// only the declaration constrains it, and both symbols are function and not total
    /// (domains.md:1563, 1621), so it is kk:t468-rand-uuid-results's `rest`: at two formats a
    /// default-mode run reads float-arith-mixed-formats first and then that row, recording
    /// `some-value` and `rest`, and leaves the application unevaluated with its definedness
    /// unknown (no longer "defined at defined arguments"); a strict run stops at
    /// float-arith-mixed-formats. The unruled pair: `2.0f ^Float 0.5` (an irrational power). A
    /// silence of the sentences at one format, `0.1f ^Float 0.0` (a zero exponent),
    /// `Infinityf ^Float Infinity`, and `atan2Float` at infinities, a negative operand, the
    /// origin and a NaN operand (kk:t532-float-atan2 (3), (6)), is the same silence at two
    /// formats: withheld, nothing read, no stop (KCore's answer 1c, 2026-12-04). Contrasts differing in the ruling alone: `9.0f ^Float 0.5`, 3, whose power t535
    /// states at every format holding 9 and 0.5, is a value of an unnamed format, defined,
    /// reading the format's row alone; `4.0f ^Float 0.5`, 2, stated at every format holding 4
    /// and 0.5 too, p1x3 among the least of them, reads kk:t525-float-bounds-no-positive-datum
    /// (3)'s float-thin-format-finite-data after it (re-pinned, cause: a8's ruling (2),
    /// 2026-12-02; it read the format's row alone); `atan2Float(NaN, 1.0)` at one format reads
    /// `rest` alone.
    /// A power that is no datum of some format holding both operands reads the same two rows,
    /// the one-format application being unruled there, where the declaration allows some value
    /// or none (kk:t145-float-arith-two-formats, a8's corrected ruling 2026-12-02,
    /// [`exact_power_at_two_formats`]): `3.0f ^Float 20.0` and `3.0 ^Float 20.0f`, 3^20 having
    /// 32 significant bits where p3x4 holds 3 and 20 with 3; and `2.0f ^Float 3.0`, 8, past
    /// p2x2's largest exponent, 1, where p2x2 holds 2 and 3 (moved, cause: that ruling; it was a
    /// value of an unnamed format, 8 being a datum of binary32 and of binary64). `atan2Float(1.0f, 1.0)` and
    /// `atan2Float(0.5f, 1.0)` read t532's rows after the format's, as at one format (a8's
    /// ruling, 2026-12-02; moved: nothing was claimed there): float-atan2-irrational-rounding,
    /// and atan2-argument-order where the values differ, under `nearest-even` a value of an
    /// unnamed format, defined. Where the one-format value rests on a zero token's sign
    /// (`atan2Float(0.0f, 1.0)`), nothing is claimed and nothing read.
    #[test]
    fn power_and_arctangent_at_two_formats_keep_the_one_format_ruling() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{ParameterReading, REST, ReadingMode, SOME_VALUE, chosen_reading};
        let mixed = OpenPoint::FLOAT_ARITH_MIXED_FORMATS;
        let declaration = OpenPoint::RANDOM_AND_UUID_RESULTS;
        assert_eq!(chosen_reading(declaration, false), Some(REST));
        let defined = |result: &BuiltinResult| {
            matches!(
                result,
                BuiltinResult::Value(_)
                    | BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                        defined_at_defined_arguments: true,
                        at_a_silence: false,
                        ..
                    })
            )
        };
        let mut expected = vec![
            ParameterReading::of(mixed, SOME_VALUE),
            ParameterReading::of(declaration, REST),
        ];
        expected.sort();
        // A silence at one format (a zero exponent, infinities, a negative operand, the origin,
        // a NaN atan2 operand) is the same silence at two: withheld, nothing read, no strict
        // stop. Every reading of the format's row agrees with the one-format answer there, so
        // that row is not consumed (KCore's answer 1c, 2026-12-04). Re-pinned twice: t468's
        // `rest` was read after the format's row (KCore's ruling 2026-12-04), then the format's
        // row alone (answer 1c).
        for (hook, left, right) in [
            ("FLOAT.pow", "0.1f", "0.0"),
            ("FLOAT.pow", "Infinityf", "Infinity"),
            ("FLOAT.atan2", "Infinityf", "Infinity"),
            ("FLOAT.atan2", "-1.0f", "1.0"),
            ("FLOAT.atan2", "0.0f", "0.0"),
            ("FLOAT.atan2", "NaNf", "1.0"),
        ] {
            let arguments = [float(left), float(right)];
            let evaluation = || evaluate(hook, &arguments);
            let (result, readings) = in_mode(ReadingMode::Default, evaluation)
                .unwrap_or_else(|stop| panic!("{hook}({left}, {right}) stopped at {stop}"));
            assert!(!defined(&result), "{hook}({left}, {right}): {result:?}");
            assert_eq!(readings, [], "{hook}({left}, {right})");
            let (strict, readings) = in_mode(ReadingMode::Strict, evaluation)
                .unwrap_or_else(|stop| panic!("{hook}({left}, {right}) strict stopped at {stop}"));
            assert_eq!(strict, result, "{hook}({left}, {right}) strict");
            assert_eq!(readings, [], "{hook}({left}, {right}) strict");
        }
        for (hook, left, right) in [
            ("FLOAT.pow", "2.0f", "0.5"),
            ("FLOAT.pow", "3.0f", "20.0"),
            ("FLOAT.pow", "3.0", "20.0f"),
            ("FLOAT.pow", "2.0f", "3.0"),
        ] {
            let arguments = [float(left), float(right)];
            let evaluation = || evaluate(hook, &arguments);
            let (result, mut readings) = in_mode(ReadingMode::Default, evaluation)
                .unwrap_or_else(|stop| panic!("{hook}({left}, {right}) stopped at {stop}"));
            readings.sort();
            assert!(!defined(&result), "{hook}({left}, {right}): {result:?}");
            assert_eq!(readings, expected, "{hook}({left}, {right})");
            assert_eq!(
                in_mode(ReadingMode::Strict, evaluation).err(),
                Some(mixed),
                "{hook}({left}, {right}) strict"
            );
        }
        // Ruled at every format holding both operands: a value, its format unnamed.
        assert_mixed_formats_at_two_formats_only("FLOAT.pow", ["9.0f", "0.5"], &[], ["2.0", "3.0"]);
        assert_mixed_formats_at_two_formats_only(
            "FLOAT.pow",
            ["4.0f", "0.5"],
            &[ParameterReading::of(
                OpenPoint::FLOAT_THIN_FORMAT_FINITE_DATA,
                crate::open_point::IEEE_ENCODING,
            )],
            ["2.0", "3.0"],
        );
        // At one format the silence reads nothing (re-pinned, cause: KCore's ruling 2026-12-04;
        // it read t468's `rest`).
        assert_eq!(
            in_mode(ReadingMode::Default, || evaluate(
                "FLOAT.atan2",
                &[float("NaN"), float("1.0")]
            ))
            .map(|(_, readings)| readings),
            Ok(vec![])
        );
        // Two positive values: the rounding row, with the order's where they differ, read after
        // the format's row; under nearest-even a value of an unnamed format, defined, which needs
        // no arctangent computed.
        let rounding = ParameterReading::of(
            OpenPoint::FLOAT_ATAN2_IRRATIONAL_ROUNDING,
            crate::open_point::NEAREST_EVEN,
        );
        let order = ParameterReading::of(
            OpenPoint::ATAN2_ARGUMENT_ORDER,
            crate::open_point::ORDINATE_FIRST,
        );
        let format = ParameterReading::of(mixed, SOME_VALUE);
        for (left, right, mut expected) in [
            ("1.0f", "1.0", vec![format, rounding]),
            ("0.5f", "1.0", vec![format, order, rounding]),
        ] {
            let arguments = [float(left), float(right)];
            let evaluation = || evaluate("FLOAT.atan2", &arguments);
            let (result, mut readings) = in_mode(ReadingMode::Default, evaluation)
                .unwrap_or_else(|stop| panic!("atan2Float({left}, {right}) stopped at {stop}"));
            readings.sort();
            expected.sort();
            assert_eq!(readings, expected, "atan2Float({left}, {right})");
            assert!(defined(&result), "atan2Float({left}, {right}): {result:?}");
            assert_eq!(
                in_mode(ReadingMode::Strict, evaluation).err(),
                Some(mixed),
                "atan2Float({left}, {right}) strict"
            );
        }
        // Nothing claimed, nothing read: a zero beside a positive operand at two formats (at
        // one format, `arctangent_beside_a_zero_reads_the_order_and_the_zero_sign`).
        let arguments = [float("0.0f"), float("1.0")];
        assert_eq!(
            in_mode(ReadingMode::Strict, || evaluate("FLOAT.atan2", &arguments)),
            Ok((
                BuiltinResult::Unsupported(UnsupportedHookReason::NotImplemented),
                vec![]
            )),
            "atan2Float(0.0f, 1.0)"
        );
    }

    /// At two formats a zero token's sign is a fact about the operand, read as at one format
    /// (a8's ruling (a), 2026-12-01): `0.0f -Float 0.0` and `0.0 -Float 0.0f` are zero sums,
    /// zero-result-sign's point, a positive zero of a format no text names that rests on the
    /// tokens' signs, so float-zero-literal-sign is read beside it; `-0.0f -Float 0.0` the
    /// negative zero (the case's pick `nan-and-negative-zero`); `-0.0f *Float 2.0` a negative
    /// zero at no point but the zero sign's. At two formats a rounding row is read only where
    /// its readings part on existence (a8's ruling, 2026-12-02): float-inexact-arithmetic-rounding's
    /// `nearest-even` gives a value and its `rest` some Float or none
    /// (krs/semantics/kore/texts/t804-float-inexact-arithmetic/entry.toml:47-50, 54-57), and the
    /// result's format is unnamed, ranging over the formats holding both operands
    /// (kk:t145-float-arith-two-formats), so they part wherever the exact result is no datum of
    /// one of those ([`exact_result_at_every_format`]). `0.1f +Float 0.2` and `1.0f /Float 3.0`
    /// are no datum of a format with both fields at least 2 holding both, and read the format's
    /// row and then the rounding row, a value of an unnamed format under `nearest-even`.
    /// `1.0f +Float 1.0` and `1.0f /Float 2.0` are data of every such format, and not of a thin
    /// one holding both (2 of p2x1, 0.5 of p1x2), so they read
    /// kk:t525-float-bounds-no-positive-datum (3)'s float-thin-format-finite-data too, the data
    /// of thin formats being that point's; so does `1.0p300000x20 +Float 1.0`, whose rounding at
    /// its precision is past the arithmetic's size bound, the predicate needing no rounding. A
    /// strict run granted the format's `some-value` alone stops at the rounding row at every one
    /// of these (t804's `rest` is no reading a run can name: krust admits only the row's
    /// default); granted `nearest-even` too, it has the value at `0.1f +Float 0.2` and stops at
    /// float-thin-format-finite-data at `1.0f +Float 1.0`; granted `ieee-encoding` as well, it
    /// has the value there too. Every verdict a least format with a field of 1 takes part in reads
    /// that point (a8's ruling (2), 2026-12-02): `-1.0f *Float 2.0` and `2.0f /Float 2.0`, -2 and
    /// 1 data of every format holding both, p1x2 among the least, read it alone, and a strict run
    /// granted only the format's `some-value` stops there; `6.0f /Float 3.0`, whose least
    /// formats holding both have both fields at least 2, and `1.0f *Float 1.0`, an operand's own
    /// value, read the format's row alone, and that run has their values. Re-pinned (cause: a8's
    /// rulings (1) and (2), 2026-12-02, and the row's landing at 806129a38a): the thin cases read
    /// float-min-value-off-domain, a mislabel, and `-1.0f *Float 2.0` the format's row alone.
    /// Contrasts differing in the cause alone: `-1.0f *Float 2.0` and `1.0f +Float 1.0`, one
    /// operand pair's formats; `Infinityf +Float 1.0` and `-1.0f *Float Infinity`, an infinity,
    /// and `1.0f /Float Infinity`, a zero, read the format's row and then
    /// kk:t849-float-arith-infinite-operand's row beside its premise float-infinity-token-order
    /// (re-pinned, FLOATINF: the format's row alone, the value resting on no row); binary64's `0.0 -Float 0.0`, whose positive zero domains.md:1553 states, reads
    /// nothing, where `0.0 -Float 0.0f`, a binary32 subtrahend, is no instance of that sentence;
    /// and `0.1 +Float 0.2` at one format reads the rounding row alone. Every value at two
    /// formats is left unevaluated, defined at defined arguments: the sign it has is a fact no
    /// term krust writes states.
    #[test]
    fn two_formats_read_the_zero_literal_sign_and_a_rounding_row_that_parts_existence() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{
            ENDS, IEEE_ENCODING, INFINITY_LIMIT, LIMIT_SIGNED_ZERO, NAN_AND_NEGATIVE_ZERO,
            NEAREST_EVEN, NamedReadings, ParameterReading, ReadingMode, ReadingScope,
            SIGNED_LIMITS, SOME_VALUE, WRITTEN_SIGN,
        };
        let of = ParameterReading::of;
        let format = of(OpenPoint::FLOAT_ARITH_MIXED_FORMATS, SOME_VALUE);
        let sign = of(OpenPoint::FLOAT_ZERO_LITERAL_SIGN, WRITTEN_SIGN);
        let positive = of(OpenPoint::FLOAT_ZERO_RESULT_SIGN, SIGNED_LIMITS);
        let negative = of(OpenPoint::FLOAT_ZERO_RESULT_SIGN, NAN_AND_NEGATIVE_ZERO);
        let rounding = of(OpenPoint::FLOAT_INEXACT_ARITHMETIC_ROUNDING, NEAREST_EVEN);
        let thin = of(OpenPoint::FLOAT_THIN_FORMAT_FINITE_DATA, IEEE_ENCODING);
        let ends = of(OpenPoint::FLOAT_INFINITY_TOKEN_ORDER, ENDS);
        let limit = of(OpenPoint::FLOAT_ARITH_INFINITE_OPERAND, INFINITY_LIMIT);
        let signed_zero = of(OpenPoint::FLOAT_ARITH_INFINITE_DIVISOR, LIMIT_SIGNED_ZERO);
        for (hook, left, right, mut expected) in [
            ("FLOAT.sub", "0.0f", "0.0", vec![format, positive, sign]),
            ("FLOAT.sub", "0.0", "0.0f", vec![format, positive, sign]),
            ("FLOAT.sub", "-0.0f", "0.0", vec![format, negative, sign]),
            ("FLOAT.mul", "-0.0f", "2.0", vec![format, sign]),
            ("FLOAT.mul", "-1.0f", "2.0", vec![format, thin]),
            ("FLOAT.div", "2.0f", "2.0", vec![format, thin]),
            ("FLOAT.div", "6.0f", "3.0", vec![format]),
            ("FLOAT.mul", "1.0f", "1.0", vec![format]),
            ("FLOAT.add", "1.0f", "1.0", vec![format, rounding, thin]),
            ("FLOAT.div", "1.0f", "2.0", vec![format, rounding, thin]),
            ("FLOAT.add", "0.1f", "0.2", vec![format, rounding]),
            ("FLOAT.div", "1.0f", "3.0", vec![format, rounding]),
            (
                "FLOAT.add",
                "1.0p300000x20",
                "1.0",
                vec![format, rounding, thin],
            ),
            ("FLOAT.add", "Infinityf", "1.0", vec![format, ends, limit]),
            ("FLOAT.mul", "-1.0f", "Infinity", vec![format, ends, limit]),
            (
                "FLOAT.div",
                "1.0f",
                "Infinity",
                vec![format, ends, signed_zero],
            ),
            ("FLOAT.sub", "0.0", "0.0", vec![]),
            ("FLOAT.add", "0.1", "0.2", vec![rounding]),
        ] {
            let arguments = [float(left), float(right)];
            let (result, mut readings) =
                in_mode(ReadingMode::Default, || evaluate(hook, &arguments))
                    .unwrap_or_else(|stop| panic!("{hook}({left}, {right}) stopped at {stop}"));
            readings.sort();
            expected.sort();
            assert_eq!(readings, expected, "{hook}({left}, {right})");
            if expected.contains(&format) {
                assert!(
                    matches!(
                                            result,
                                            BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                                                defined_at_defined_arguments: true,
                    at_a_silence: false,
                                                point: Some(found),
                                                ..
                                            }) if found == OpenPoint::FLOAT_ARITH_MIXED_FORMATS
                                        ),
                    "{hook}({left}, {right}): {result:?}"
                );
            }
        }
        // A strict run granted the format's `some-value` and t804's `nearest-even`, differing in
        // the cause alone: where only a thin format lacks the exact result it stops at
        // float-thin-format-finite-data, the row it was not granted; where a wider one lacks it,
        // it has the value of an unnamed format.
        let granted = NamedReadings::from_ids(&[
            "kk:t145-float-arith-two-formats#some-value",
            "kk:t804-float-inexact-arithmetic#nearest-even",
        ])
        .unwrap();
        let run = ReadingScope::enter_named(ReadingMode::Strict, granted);
        let arguments = [float("1.0f"), float("1.0")];
        assert_eq!(
            in_mode(ReadingMode::Strict, || evaluate("FLOAT.add", &arguments)).err(),
            Some(OpenPoint::FLOAT_THIN_FORMAT_FINITE_DATA),
            "1.0f +Float 1.0 granted some-value and nearest-even"
        );
        let arguments = [float("0.1f"), float("0.2")];
        let (_, mut readings) = in_mode(ReadingMode::Strict, || evaluate("FLOAT.add", &arguments))
            .unwrap_or_else(|stop| panic!("0.1f +Float 0.2 granted stopped at {stop}"));
        readings.sort();
        let mut expected = vec![format, rounding];
        expected.sort();
        assert_eq!(readings, expected, "0.1f +Float 0.2 granted");
        drop(run);
        // Granted the thin point's `ieee-encoding` as well, the same run has the value at
        // `1.0f +Float 1.0`, the three readings recorded.
        let granted = NamedReadings::from_ids(&[
            "kk:t145-float-arith-two-formats#some-value",
            "kk:t804-float-inexact-arithmetic#nearest-even",
            "kk:t525-float-bounds-no-positive-datum/thin-format-finite-data#ieee-encoding",
        ])
        .unwrap();
        let run = ReadingScope::enter_named(ReadingMode::Strict, granted);
        let arguments = [float("1.0f"), float("1.0")];
        let (_, mut readings) = in_mode(ReadingMode::Strict, || evaluate("FLOAT.add", &arguments))
            .unwrap_or_else(|stop| panic!("1.0f +Float 1.0 granted all stopped at {stop}"));
        readings.sort();
        let mut expected = vec![format, rounding, thin];
        expected.sort();
        assert_eq!(readings, expected, "1.0f +Float 1.0 granted all three");
        drop(run);
        // Granted only the format's `some-value`, differing in the cause alone: a datum of every
        // format holding both found so at a least format with a field of 1 stops at the thin
        // point; found so at wider formats, or an operand's own value, it has the value.
        let granted =
            NamedReadings::from_ids(&["kk:t145-float-arith-two-formats#some-value"]).unwrap();
        let run = ReadingScope::enter_named(ReadingMode::Strict, granted);
        for (hook, left, right) in [("FLOAT.mul", "-1.0f", "2.0"), ("FLOAT.div", "2.0f", "2.0")] {
            let arguments = [float(left), float(right)];
            assert_eq!(
                in_mode(ReadingMode::Strict, || evaluate(hook, &arguments)).err(),
                Some(OpenPoint::FLOAT_THIN_FORMAT_FINITE_DATA),
                "{hook}({left}, {right}) granted some-value"
            );
        }
        for (hook, left, right) in [("FLOAT.div", "6.0f", "3.0"), ("FLOAT.mul", "1.0f", "1.0")] {
            let arguments = [float(left), float(right)];
            let (_, readings) = in_mode(ReadingMode::Strict, || evaluate(hook, &arguments))
                .unwrap_or_else(|stop| panic!("{hook}({left}, {right}) granted stopped at {stop}"));
            assert_eq!(
                readings,
                [format],
                "{hook}({left}, {right}) granted some-value"
            );
        }
        drop(run);
        // A strict run granted only the format's `some-value` (no rounding reading taken),
        // differing in the cause alone: where the exact result is no datum of some format
        // holding both it stops at the rounding row, whose readings part existence (past the
        // size bound too, asserting no value); at an infinity it stops at the premise of
        // kk:t849-float-arith-infinite-operand's row, float-infinity-token-order (moved, FLOATINF:
        // it had the value with the format's row alone, the infinity resting on no row).
        let granted =
            NamedReadings::from_ids(&["kk:t145-float-arith-two-formats#some-value"]).unwrap();
        let run = ReadingScope::enter_named(ReadingMode::Strict, granted);
        for (hook, left, right) in [
            ("FLOAT.add", "0.1f", "0.2"),
            ("FLOAT.div", "1.0f", "3.0"),
            ("FLOAT.add", "1.0f", "1.0"),
            ("FLOAT.add", "1.0p300000x20", "1.0"),
        ] {
            let arguments = [float(left), float(right)];
            assert_eq!(
                in_mode(ReadingMode::Strict, || evaluate(hook, &arguments)).err(),
                Some(OpenPoint::FLOAT_INEXACT_ARITHMETIC_ROUNDING),
                "{hook}({left}, {right}) granted some-value"
            );
        }
        let arguments = [float("Infinityf"), float("1.0")];
        assert_eq!(
            in_mode(ReadingMode::Strict, || evaluate("FLOAT.add", &arguments)).err(),
            Some(OpenPoint::FLOAT_INFINITY_TOKEN_ORDER),
            "Infinityf +Float 1.0 granted some-value"
        );
        drop(run);
    }

    /// `hook` applied to `left` and `right` reads no part of float-arith-mixed-formats, in a
    /// default-mode and in a strict run.
    fn assert_reads_no_mixed_formats(hook: &str, left: &str, right: &str) {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::ReadingMode;
        let point = OpenPoint::FLOAT_ARITH_MIXED_FORMATS;
        let arguments = [float(left), float(right)];
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let (_, readings) = in_mode(mode, || evaluate(hook, &arguments))
                .unwrap_or_else(|stop| panic!("{hook}({left}, {right}) stopped at {stop}"));
            assert!(
                readings
                    .iter()
                    .all(|reading| reading.parameter != point.parameter_name()),
                "{hook}({left}, {right}): {readings:?}"
            );
        }
    }

    /// `hook`, one kk:t145-float-arith-two-formats names, at `two` (operands of two formats) is
    /// the point float-arith-mixed-formats: a default-mode run takes `some-value`, records it
    /// beside `rows`, the rows the same operation at one format reads at those values
    /// ([`one_format_answer`]), and leaves the application unevaluated, defined at defined
    /// arguments; a strict run stops at float-arith-mixed-formats. At `one` (operands of one
    /// format) it reads no part of the point.
    fn assert_mixed_formats_at_two_formats_only(
        hook: &str,
        two: [&str; 2],
        rows: &[crate::open_point::ParameterReading],
        one: [&str; 2],
    ) {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{ParameterReading, ReadingMode, SOME_VALUE};
        let point = OpenPoint::FLOAT_ARITH_MIXED_FORMATS;
        assert!(MIXED_FORMAT_HOOKS.contains(&hook), "{hook}");
        let arguments = two.map(float);
        let evaluation = || evaluate(hook, &arguments);
        let (result, mut readings) = in_mode(ReadingMode::Default, evaluation)
            .unwrap_or_else(|stop| panic!("{hook}{two:?}: default stopped at {stop}"));
        let mut expected = vec![ParameterReading::of(point, SOME_VALUE)];
        expected.extend_from_slice(rows);
        expected.sort();
        readings.sort();
        assert!(
            matches!(
                            result,
                            BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                                point: Some(found),
                                defined_at_defined_arguments: true,
            at_a_silence: false,
                                ..
                            }) if found == point
                        ),
            "{hook}{two:?}: {result:?}"
        );
        assert_eq!(readings, expected, "{hook}{two:?}");
        assert_eq!(
            in_mode(ReadingMode::Strict, evaluation).err(),
            Some(point),
            "{hook}{two:?} strict"
        );
        assert_reads_no_mixed_formats(hook, one[0], one[1]);
    }

    /// kk:t145-float-arith-two-formats names `-Float`: `1.0f -Float 1.0` is the point; `3.0f
    /// -Float 1.0f` is computed, reading none of it. (Moved from k-rust's binary64 difference,
    /// class float-destination.) Re-pinned (cause: a8's ruling 2026-12-01, the one-format answer
    /// read at two formats): `1.0f -Float 1.0`, whose values cancel, reads zero-result-sign's
    /// `signed-limits` too, a positive zero of a format no text names. `2.0f -Float 1.0`, 1, an
    /// operand's value and so a datum of every format holding both, reads the format's row alone
    /// (re-pinned back, cause: a8's corrected ruling 2026-12-02, the formats holding both
    /// operands, [`exact_result_at_every_format`]; under the ruling's first form it read
    /// float-inexact-arithmetic-rounding too, 1 being no datum of p1x1).
    #[test]
    fn subtraction_at_two_formats_reads_float_arith_mixed_formats() {
        use crate::open_point::{ParameterReading, SIGNED_LIMITS};
        let positive = ParameterReading::of(OpenPoint::FLOAT_ZERO_RESULT_SIGN, SIGNED_LIMITS);
        assert_mixed_formats_at_two_formats_only(
            "FLOAT.sub",
            ["1.0f", "1.0"],
            &[positive],
            ["3.0f", "1.0f"],
        );
        assert_mixed_formats_at_two_formats_only(
            "FLOAT.sub",
            ["2.0f", "1.0"],
            &[],
            ["3.0f", "1.0f"],
        );
    }

    /// kk:t145-float-arith-two-formats names `*Float`: `1.0f *Float 2.0` is the point (moved from
    /// k-rust's binary64 product, class float-destination); `2.0 *Float 0.5` reads none of it.
    /// `1.0f *Float 2.0`, 2, a datum of every format holding both, reads the format's row alone
    /// (re-pinned back, cause: a8's corrected ruling 2026-12-02, [`exact_result_at_every_format`];
    /// under the ruling's first form it read float-inexact-arithmetic-rounding too).
    #[test]
    fn multiplication_at_two_formats_reads_float_arith_mixed_formats() {
        assert_mixed_formats_at_two_formats_only("FLOAT.mul", ["1.0f", "2.0"], &[], ["2.0", "0.5"]);
    }

    /// kk:t145-float-arith-two-formats names `/Float`: `1.0f /Float 2.0` is the point, a zero
    /// divisor of the other format included (moved from k-rust's binary64 quotient, class
    /// float-destination); `1.0f /Float 2.0f` reads none of it. Re-pinned (cause: a8's ruling
    /// 2026-12-01, the one-format answer read at two formats): `1.0p24x8 /Float 0.0` reads
    /// zero-divisor's `signed-limits`, an infinity whose sign rests on the zero token's, so
    /// float-zero-literal-sign's `written-sign` too. Re-pinned (cause: a8's corrected ruling
    /// 2026-12-02, [`exact_result_at_every_format`]): `1.0f /Float 2.0`, 0.5, a datum of every
    /// format with both fields at least 2 holding 1 and 2 and of no datum of p1x2, which holds
    /// both, reads float-inexact-arithmetic-rounding and t525 (3)'s
    /// float-thin-format-finite-data after the format's row (under the ruling's first form, the
    /// rounding row alone; re-pinned, cause: a8's ruling (1) 2026-12-02, from
    /// float-min-value-off-domain, a mislabel).
    #[test]
    fn division_at_two_formats_reads_float_arith_mixed_formats() {
        use crate::open_point::{
            IEEE_ENCODING, NEAREST_EVEN, ParameterReading, SIGNED_LIMITS, WRITTEN_SIGN,
        };
        assert_mixed_formats_at_two_formats_only(
            "FLOAT.div",
            ["1.0f", "2.0"],
            &[
                ParameterReading::of(OpenPoint::FLOAT_INEXACT_ARITHMETIC_ROUNDING, NEAREST_EVEN),
                ParameterReading::of(OpenPoint::FLOAT_THIN_FORMAT_FINITE_DATA, IEEE_ENCODING),
            ],
            ["1.0f", "2.0f"],
        );
        assert_mixed_formats_at_two_formats_only(
            "FLOAT.div",
            ["1.0p24x8", "0.0"],
            &[
                ParameterReading::of(OpenPoint::FLOAT_ZERO_DIVISOR, SIGNED_LIMITS),
                ParameterReading::of(OpenPoint::FLOAT_ZERO_LITERAL_SIGN, WRITTEN_SIGN),
            ],
            ["1.0", "2.0"],
        );
    }

    /// kk:t145-float-arith-two-formats names `%Float`: `1.0f %Float 2.0` is the point, read
    /// before any of kk:t809-float-rem-special-operands' (a zero divisor of the other format
    /// included; moved from an application left unevaluated with no reading); `5.5 %Float 2.0`
    /// reads none of it. Re-pinned (cause: a8's ruling 2026-12-01, the one-format answer read at
    /// two formats): `1.0 %Float 0.0f` reads t809's zero-divisor `zero-divisor-nan` too, a NaN
    /// at either zero, so no zero sign; `1.0f %Float 2.0`, a nonzero remainder, 1, a datum of
    /// every format holding 1 and 2, which kk:t536-float-rem-non-tie states at each, reads the
    /// format's row alone (unchanged by a8's corrected ruling 2026-12-02, the predicate of
    /// [`at_every_format_holding`]).
    #[test]
    fn remainder_at_two_formats_reads_float_arith_mixed_formats() {
        use crate::open_point::{ParameterReading, ZERO_DIVISOR_NAN};
        assert_mixed_formats_at_two_formats_only("FLOAT.rem", ["1.0f", "2.0"], &[], ["5.5", "2.0"]);
        assert_mixed_formats_at_two_formats_only(
            "FLOAT.rem",
            ["1.0", "0.0f"],
            &[ParameterReading::of(
                OpenPoint::FLOAT_REM_ZERO_DIVISOR,
                ZERO_DIVISOR_NAN,
            )],
            ["5.5", "2.0"],
        );
    }

    /// kk:t145-float-arith-two-formats names `^Float`: `1.0f ^Float 2.0` is the point (moved from
    /// an application the dispatch declined by name); at one format `2.0 ^Float 2.0` reads
    /// nothing of it. Re-pinned (cause: kk:t535-float-pow-exact settled): `2.0 ^Float 2.0` is
    /// `4.0`, no longer declined.
    /// The least formats holding a value are several where subnormals couple precision and
    /// exponent width ([`least_formats_holding`]): 1 is a normal datum of p1x2 and a subnormal
    /// one of p2x1 (one exponent bit leaves only the subnormal code), and a datum of neither p1x1
    /// (kk:t525-float-bounds-no-positive-datum (3): its finite data are its zeros); 2 is a datum
    /// of p1x2 and not of p2x1, 0.5 of p2x2 and not of p1x2. Restricted to fields at least 2, the
    /// least format holding 1 and 2 is p2x2. [`Dyadic::datum_of`] agrees with the backend's one
    /// rounding (`round_to_format` keeps exactly the data) at every format p2x2 to p5x4 and every
    /// dyadic with an odd significand below 32 and a quantum from -12 to 12.
    #[test]
    fn least_formats_holding_a_value_are_its_minimal_formats() {
        use num_bigint::BigUint;
        let dyadic = |significand: u32, quantum: i64| Dyadic {
            significand: BigUint::from(significand),
            quantum: BigInt::from(quantum),
        };
        let fields = |formats: Vec<(BigInt, u64)>| -> Vec<(i64, u64)> {
            formats
                .into_iter()
                .map(|(precision, exponent_bits)| (precision.to_i64().unwrap(), exponent_bits))
                .collect()
        };
        let one = dyadic(1, 0);
        assert_eq!(
            fields(least_formats_holding(std::slice::from_ref(&one), 1)),
            [(2, 1), (1, 2)]
        );
        assert!(!one.datum_of(&BigInt::from(1), 1));
        let two = dyadic(1, 1);
        assert!(two.datum_of(&BigInt::from(1), 2));
        assert!(!two.datum_of(&BigInt::from(2), 1));
        let half = dyadic(1, -1);
        assert!(half.datum_of(&BigInt::from(2), 2));
        assert!(!half.datum_of(&BigInt::from(1), 2));
        assert_eq!(fields(least_formats_holding(&[one, two], 2)), [(2, 2)]);
        assert_eq!(fields(least_formats_holding(&[], 1)), [(1, 1)]);
        for precision in 2..=5_u32 {
            for exponent_bits in 2..=4_u32 {
                let format = FloatFormat::of(precision, exponent_bits);
                for significand in (1..32_u32).step_by(2) {
                    for quantum in -12..=12_i64 {
                        let value = dyadic(significand, quantum);
                        let (numerator, denominator) = if quantum >= 0 {
                            (BigUint::from(significand) << quantum, BigUint::from(1_u8))
                        } else {
                            (BigUint::from(significand), BigUint::from(1_u8) << -quantum)
                        };
                        let kept = match round_to_format(
                            false,
                            numerator.clone(),
                            denominator.clone(),
                            &format,
                        ) {
                            Ok(Rounding::Value(rounded)) => {
                                rounded.ratio().is_some_and(|(_, held, over)| {
                                    held * &denominator == &numerator * over
                                })
                            }
                            _ => false,
                        };
                        assert_eq!(
                            value.datum_of(&BigInt::from(precision), u64::from(exponent_bits)),
                            kept,
                            "{significand} * 2^{quantum} at {format}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn power_at_two_formats_reads_float_arith_mixed_formats() {
        assert_mixed_formats_at_two_formats_only("FLOAT.pow", ["1.0f", "2.0"], &[], ["2.0", "2.0"]);
        assert_eq!(
            evaluate("FLOAT.pow", &[float("2.0"), float("2.0")]),
            Ok(datum("4.0"))
        );
    }

    /// kk:t837-float-arith-nan-operand: `+Float`, `-Float`, `*Float` and `/Float` with a NaN
    /// operand, two operands of one format, whatever the other operand (the entry's (5)), in
    /// binary64, binary32 and a format held exactly (p20x4), are the point
    /// float-arith-nan-operand. A default-mode run takes the registry's default
    /// `nan-propagates`, records it and gives a NaN of the format whose datum it does not name
    /// ([`assert_unnamed_nan`]), reading no zero's sign; a strict run stops there; work in no
    /// scope withholds. Before, the NaN was computed with no reading in every mode (a silent
    /// pick), and then, with the reading, as the canonical NaN token (a pick of the datum, which
    /// the reading does not make: a8's ruling on NaN data, 2026-12-01).
    #[test]
    fn arithmetic_at_a_nan_operand_reads_float_arith_nan_operand() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{NAN_PROPAGATES, ParameterReading, ReadingMode, chosen_reading};
        let point = OpenPoint::FLOAT_ARITH_NAN_OPERAND;
        assert_eq!(chosen_reading(point, false), Some(NAN_PROPAGATES));
        for hook in ["FLOAT.add", "FLOAT.sub", "FLOAT.mul", "FLOAT.div"] {
            let mut cases = vec![
                ("NaN", "1.0", "NaN"),
                ("1.0", "NaN", "NaN"),
                ("NaN", "NaN", "NaN"),
                ("Infinity", "NaN", "NaN"),
                ("NaN", "-Infinity", "NaN"),
                ("-0.0", "NaN", "NaN"),
                ("NaNf", "1.0f", "NaNf"),
                ("2.5f", "NaNf", "NaNf"),
                ("NaNp20x4", "1.0p20x4", "NaNp20x4"),
                ("1.0p20x4", "NaNp20x4", "NaNp20x4"),
            ];
            // A zero divisor is t143's point zero-divisor (below); a zero beside a NaN elsewhere
            // is this point's.
            if hook != "FLOAT.div" {
                cases.extend([("NaN", "0.0", "NaN"), ("NaNf", "-0.0f", "NaNf")]);
            }
            for (left, right, nan) in cases {
                let arguments = [float(left), float(right)];
                let evaluation = || evaluate(hook, &arguments);
                let (result, readings) = in_mode(ReadingMode::Default, evaluation)
                    .unwrap_or_else(|stop| panic!("{hook}({left}, {right}) stopped at {stop}"));
                assert_unnamed_nan(&result, nan, &format!("{hook}({left}, {right})"));
                assert_eq!(
                    readings,
                    [ParameterReading::of(point, NAN_PROPAGATES)],
                    "{hook}({left}, {right}) default"
                );
                assert_eq!(
                    in_mode(ReadingMode::Strict, evaluation),
                    Err(point),
                    "{hook}({left}, {right}) strict"
                );
                let result = evaluation().expect("work in no scope");
                assert!(
                    matches!(
                        result,
                        BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified { .. })
                    ),
                    "{hook}({left}, {right}) in no scope: {result:?}"
                );
            }
        }
    }

    /// What `nan-propagates` of kk:t837-float-arith-nan-operand gives at a NaN operand of one
    /// format: a NaN of the format whose datum the reading does not name ("Which NaN datum is
    /// not said"), left unevaluated, defined at defined arguments and naming the point; never
    /// `nan`, the format's canonical NaN token, which names one datum.
    fn assert_unnamed_nan(result: &BuiltinResult, nan: &str, label: &str) {
        assert_ne!(result, &datum(nan), "{label}");
        assert!(
            matches!(
                            result,
                            BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                                defined_at_defined_arguments: true,
            at_a_silence: false,
                                point: Some(found),
                                ..
                            }) if *found == OpenPoint::FLOAT_ARITH_NAN_OPERAND
                        ),
            "{label}: {result:?}"
        );
    }

    /// The contrasts of `arithmetic_at_a_nan_operand_reads_float_arith_nan_operand`, each
    /// differing from a case there in the cause alone. No NaN operand: `1.0 +Float 2.0` is
    /// computed, and `Infinity -Float Infinity`, a NaN result of no NaN operand (the entry's
    /// (6) leaves infinite operands unruled), reads no part of the point. A hook the entry does
    /// not name: `maxFloat(NaN, 1.0)` reads no part of it. A zero divisor: `NaN /Float 0.0` and
    /// `NaN /Float -0.0` stay kk:t143-float-special-operands's point zero-divisor (the entry's
    /// (5)), whose case picks `nan-and-negative-zero`, a NaN, while `NaN /Float 2.0` is this
    /// point's.
    #[test]
    fn arithmetic_without_a_nan_operand_or_at_a_zero_divisor_reads_no_nan_operand_point() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{NAN_AND_NEGATIVE_ZERO, ParameterReading, ReadingMode};
        let point = OpenPoint::FLOAT_ARITH_NAN_OPERAND;
        let reads_no_part = |hook: &str, left: &str, right: &str| {
            let arguments = [float(left), float(right)];
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                match in_mode(mode, || evaluate(hook, &arguments)) {
                    Ok((_, readings)) => assert!(
                        readings
                            .iter()
                            .all(|reading| reading.parameter != point.parameter_name()),
                        "{hook}({left}, {right}) {mode:?}: {readings:?}"
                    ),
                    Err(stopped) => assert_ne!(stopped, point, "{hook}({left}, {right}) {mode:?}"),
                }
            }
        };
        assert_eq!(
            in_mode(ReadingMode::Strict, || evaluate(
                "FLOAT.add",
                &[float("1.0"), float("2.0")]
            )),
            Ok((datum("3.0"), Vec::new()))
        );
        // No NaN operand: kk:t849-float-arith-infinite-operand's point indeterminate, not this
        // row (moved: a silence, withheld, before FLOATINF; the token `NaN` before that).
        reads_no_part("FLOAT.sub", "Infinity", "Infinity");
        reads_no_part("FLOAT.max", "NaN", "1.0");
        reads_no_part("FLOAT.min", "1.0", "NaN");
        let zero_divisor = OpenPoint::FLOAT_ZERO_DIVISOR;
        for divisor in ["0.0", "-0.0"] {
            let arguments = [float("NaN"), float(divisor)];
            let evaluation = || evaluate("FLOAT.div", &arguments);
            // A NaN no datum of which the reading names: the quotient stays (moved: was `NaN`).
            let result = in_mode(ReadingMode::Default, evaluation);
            assert!(
                matches!(
                    &result,
                    Ok((
                        BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                            point: Some(at),
                            ..
                        }),
                        readings,
                    )) if *at == zero_divisor
                        && *readings
                            == vec![ParameterReading::of(zero_divisor, NAN_AND_NEGATIVE_ZERO)]
                ),
                "NaN / {divisor} default: {result:?}"
            );
            assert_eq!(
                in_mode(ReadingMode::Strict, evaluation),
                Err(zero_divisor),
                "NaN / {divisor} strict"
            );
        }
        assert_eq!(
            in_mode(ReadingMode::Strict, || evaluate(
                "FLOAT.div",
                &[float("NaN"), float("2.0")]
            )),
            Err(point)
        );
    }

    /// `^Float` with a NaN operand, two operands of one format, is the point
    /// float-arith-nan-operand (kk:t837-float-arith-nan-operand names `^Float`): a default-mode
    /// run takes `nan-propagates`, records it and gives a NaN of the format whose datum it does
    /// not name ([`assert_unnamed_nan`]), at the unit pairs
    /// `NaN ^Float 0.0`, `NaN ^Float -0.0` and `1.0 ^Float NaN` too (the row's reason: the
    /// default holds there); a strict run stops there; work in no scope withholds. Before, the
    /// application was left `NotImplemented`, a refusal no registry row names. Contrasts, each
    /// differing in the NaN alone: `2.0 ^Float 3.0` is still t535's `8.0`, reading nothing, and
    /// `Infinity ^Float 2.0` and `2.0 ^Float 0.0` are still not evaluated. The value
    /// `unit-power-one` would give at a unit pair is 1.0 of the format, and only there.
    #[test]
    fn power_at_a_nan_operand_reads_float_arith_nan_operand() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{NAN_PROPAGATES, ParameterReading, ReadingMode};
        let point = OpenPoint::FLOAT_ARITH_NAN_OPERAND;
        for (base, exponent, nan) in [
            ("NaN", "1.0", "NaN"),
            ("1.0", "NaN", "NaN"),
            ("NaN", "NaN", "NaN"),
            ("NaN", "0.0", "NaN"),
            ("NaN", "-0.0", "NaN"),
            ("-1.0", "NaN", "NaN"),
            ("Infinity", "NaN", "NaN"),
            ("NaNf", "2.0f", "NaNf"),
            ("1.0f", "NaNf", "NaNf"),
            ("NaNp20x4", "0.0p20x4", "NaNp20x4"),
        ] {
            let arguments = [float(base), float(exponent)];
            let evaluation = || evaluate("FLOAT.pow", &arguments);
            let (result, readings) = in_mode(ReadingMode::Default, evaluation)
                .unwrap_or_else(|stop| panic!("{base} ^Float {exponent} stopped at {stop}"));
            assert_unnamed_nan(&result, nan, &format!("{base} ^Float {exponent}"));
            assert_eq!(
                readings,
                [ParameterReading::of(point, NAN_PROPAGATES)],
                "{base} ^Float {exponent} default"
            );
            assert_eq!(
                in_mode(ReadingMode::Strict, evaluation),
                Err(point),
                "{base} ^Float {exponent} strict"
            );
            let result = evaluation().expect("work in no scope");
            assert!(
                matches!(
                    result,
                    BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified { .. })
                ),
                "{base} ^Float {exponent} in no scope: {result:?}"
            );
        }
        assert_eq!(
            in_mode(ReadingMode::Strict, || evaluate(
                "FLOAT.pow",
                &[float("2.0"), float("3.0")]
            )),
            Ok((datum("8.0"), Vec::new()))
        );
        // No NaN operand: a silence, withheld, not this row (re-pinned, cause: KCore's ruling
        // 2026-12-04; before, t468's `rest`).
        for (base, exponent) in [("Infinity", "2.0"), ("2.0", "0.0")] {
            assert_withheld_at_a_silence_at("FLOAT.pow", &[base, exponent]);
        }
        let value = |text: &str| {
            read_float("FLOAT.pow", &float(text))
                .expect("a Float")
                .expect("a Float value")
                .exact()
                .expect("read exactly")
        };
        for (base, exponent) in [
            ("NaN", "0.0"),
            ("NaN", "-0.0"),
            ("1.0", "NaN"),
            ("NaNf", "0.0f"),
        ] {
            let one = unit_pair_power(&value(base), &value(exponent));
            assert!(
                one.as_ref()
                    .is_some_and(|one| one.same_value(&value("1.0"))),
                "{base} ^Float {exponent}: {one:?}"
            );
        }
        for (base, exponent) in [
            ("NaN", "1.0"),
            ("-1.0", "NaN"),
            ("NaN", "NaN"),
            ("2.0", "NaN"),
        ] {
            assert_eq!(
                unit_pair_power(&value(base), &value(exponent)),
                None,
                "{base} ^Float {exponent}"
            );
        }
    }

    /// A NaN operand at two formats: float-arith-mixed-formats decides only the result's format,
    /// so the answer is the one-format answer at those operands with its format unnamed (a8's
    /// ruling, 2026-12-01). `+Float`, `-Float`, `*Float`, `/Float` and `^Float` read
    /// float-arith-mixed-formats and then float-arith-nan-operand: a default-mode run records
    /// `some-value` and `nan-propagates` and leaves the application unevaluated, a NaN of a format
    /// no text names, defined at defined arguments; a strict run stops at
    /// float-arith-mixed-formats, whose question comes first (kk:t837-float-arith-nan-operand
    /// (5); a8's ruling, 2026-12-01; before, it stopped at float-arith-nan-operand); work in no
    /// scope withholds; a strict run granted `some-value` stops at float-arith-nan-operand, the
    /// row it was not granted (before, the stop named float-arith-mixed-formats, which it had
    /// taken). Contrasts: `Infinityf +Float 2.0`, no NaN, reads float-arith-mixed-formats and
    /// kk:t849-float-arith-infinite-operand's float-arith-infinite-operand beside its premise
    /// float-infinity-token-order (re-pinned, FLOATINF: it read float-arith-mixed-formats alone,
    /// the infinity's value resting on no row; re-pinned before from `1.0f +Float 2.0`, which reads float-inexact-arithmetic-rounding and
    /// kk:t525-float-bounds-no-positive-datum (3)'s float-thin-format-finite-data too, its 3 no
    /// datum of p1x2, which holds 1 and 2: a8's corrected ruling 2026-12-02,
    /// [`exact_result_at_every_format`]);
    /// `NaN /Float 0.0f`, a zero divisor, is no point of kk:t837-float-arith-nan-operand but
    /// kk:t143-float-special-operands's zero-divisor, whose case picks `nan-and-negative-zero`, a
    /// NaN at either zero, so no zero sign is read; `NaN %Float 1.0f` is
    /// kk:t809-float-rem-special-operands's nan-operand. Re-pinned (cause: a8's ruling
    /// 2026-12-01, every row that decides the one-format answer is read at two formats): both
    /// read float-arith-mixed-formats alone before.
    #[test]
    fn nan_operand_at_two_formats_reads_both_rows() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{
            ENDS, INFINITY_LIMIT, NAN_AND_NEGATIVE_ZERO, NAN_OPERAND_NAN, NAN_PROPAGATES,
            NamedReadings, ParameterReading, ReadingMode, ReadingScope, SOME_VALUE,
        };
        let point = OpenPoint::FLOAT_ARITH_NAN_OPERAND;
        let format_point = OpenPoint::FLOAT_ARITH_MIXED_FORMATS;
        let unnamed = |result: &BuiltinResult| {
            matches!(
                            result,
                            BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                                point: Some(found),
                                defined_at_defined_arguments: true,
            at_a_silence: false,
                                ..
                            }) if *found == format_point
                        )
        };
        let mut both = vec![
            ParameterReading::of(point, NAN_PROPAGATES),
            ParameterReading::of(format_point, SOME_VALUE),
        ];
        both.sort();
        for hook in NAN_OPERAND_HOOKS {
            for (left, right) in [
                ("NaNf", "1.0"),
                ("1.0", "NaNf"),
                ("NaN", "2.0f"),
                ("NaNf", "Infinity"),
                ("NaN", "NaNf"),
                ("NaNp20x4", "1.0"),
            ] {
                let arguments = [float(left), float(right)];
                let evaluation = || evaluate(hook, &arguments);
                let (result, mut readings) = in_mode(ReadingMode::Default, evaluation)
                    .unwrap_or_else(|stop| panic!("{hook}({left}, {right}) stopped at {stop}"));
                readings.sort();
                assert!(unnamed(&result), "{hook}({left}, {right}): {result:?}");
                assert_eq!(readings, both, "{hook}({left}, {right})");
                assert_eq!(
                    in_mode(ReadingMode::Strict, evaluation).err(),
                    Some(format_point),
                    "{hook}({left}, {right}) strict"
                );
                let result = evaluation().expect("work in no scope");
                assert!(
                    matches!(
                        result,
                        BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified { .. })
                    ),
                    "{hook}({left}, {right}) in no scope: {result:?}"
                );
            }
        }
        let granted =
            NamedReadings::from_ids(&["kk:t145-float-arith-two-formats#some-value"]).unwrap();
        for (left, right) in [("NaNf", "1.0"), ("1.0", "NaNf")] {
            let arguments = [float(left), float(right)];
            let run = ReadingScope::enter_named(ReadingMode::Strict, granted.clone());
            assert_eq!(
                in_mode(ReadingMode::Strict, || evaluate("FLOAT.add", &arguments)).err(),
                Some(point),
                "+Float({left}, {right}) granted some-value"
            );
            drop(run);
        }
        let format = ParameterReading::of(format_point, SOME_VALUE);
        for (hook, left, right, mut expected) in [
            (
                "FLOAT.add",
                "Infinityf",
                "2.0",
                vec![
                    format,
                    ParameterReading::of(OpenPoint::FLOAT_INFINITY_TOKEN_ORDER, ENDS),
                    ParameterReading::of(OpenPoint::FLOAT_ARITH_INFINITE_OPERAND, INFINITY_LIMIT),
                ],
            ),
            (
                "FLOAT.div",
                "NaN",
                "0.0f",
                vec![
                    format,
                    ParameterReading::of(OpenPoint::FLOAT_ZERO_DIVISOR, NAN_AND_NEGATIVE_ZERO),
                ],
            ),
            (
                "FLOAT.rem",
                "NaN",
                "1.0f",
                vec![
                    format,
                    ParameterReading::of(OpenPoint::FLOAT_REM_NAN_OPERAND, NAN_OPERAND_NAN),
                ],
            ),
        ] {
            let arguments = [float(left), float(right)];
            let (result, mut readings) =
                in_mode(ReadingMode::Default, || evaluate(hook, &arguments))
                    .unwrap_or_else(|stop| panic!("{hook}({left}, {right}) stopped at {stop}"));
            readings.sort();
            expected.sort();
            assert_eq!(readings, expected, "{hook}({left}, {right})");
            assert!(unnamed(&result), "{hook}({left}, {right}): {result:?}");
        }
    }

    /// kk:t535-float-pow-exact's points: the left operand is the base, and where the real power
    /// of two positive operands of one format is the value of a datum of that format, that datum
    /// is the application's value. Each point in binary64 and in binary32, both operand orders
    /// written, so the base is told from the exponent (`2.0 ^Float 3.0` is 8, `3.0 ^Float 2.0`
    /// 9), and in a format the backend reads exactly but does not round in (p113x15). Reading no
    /// open point.
    #[test]
    fn power_at_t535s_points_is_the_exact_datum() {
        let points = [
            ("2.0", "2.0", "4.0"),
            ("3.0", "3.0", "27.0"),
            ("2.0", "4.0", "16.0"),
            ("4.0", "2.0", "16.0"),
            ("2.0", "3.0", "8.0"),
            ("3.0", "2.0", "9.0"),
        ];
        for suffix in ["", "f", "p113x15"] {
            for (base, exponent, power) in points {
                let (base, exponent, power) = (
                    format!("{base}{suffix}"),
                    format!("{exponent}{suffix}"),
                    format!("{power}{suffix}"),
                );
                assert_eq!(
                    evaluate("FLOAT.pow", &[float(&base), float(&exponent)]),
                    Ok(datum(&power)),
                    "{base} ^Float {exponent}"
                );
                assert_reads_no_mixed_formats("FLOAT.pow", &base, &exponent);
            }
        }
    }

    /// t535's statement beyond its listed points, each a positive base and exponent whose real
    /// power is a datum's value: an exponent that is no integer where the base has the exact
    /// root (`4.0 ^Float 0.5` is 2, `0.25 ^Float 0.5` is 0.5, `9.0 ^Float 1.5` is 27, `16.0
    /// ^Float 0.25` is 2), a base of 1 at any exponent, powers reaching the format's least
    /// subnormal and its largest power of two, a power of 53 significant bits (3^33), and a base
    /// that is no integer.
    #[test]
    fn power_is_exact_wherever_the_real_power_is_a_datum() {
        for (base, exponent, power) in [
            ("4.0", "0.5", "2.0"),
            ("0.25", "0.5", "0.5"),
            ("9.0", "1.5", "27.0"),
            ("16.0", "0.25", "2.0"),
            ("9.0f", "0.5f", "3.0f"),
            ("1.0", "1.0e300", "1.0"),
            ("1.0", "0.1", "1.0"),
            ("0.5", "1074.0", "4.9406564584124654e-324"),
            ("2.0", "1023.0", "8.98846567431158e307"),
            ("0.5f", "149.0f", "1.0e-45f"),
            ("3.0", "33.0", "5559060566555523.0"),
            ("1.5", "2.0", "2.25"),
        ] {
            assert_eq!(
                evaluate("FLOAT.pow", &[float(base), float(exponent)]),
                Ok(datum(power)),
                "{base} ^Float {exponent}"
            );
        }
    }

    /// kk:t826-float-pow-negative-base's points: at a negative base and an exponent whose value
    /// is a positive integer, the power is the product of that many factors of the base, and
    /// where it is a datum's value that datum is the application's value, negative at an odd
    /// exponent (`-2.0 ^Float 3.0` is `-8.0`, the final `c(-8.0p53x11)` of control c1565) and
    /// positive at an even one; in binary64, binary32 and p113x15, reading no open point. The
    /// contrast pins the cause of t826's open case: `-4.0 ^Float 0.5` is left unevaluated while
    /// `-4.0 ^Float 2.0` is `16.0` and `4.0 ^Float 0.5` is `2.0`, so only the negative base at an
    /// exponent that is no integer is declined, not the base or the exponent alone.
    #[test]
    fn power_at_a_negative_base_and_integer_exponent_is_the_exact_datum() {
        let points = [
            ("-2.0", "3.0", "-8.0"),
            ("-2.0", "2.0", "4.0"),
            ("-3.0", "3.0", "-27.0"),
            ("-0.5", "3.0", "-0.125"),
            ("-1.0", "1.0e300", "1.0"),
            ("-1.5", "1.0", "-1.5"),
        ];
        for suffix in ["", "f", "p113x15"] {
            for (base, exponent, power) in points {
                if suffix == "f" && exponent == "1.0e300" {
                    continue;
                }
                let (base, exponent, power) = (
                    format!("{base}{suffix}"),
                    format!("{exponent}{suffix}"),
                    format!("{power}{suffix}"),
                );
                assert_eq!(
                    evaluate("FLOAT.pow", &[float(&base), float(&exponent)]),
                    Ok(datum(&power)),
                    "{base} ^Float {exponent}"
                );
                assert_reads_no_mixed_formats("FLOAT.pow", &base, &exponent);
            }
        }
        for (base, exponent, power) in [("-4.0", "2.0", "16.0"), ("4.0", "0.5", "2.0")] {
            assert_eq!(
                evaluate("FLOAT.pow", &[float(base), float(exponent)]),
                Ok(datum(power)),
                "{base} ^Float {exponent}"
            );
        }
        // A negative base at an exponent no integer: unruled (t826 (5)), a silence, withheld
        // (re-pinned, cause: KCore's ruling 2026-12-04; before, t468's `rest`).
        assert_withheld_at_a_silence_at("FLOAT.pow", &["-4.0", "0.5"]);
    }

    /// The silences of `^Float` no entry gives a reading at (kk:t535-float-pow-exact (5),
    /// kk:t826-float-pow-negative-base (5), kk:t845-float-pow-inexact (7)): a zero or negative
    /// exponent, a zero base, a negative base at an exponent that is no integer, an infinite
    /// operand. The hook is described, so each is withheld, nothing read or recorded, no stop
    /// ([`assert_withheld_at_a_silence_at`]). Re-pinned (cause: KCore's ruling 2026-12-04):
    /// before, kk:t468-rand-uuid-results's `rest`, recorded, and a strict stop. The contrast, an
    /// inexact power, is a described point with a row
    /// (`power_where_t535_states_nothing_takes_the_declaration_reading`).
    #[test]
    fn power_at_a_silence_is_withheld() {
        for (base, exponent) in [
            ("0.0", "2.0"),
            ("-0.0", "2.0"),
            ("2.0", "0.0"),
            ("2.0", "-0.0"),
            ("-2.0", "0.0"),
            ("2.0", "-1.0"),
            ("-2.0", "-1.0"),
            ("-8.0", "0.5"),
            ("-4.0", "0.5"),
            ("Infinity", "2.0"),
            ("-Infinity", "3.0"),
            ("2.0", "Infinity"),
        ] {
            assert_withheld_at_a_silence_at("FLOAT.pow", &[base, exponent]);
        }
    }

    /// Every case kk:t535-float-pow-exact and kk:t826-float-pow-negative-base leave open (their
    /// reasons (5)), which no other sentence and no decided row states a value at: only the
    /// declaration, function and not total, constrains the application, so it takes the
    /// declaration's reading ([`assert_takes_the_declaration_reading`]). Moved (cause: a8's
    /// ruling, 2026-12-02): the backend answered `NotImplemented` there, reading nothing. A zero
    /// operand, a negative exponent (at either sign of base), a negative base at an exponent that
    /// is no
    /// integer, an infinite operand; a power that is the value of no datum, at either sign
    /// of base: irrational (`2.0 ^Float 0.5`, `8.0 ^Float 0.25`),
    /// of more significant bits than the format holds (3^34 needs 54, `1.5 ^Float 100.0`), beyond
    /// the largest finite value (`2.0 ^Float 1024.0`, `2.0 ^Float 1.0e300`) or below the least
    /// subnormal (`0.5 ^Float 1075.0`). A rounded power names a datum at every one of these; the
    /// text names none. A NaN operand is no longer among them: it is row float-arith-nan-operand's
    /// (`power_at_a_nan_operand_reads_float_arith_nan_operand`). Contrasts differing in the
    /// cause alone: `2.0 ^Float 3.0`, a datum t535 names, is that value, reading nothing; and
    /// `2.0p53x40 ^Float 2000000.0p53x40`, 2^2000000, whose being a datum of the wide format the
    /// backend's arithmetic does not decide, stays the unsupported hook reading nothing, where
    /// binary64's `2.0 ^Float 2000000.0`, beyond binary64's range, is unruled (listed above).
    #[test]
    fn power_where_t535_states_nothing_takes_the_declaration_reading() {
        for (base, exponent) in [
            ("-3.0", "34.0"),
            ("-2.0", "1024.0"),
            ("2.0", "0.5"),
            ("8.0", "0.25"),
            ("3.0", "34.0"),
            ("1.5", "100.0"),
            ("2.0", "1024.0"),
            ("2.0", "1.0e300"),
            ("0.5", "1075.0"),
            ("2.0f", "128.0f"),
            ("3.0f", "16.0f"),
            ("2.0p113x15", "0.5p113x15"),
            ("2.0", "2000000.0"),
        ] {
            assert_takes_the_declaration_reading("FLOAT.pow", base, exponent);
        }
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::ReadingMode;
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            assert_eq!(
                in_mode(mode, || evaluate(
                    "FLOAT.pow",
                    &[float("2.0"), float("3.0")]
                )),
                Ok((datum("8.0"), vec![])),
                "{mode:?}"
            );
            assert_eq!(
                in_mode(mode, || evaluate(
                    "FLOAT.pow",
                    &[float("2.0p53x40"), float("2000000.0p53x40")]
                )),
                Ok((
                    BuiltinResult::Unsupported(UnsupportedHookReason::NotImplemented),
                    vec![]
                )),
                "{mode:?}"
            );
        }
    }

    /// `hook` at `left` and `right`, two operands of one format where no sentence and no decided
    /// row states a value, takes the declaration's reading (`super::super::declaration_reading`):
    /// the symbol, function and not total, is kk:t468-rand-uuid-results's point, decided `rest`,
    /// so a default-mode run records `rest` alone and leaves the application unevaluated with its
    /// definedness unknown, at that point; a strict run stops there.
    fn assert_takes_the_declaration_reading(hook: &str, left: &str, right: &str) {
        assert_takes_the_declaration_reading_at(hook, &[left, right]);
    }

    /// [`assert_takes_the_declaration_reading`] at the operands `operands`, of any number.
    fn assert_takes_the_declaration_reading_at(hook: &str, operands: &[&str]) {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{ParameterReading, REST, ReadingMode};
        let point = OpenPoint::RANDOM_AND_UUID_RESULTS;
        let arguments: Vec<Term> = operands.iter().map(|operand| float(operand)).collect();
        let evaluation = || evaluate(hook, &arguments);
        let (result, readings) = in_mode(ReadingMode::Default, evaluation)
            .unwrap_or_else(|stop| panic!("{hook}{operands:?} stopped at {stop}"));
        assert_eq!(
            readings,
            [ParameterReading::of(point, REST)],
            "{hook}{operands:?}"
        );
        assert!(
            matches!(
                            result,
                            BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                                defined_at_defined_arguments: false,
            at_a_silence: false,
                                point: Some(found),
                                ..
                            }) if found == point
                        ),
            "{hook}{operands:?}: {result:?}"
        );
        assert_eq!(
            in_mode(ReadingMode::Strict, evaluation).err(),
            Some(point),
            "{hook}{operands:?} strict"
        );
    }

    /// `hook` at `operands`, a described hook at a silence of its sentence that no entry gives a
    /// reading at, is withheld ([`super::super::withheld_at_a_silence`]; KCore's ruling
    /// 2026-12-04): no row is read or recorded in a default-mode run, a strict run does not stop,
    /// and the application is left as written with its definedness unknown (the symbols are not
    /// `total`) and no point named. The contrast, a declaration that is `total`, makes it
    /// defined (`a_silence_asks_no_existence_basis`).
    fn assert_withheld_at_a_silence_at(hook: &str, operands: &[&str]) {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::ReadingMode;
        let arguments: Vec<Term> = operands.iter().map(|operand| float(operand)).collect();
        let evaluation = || evaluate(hook, &arguments);
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let (result, readings) = in_mode(mode, evaluation)
                .unwrap_or_else(|stop| panic!("{hook}{operands:?} stopped at {stop}"));
            assert!(readings.is_empty(), "{hook}{operands:?}: {readings:?}");
            assert!(
                matches!(
                    result,
                    BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                        defined: false,
                        defined_at_defined_arguments: false,
                        point: None,
                        ..
                    })
                ),
                "{hook}{operands:?}: {result:?}"
            );
        }
    }

    /// `^Float` reads its operands as the other binary hooks do: a symbolic operand is no
    /// application the builtin decides yet, and a third argument is an arity error, so the
    /// dispatch has an evaluator at the name (`evaluated::NOT_EVALUATED` does not list it).
    #[test]
    fn power_reads_its_operands_as_a_binary_hook() {
        let variable = Term::variable(crate::term::Variable::new(
            "X",
            Sort::builtin(BuiltinSort::Float),
        ));
        assert_eq!(
            evaluate("FLOAT.pow", &[float("2.0"), variable.clone()]),
            Ok(BuiltinResult::NotApplicable)
        );
        assert_eq!(
            evaluate("FLOAT.pow", &[variable, float("2.0")]),
            Ok(BuiltinResult::NotApplicable)
        );
        assert!(matches!(
            evaluate("FLOAT.pow", &[float("2.0"), float("2.0"), float("2.0")]),
            Err(crate::stop::Unwind::Fail(error))
                if matches!(*error, BuiltinError::WrongArity { .. })
        ));
    }

    /// kk:t145-float-arith-two-formats names `atan2Float`: `atan2Float(1.0f, 1.0)` is the point;
    /// `atan2Float(-1.0f, 1.0)`, a silence at one format (kk:t532-float-atan2 (6)), is not
    /// (below). Moved (cause: a8's ruling 2026-12-02, two formats give a value only where one format has
    /// one): `atan2Float(1.0f, 1.0)` was the point under some-value, defined at defined
    /// arguments; its one-format value rests on t532's irrational-angle and argument-order, which
    /// krust reads at no row, so nothing is claimed there now
    /// (`power_and_arctangent_at_two_formats_keep_the_one_format_ruling`). At one format
    /// `atan2Float(1.0f, 1.0f)` reads no part of float-arith-mixed-formats.
    #[test]
    fn arctangent_at_two_formats_reads_float_arith_mixed_formats() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::ReadingMode;
        // Re-pinned (cause: KCore's answer 1c, 2026-12-04): `atan2Float(-1.0f, 1.0)`, a silence
        // at one format, is the same silence at two, the format's row not consumed, so a strict
        // evaluation does not stop; it stopped at float-arith-mixed-formats. The contrast,
        // differing in the one-format ruling alone: `atan2Float(1.0f, 1.0)`, two positive
        // operands, reads the format's row first, and a strict evaluation stops there.
        assert!(
            in_mode(ReadingMode::Strict, || evaluate(
                "FLOAT.atan2",
                &[float("-1.0f"), float("1.0")]
            ))
            .is_ok_and(|(_, readings)| readings.is_empty())
        );
        assert_eq!(
            in_mode(ReadingMode::Strict, || evaluate(
                "FLOAT.atan2",
                &[float("1.0f"), float("1.0")]
            ))
            .err(),
            Some(OpenPoint::FLOAT_ARITH_MIXED_FORMATS)
        );
        let (_, readings) = in_mode(ReadingMode::Default, || {
            evaluate("FLOAT.atan2", &[float("1.0f"), float("1.0f")])
        })
        .expect("a default-mode run takes the decided readings");
        assert!(
            readings.iter().all(|reading| reading.parameter
                != OpenPoint::FLOAT_ARITH_MIXED_FORMATS.parameter_name()),
            "{readings:?}"
        );
    }

    /// The text of the Float datum `result` is, `None` where it is no value.
    fn datum_text(result: &BuiltinResult) -> Option<String> {
        match result {
            BuiltinResult::Value(term) => float_text(term).map(str::to_owned),
            _ => None,
        }
    }

    /// `atan2Float` at two positive finite operands of one format is at kk:t532-float-atan2
    /// (3a)'s irrational angle, row float-atan2-irrational-rounding, decided `nearest-even`: the
    /// datum nearest the angle. A default-mode run records the reading, and
    /// atan2-argument-order's `ordinate-first` where the two values differ and so name two
    /// angles, and gives that datum, the first operand the ordinate; a strict run stops at the
    /// rounding row. Moved (cause: lane FLOATEVAL's correctly rounded evaluator, which computes
    /// the datum the reading states): `ValueUncomputed`. Hand-checkable: pi/4 at `(1.0, 1.0)` in
    /// binary64 and at `(3.0f, 3.0f)` in binary32 (0x3F490FDB, pi/4 lying 2.2e-8 below it and
    /// 3.8e-8 above its predecessor), arctan(1/2) at `(1.0, 2.0)` (arctan 2 under the other order),
    /// and pi/2 at `(1.0e300, 1.0e-300)`, whose angle is within 1e-600 of it.
    ///
    /// `atan2Float(1.0, 0.0)`, the positive zero the abscissa under ordinate-first, is the angle
    /// pi/2 (control c3937's value, 1.5707963267948965579989817342720925807952880859375), read
    /// with the order, the zero token's sign (float-zero-literal-sign, `written-sign`) and the
    /// rounding row; `atan2Float(1.0, 1.0e-400)`, a nonzero decimal naming the positive zero by
    /// its rounding, reads no sign row. Contrasts: `atan2Float(1.0, 1.0)`, pi/4 under both
    /// orders, reads no order; `atan2Float(0.0, 1.0)`, the zero the ordinate, a zero of 0 angle
    /// whose sign no sentence states, and `atan2Float(-0.0, 1.0)`, unruled
    /// (`arctangent_beside_a_zero_reads_the_order_and_the_zero_sign`); and
    /// `atan2Float(-1.0, 1.0)` is unruled, a silence, withheld
    /// (`arctangent_where_t532_rules_nothing_is_withheld`).
    #[test]
    fn arctangent_at_an_irrational_angle_reads_t532s_rows() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{
            NEAREST_EVEN, ORDINATE_FIRST, ParameterReading, ReadingMode, WRITTEN_SIGN,
        };
        let rounding = OpenPoint::FLOAT_ATAN2_IRRATIONAL_ROUNDING;
        let order = ParameterReading::of(OpenPoint::ATAN2_ARGUMENT_ORDER, ORDINATE_FIRST);
        let rounded = ParameterReading::of(rounding, NEAREST_EVEN);
        let sign = ParameterReading::of(OpenPoint::FLOAT_ZERO_LITERAL_SIGN, WRITTEN_SIGN);
        let p113 = |text: &str| read_float_value(text).unwrap().unwrap();
        let atan_two_at_p113 =
            transcendental::angle_correctly_rounded(&p113("2.0p113x15"), &p113("1.0p113x15"))
                .unwrap()
                .text();
        let half_pi = KFloat::Binary64(std::f64::consts::FRAC_PI_2).token();
        for (left, right, mut expected, datum) in [
            (
                "1.0",
                "1.0",
                vec![rounded],
                KFloat::Binary64(std::f64::consts::FRAC_PI_4).token(),
            ),
            (
                "3.0f",
                "3.0f",
                vec![rounded],
                KFloat::Binary32(f32::from_bits(0x3F49_0FDB)).token(),
            ),
            (
                "1.0",
                "2.0",
                vec![order, rounded],
                KFloat::Binary64(0.463_647_609_000_806_1).token(),
            ),
            ("1.0e300", "1.0e-300", vec![order, rounded], half_pi.clone()),
            (
                "2.0p113x15",
                "1.0p113x15",
                vec![order, rounded],
                atan_two_at_p113,
            ),
            ("1.0", "0.0", vec![order, sign, rounded], half_pi.clone()),
            ("1.0", "1.0e-400", vec![order, rounded], half_pi.clone()),
        ] {
            let arguments = [float(left), float(right)];
            let evaluation = || evaluate("FLOAT.atan2", &arguments);
            let (result, mut readings) = in_mode(ReadingMode::Default, evaluation)
                .unwrap_or_else(|stop| panic!("atan2Float({left}, {right}) stopped at {stop}"));
            readings.sort();
            expected.sort();
            assert_eq!(readings, expected, "atan2Float({left}, {right})");
            assert_eq!(
                datum_text(&result),
                Some(datum),
                "atan2Float({left}, {right}): {result:?}"
            );
            assert_eq!(
                in_mode(ReadingMode::Strict, evaluation).err(),
                Some(rounding),
                "atan2Float({left}, {right}) strict"
            );
        }
    }

    /// `atan2Float` at a zero beside a positive finite operand of one format
    /// (kk:t532-float-atan2 (4); a8's ruling FLOATROWS f1, 2026-12-02). Moved (cause: that
    /// ruling): `NotImplemented`, reading nothing. A default-mode run reads which zero the token
    /// names (float-zero-literal-sign, `written-sign`: t532 (6) rules no zero of negative sign)
    /// and which operand is the ordinate (atan2-argument-order, `ordinate-first`):
    /// `atan2Float(0.0, 1.0)` is the angle 0, a zero of binary64 whose sign no sentence states,
    /// left unevaluated, defined, no point of its own; `atan2Float(1.0, 0.0)` is pi/2, read at
    /// float-atan2-irrational-rounding too, the datum nearest pi/2 (moved by lane FLOATEVAL's
    /// evaluator: `ValueUncomputed`). The contrast where the zero's
    /// sign is written negative, `atan2Float(-0.0, 1.0)`, is unruled: a silence, withheld after
    /// the zero's sign is read, definedness unknown. A strict run stops at each.
    #[test]
    fn arctangent_beside_a_zero_reads_the_order_and_the_zero_sign() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{
            NEAREST_EVEN, ORDINATE_FIRST, ParameterReading, ReadingMode, WRITTEN_SIGN,
        };
        let of = ParameterReading::of;
        let sign = of(OpenPoint::FLOAT_ZERO_LITERAL_SIGN, WRITTEN_SIGN);
        let order = of(OpenPoint::ATAN2_ARGUMENT_ORDER, ORDINATE_FIRST);
        let rounding = OpenPoint::FLOAT_ATAN2_IRRATIONAL_ROUNDING;
        let rounded = of(rounding, NEAREST_EVEN);
        for (left, right, mut expected, halt) in [
            (
                "0.0",
                "1.0",
                vec![sign, order],
                OpenPoint::ATAN2_ARGUMENT_ORDER,
            ),
            (
                "0.0f",
                "2.5f",
                vec![sign, order],
                OpenPoint::ATAN2_ARGUMENT_ORDER,
            ),
            ("1.0", "0.0", vec![sign, order, rounded], rounding),
            // Re-pinned (cause: KCore's ruling 2026-12-04): a silence, withheld after the zero's
            // sign alone; t468's `rest` was read after it.
            (
                "-0.0",
                "1.0",
                vec![sign],
                OpenPoint::FLOAT_ZERO_LITERAL_SIGN,
            ),
        ] {
            let arguments = [float(left), float(right)];
            let evaluation = || evaluate("FLOAT.atan2", &arguments);
            let (result, mut readings) = in_mode(ReadingMode::Default, evaluation)
                .unwrap_or_else(|stop| panic!("atan2Float({left}, {right}) stopped at {stop}"));
            readings.sort();
            expected.sort();
            assert_eq!(readings, expected, "atan2Float({left}, {right})");
            let zero = left.starts_with('0');
            let unruled = left.starts_with('-');
            assert!(
                match &result {
                    BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                        defined,
                        defined_at_defined_arguments,
                        point,
                        ..
                    }) if zero => *defined && *defined_at_defined_arguments && point.is_none(),
                    BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                        defined: false,
                        ..
                    }) => unruled,
                    BuiltinResult::Value(term) => {
                        !zero
                            && !unruled
                            && float_text(term)
                                == Some(&*KFloat::Binary64(std::f64::consts::FRAC_PI_2).token())
                    }
                    _ => false,
                },
                "atan2Float({left}, {right}): {result:?}"
            );
            assert_eq!(
                in_mode(ReadingMode::Strict, evaluation).err(),
                Some(halt),
                "atan2Float({left}, {right}) strict"
            );
        }
    }

    /// A zero whose sign no sentence states stays the application and keeps the facts stated of
    /// it ([`SomeZero`]): `maxFloat(0.0, -0.0)` (kk:t814-float-max-min-zero (4)) and
    /// `atan2Float(0.0, 1.0)` under `ordinate-first`. Its value is 0, so a comparison with it is
    /// decided whichever zero it is (domains.md:1636-1638): `==Float 0.0` and `==Float -0.0`
    /// true, `<Float 1.0` true, `>Float -1.0` true, `==Float` the other such zero true, `<Float
    /// Infinity` true at float-infinity-token-order's `ends`; and `isNaN` of it is false. The
    /// min/max zero reads nothing, in both modes; the arctangent's reads its producer's rows, and
    /// a strict run stops. `signFloat` of it is unanswered, its sign unstated; the contrast that
    /// differs only in the sign being written, `signFloat(-0.0)`, is answered at
    /// float-zero-literal-sign. A term that is no such zero, `maxFloat(1.0, 0.0)` unevaluated, is
    /// compared by nothing here.
    #[test]
    fn a_zero_of_unstated_sign_is_compared_by_its_value_and_its_sign_stays_unread() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{
            ENDS, ORDINATE_FIRST, ParameterReading, ReadingMode, WRITTEN_SIGN,
        };
        let of = ParameterReading::of;
        let truth = |value: bool| BuiltinResult::Value(bool_term(value));
        let max = float_application("FLOAT.max", vec![float("0.0"), float("-0.0")]);
        let min = float_application("FLOAT.min", vec![float("-0.0f"), float("0.0f")]);
        let angle = float_application("FLOAT.atan2", vec![float("0.0"), float("1.0")]);
        let sign = of(OpenPoint::FLOAT_ZERO_LITERAL_SIGN, WRITTEN_SIGN);
        let order = of(OpenPoint::ATAN2_ARGUMENT_ORDER, ORDINATE_FIRST);
        let ends = of(OpenPoint::FLOAT_INFINITY_TOKEN_ORDER, ENDS);
        for (zero, mut rows) in [(&max, vec![]), (&min, vec![]), (&angle, vec![sign, order])] {
            rows.sort();
            for (hook, other, holds, extra) in [
                ("FLOAT.eq", float("0.0"), true, None),
                ("FLOAT.eq", float("-0.0"), true, None),
                ("FLOAT.eq", float("1.0"), false, None),
                ("FLOAT.lt", float("1.0"), true, None),
                ("FLOAT.gt", float("-1.0"), true, None),
                ("FLOAT.eq", max.clone(), true, None),
                ("FLOAT.lt", float("Infinity"), true, Some(ends)),
            ] {
                let arguments = [zero.clone(), other];
                let (result, mut readings) =
                    in_mode(ReadingMode::Default, || evaluate(hook, &arguments))
                        .unwrap_or_else(|stop| panic!("{hook}({zero:?}) stopped at {stop}"));
                readings.sort();
                let mut expected = rows.clone();
                expected.extend(extra);
                expected.sort();
                assert_eq!(result, truth(holds), "{hook}({zero:?})");
                assert_eq!(readings, expected, "{hook}({zero:?})");
            }
            let arguments = [zero.clone()];
            let (result, readings) =
                in_mode(ReadingMode::Default, || evaluate("FLOAT.isNaN", &arguments))
                    .unwrap_or_else(|stop| panic!("isNaN({zero:?}) stopped at {stop}"));
            assert_eq!(
                (result, readings),
                (truth(false), rows.clone()),
                "isNaN({zero:?})"
            );
            let strict = in_mode(ReadingMode::Strict, || {
                evaluate("FLOAT.eq", &[zero.clone(), float("0.0")])
            });
            if rows.is_empty() {
                assert_eq!(strict, Ok((truth(true), vec![])), "{zero:?} strict");
            } else {
                assert!(strict.is_err(), "{zero:?} strict: {strict:?}");
            }
            let unanswered = in_mode(ReadingMode::Default, || evaluate("FLOAT.sign", &arguments));
            assert!(
                !matches!(unanswered, Ok((BuiltinResult::Value(_), _))),
                "signFloat({zero:?}): {unanswered:?}"
            );
        }
        assert_eq!(
            in_mode(ReadingMode::Default, || evaluate(
                "FLOAT.sign",
                &[float("-0.0")]
            )),
            Ok((truth(true), vec![sign])),
            "signFloat(-0.0)"
        );
        let other = float_application("FLOAT.max", vec![float("1.0"), float("0.0")]);
        assert!(
            some_zero(&other).unwrap().is_none(),
            "maxFloat(1.0, 0.0) is a datum, no zero of unstated sign"
        );
    }

    /// `expFloat`, `sinFloat`, `cosFloat` and `atanFloat` at a finite nonzero operand are at
    /// kk:t725-float-exp-sin-cos-atan (4)'s point, row float-exp-sin-cos-atan-rounding, decided
    /// `nearest-even`: the datum nearest the irrational real value. A default-mode run records
    /// the reading and gives that datum; a strict run stops at the row. Moved (cause: lane
    /// FLOATEVAL's correctly rounded evaluator, which computes the datum the reading states):
    /// `ValueUncomputed`. Hand-checkable: e^1 in binary64 (0x4005BF0A8B145769), and at 1.0e-300
    /// e^x and cos x within 1e-300 of 1, sin x and arctan x within 1e-900 (relative 1e-600) of
    /// x, so 1.0, 1.0, 1.0e-300 and 1.0e-300. Past the evaluator's ceiling (`sinFloat` of
    /// 1.5e30000 at p53x18, whose reduction reads pi past `MAX_REDUCTION_BITS`), the row is still
    /// read and the value stays `ValueUncomputed`.
    ///
    /// Contrasts, each reading nothing in both modes: `expFloat` and `cosFloat` at a zero of a
    /// format whose fields are at least 2 are 1.0 of that format (t725 (3), (3a); a8's ruling,
    /// 2026-12-02), and `sinFloat` and `atanFloat` at a zero of any format the evaluator reads a
    /// zero whose sign the text does not state
    /// (`exp_sin_cos_atan_at_a_zero_of_binary64_are_the_values_t725_states`; a format with a field
    /// of 1 is refused, `exp_and_cos_at_a_zero_of_a_thin_format_are_refused`). Moved
    /// (cause: t725 (3a) applied at this merge): at the zeros of binary32 and p113x15 they were
    /// the unsupported hook.
    #[test]
    fn exp_sin_cos_atan_at_a_finite_nonzero_operand_read_their_rounding_row() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{NEAREST_EVEN, ParameterReading, ReadingMode};
        let point = OpenPoint::FLOAT_EXP_SIN_COS_ATAN_ROUNDING;
        let functions = [
            ("FLOAT.exp", Transcendental::Exp),
            ("FLOAT.sin", Transcendental::Sin),
            ("FLOAT.cos", Transcendental::Cos),
            ("FLOAT.atan", Transcendental::Atan),
        ];
        let binary64 = |value: f64| Some(KFloat::Binary64(value).token());
        let hand_checked = [
            (
                "FLOAT.exp",
                "1.0",
                binary64(f64::from_bits(0x4005_BF0A_8B14_5769)),
            ),
            ("FLOAT.exp", "1.0e-300", binary64(1.0)),
            ("FLOAT.cos", "1.0e-300", binary64(1.0)),
            ("FLOAT.sin", "1.0e-300", binary64(1.0e-300)),
            ("FLOAT.atan", "1.0e-300", binary64(1.0e-300)),
        ];
        for (hook, function) in functions {
            for operand in ["1.0", "-0.5f", "1.0e-300", "3.0p113x15", "1.5e30000p53x18"] {
                let arguments = [float(operand)];
                let evaluation = || evaluate(hook, &arguments);
                let (result, readings) = in_mode(ReadingMode::Default, evaluation)
                    .unwrap_or_else(|stop| panic!("{hook}({operand}) stopped at {stop}"));
                assert_eq!(
                    readings,
                    [ParameterReading::of(point, NEAREST_EVEN)],
                    "{hook}({operand})"
                );
                let exact = read_float_value(operand).unwrap().unwrap();
                match transcendental::correctly_rounded(function, &exact) {
                    Some(datum) => {
                        assert_eq!(datum_text(&result), Some(datum.text()), "{hook}({operand})");
                    }
                    None => assert!(
                        matches!(
                            (hook, operand, &result),
                            (
                                "FLOAT.sin" | "FLOAT.cos",
                                "1.5e30000p53x18",
                                BuiltinResult::Unsupported(
                                    UnsupportedHookReason::ValueUncomputed { .. }
                                )
                            )
                        ),
                        "{hook}({operand}): {result:?}"
                    ),
                }
                if let Some((_, _, datum)) = hand_checked
                    .iter()
                    .find(|(of, at, _)| *of == hook && *at == operand)
                {
                    assert_eq!(&datum_text(&result), datum, "{hook}({operand})");
                }
                assert_eq!(
                    in_mode(ReadingMode::Strict, evaluation).err(),
                    Some(point),
                    "{hook}({operand}) strict"
                );
            }
            for operand in ["0.0", "-0.0f", "0.0p5x3", "-0.0p113x15"] {
                if matches!(hook, "FLOAT.exp" | "FLOAT.cos") {
                    let one = float_text(&float(operand)).map(|zero| {
                        let format = read_float_value(zero).unwrap().unwrap().format;
                        let Ok(Rounding::Value(one)) =
                            round_to_format(false, 1_u8.into(), 1_u8.into(), &format)
                        else {
                            panic!("1 is a datum of {zero}'s format");
                        };
                        one.text()
                    });
                    for mode in [ReadingMode::Default, ReadingMode::Strict] {
                        let (result, readings) =
                            in_mode(mode, || evaluate(hook, &[float(operand)])).unwrap_or_else(
                                |stop| panic!("{hook}({operand}) stopped at {stop}"),
                            );
                        assert_eq!(
                            (datum_text(&result), readings),
                            (one.clone(), vec![]),
                            "{hook}({operand}) {mode:?}"
                        );
                    }
                } else {
                    assert_reads_nothing(hook, operand, a_zero_of_unstated_sign);
                }
            }
        }
    }

    /// `hook` at the one operand `operand` is at the rounding row `point`, decided
    /// `nearest-even`: a default-mode run records that reading alone and the application is the
    /// datum `expected` (its text); a strict run stops at the row.
    fn assert_reads_the_rounding_row(hook: &str, operand: &str, point: OpenPoint, expected: &str) {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{NEAREST_EVEN, ParameterReading, ReadingMode};
        let arguments = [float(operand)];
        let evaluation = || evaluate(hook, &arguments);
        let (result, readings) = in_mode(ReadingMode::Default, evaluation)
            .unwrap_or_else(|stop| panic!("{hook}({operand}) stopped at {stop}"));
        assert_eq!(
            readings,
            [ParameterReading::of(point, NEAREST_EVEN)],
            "{hook}({operand})"
        );
        assert_eq!(
            datum_text(&result).as_deref(),
            Some(expected),
            "{hook}({operand})"
        );
        assert_eq!(
            in_mode(ReadingMode::Strict, evaluation).err(),
            Some(point),
            "{hook}({operand}) strict"
        );
    }

    /// `hook` at the one operand `operand` reads no row and stops nowhere, in a default-mode run
    /// and in a strict one, and its result satisfies `expected` in both.
    fn assert_reads_nothing(hook: &str, operand: &str, expected: impl Fn(&BuiltinResult) -> bool) {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::ReadingMode;
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let (result, readings) = in_mode(mode, || evaluate(hook, &[float(operand)]))
                .unwrap_or_else(|stop| panic!("{hook}({operand}) {mode:?} stopped at {stop}"));
            assert_eq!(readings, [], "{hook}({operand}) {mode:?}");
            assert!(expected(&result), "{hook}({operand}) {mode:?}: {result:?}");
        }
    }

    /// Whether `result` is a zero of binary64 whose sign the text does not state
    /// ([`zero_of_unstated_sign`]): the application left unevaluated, defined, at no open point.
    fn a_zero_of_unstated_sign(result: &BuiltinResult) -> bool {
        matches!(
            result,
            BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                defined: true,
                defined_at_defined_arguments: true,
                at_a_silence: false,
                point: None,
                ..
            })
        )
    }

    /// kk:t725-float-exp-sin-cos-atan (3): at either zero of binary64 `expFloat` and `cosFloat`
    /// are 1.0, and `sinFloat` and `atanFloat` a zero of binary64 whose sign the text does not
    /// state, under both readings of t725's point and whichever zero the token names (t725 (2)),
    /// so nothing is read and nothing stops, in either mode. The binary64 zero written with the
    /// suffix `p53x11` is the same datum. The zeros of other formats are pinned beside the
    /// rounding row (`exp_sin_cos_atan_at_a_finite_nonzero_operand_read_their_rounding_row`,
    /// t725 (3a)). The four take a step (sin and atan the correctly rounded datum at a finite
    /// nonzero operand), so at an operand that is no Float domain value they are symbolic
    /// (`NotApplicable`), as every evaluated hook is (a8's ruling 2026-12-02 delisted them from
    /// `evaluated::NOT_EVALUATED`), and so is `logFloat`, which takes one too (the correctly
    /// rounded datum, kk:t824-float-log-tan-asin-acos-operands); the contrast `exponentFloat`,
    /// which takes none, is refused by name. Moved (cause: lane FLOAT-STATED, t725 (3) applied):
    /// every zero was the unsupported hook; (cause: the delisting) `sinFloat(X)` and
    /// `atanFloat(X)` were refused by name; (cause: the evaluator computes `logFloat`) `logFloat(X)`
    /// was the contrast refused by name.
    #[test]
    fn exp_sin_cos_atan_at_a_zero_of_binary64_are_the_values_t725_states() {
        let one = binary64_term(1.0);
        for operand in ["0.0", "-0.0", "0.0p53x11", "-0.0p53x11"] {
            for hook in ["FLOAT.exp", "FLOAT.cos"] {
                assert_reads_nothing(hook, operand, |result| {
                    *result == BuiltinResult::Value(one.clone())
                });
            }
            for hook in ["FLOAT.sin", "FLOAT.atan"] {
                assert_reads_nothing(hook, operand, a_zero_of_unstated_sign);
            }
        }
        let variable = Term::variable(crate::term::Variable::new(
            "X",
            Sort::builtin(BuiltinSort::Float),
        ));
        for (hook, expected) in [
            ("FLOAT.exp", BuiltinResult::NotApplicable),
            ("FLOAT.cos", BuiltinResult::NotApplicable),
            ("FLOAT.sin", BuiltinResult::NotApplicable),
            ("FLOAT.atan", BuiltinResult::NotApplicable),
            ("FLOAT.log", BuiltinResult::NotApplicable),
            (
                "FLOAT.exponent",
                BuiltinResult::Unsupported(UnsupportedHookReason::NotImplemented),
            ),
        ] {
            assert_eq!(
                evaluate(hook, std::slice::from_ref(&variable)),
                Ok(expected),
                "{hook}(X)"
            );
        }
        assert_eq!(
            evaluate("FLOAT.atan2", &[variable.clone(), float("1.0")]),
            Ok(BuiltinResult::NotApplicable),
            "atan2Float(X, 1.0)"
        );
    }

    /// kk:t725-float-exp-sin-cos-atan (3a) at a format with a field of 1: a8's ruling
    /// (2026-12-02) makes `expFloat` and `cosFloat` at a zero 1.0 of the format where 1 is a datum
    /// of it, and the declaration's reading at p1x1, where none is, which rests on
    /// kk:t525-float-bounds-no-positive-datum (3)'s point thin-format-finite-data (row
    /// float-thin-format-finite-data, decided `ieee-encoding`). The domain reads no token of
    /// such a format (`UncomputedFormat`) and writes no datum of one, so:
    ///
    /// - at 0.0p2x1 (1 a subnormal datum) and -0.0p1x3 (1 a normal one) a default-mode run
    ///   records `ieee-encoding` and leaves the application unevaluated, its value existing
    ///   (`ValueUncomputed`); a strict run stops at the row;
    /// - at 0.0p1x1 (no datum 1) no reading of the row states a value: a silence, withheld,
    ///   nothing read, no stop (re-pinned, cause: KCore's ruling 2026-12-04; it read the row and
    ///   kk:t468-rand-uuid-results's `rest`).
    ///
    /// Contrasts: `sinFloat(0.0p2x1)` and `expFloat(1.0p2x1)`, differing only in the hook or
    /// in the operand being no zero token, stay the unsupported `NotImplemented`, reading
    /// nothing; `expFloat(0.0p2x3)` and `cosFloat(-0.0p2x3)`, differing only in the format
    /// having no field of 1, are 1.0p2x3, reading nothing. Moved (cause: lane FLOATFWD, a8's
    /// ruling applied at its row): the unsupported hook, reading nothing, at the three zeros.
    #[test]
    fn exp_and_cos_at_a_zero_of_a_thin_format_read_its_finite_data() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{IEEE_ENCODING, ParameterReading, ReadingMode};
        let thin = OpenPoint::FLOAT_THIN_FORMAT_FINITE_DATA;
        for (hook, operand) in [
            ("FLOAT.exp", "0.0p2x1"),
            ("FLOAT.exp", "-0.0p1x3"),
            ("FLOAT.cos", "0.0p2x1"),
            ("FLOAT.cos", "-0.0p1x3"),
        ] {
            assert_eq!(
                read_float_value(operand),
                Err(FloatTextRefusal::UncomputedFormat),
                "{operand}"
            );
            let arguments = [float(operand)];
            let evaluation = || evaluate(hook, &arguments);
            let (result, readings) = in_mode(ReadingMode::Default, evaluation)
                .unwrap_or_else(|stop| panic!("{hook}({operand}) stopped at {stop}"));
            assert_eq!(
                readings,
                [ParameterReading::of(thin, IEEE_ENCODING)],
                "{hook}({operand})"
            );
            assert!(
                matches!(
                    result,
                    BuiltinResult::Unsupported(UnsupportedHookReason::ValueUncomputed { .. })
                ),
                "{hook}({operand}): {result:?}"
            );
            assert_eq!(
                in_mode(ReadingMode::Strict, evaluation).err(),
                Some(thin),
                "{hook}({operand}) strict"
            );
        }
        // At p1x1 no reading of the thin row states a value (ieee-encoding holds no 1 there,
        // rest no data): a silence, withheld, no row read. Re-pinned (cause: KCore's ruling
        // 2026-12-04): before, the thin row and kk:t468-rand-uuid-results's `rest`.
        for hook in ["FLOAT.exp", "FLOAT.cos"] {
            assert_withheld_at_a_silence_at(hook, &["0.0p1x1"]);
        }
        let not_implemented = |result: &BuiltinResult| {
            matches!(
                result,
                BuiltinResult::Unsupported(UnsupportedHookReason::NotImplemented)
            )
        };
        for (hook, operand) in [("FLOAT.sin", "0.0p2x1"), ("FLOAT.exp", "1.0p2x1")] {
            assert_reads_nothing(hook, operand, not_implemented);
        }
        let one = read_float_value("1.0p2x3").unwrap().unwrap().text();
        for (hook, operand) in [("FLOAT.exp", "0.0p2x3"), ("FLOAT.cos", "-0.0p2x3")] {
            assert_reads_nothing(hook, operand, |result| {
                datum_text(result).as_ref() == Some(&one)
            });
        }
    }

    /// kk:t725-float-exp-sin-cos-atan (5), (4a): at an infinity of every format, which is no real
    /// number, no sentence of the four names a value, under both readings of t725's point: a
    /// silence of described hooks, withheld, nothing read or recorded, no stop
    /// ([`assert_withheld_at_a_silence_at`]). Re-pinned (cause: KCore's ruling 2026-12-04):
    /// before, kk:t468-rand-uuid-results's `rest`, recorded, and a strict stop. The contrast
    /// differing only in the operand's value, a finite nonzero one, reads the rounding row
    /// instead (`exp_sin_cos_atan_at_a_finite_nonzero_operand_read_their_rounding_row`).
    #[test]
    fn exp_sin_cos_atan_at_an_infinity_are_withheld() {
        for hook in ["FLOAT.exp", "FLOAT.sin", "FLOAT.cos", "FLOAT.atan"] {
            for operand in ["Infinity", "-Infinity", "Infinityf", "-Infinityp113x15"] {
                assert_withheld_at_a_silence_at(hook, &[operand]);
            }
        }
    }

    /// `logFloat`, `tanFloat`, `asinFloat` and `acosFloat` at the finite binary64 operands
    /// kk:t531-float-log-tan-asin-acos, kk:t824-float-log-tan-asin-acos-operands and
    /// kk:t820-float-log-zero rule, by the real value the sentence names there (t824 (2)):
    ///
    /// - 0 (t531 (3), t824 (3)): a zero of binary64 whose sign the text does not state, reading
    ///   nothing in either mode;
    /// - no real value (t531 (4), t824 (5), t820): a silence, withheld, nothing read;
    /// - an irrational value (t824 (4), t531 (4)): row float-transcendental-rounding, decided
    ///   `nearest-even`, recorded by a default-mode run, the application the datum of binary64
    ///   nearest the value as the domain's correctly rounded evaluator gives it (its values are
    ///   pinned against hand-checked ones in `k_rust_domain`'s `transcendental` tests; ln 2, pi/6,
    ///   pi/2 and pi here), and stopped at by a strict one. Moved (cause: the evaluator computes
    ///   the four): the value was uncomputed (`ValueUncomputed`).
    ///
    /// Contrasts differing only in the operand's format, reading nothing in either mode and
    /// staying the unsupported hook: finite binary32 and p113x15 operands, which every entry of
    /// the four leaves unruled (t531 (6), t824 (9), t820 (7)). The infinities, which those
    /// paragraphs also leave unruled, are withheld as silences
    /// (`log_tan_asin_acos_at_an_infinity_are_withheld`). Moved (cause: lane
    /// FLOAT-STATED, t824 and t531 applied): every operand but a NaN was the unsupported hook.
    #[test]
    fn log_tan_asin_acos_take_what_t531_t824_and_t820_state() {
        for (hook, operand) in [
            ("FLOAT.log", "1.0"),
            ("FLOAT.tan", "0.0"),
            ("FLOAT.tan", "-0.0"),
            ("FLOAT.asin", "0.0"),
            ("FLOAT.asin", "-0.0"),
            ("FLOAT.acos", "1.0"),
        ] {
            assert_reads_nothing(hook, operand, a_zero_of_unstated_sign);
        }
        for (hook, operand) in [
            ("FLOAT.log", "0.0"),
            ("FLOAT.log", "-0.0"),
            ("FLOAT.log", "-3.0"),
            ("FLOAT.log", "-1.0e-300"),
            ("FLOAT.asin", "-2.0"),
            ("FLOAT.asin", "1.0000000000000002"),
            ("FLOAT.acos", "1.5"),
            ("FLOAT.acos", "-2.0"),
        ] {
            // Re-pinned (cause: KCore's ruling 2026-12-04): a silence, withheld; before, t468.
            assert_withheld_at_a_silence_at(hook, &[operand]);
        }
        let point = OpenPoint::FLOAT_TRANSCENDENTAL_ROUNDING;
        for (hook, operand) in [
            ("FLOAT.log", "2.0"),
            ("FLOAT.log", "3.0"),
            ("FLOAT.log", "0.5"),
            ("FLOAT.log", "1.0e-300"),
            ("FLOAT.tan", "0.5"),
            // t531 (4)'s listed irrational operands, under t824's point (a8's ruling, 2026-12-02).
            ("FLOAT.tan", "1.0"),
            ("FLOAT.asin", "0.5"),
            ("FLOAT.tan", "-1.0e300"),
            ("FLOAT.asin", "-0.5"),
            ("FLOAT.asin", "1.0"),
            ("FLOAT.asin", "-1.0"),
            ("FLOAT.acos", "0.0"),
            ("FLOAT.acos", "-0.0"),
            ("FLOAT.acos", "-1.0"),
            ("FLOAT.acos", "0.5"),
        ] {
            let function = match hook {
                "FLOAT.log" => Transcendental::Log,
                "FLOAT.tan" => Transcendental::Tan,
                "FLOAT.asin" => Transcendental::Asin,
                _ => Transcendental::Acos,
            };
            let exact = read_float_value(operand).unwrap().unwrap();
            let datum = transcendental::correctly_rounded(function, &exact)
                .unwrap_or_else(|| panic!("{hook}({operand}) is computed"));
            assert_reads_the_rounding_row(hook, operand, point, &datum.text());
        }
        // Hand-checked: the data of binary64 nearest ln 2, pi/6, pi/2 and pi
        // (`std::f64::consts`).
        let binary64 = |value: f64| KFloat::Binary64(value).token();
        for (hook, operand, value) in [
            ("FLOAT.log", "2.0", std::f64::consts::LN_2),
            ("FLOAT.asin", "0.5", std::f64::consts::FRAC_PI_6),
            ("FLOAT.acos", "0.0", std::f64::consts::FRAC_PI_2),
            ("FLOAT.acos", "-1.0", std::f64::consts::PI),
        ] {
            assert_reads_the_rounding_row(hook, operand, point, &binary64(value));
        }
        for hook in ["FLOAT.log", "FLOAT.tan", "FLOAT.asin", "FLOAT.acos"] {
            for operand in ["2.0f", "0.0f", "1.0f", "-3.0f", "2.0p113x15"] {
                assert_reads_nothing(hook, operand, |result| {
                    *result == BuiltinResult::Unsupported(UnsupportedHookReason::NotImplemented)
                });
            }
        }
    }

    /// `logFloat`, `tanFloat`, `asinFloat` and `acosFloat` at an infinity of every format the
    /// evaluator reads: each sentence names a function of a real value
    /// (kk:t531-float-log-tan-asin-acos (2)), an infinity is none (domains.md:1541), and no
    /// sentence reads the infinities as extended reals (kk:t820-float-log-zero (3)), so no
    /// sentence names a value: a silence of described hooks, withheld, nothing read or recorded,
    /// no stop. Re-pinned (cause: KCore's ruling 2026-12-04): before, kk:t468-rand-uuid-results's
    /// `rest`. Moved: `logFloat(Infinity)` of binary64 was withheld here too; it is
    /// kk:t848-float-log-tan-asin-acos-special-operands's log-infinity now (cause: FLOATROWS-6;
    /// `an_infinite_operand_reads_the_max_min_round_and_log_rows`). The contrast differing only in
    /// the operand's value, a finite one of the same formats, is pinned in
    /// `log_tan_asin_acos_take_what_t531_t824_and_t820_state` (the rounding row at binary64, the
    /// unsupported hook reading nothing at binary32 and p113x15).
    #[test]
    fn log_tan_asin_acos_at_an_infinity_are_withheld() {
        for hook in ["FLOAT.log", "FLOAT.tan", "FLOAT.asin", "FLOAT.acos"] {
            for operand in ["Infinity", "-Infinity", "Infinityf", "-Infinityp113x15"] {
                if hook == "FLOAT.log" && operand == "Infinity" {
                    continue;
                }
                assert_withheld_at_a_silence_at(hook, &[operand]);
            }
        }
    }

    /// `atan2Float` at one format where kk:t532-float-atan2 rules nothing, an infinite operand, a
    /// negative one ((6)) and the origin ((3)), is a silence of the described hook: withheld,
    /// nothing read or recorded, no stop. Re-pinned (cause: KCore's ruling 2026-12-04): before,
    /// kk:t468-rand-uuid-results's `rest`, recorded, and a strict stop.
    #[test]
    fn arctangent_where_t532_rules_nothing_is_withheld() {
        for (left, right) in [
            ("Infinity", "1.0"),
            ("1.0", "-Infinity"),
            ("-1.0", "1.0"),
            ("1.0", "-2.0"),
            ("0.0", "0.0"),
            ("-0.0", "0.0"),
            ("Infinityf", "1.0f"),
            ("-1.0p113x15", "1.0p113x15"),
        ] {
            assert_withheld_at_a_silence_at("FLOAT.atan2", &[left, right]);
        }
    }

    /// `MIXED_FORMAT_HOOKS` is exactly the `hook` list of kk:t145-float-arith-two-formats'
    /// ruling.
    #[test]
    fn mixed_format_hooks_are_the_hooks_t145_names() {
        assert_eq!(
            MIXED_FORMAT_HOOKS,
            [
                "FLOAT.add",
                "FLOAT.sub",
                "FLOAT.mul",
                "FLOAT.div",
                "FLOAT.rem",
                "FLOAT.pow",
                "FLOAT.atan2",
            ]
        );
    }

    /// `Float2Int` of NaN or an infinity, in every format (one the backend does not compute
    /// included, decided from the token), is the open point float-to-int-non-finite, decided
    /// `rest`: a default-mode run takes krust's pick `unspecified`, the application left
    /// unevaluated naming the point, and records it; a strict run stops there; outside a run's
    /// scope no reading is taken and the application is left so. Moved: every mode left the
    /// leaf unevaluated, recording nothing and stopping nowhere (cause: the leaf was returned
    /// directly, not through `super::at_open_point`).
    #[test]
    fn float_to_int_of_a_non_finite_operand_is_the_point_float_to_int_non_finite() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{OpenPoint, ParameterReading, ReadingMode, UNSPECIFIED};
        let point = OpenPoint::FLOAT_TO_INT_NON_FINITE;
        let names_the_point = |result: &BuiltinResult| {
            matches!(
                result,
                BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                    point: Some(found),
                    ..
                }) if *found == point
            )
        };
        for token in [
            "Infinity",
            "-Infinityf",
            "NaNf",
            "NaN",
            "NaNp113x15",
            "+Infinityp99999999999x8",
        ] {
            let arguments = [float(token)];
            let evaluation = || evaluate("FLOAT.float2int", &arguments);
            match in_mode(ReadingMode::Default, evaluation) {
                Ok((result, readings)) => {
                    assert!(names_the_point(&result), "{token}: {result:?}");
                    assert_eq!(
                        readings,
                        [ParameterReading::of(point, UNSPECIFIED)],
                        "{token}"
                    );
                }
                Err(stopped) => panic!("{token}: default stopped at {stopped}"),
            }
            assert_eq!(
                in_mode(ReadingMode::Strict, evaluation).err(),
                Some(point),
                "{token}"
            );
            match evaluation() {
                Ok(result) => assert!(names_the_point(&result), "{token}: {result:?}"),
                Err(_) => panic!("{token}: outside a run"),
            }
        }
    }

    /// `minValueFloat` is "the smallest positive finite value expressible" in the format
    /// (`domains.md`:1603-1604): the least subnormal, `2^-149` in binary32 and `2^-1074` in
    /// binary64, read back as krust's Float value and compared with that of a literal of the
    /// value, the power of two itself and the encoding whose one set bit is the lowest. It is
    /// below the smallest normal value, and positive.
    #[test]
    fn min_value_is_the_least_positive_subnormal_of_binary32_and_binary64() {
        let int = |value: i64| int_term(BigInt::from(value));
        for (precision, exponent_bits, literal, power) in [
            (24, 8, "1.40129846e-45f", -149),
            (53, 11, "4.9406564584124654e-324", -1074),
        ] {
            let case = format!("minValueFloat({precision}, {exponent_bits})");
            let Ok(BuiltinResult::Value(term)) =
                evaluate("FLOAT.minValue", &[int(precision), int(exponent_bits)])
            else {
                panic!("{case} has a value");
            };
            let value = computed(&term);
            let expected = computed(&float(literal));
            // Two normal powers of two, whose product, a power of two the format holds, is exact.
            let exact = 2.0_f64.powi(power / 2) * 2.0_f64.powi(power - power / 2);
            match (value, expected) {
                (KFloat::Binary32(value), KFloat::Binary32(expected)) => {
                    assert_eq!(value.to_bits(), expected.to_bits(), "{case}");
                    assert_eq!(value.to_bits(), 1, "{case}");
                    assert!(value > 0.0 && value < f32::MIN_POSITIVE, "{case}");
                }
                (KFloat::Binary64(value), KFloat::Binary64(expected)) => {
                    assert_eq!(value.to_bits(), expected.to_bits(), "{case}");
                    assert_eq!(value.to_bits(), 1, "{case}");
                    assert!(value > 0.0 && value < f64::MIN_POSITIVE, "{case}");
                }
                other => panic!("{case}: not of the literal's format: {other:?}"),
            }
            assert_eq!(value.as_f64(), exact, "{case}");
        }
    }

    /// The seven decided points of kk:t143-float-special-operands read at the hooks, each in the
    /// three scopes: a strict run stops at the point, a default-mode run takes the decided reading
    /// (the default, or at zero-divisor and zero-result-sign the `per-case` pick the instance's
    /// case names) and records it, giving that reading's value, and work in no scope takes no
    /// reading and leaves the application unevaluated, its definedness unknown.
    #[test]
    fn the_seven_decided_special_operand_points_read_in_every_scope() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{
            ABS_INFINITY, ABS_NAN, NAN_AND_NEGATIVE_ZERO, NEG_INFINITY, NEG_NAN, OpenPoint,
            ParameterReading, ReadingMode, SIGNED_LIMITS,
        };
        /// The hook, its operands, the point, the reading, and the value read back (`None` for a
        /// NaN).
        type Case = (
            &'static str,
            &'static [&'static str],
            OpenPoint,
            &'static str,
            Option<KFloat>,
        );
        let cases: [Case; 10] = [
            (
                "FLOAT.abs",
                &["-Infinity"],
                OpenPoint::FLOAT_ABS_INFINITY,
                ABS_INFINITY,
                Some(KFloat::Binary64(f64::INFINITY)),
            ),
            (
                "FLOAT.abs",
                &["NaNf"],
                OpenPoint::FLOAT_ABS_NAN,
                ABS_NAN,
                None,
            ),
            (
                "FLOAT.neg",
                &["Infinityf"],
                OpenPoint::FLOAT_NEG_INFINITY,
                NEG_INFINITY,
                Some(KFloat::Binary32(f32::NEG_INFINITY)),
            ),
            (
                "FLOAT.neg",
                &["NaN"],
                OpenPoint::FLOAT_NEG_NAN,
                NEG_NAN,
                None,
            ),
            (
                "FLOAT.floor",
                &["-Infinity"],
                OpenPoint::FLOAT_FLOOR_INFINITY,
                SIGNED_LIMITS,
                Some(KFloat::Binary64(f64::NEG_INFINITY)),
            ),
            (
                "FLOAT.div",
                &["-1.0", "0.0"],
                OpenPoint::FLOAT_ZERO_DIVISOR,
                SIGNED_LIMITS,
                Some(KFloat::Binary64(f64::NEG_INFINITY)),
            ),
            (
                "FLOAT.div",
                &["0.0f", "-0.0f"],
                OpenPoint::FLOAT_ZERO_DIVISOR,
                NAN_AND_NEGATIVE_ZERO,
                None,
            ),
            (
                "FLOAT.sub",
                &["1.0f", "1.0f"],
                OpenPoint::FLOAT_ZERO_RESULT_SIGN,
                SIGNED_LIMITS,
                Some(KFloat::Binary32(0.0)),
            ),
            (
                "FLOAT.add",
                &["-0.0", "-0.0"],
                OpenPoint::FLOAT_ZERO_RESULT_SIGN,
                NAN_AND_NEGATIVE_ZERO,
                Some(KFloat::Binary64(-0.0)),
            ),
            (
                "FLOAT.sub",
                &["-0.0", "0.0"],
                OpenPoint::FLOAT_ZERO_RESULT_SIGN,
                NAN_AND_NEGATIVE_ZERO,
                Some(KFloat::Binary64(-0.0)),
            ),
        ];
        let bits = |value: KFloat| match value {
            KFloat::Binary32(value) => (32, u64::from(value.to_bits())),
            KFloat::Binary64(value) => (64, value.to_bits()),
        };
        for (hook, operands, point, reading, expected) in cases {
            let arguments = operands
                .iter()
                .map(|token| float(token))
                .collect::<Vec<_>>();
            let evaluation = || evaluate(hook, &arguments);
            assert_eq!(
                in_mode(ReadingMode::Strict, evaluation),
                Err(point),
                "{hook}{operands:?}: strict"
            );
            // Where the pick's value rests on which zero a zero token names (+inf or -inf as
            // `0.0` names +0 or -0; -0 or +0 as each `-0.0` or `0.0` does), the run also reads
            // float-zero-literal-sign. `0.0f /Float -0.0f` is NaN at every zero either names.
            let mut expected_readings = vec![ParameterReading::of(point, reading)];
            if [
                ("FLOAT.div", ["-1.0", "0.0"]),
                ("FLOAT.add", ["-0.0", "-0.0"]),
                ("FLOAT.sub", ["-0.0", "0.0"]),
            ]
            .iter()
            .any(|(at, pair)| *at == hook && pair.as_slice() == operands)
            {
                expected_readings.push(ParameterReading::of(
                    OpenPoint::FLOAT_ZERO_LITERAL_SIGN,
                    crate::open_point::WRITTEN_SIGN,
                ));
            }
            // `--Float` of a NaN also reads which NaN it gives: float-nan-sign-after-negation's
            // one reading `rest`, which names none. Moved: krust's pick sign-kept, the format's
            // NaN literal's element, was taken and recorded here.
            if point == OpenPoint::FLOAT_NEG_NAN {
                expected_readings.push(ParameterReading::of(
                    OpenPoint::FLOAT_NAN_SIGN_AFTER_NEGATION,
                    crate::open_point::REST,
                ));
            }
            // A scope lists its readings by parameter.
            expected_readings.sort_by_key(|reading| reading.parameter);
            match in_mode(ReadingMode::Default, evaluation) {
                // abs-nan, neg-nan, and `0.0f /Float -0.0f` under nan-and-negative-zero: a NaN
                // of the operand's format, which datum not said, the application left
                // unevaluated and defined. (Moved: the quotient was the NaN literal's element,
                // a value; KCore's ruling 2026-12-04, a row's NaN names no datum.) Defined at
                // defined arguments; `defined` is `false` outside an application under
                // evaluation, where no argument is read.
                Ok((
                    BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                        defined: false,
                        defined_at_defined_arguments: true,
                        at_a_silence: false,
                        point: Some(at),
                        ..
                    }),
                    readings,
                )) if expected.is_none() => {
                    assert_eq!(at, point, "{hook}{operands:?}: default");
                    assert_eq!(readings, expected_readings, "{hook}{operands:?}: default");
                }
                Ok((BuiltinResult::Value(value), readings)) if expected.is_some() => {
                    assert_eq!(readings, expected_readings, "{hook}{operands:?}: default");
                    let (value, expected) = (computed(&value), expected.expect("a value"));
                    assert_eq!(bits(value), bits(expected), "{hook}{operands:?}: default");
                }
                other => panic!("{hook}{operands:?}: default: {other:?}"),
            }
            assert!(
                matches!(
                    evaluation(),
                    Ok(BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                        defined: false,
                        point: Some(stopped),
                        ..
                    })) if stopped == point
                ),
                "{hook}{operands:?} in no scope: {:?}",
                evaluation()
            );
        }
    }

    /// At `p1x1`, whose finite data are the two zeros under (3)'s `ieee-encoding` of row
    /// float-thin-format-finite-data, `minValueFloat` is the open point
    /// float-min-value-off-domain, its readings said under that one (a8's ruling, 2026-12-03):
    /// a default-mode run takes and records both rows and gives no value (`no-value`); a strict
    /// run stops at the thin row, and, granted `ieee-encoding` alone, at
    /// float-min-value-off-domain, the row it lacks; granted both, it gives no value. Re-pinned
    /// (cause: that ruling): float-min-value-off-domain alone was read. At every other positive
    /// pair it is refused at a format
    /// the backend does not compute, naming no row and taking no reading, since the text gives
    /// that format a value. `maxValueFloat(1, 1)` is a zero of `p1x1`, the value 0, the datum
    /// unnamed (kk:t525-float-bounds-no-positive-datum (5)), under (3)'s reading
    /// `ieee-encoding` of row float-thin-format-finite-data: a default-mode run records that
    /// row and leaves the application unevaluated, defined at defined arguments; a strict run
    /// stops at the row. Re-pinned (cause: t525 (5) states the value only under that reading,
    /// (7)): it took no reading and was left unevaluated, defined, in every mode.
    #[test]
    fn min_value_is_the_point_float_min_value_off_domain_at_p1x1_alone() {
        use crate::builtin::Undefinedness;
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{
            IEEE_ENCODING, NO_VALUE, NamedReadings, OpenPoint, ParameterReading, ReadingMode,
            ReadingScope,
        };
        const ROW: &str = "float-min-value-off-domain";
        let int = |value: i64| int_term(BigInt::from(value));
        let (thin, off_domain) = (
            OpenPoint::FLOAT_THIN_FORMAT_FINITE_DATA,
            OpenPoint::FLOAT_MIN_VALUE_OFF_DOMAIN,
        );
        let minimum = || evaluate("FLOAT.minValue", &[int(1), int(1)]);
        let none = BuiltinResult::Bottom(Undefinedness::Stated);
        let mut both = vec![
            ParameterReading::of(thin, IEEE_ENCODING),
            ParameterReading::of(off_domain, NO_VALUE),
        ];
        both.sort();
        let sorted = |outcome: Result<(BuiltinResult, Vec<ParameterReading>), OpenPoint>| {
            outcome.map(|(result, mut readings)| {
                readings.sort();
                (result, readings)
            })
        };
        assert_eq!(
            sorted(in_mode(ReadingMode::Default, minimum)),
            Ok((none.clone(), both.clone())),
            "minValueFloat(1, 1) default"
        );
        assert_eq!(
            in_mode(ReadingMode::Strict, minimum),
            Err(thin),
            "minValueFloat(1, 1) strict"
        );
        let granted = |ids: &[&str]| {
            let run = ReadingScope::enter_named(
                ReadingMode::Strict,
                NamedReadings::from_ids(ids).unwrap(),
            );
            let outcome = sorted(in_mode(ReadingMode::Strict, minimum));
            drop(run);
            outcome
        };
        let encoding =
            "kk:t525-float-bounds-no-positive-datum/thin-format-finite-data#ieee-encoding";
        assert_eq!(
            granted(&[encoding]),
            Err(off_domain),
            "minValueFloat(1, 1) granted ieee-encoding"
        );
        assert_eq!(
            granted(&[
                encoding,
                "kk:t525-float-bounds-no-positive-datum/min-no-positive-datum#no-value",
            ]),
            Ok((none, both)),
            "minValueFloat(1, 1) granted both"
        );
        let detail = |hook: &str, precision: i64, exponent_bits: i64| {
            let arguments = [int(precision), int(exponent_bits)];
            let mut details =
                [ReadingMode::Default, ReadingMode::Strict].map(|mode| {
                    match in_mode(mode, || evaluate(hook, &arguments)) {
                        Ok((
                            BuiltinResult::Unsupported(UnsupportedHookReason::ArgumentOutOfRange {
                                detail,
                            }),
                            readings,
                        )) if readings.is_empty() => detail,
                        other => panic!("{hook}({precision}, {exponent_bits}) {mode:?}: {other:?}"),
                    }
                });
            assert_eq!(
                details[0], details[1],
                "{hook}({precision}, {exponent_bits})"
            );
            std::mem::take(&mut details[0])
        };
        let thin = OpenPoint::FLOAT_THIN_FORMAT_FINITE_DATA;
        let maximum = in_mode(ReadingMode::Default, || {
            evaluate("FLOAT.maxValue", &[int(1), int(1)])
        });
        assert!(
            matches!(
                            &maximum,
                            Ok((
                                BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                                    defined_at_defined_arguments: true,
            at_a_silence: false,
                                    point: Some(point),
                                    ..
                                }),
                                readings,
                            )) if *point == thin
                                && *readings == [ParameterReading::of(thin, IEEE_ENCODING)]
                        ),
            "maxValueFloat(1, 1) default: {maximum:?}"
        );
        assert_eq!(
            in_mode(ReadingMode::Strict, || evaluate(
                "FLOAT.maxValue",
                &[int(1), int(1)]
            )),
            Err(thin),
            "maxValueFloat(1, 1) strict"
        );
        // Every format whose fields are at least 2 has its bounds computed: binary16's least
        // subnormal 2^-24 and largest finite value 65504.
        assert_eq!(
            evaluate("FLOAT.minValue", &[int(11), int(5)]),
            Ok(BuiltinResult::Value(float("59604644775390625e-24p11x5")))
        );
        assert_eq!(
            evaluate("FLOAT.maxValue", &[int(11), int(5)]),
            Ok(BuiltinResult::Value(float("65504e0p11x5")))
        );
        for (precision, exponent_bits) in [(1, 8), (24, 1), (2, 1)] {
            let uncomputed = detail("FLOAT.minValue", precision, exponent_bits);
            assert!(
                !uncomputed.contains(ROW),
                "{precision}x{exponent_bits}: {uncomputed}"
            );
            assert!(
                uncomputed.contains(&format!("p{precision}x{exponent_bits}"))
                    && uncomputed.contains("does not evaluate FLOAT.minValue"),
                "{precision}x{exponent_bits}: {uncomputed}"
            );
        }
    }

    /// A comparison with an infinity token and no NaN operand is the open point
    /// float-infinity-token-order (kk:t144-float-comparisons): a strict run stops, a default-mode
    /// run takes `ends`, records it and gives the extended order's truth value, and work in no
    /// scope leaves it unevaluated, its definedness unknown. `<Float` and `>Float` of one token
    /// with itself, a comparison with a NaN and one of finite values are stated under every
    /// reading: computed in every mode, recording nothing.
    #[test]
    fn a_comparison_at_an_infinity_token_reads_float_infinity_token_order() {
        use crate::builtin::open_point_scopes::{assert_reads, in_mode};
        use crate::open_point::{ENDS, OpenPoint, ReadingMode};
        let compare = |hook: &'static str, left: &'static str, right: &'static str| {
            move || evaluate(hook, &[float(left), float(right)])
        };
        for (hook, left, right, holds) in [
            ("FLOAT.gt", "Infinity", "1.0", true),
            ("FLOAT.lt", "-Infinity", "1.0", true),
            ("FLOAT.lt", "-Infinity", "Infinity", true),
            ("FLOAT.eq", "Infinity", "Infinity", true),
            ("FLOAT.le", "Infinity", "Infinity", true),
            ("FLOAT.eq", "Infinity", "1.0", false),
            ("FLOAT.lt", "Infinityf", "Infinity", false),
            ("FLOAT.eq", "Infinityf", "Infinity", true),
            ("FLOAT.ge", "1.0f", "-Infinity", true),
            // isInfinite's equation: F >Float maxValueFloat(..) at the token.
            ("FLOAT.gt", "Infinity", "1.7976931348623157e308", true),
        ] {
            let evaluation = compare(hook, left, right);
            assert_reads(
                OpenPoint::FLOAT_INFINITY_TOKEN_ORDER,
                ENDS,
                &BuiltinResult::Value(bool_term(holds)),
                evaluation,
            );
            assert!(
                matches!(
                    evaluation(),
                    Ok(BuiltinResult::Unsupported(
                        UnsupportedHookReason::Unspecified {
                            defined: false,
                            point: Some(OpenPoint::FLOAT_INFINITY_TOKEN_ORDER),
                            ..
                        }
                    ))
                ),
                "{hook}({left}, {right}) in no scope: {:?}",
                evaluation()
            );
        }
        for (hook, left, right, holds) in [
            ("FLOAT.lt", "Infinity", "Infinity", false),
            ("FLOAT.gt", "-Infinity", "-Infinity", false),
            ("FLOAT.gt", "Infinityf", "Infinityf", false),
            ("FLOAT.lt", "NaN", "Infinity", false),
            ("FLOAT.eq", "Infinity", "NaN", false),
            ("FLOAT.lt", "1.0", "2.0", true),
        ] {
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                assert_eq!(
                    in_mode(mode, compare(hook, left, right)),
                    Ok((BuiltinResult::Value(bool_term(holds)), Vec::new())),
                    "{hook}({left}, {right}) {mode:?}"
                );
            }
            assert_eq!(
                compare(hook, left, right)(),
                Ok(BuiltinResult::Value(bool_term(holds))),
                "{hook}({left}, {right}) in no scope"
            );
        }
        // isNaN at the token, of a format the backend computes or not, is the same point.
        for token in ["Infinity", "-Infinityf", "Infinityp113x15"] {
            let evaluation = || evaluate("FLOAT.isNaN", &[float(token)]);
            assert_reads(
                OpenPoint::FLOAT_INFINITY_TOKEN_ORDER,
                ENDS,
                &BuiltinResult::Value(bool_term(false)),
                evaluation,
            );
            assert!(
                matches!(
                    evaluation(),
                    Ok(BuiltinResult::Unsupported(
                        UnsupportedHookReason::Unspecified {
                            point: Some(OpenPoint::FLOAT_INFINITY_TOKEN_ORDER),
                            ..
                        }
                    ))
                ),
                "isNaN({token}) in no scope"
            );
        }
        for (token, holds) in [("NaN", true), ("1.0", false), ("1e0p113x15", false)] {
            assert_eq!(
                in_mode(ReadingMode::Strict, || evaluate(
                    "FLOAT.isNaN",
                    &[float(token)]
                )),
                Ok((BuiltinResult::Value(bool_term(holds)), Vec::new())),
                "isNaN({token})"
            );
        }
    }

    /// Which zero a token of value 0 names is the open point float-zero-literal-sign
    /// (kk:t290-float-literal-neg-zero) wherever an answer rests on it: `signFloat` of a zero
    /// token, of any format whose fields are at least 2, and a result whose datum differs between
    /// the zeros an operand token may name. A strict run stops there, a default-mode run takes
    /// `written-sign`, records it and gives the written sign's value, and work in no scope leaves
    /// the application unevaluated. A comparison at a zero, a result that is one datum whichever
    /// zero is named (`0.0 +Float 1.0`, `0.0 -Float 0.0`, `--Float 0.0` stated by
    /// `domains.md`:1554, `absFloat` under `abs-positive-zero`) reads nothing of the point.
    #[test]
    fn an_answer_resting_on_a_zero_token_sign_reads_float_zero_literal_sign() {
        use crate::builtin::open_point_scopes::{assert_reads, in_mode};
        use crate::open_point::{
            ABS_POSITIVE_ZERO, NEG_FLIP_ZERO, OpenPoint, ParameterReading, ReadingMode,
            WRITTEN_SIGN,
        };
        const POINT: OpenPoint = OpenPoint::FLOAT_ZERO_LITERAL_SIGN;
        // A hook's Float value is stored in the canonicalizer's text of its value.
        let canonical = |token: &str| {
            let text = crate::builtin::canonical_float_text(token).expect("a Float literal");
            BuiltinResult::Value(Term::domain_value_of_canonical(
                DomainKind::Float,
                Sort::builtin(BuiltinSort::Float),
                text,
            ))
        };
        let unevaluated = |result: HookResult<BuiltinResult>| {
            matches!(
                result,
                Ok(BuiltinResult::Unsupported(
                    UnsupportedHookReason::Unspecified {
                        point: Some(POINT),
                        ..
                    }
                ))
            )
        };
        let sign = |negative: bool| BuiltinResult::Value(bool_term(negative));
        let reads: [(&str, &[&str], BuiltinResult); 7] = [
            ("FLOAT.sign", &["-0.0"], sign(true)),
            ("FLOAT.sign", &["0.0"], sign(false)),
            ("FLOAT.sign", &["-0.0f"], sign(true)),
            ("FLOAT.sign", &["-0.0p113x15"], sign(true)),
            ("FLOAT.mul", &["0.0", "2.0"], canonical("0.0")),
            // Moved: was `floorFloat(-0.0)`, -0.0 under `written-sign`; a zero result of the
            // integral roundings is now a zero of unstated sign whichever zero the token names
            // (kk:t247-float-round-integral (4)), reading nothing (`unary`).
            ("FLOAT.mul", &["-0.0", "2.0"], canonical("-0.0")),
            // `1.0e-400` is no zero token and names the positive zero (AM-8); `0.0` beside it
            // is one datum under `written-sign`, and under `rest` may be the other zero, of
            // which pair kk:t814-float-max-min-zero (4) names neither.
            ("FLOAT.max", &["0.0", "1.0e-400"], canonical("0.0")),
        ];
        for (hook, operands, expected) in reads {
            let arguments: Vec<Term> = operands.iter().map(|token| float(token)).collect();
            let evaluation = || evaluate(hook, &arguments);
            assert_reads(POINT, WRITTEN_SIGN, &expected, evaluation);
            assert!(unevaluated(evaluation()), "{hook}{operands:?} in no scope");
        }
        // At a point of kk:t143-float-special-operands whose pick's value rests on the zero a
        // token names, the answer reads both rows together (a scope lists them by parameter): a
        // strict run stops at the point. `-0.0 +Float 0.0` is +0 at +0 and -0 at -0
        // (zero-result-sign's per-case picks), and `1.0 /Float -0.0` is -inf at -0 and +inf at
        // +0.
        let at_points: [(&str, &[&str], OpenPoint, &str, BuiltinResult); 2] = [
            (
                "FLOAT.add",
                &["-0.0", "0.0"],
                OpenPoint::FLOAT_ZERO_RESULT_SIGN,
                crate::open_point::SIGNED_LIMITS,
                canonical("0.0"),
            ),
            (
                "FLOAT.div",
                &["1.0", "-0.0"],
                OpenPoint::FLOAT_ZERO_DIVISOR,
                crate::open_point::SIGNED_LIMITS,
                canonical("-Infinity"),
            ),
        ];
        for (hook, operands, point, pick, expected) in at_points {
            let arguments: Vec<Term> = operands.iter().map(|token| float(token)).collect();
            let evaluation = || evaluate(hook, &arguments);
            assert_eq!(
                in_mode(ReadingMode::Strict, evaluation),
                Err(point),
                "{hook}{operands:?} strict"
            );
            let mut readings = vec![
                ParameterReading::of(point, pick),
                ParameterReading::of(POINT, WRITTEN_SIGN),
            ];
            readings.sort_by_key(|reading| reading.parameter);
            assert_eq!(
                in_mode(ReadingMode::Default, evaluation),
                Ok((expected, readings)),
                "{hook}{operands:?} default"
            );
        }
        // `--Float -0.0`: neg-zero's `neg-flip-zero` gives the other zero of the operand's, so
        // the answer rests on both points, read together.
        let negation = || evaluate("FLOAT.neg", &[float("-0.0")]);
        assert_eq!(
            in_mode(ReadingMode::Strict, negation),
            Err(OpenPoint::FLOAT_NEG_ZERO)
        );
        assert_eq!(
            in_mode(ReadingMode::Default, negation),
            Ok((
                canonical("0.0"),
                vec![
                    ParameterReading::of(OpenPoint::FLOAT_NEG_ZERO, NEG_FLIP_ZERO),
                    ParameterReading::of(POINT, WRITTEN_SIGN),
                ]
            ))
        );
        // `-1.0e-400` is no zero token: its decimal is nonzero and rounds to the negative zero
        // (AM-8), whatever a zero token names.
        // `minFloat` at a zero beside a nonzero value is the zero operand itself, whichever
        // datum it names (kk:t814-float-max-min-zero (3), (5)).
        let controls: [(&str, &[&str], BuiltinResult); 9] = [
            (
                "FLOAT.min",
                &["0.0", "1.0"],
                BuiltinResult::Value(float("0.0")),
            ),
            (
                "FLOAT.max",
                &["-1.0", "-0.0"],
                BuiltinResult::Value(float("-0.0")),
            ),
            ("FLOAT.eq", &["0.0", "-0.0"], sign(true)),
            ("FLOAT.add", &["0.0", "1.0"], canonical("1.0")),
            ("FLOAT.sub", &["0.0", "0.0"], canonical("0.0")),
            ("FLOAT.sign", &["1.0"], sign(false)),
            ("FLOAT.neg", &["0.0"], canonical("-0.0")),
            ("FLOAT.sign", &["-1.0e-400"], sign(true)),
            ("FLOAT.mul", &["-1.0e-400", "2.0"], canonical("-0.0")),
        ];
        for (hook, operands, expected) in controls {
            let arguments: Vec<Term> = operands.iter().map(|token| float(token)).collect();
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                assert_eq!(
                    in_mode(mode, || evaluate(hook, &arguments)),
                    Ok((expected.clone(), Vec::new())),
                    "{hook}{operands:?} {mode:?}"
                );
            }
        }
        // `--Float -1.0e-400` reads neg-zero alone: its operand is the negative zero.
        assert_eq!(
            in_mode(ReadingMode::Default, || evaluate(
                "FLOAT.neg",
                &[float("-1.0e-400")]
            )),
            Ok((
                canonical("0.0"),
                vec![ParameterReading::of(
                    OpenPoint::FLOAT_NEG_ZERO,
                    NEG_FLIP_ZERO
                )]
            ))
        );
        // `1.0 /Float -1.0e-400` reads zero-divisor alone: its divisor is the negative zero.
        assert_eq!(
            in_mode(ReadingMode::Default, || evaluate(
                "FLOAT.div",
                &[float("1.0"), float("-1.0e-400")]
            )),
            Ok((
                canonical("-Infinity"),
                vec![ParameterReading::of(
                    OpenPoint::FLOAT_ZERO_DIVISOR,
                    crate::open_point::SIGNED_LIMITS
                )]
            ))
        );
        // `absFloat(-0.0)` under abs-positive-zero is the positive zero whichever zero is named.
        assert_eq!(
            in_mode(ReadingMode::Default, || evaluate(
                "FLOAT.abs",
                &[float("-0.0")]
            )),
            Ok((
                canonical("0.0"),
                vec![ParameterReading::of(
                    OpenPoint::FLOAT_ABS_ZERO,
                    ABS_POSITIVE_ZERO
                )]
            ))
        );
    }

    /// float-literal-above-range beside a symbolic operand: at the infinity the sum is not
    /// evaluated, so krust computes no answer under the pick, and `rest` states nothing; what
    /// krust gives rests on no reading, and no mode records or stops (ruling a8). Moved: a
    /// default-mode run recorded `overflow-to-infinity` and a strict run stopped there.
    #[test]
    fn an_above_range_literal_beside_a_symbolic_operand_reads_nothing() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::ReadingMode;
        let x = Term::variable(crate::term::Variable::new(
            "X",
            crate::term::Sort::simple("SortFloat"),
        ));
        let arguments = [float("1.0e400"), x];
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            assert_eq!(
                in_mode(mode, || evaluate("FLOAT.add", &arguments)),
                Ok((BuiltinResult::NotApplicable, Vec::new())),
                "{mode:?}"
            );
        }
    }

    /// float-literal-above-range (kk:t90-float-literal-forms, decided `rest`): a literal above
    /// its format's range names no value the text states, so every hook applied to one is at
    /// the open point. A strict run stops there, and work in no scope leaves the application
    /// unevaluated: under `rest` the literal is no infinite operand, so
    /// float-infinity-token-order is not read at it. A default-mode run takes krust's pick
    /// `overflow-to-infinity`, records it, and gives what the hook gives with each such literal
    /// written as the infinity of its format and sign, with that infinity's own readings beside
    /// the pick. The literal is read in its stored above-range text and as written; MAX and a
    /// spelling between MAX and the overflow threshold are values.
    #[test]
    fn every_hook_at_an_above_range_literal_reads_float_literal_above_range() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{OVERFLOW_TO_INFINITY, OpenPoint, ParameterReading, ReadingMode};
        const POINT: OpenPoint = OpenPoint::FLOAT_LITERAL_ABOVE_RANGE;
        let unevaluated = |result: &BuiltinResult| {
            matches!(
                result,
                BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                    point: Some(POINT),
                    ..
                })
            )
        };
        let int = |value: i64| int_term(BigInt::from(value));
        // Each case, and the same application with every above-range literal written as the
        // infinity of its format and sign.
        let cases: Vec<(&str, Vec<Term>, Vec<Term>)> = vec![
            (
                "FLOAT.eq",
                vec![float("1.0e400"), float("1.7976931348623157e308")],
                vec![float("Infinity"), float("1.7976931348623157e308")],
            ),
            (
                "FLOAT.eq",
                vec![float("1.e400p53x11"), float("1.e400p53x11")],
                vec![float("Infinity"), float("Infinity")],
            ),
            (
                "FLOAT.lt",
                vec![float("-1.0e400"), float("0.0")],
                vec![float("-Infinity"), float("0.0")],
            ),
            (
                "FLOAT.gt",
                vec![float("Infinity"), float("1.0e400")],
                vec![float("Infinity"), float("Infinity")],
            ),
            (
                "FLOAT.mul",
                vec![float("1.0e400"), float("0.5")],
                vec![float("Infinity"), float("0.5")],
            ),
            (
                "FLOAT.add",
                vec![float("1.0f"), float("1.0e39f")],
                vec![float("1.0f"), float("Infinityf")],
            ),
            (
                "FLOAT.abs",
                vec![float("-1.0e400")],
                vec![float("-Infinity")],
            ),
            ("FLOAT.neg", vec![float("1.0e400")], vec![float("Infinity")]),
            (
                "FLOAT.sign",
                vec![float("-1.0e400")],
                vec![float("-Infinity")],
            ),
            (
                "FLOAT.isNaN",
                vec![float("1.0e400")],
                vec![float("Infinity")],
            ),
            (
                "FLOAT.precision",
                vec![float("1.0e400")],
                vec![float("Infinity")],
            ),
            (
                "FLOAT.precision",
                vec![float("1.e400p11x5")],
                vec![float("Infinityp11x5")],
            ),
            (
                "FLOAT.float2int",
                vec![float("1.0e400")],
                vec![float("Infinity")],
            ),
            (
                "FLOAT.round",
                vec![float("1.0e400"), int(24), int(8)],
                vec![float("Infinity"), int(24), int(8)],
            ),
            (
                "FLOAT.root",
                vec![float("1.0e400"), int(2)],
                vec![float("Infinity"), int(2)],
            ),
        ];
        for (hook, arguments, overflowed) in &cases {
            let evaluation = || evaluate(hook, arguments);
            assert_eq!(
                in_mode(ReadingMode::Strict, evaluation),
                Err(POINT),
                "{hook}{arguments:?} strict"
            );
            let (result, readings) =
                in_mode(ReadingMode::Default, evaluation).expect("a default-mode run");
            let (expected, infinity_readings) =
                in_mode(ReadingMode::Default, || evaluate(hook, overflowed))
                    .expect("a default-mode run at the infinity");
            assert_eq!(result, expected, "{hook}{arguments:?}");
            let mut expected_readings = vec![ParameterReading::of(POINT, OVERFLOW_TO_INFINITY)];
            expected_readings.extend(infinity_readings);
            let mut readings = readings;
            for list in [&mut readings, &mut expected_readings] {
                list.sort_by_key(|reading| (reading.parameter, reading.reading));
            }
            assert_eq!(readings, expected_readings, "{hook}{arguments:?}");
            let result = evaluation().expect("work in no scope");
            assert!(
                unevaluated(&result),
                "{hook}{arguments:?} in no scope: {result:?}"
            );
        }
        // The pick computes: `1.0e400 *Float 0.5` is the infinity.
        assert_eq!(
            in_mode(ReadingMode::Default, || evaluate(
                "FLOAT.mul",
                &[float("1.0e400"), float("0.5")]
            ))
            .map(|(result, _)| result),
            Ok(BuiltinResult::Value(float_term(KFloat::Binary64(
                f64::INFINITY
            ))))
        );
        // The side classifiers read no value of it.
        let above = [float("1.0e400"), float("-1.0e400")];
        assert!(!float2int_tie(&above[..1]));
        // MAX, and a spelling between MAX and the threshold, are values.
        for token in ["1.7976931348623157e308", "1.7976931348623158e308"] {
            assert_eq!(computed(&float(token)).as_f64(), f64::MAX, "{token}");
        }
        // A text of the above-range shape written without the canonicalizer is classified on its
        // value: `291.e-4` is in range.
        assert_eq!(computed(&float("291.e-4p53x11")).as_f64(), 0.0291);
        assert!(matches!(
            read_float("test", &float("5.e1p11x5")),
            Ok(Some(Operand::Generic { value, .. })) if value.text() == "5e1p11x5"
        ));
        assert_eq!(
            in_mode(ReadingMode::Strict, || evaluate(
                "FLOAT.eq",
                &[
                    float("1.7976931348623158e308"),
                    float("1.7976931348623157e308")
                ]
            )),
            Ok((BuiltinResult::Value(bool_term(true)), Vec::new()))
        );
    }

    /// Under a `choice_sampling` seed whose bit is set, a `Float2Int` tie (class
    /// `float-rounding`) gives the other integer and a `rootFloat` outside its described domain
    /// (`outside-domain`) another value of the format: each is a value some model of the text
    /// gives. The conversions, roots and roundings to an integer that the amendments determine
    /// (`docs/amendments.md`, AM-4 to AM-6) give k-rust's value under every seed.
    #[cfg(feature = "choice-sampling")]
    #[test]
    fn a_seed_takes_the_other_tie_integer_and_another_root_outside_the_domain() {
        use std::num::NonZeroU64;
        // In a default-mode run: a root of a zero token rests on which zero it names
        // (float-zero-literal-sign), and the run takes `written-sign`.
        let value = |hook: &str, arguments: &[Term]| {
            let _default =
                crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
            match evaluate(hook, arguments) {
                Ok(BuiltinResult::Value(value)) => value,
                other => panic!("{hook} has a value: {other:?}"),
            }
        };
        let number = |term: &Term| match read_float("test", term) {
            Ok(Some(Operand::Computed(value))) => value,
            _ => panic!("a computed Float: {term:?}"),
        };
        let int = |value: i64| int_term(BigInt::from(value));
        let both = |hook: &str, arguments: &[Term]| {
            let own = value(hook, arguments);
            let other = crate::choice_sampling::with_seed(NonZeroU64::new(1).unwrap(), || {
                value(hook, arguments)
            });
            (own, other)
        };
        let floats = |hook: &str, arguments: &[Term]| {
            let (own, other) = both(hook, arguments);
            (number(&own), number(&other))
        };
        // Float2Int at a tie: the other integer.
        for (tie, own, other) in [("2.5", 2, 3), ("-2.5", -2, -3), ("3.5", 4, 3)] {
            assert_eq!(
                both("FLOAT.float2int", &[float(tie)]),
                (int(own), int(other)),
                "{tie}"
            );
        }
        // Outside the domain: another value of the format. (Moved: `rootFloat(-4.0, 2)` gave a
        // NaN, another value under the seed; kk:t819-float-root-off-domain (4) states none, so it
        // is the declaration reading now, `root`, and no class.)
        // Moved: own was IEEE `rootn`'s positive zero (cause: FLOATROOT) and other the NaN token
        // (cause: FLOATROWS-5 item 0); Default's value is row float-root-zero-sign's
        // `operand-sign`, -0.0, and the seed's other the other zero, since every model gives a
        // zero there (kk:t819-float-root-off-domain (5)).
        let (own, other) = floats("FLOAT.root", &[float("-0.0"), int(2)]);
        assert!(
            own.as_f64() == 0.0 && other.as_f64() == 0.0,
            "{own:?} {other:?}"
        );
        assert!(own.as_f64().is_sign_negative() && !other.as_f64().is_sign_negative());
        // A seed chooses no value of `rootFloat(0.0, 2)`, +0.0 by the description, and does not
        // move whether its zero token's sign is read: -0.0's even root is left open whatever
        // the seed, so every run reads float-zero-literal-sign there.
        let run = || {
            let scope =
                crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
            let result = evaluate("FLOAT.root", &[float("0.0"), int(2)]);
            (result, scope.readings())
        };
        let unseeded = run();
        assert_eq!(
            unseeded.1,
            [crate::open_point::ParameterReading::of(
                crate::open_point::OpenPoint::FLOAT_ZERO_LITERAL_SIGN,
                crate::open_point::WRITTEN_SIGN
            )]
        );
        for seed in [1, 2, 3] {
            let seeded = crate::choice_sampling::with_seed(NonZeroU64::new(seed).unwrap(), run);
            assert_eq!(seeded, unseeded, "seed {seed}");
        }
        // Determined values do not move: those no text left open, and those the amendments
        // determine (an inexact or overflowing conversion, 0, an inexact root, a rounding to an
        // integer of a NaN, an infinity or to a zero, and a root in a positive degree of a NaN, a
        // zero, an infinity or an odd root of a negative value).
        for (hook, arguments) in [
            ("FLOAT.int2float", vec![int(3), int(24), int(8)]),
            ("FLOAT.round", vec![float("0.5"), int(24), int(8)]),
            ("FLOAT.float2int", vec![float("2.4")]),
            ("FLOAT.root", vec![float("4.0"), int(2)]),
            ("FLOAT.floor", vec![float("1.5")]),
            ("FLOAT.int2float", vec![int(16_777_217), int(24), int(8)]),
            ("FLOAT.int2float", vec![int(0), int(24), int(8)]),
            (
                "FLOAT.int2float",
                vec![int_term(BigInt::from(2).pow(128u32)), int(24), int(8)],
            ),
            ("FLOAT.round", vec![float("0.1"), int(24), int(8)]),
            ("FLOAT.round", vec![float("1.0e-50"), int(24), int(8)]),
            ("FLOAT.round", vec![float("1.0e300"), int(24), int(8)]),
            ("FLOAT.root", vec![float("2.0f"), int(3)]),
            ("FLOAT.root", vec![float("3.0"), int(3)]),
            ("FLOAT.floor", vec![float("0.5")]),
            ("FLOAT.ceil", vec![float("-0.5")]),
            ("FLOAT.ceil", vec![float("Infinity")]),
            ("FLOAT.trunc", vec![float("NaN")]),
            ("FLOAT.root", vec![float("0.0"), int(3)]),
            ("FLOAT.root", vec![float("-0.0"), int(3)]),
            ("FLOAT.root", vec![float("0.0f"), int(2)]),
            // Moved: a NaN and an infinite operand are given no value now (kk:t522-float-root
            // (6), `root`), so they are no determined value here.
            ("FLOAT.root", vec![float("-8.0"), int(3)]),
            ("FLOAT.root", vec![float("-3.0f"), int(3)]),
        ] {
            let (own, other) = both(hook, &arguments);
            assert_eq!(own, other, "{hook}{arguments:?}");
        }
    }

    /// GAP A2: the values IEEE 754 gives in a default-mode run (`docs/amendments.md`):
    /// `Int2Float` and `roundFloat` correctly rounded under roundTiesToEven, an overflow to the
    /// infinity of the sign, the decided default `nearest-even` of float-inexact-conversion where
    /// the conversion is inexact (AM-4 once, now the registry's; the run records it,
    /// `inexact_conversions_read_float_inexact_conversion`); an inexact root correctly
    /// rounded (AM-4); AM-5, `Int2Float` of 0 is `+0`; AM-6, `floorFloat`, `ceilFloat` and
    /// `truncFloat` are roundToIntegral in their direction (at a NaN, the declaration reading), an infinity to itself,
    /// a zero result a zero of unstated sign (kk:t247-float-round-integral (4), narrowing AM-6).
    /// Moved: `value` evaluated in no scope, which now
    /// withholds an inexact conversion; it evaluates in a default-mode run.
    #[test]
    fn the_amended_conversions_roots_and_integral_roundings_are_ieee_754s() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{OpenPoint, ReadingMode};
        let value = |hook: &str, arguments: &[Term]| match in_mode(ReadingMode::Default, || {
            evaluate(hook, arguments)
        })
        .map(|(result, _)| result)
        {
            Ok(BuiltinResult::Value(value)) => match read_float("test", &value) {
                Ok(Some(Operand::Computed(value))) => value,
                _ => panic!("a computed Float: {value:?}"),
            },
            other => panic!("{hook} has a value: {other:?}"),
        };
        let int = |value: i64| int_term(BigInt::from(value));
        let bits32 = |value: KFloat| match value {
            KFloat::Binary32(value) => value.to_bits(),
            KFloat::Binary64(_) => panic!("binary32"),
        };
        let bits64 = |value: KFloat| match value {
            KFloat::Binary64(value) => value.to_bits(),
            KFloat::Binary32(_) => panic!("binary64"),
        };
        // Ties to even: 2^24 + 1 and 2^24 + 3 lie halfway; 2^53 + 1 likewise in binary64.
        let i2f32 = |integer: BigInt| {
            bits32(value(
                "FLOAT.int2float",
                &[int_term(integer), int(24), int(8)],
            ))
        };
        assert_eq!(i2f32(BigInt::from(16_777_217)), 16_777_216.0_f32.to_bits());
        assert_eq!(i2f32(BigInt::from(16_777_219)), 16_777_220.0_f32.to_bits());
        assert_eq!(
            i2f32(BigInt::from(-16_777_217)),
            (-16_777_216.0_f32).to_bits()
        );
        assert_eq!(
            bits64(value(
                "FLOAT.int2float",
                &[
                    int_term(BigInt::from(9_007_199_254_740_993_i64)),
                    int(53),
                    int(11)
                ]
            )),
            9_007_199_254_740_992.0_f64.to_bits()
        );
        // Bits below the halfway point decide: 2^60 + 2^36 + 1 is just above the midpoint
        // 2^60 + 2^36 of two binary32 neighbours, so it rounds up.
        let above_midpoint = (BigInt::from(1) << 60_usize) + (BigInt::from(1) << 36_usize) + 1;
        assert_eq!(
            i2f32(above_midpoint),
            (2.0_f32.powi(60) + 2.0_f32.powi(37)).to_bits()
        );
        // 0 is +0 in both formats.
        assert_eq!(i2f32(BigInt::from(0)), 0.0_f32.to_bits());
        assert_eq!(
            bits64(value("FLOAT.int2float", &[int(0), int(53), int(11)])),
            0.0_f64.to_bits()
        );
        // Overflow: at or past the threshold MAX + half an ulp, the infinity of the sign; below
        // it, the largest finite value.
        let threshold = (BigInt::from(1) << 128_usize) - (BigInt::from(1) << 103_usize);
        assert_eq!(i2f32(threshold.clone()), f32::INFINITY.to_bits());
        assert_eq!(i2f32(-threshold.clone()), f32::NEG_INFINITY.to_bits());
        assert_eq!(i2f32(threshold - 1), f32::MAX.to_bits());
        // roundFloat: binary64 to binary32, nearest, overflow and underflow with the sign.
        let round32 = |token: &str| bits32(value("FLOAT.round", &[float(token), int(24), int(8)]));
        assert_eq!(round32("0.1"), 0.1_f32.to_bits());
        assert_eq!(round32("1.0e300"), f32::INFINITY.to_bits());
        assert_eq!(round32("-1.0e300"), f32::NEG_INFINITY.to_bits());
        assert_eq!(round32("-1.0e-50"), (-0.0_f32).to_bits());
        // 1 + 2^-24 is the binary32 midpoint of 1 and 1 + 2^-23: to the even, 1.
        assert_eq!(round32("1.000000059604644775390625"), 1.0_f32.to_bits());
        // Inexact roots, correctly rounded: sqrt(2) and cbrt(2) in binary64 are the nearest floats.
        let root64 = |radicand: &str, degree: i64| {
            bits64(value("FLOAT.root", &[float(radicand), int(degree)]))
        };
        assert_eq!(root64("2.0", 2), 2.0_f64.sqrt().to_bits());
        assert_eq!(root64("2.0", 3), 1.2599210498948732_f64.to_bits());
        // roundToIntegral.
        let unary = |hook: &str, token: &str| value(hook, &[float(token)]);
        for hook in ["FLOAT.floor", "FLOAT.ceil", "FLOAT.trunc"] {
            // Moved: at a NaN the three gave a NaN, AM-6's IEEE value, which no sentence states;
            // they take the declaration reading now (`unary`).
            assert!(!unary(hook, "1.5").is_nan(), "{hook}");
            // Moved: at a zero the three gave the zero of the argument's sign, -0 at `-0.0` in a
            // default-mode run reading float-zero-literal-sign (AM-6). kk:t247-float-round-integral
            // (4) states the value 0 there and names neither zero, whichever zero the token
            // names: a zero of unstated sign, reading nothing, in both modes (`unary`).
            for zero in ["-0.0", "0.0", "-0.0f", "0.0p11x4"] {
                assert_reads_nothing(hook, zero, a_zero_of_unstated_sign);
            }
        }
        for hook in ["FLOAT.ceil", "FLOAT.trunc"] {
            assert_eq!(
                bits64(unary(hook, "Infinity")),
                f64::INFINITY.to_bits(),
                "{hook}"
            );
            assert_eq!(
                bits64(unary(hook, "-Infinity")),
                f64::NEG_INFINITY.to_bits(),
                "{hook}"
            );
        }
        // `floorFloat` of an infinity is the point floor-infinity of
        // kk:t143-float-special-operands, whose default `signed-limits` gives the infinity
        // itself: a strict run stops there, and only a default-mode run takes it.
        for (token, infinity) in [
            ("Infinity", f64::INFINITY),
            ("-Infinity", f64::NEG_INFINITY),
        ] {
            crate::builtin::open_point_scopes::assert_reads(
                OpenPoint::FLOAT_FLOOR_INFINITY,
                crate::open_point::SIGNED_LIMITS,
                &BuiltinResult::Value(float_term(KFloat::Binary64(infinity))),
                || evaluate("FLOAT.floor", &[float(token)]),
            );
        }
        assert_eq!(bits64(unary("FLOAT.floor", "-0.5")), (-1.0_f64).to_bits());
        assert_eq!(bits64(unary("FLOAT.ceil", "0.5")), 1.0_f64.to_bits());
        // Moved: a non-integer whose integer is 0 gave the zero of its sign (AM-6), `+0.0` at
        // `floorFloat(0.5)` and `truncFloat(0.7f)`, `-0.0` at `ceilFloat(-0.5)` and
        // `truncFloat(-0.7)`. kk:t247-float-round-integral states the value 0 and names neither
        // zero: a zero of unstated sign, reading nothing, in both modes. The contrast whose
        // integer is not 0, `floorFloat(-0.5)` and `ceilFloat(0.5)` above, is the datum.
        for (hook, operand) in [
            ("FLOAT.floor", "0.5"),
            ("FLOAT.floor", "0.5p11x5"),
            ("FLOAT.ceil", "-0.5"),
            ("FLOAT.ceil", "-0.5f"),
            ("FLOAT.trunc", "-0.7"),
            ("FLOAT.trunc", "0.7f"),
        ] {
            assert_reads_nothing(hook, operand, a_zero_of_unstated_sign);
        }
        // Its value is 0, so it equals both zeros and is below 1.0, reading nothing ([`SomeZero`]).
        let half_floor = float_application("FLOAT.floor", vec![float("0.5")]);
        for (hook, other, holds) in [
            ("FLOAT.eq", "0.0", true),
            ("FLOAT.eq", "-0.0", true),
            ("FLOAT.lt", "1.0", true),
            ("FLOAT.lt", "0.0", false),
        ] {
            let (result, readings) = in_mode(ReadingMode::Strict, || {
                evaluate(hook, &[half_floor.clone(), float(other)])
            })
            .unwrap_or_else(|stop| panic!("{hook}(floorFloat(0.5), {other}) stopped at {stop}"));
            assert_eq!(readings, [], "{hook}(floorFloat(0.5), {other})");
            assert_eq!(
                result,
                BuiltinResult::Value(bool_term(holds)),
                "{hook}(floorFloat(0.5), {other})"
            );
        }
    }

    /// kk:t142-float-inexact-rounding: an `Int2Float` or `roundFloat` whose input is no datum of
    /// the target format is the open point float-inexact-conversion. A default-mode run takes the
    /// registry's default `nearest-even`, records it and gives the input rounded to nearest, ties
    /// to even (a tie at either parity, a generic format, an overflow, an underflow); a strict
    /// run stops there; a strict run granted `nearest-even` takes it; work in no scope withholds.
    /// An exact conversion is its input under every reading: it reads nothing and stops nowhere.
    #[test]
    fn inexact_conversions_read_float_inexact_conversion() {
        use crate::builtin::open_point_scopes::{assert_reads, in_mode};
        use crate::open_point::{
            NEAREST_EVEN, NamedReadings, ParameterReading, ReadingMode, ReadingScope,
        };
        let point = OpenPoint::FLOAT_INEXACT_CONVERSION;
        let int = |value: BigInt| int_term(value);
        let small = |value: i64| int_term(BigInt::from(value));
        let binary32 = |value: f32| BuiltinResult::Value(float_term(KFloat::Binary32(value)));
        // 4, the even of 4 and 6 in p2x3 (5 is midway): Int2Float(5, 2, 3).
        let p2x3 = FloatFormat::of(2, 3);
        let Ok(Rounding::Value(four)) = round_to_format(false, 5_u8.into(), 1_u8.into(), &p2x3)
        else {
            panic!("5 rounds to a value of p2x3");
        };
        assert_eq!(four.ratio(), Some((false, 4_u8.into(), 1_u8.into())));
        let inexact: Vec<(&str, Vec<Term>, BuiltinResult)> = vec![
            // 2^24 + 1: the even neighbour is the lower one, 2^24 (c327).
            (
                "FLOAT.int2float",
                vec![small(16_777_217), small(24), small(8)],
                binary32(16_777_216.0),
            ),
            // 2^24 + 3: the even neighbour is the upper one, 2^24 + 4 (c1756).
            (
                "FLOAT.int2float",
                vec![small(16_777_219), small(24), small(8)],
                binary32(16_777_220.0),
            ),
            (
                "FLOAT.int2float",
                vec![small(-16_777_217), small(24), small(8)],
                binary32(-16_777_216.0),
            ),
            (
                "FLOAT.int2float",
                vec![small(5), small(2), small(3)],
                BuiltinResult::Value(datum_term(&four)),
            ),
            (
                "FLOAT.int2float",
                vec![int(BigInt::from(2).pow(128_u32)), small(24), small(8)],
                binary32(f32::INFINITY),
            ),
            (
                "FLOAT.round",
                vec![float("0.1"), small(24), small(8)],
                binary32(0.1),
            ),
            (
                "FLOAT.round",
                vec![float("1.0e300"), small(24), small(8)],
                binary32(f32::INFINITY),
            ),
            (
                "FLOAT.round",
                vec![float("-1.0e-50"), small(24), small(8)],
                binary32(-0.0),
            ),
        ];
        let granted =
            NamedReadings::from_ids(&["kk:t142-float-inexact-rounding#nearest-even"]).unwrap();
        for (hook, arguments, expected) in &inexact {
            let evaluation = || evaluate(hook, arguments);
            assert_reads(point, NEAREST_EVEN, expected, evaluation);
            let _run = ReadingScope::enter_named(ReadingMode::Strict, granted.clone());
            assert_eq!(
                in_mode(ReadingMode::Strict, evaluation),
                Ok((
                    expected.clone(),
                    vec![ParameterReading::of(point, NEAREST_EVEN)]
                )),
                "{hook}{arguments:?} granted"
            );
            drop(_run);
            let result = evaluation().expect("work in no scope");
            assert!(
                matches!(
                    result,
                    BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified { .. })
                ),
                "{hook}{arguments:?} in no scope: {result:?}"
            );
        }
        // Exact: the input itself, in every mode and in no scope, reading nothing.
        let Ok(Rounding::Value(exact_four)) =
            round_to_format(false, 4_u8.into(), 1_u8.into(), &p2x3)
        else {
            panic!("4 is a value of p2x3");
        };
        let exact: Vec<(&str, Vec<Term>, BuiltinResult)> = vec![
            (
                "FLOAT.int2float",
                vec![small(3), small(24), small(8)],
                binary32(3.0),
            ),
            (
                "FLOAT.int2float",
                vec![small(16_777_218), small(24), small(8)],
                binary32(16_777_218.0),
            ),
            (
                "FLOAT.int2float",
                vec![small(0), small(24), small(8)],
                binary32(0.0),
            ),
            (
                "FLOAT.int2float",
                vec![small(4), small(2), small(3)],
                BuiltinResult::Value(datum_term(&exact_four)),
            ),
            (
                "FLOAT.round",
                vec![float("0.5"), small(24), small(8)],
                binary32(0.5),
            ),
            // Moved: `roundFloat(Infinity, 24, 8)` was pinned here, Infinity of binary32 reading
            // nothing; that value rests on kk:t847-float-round-special-operands's
            // `infinity-kept` under kk:t144-float-comparisons's `ends`, so it reads both now
            // (cause: FLOATROWS-6; `an_infinite_operand_reads_the_max_min_round_and_log_rows`).
        ];
        for (hook, arguments, expected) in &exact {
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                assert_eq!(
                    in_mode(mode, || evaluate(hook, arguments)),
                    Ok((expected.clone(), Vec::new())),
                    "{hook}{arguments:?} {mode:?}"
                );
            }
            assert_eq!(
                evaluate(hook, arguments).expect("work in no scope"),
                *expected,
                "{hook}{arguments:?} in no scope"
            );
        }
    }

    /// kk:t821-float-max-min-formats: `minFloat` and `maxFloat` over a binary32 and a binary64
    /// operand, in every spelling and in both orders.
    /// - (3) Finite values that differ: the operand of smaller (larger) value, as written
    ///   (`maxFloat(1.0, 2.0f)` is `2.0f`, `minFloat(0.0f, 1.0)` is the operand `0.0f`, its zero
    ///   literal's sign not read, (5)). (Moved: k-rust's binary64 widening, class
    ///   float-destination.)
    /// - (4) One finite value (`1.0f` beside `1.0`, a zero beside a zero of the other format):
    ///   one of the two data, unnamed, so unevaluated, defined, resting on no point. (Moved:
    ///   class float-destination, k-rust's binary64 operand in an execution.)
    /// - A NaN or an infinite operand, two included, which t523 (5) and t821 (7) leave unruled:
    ///   a silence of the described hooks, withheld ([`max_min_unruled`],
    ///   `super::withheld_at_a_silence`), at two formats. Moved: a NaN at one format
    ///   (`maxFloat(1.0f, NaNf)`, `minFloat(NaN, 1.0)`) was withheld too; it reads
    ///   kk:t846-float-max-min-special-operands's row float-max-min-nan-operand now (cause:
    ///   FLOATROWS-5), and an infinity at one format (`maxFloat(Infinity, 1.0)`) its row
    ///   float-max-min-infinite-operand (cause: FLOATROWS-6), while both at two formats stay
    ///   t821 (7)'s silence.
    #[test]
    fn min_and_max_over_two_formats_give_the_selected_operand_and_leave_the_rest_unevaluated() {
        let result = |hook: &str, left: &str, right: &str| {
            evaluate(hook, &[float(left), float(right)])
                .unwrap_or_else(|error| panic!("{hook}({left}, {right}): {error:?}"))
        };
        let binary32 = |spelling: &str| {
            ["f", "F", "p24x8", "p024x008", "P24X8"].map(|suffix| format!("{spelling}{suffix}"))
        };
        let binary64 = |spelling: &str| {
            ["", "d", "D", "p53x11", "p053x0011"].map(|suffix| format!("{spelling}{suffix}"))
        };
        // (3): the selected operand, as written.
        for (single, double, minimum_is_single) in [
            ("1.5", "1.0", false),
            ("2.0", "1.0", false),
            ("0.5", "-3.0", false),
            ("0.0", "1.0", true),
            ("-3.0", "2.5", true),
        ] {
            for single in binary32(single) {
                for double in binary64(double) {
                    let (low, high) = if minimum_is_single {
                        (&single, &double)
                    } else {
                        (&double, &single)
                    };
                    for (left, right) in [(&single, &double), (&double, &single)] {
                        for (hook, expected) in [("FLOAT.min", low), ("FLOAT.max", high)] {
                            assert_eq!(
                                result(hook, left, right),
                                BuiltinResult::Value(float(expected)),
                                "{hook}({left}, {right})"
                            );
                        }
                    }
                }
            }
        }
        let unevaluated = |hook: &str, left: &str, right: &str, defined: bool| {
            let outcome = result(hook, left, right);
            let BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                defined: is_defined,
                defined_at_defined_arguments,
                point: None,
                ..
            }) = outcome
            else {
                panic!("{hook}({left}, {right}) is unevaluated at no point: {outcome:?}");
            };
            assert_eq!(
                (is_defined, defined_at_defined_arguments),
                (defined, defined),
                "{hook}({left}, {right})"
            );
        };
        for hook in ["FLOAT.min", "FLOAT.max"] {
            // (4): one value, two data.
            for single in binary32("1.0") {
                for double in binary64("1.0") {
                    unevaluated(hook, &single, &double, true);
                    unevaluated(hook, &double, &single, true);
                }
            }
            for (left, right) in [("0.0f", "-0.0"), ("-0.0f", "0.0"), ("0.0", "0.0f")] {
                unevaluated(hook, left, right, true);
            }
        }
        // A NaN or an infinity at two formats: a silence of the described hooks (no catalogue
        // entry states min or max there, t523 (5), t821 (7)), withheld, nothing read, no stop.
        // Re-pinned (cause: KCore's ruling 2026-12-04): before, t468's `rest`, recorded, and a
        // strict stop. Moved: the contrast at one format (`maxFloat(Infinity, 1.0)`,
        // `maxFloat(Infinity, Infinity)`, `maxFloat(Infinityp20x4, 1.0p20x4)`) was withheld the
        // same way; it reads t846's row float-max-min-infinite-operand now (cause: FLOATROWS-6;
        // `an_infinite_operand_reads_the_max_min_round_and_log_rows`).
        for (hook, left, right) in [
            ("FLOAT.max", "NaNf", "1.0"),
            ("FLOAT.min", "1.0f", "NaN"),
            ("FLOAT.max", "NaNf", "NaN"),
            ("FLOAT.max", "Infinityf", "1.0"),
            ("FLOAT.min", "1.0f", "-Infinity"),
            ("FLOAT.max", "Infinityf", "Infinity"),
            ("FLOAT.min", "-Infinity", "-Infinityf"),
        ] {
            assert_withheld_at_a_silence_at(hook, &[left, right]);
        }
    }

    /// A silence of a described hook (`maxFloat(NaNf, 1.0)`, a NaN at two formats,
    /// kk:t821-float-max-min-formats (7); moved from `maxFloat(NaN, 1.0)`, which reads t846's
    /// row now, FLOATROWS-5) asks no
    /// existence basis of the declaration and reads no row (`super::withheld_at_a_silence`;
    /// KCore's ruling 2026-12-04): where the one value rests on `functional{}()` alone a strict
    /// run does not stop, kk:t397-functional-attribute-alone unread, and the definedness is
    /// unknown; a totality stated `false` leaves it unknown too, and one stated `true` makes the
    /// application defined, the contrast differing in the cause alone. Re-pinned (cause: that
    /// ruling): the declaration reading stopped at t397's point, and at
    /// kk:t468-rand-uuid-results's under `false`.
    #[test]
    fn a_silence_asks_no_existence_basis() {
        use crate::builtin::{Application, Totality};
        use crate::open_point::{ReadingMode, ReadingScope};
        let arguments = [float("NaNf"), float("1.0")];
        let run = |total: Totality| {
            let scope = ReadingScope::enter(ReadingMode::Strict);
            let result = {
                let _application = Application::enter(total, &arguments);
                evaluate("FLOAT.max", &arguments)
            };
            (result, scope.opened())
        };
        for total in [
            Totality::RestsOnFunctionalAttribute,
            Totality::Stated(false),
        ] {
            let (result, opened) = run(total);
            assert!(
                matches!(
                    result,
                    Ok(BuiltinResult::Unsupported(
                        UnsupportedHookReason::Unspecified {
                            defined: false,
                            defined_at_defined_arguments: false,
                            point: None,
                            ..
                        }
                    ))
                ),
                "{result:?}"
            );
            assert_eq!(opened, None);
        }
        let (result, opened) = run(Totality::Stated(true));
        assert!(
            matches!(
                result,
                Ok(BuiltinResult::Unsupported(
                    UnsupportedHookReason::Unspecified {
                        defined_at_defined_arguments: true,
                        // A held final (main's f9c85d2029, kk:t841's withholding).
                        at_a_silence: true,
                        point: None,
                        ..
                    }
                ))
            ),
            "{result:?}"
        );
        assert_eq!(opened, None);
    }

    /// `precisionFloat` and `exponentBitsFloat` at a NaN literal are stated: kk:t726-float-
    /// precision-exponent-bits (4) leaves the NaN tokens' format to the literal-forms entry, and
    /// kk:t90-float-literal-forms (3), in what it states under every reading, gives it: `NaN`
    /// with a suffix names a value of the suffix's format, every NaN literal of a format one
    /// element of that format. So t726 (1)'s fields are 53 at `NaN`, 24 at `NaNf` and 5 bits of
    /// exponent at `NaNp10x5`, in every mode, nothing read or recorded (FLOATROWS-3 item 2: not
    /// kk:t296-total-silent-hook's unnamed value).
    #[test]
    fn the_format_fields_of_a_nan_literal_are_its_suffixs() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::ReadingMode;
        for (hook, operand, field) in [
            ("FLOAT.precision", "NaN", 53),
            ("FLOAT.precision", "NaNf", 24),
            ("FLOAT.exponentBits", "NaNp10x5", 5),
        ] {
            let arguments = [float(operand)];
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                assert_eq!(
                    in_mode(mode, || evaluate(hook, &arguments)),
                    Ok((
                        BuiltinResult::Value(int_term(BigInt::from(field))),
                        Vec::new()
                    )),
                    "{hook}({operand}) {mode:?}"
                );
            }
        }
    }

    /// The two-format declaration reading of `^Float` (`declaration_reading_at_two_formats`)
    /// asks the existence bases first, as the one-format one does: at `2.0f ^Float 0.5`, unruled
    /// at some format holding both operands (an irrational power), where the one value rests on
    /// `functional{}()` alone a strict run not granted kk:t397-functional-attribute-alone's
    /// `functional-axiom` stops at t397's point, before float-arith-mixed-formats and
    /// kk:t468-rand-uuid-results. The contrast differs in the cause alone: declared a function
    /// and not total (domains.md:1621), the run stops at float-arith-mixed-formats, the first
    /// row of the two-format reading (kk:t145-float-arith-two-formats).
    #[test]
    fn power_at_two_formats_stops_at_the_point_its_existence_rests_on() {
        use crate::builtin::{Application, Totality};
        use crate::open_point::{ReadingMode, ReadingScope};
        use crate::stop::Unwind;
        let arguments = [float("2.0f"), float("0.5")];
        let stopped_at = |total: Totality| {
            let _scope = ReadingScope::enter(ReadingMode::Strict);
            let _application = Application::enter(total, &arguments);
            match evaluate("FLOAT.pow", &arguments) {
                Err(Unwind::Fail(error)) => match *error {
                    BuiltinError::OpenPoint { points, .. } => points.single(),
                    other => panic!("{other:?}"),
                },
                other => panic!("{other:?}"),
            }
        };
        assert_eq!(
            stopped_at(Totality::RestsOnFunctionalAttribute),
            Some(OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING)
        );
        assert_eq!(
            stopped_at(Totality::Stated(false)),
            Some(OpenPoint::FLOAT_ARITH_MIXED_FORMATS)
        );
    }

    /// kk:t814-float-max-min-zero (4): `minFloat` and `maxFloat` of a format's two zeros, in
    /// either order, are a zero whose sign the text does not state, one datum of the two and no
    /// open point. The application is left unevaluated, defined, in every mode, reading nothing
    /// and choosing nothing (was class `signed-zero`, k-rust's `-0.0` for `minFloat` and `+0.0`
    /// for `maxFloat`). The contrast differs only in the operands being one datum (one token
    /// twice) or of different values: there the value is that datum, or the operand of smaller
    /// (larger) value as written (t814 (3)), again reading nothing.
    #[test]
    fn min_and_max_of_the_two_zeros_are_unevaluated_and_defined() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::ReadingMode;
        for hook in ["FLOAT.min", "FLOAT.max"] {
            for (left, right) in [
                ("0.0", "-0.0"),
                ("-0.0", "0.0"),
                ("0.0f", "-0.0f"),
                ("-0.0f", "0.0f"),
            ] {
                let arguments = [float(left), float(right)];
                for mode in [ReadingMode::Default, ReadingMode::Strict] {
                    let outcome = in_mode(mode, || evaluate(hook, &arguments));
                    let Ok((
                        BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                            defined: true,
                            defined_at_defined_arguments: true,
                            at_a_silence: false,
                            point: None,
                            ..
                        }),
                        readings,
                    )) = &outcome
                    else {
                        panic!("{hook}({left}, {right}) {mode:?}: {outcome:?}");
                    };
                    assert!(readings.is_empty(), "{hook}({left}, {right}) {mode:?}");
                }
            }
        }
        for (hook, left, right, expected) in [
            ("FLOAT.min", "0.0", "0.0", "0.0"),
            ("FLOAT.max", "-0.0", "-0.0", "-0.0"),
            ("FLOAT.min", "-0.0", "1.0", "-0.0"),
            ("FLOAT.max", "-1.0", "0.0", "0.0"),
        ] {
            let arguments = [float(left), float(right)];
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                let outcome = in_mode(mode, || evaluate(hook, &arguments));
                let Ok((BuiltinResult::Value(value), readings)) = &outcome else {
                    panic!("{hook}({left}, {right}) {mode:?}: {outcome:?}");
                };
                assert_eq!(
                    computed(value).token(),
                    computed(&float(expected)).token(),
                    "{hook}({left}, {right}) {mode:?}"
                );
                assert!(readings.is_empty(), "{hook}({left}, {right}) {mode:?}");
            }
        }
    }

    fn string(text: &str) -> Term {
        Term::string(text)
    }

    /// c323-floatslice-host-format's shape: `absFloat(1.5p20x8)` has a value, and the exact
    /// operations at a format other than binary32 and binary64 are computed, reading the same
    /// open points as at binary64.
    #[test]
    fn exact_operations_at_a_generic_format_have_values() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::ReadingMode;
        let value = |result| match result {
            Ok(BuiltinResult::Value(term)) => term,
            other => panic!("a value: {other:?}"),
        };
        assert_eq!(
            value(evaluate("FLOAT.abs", &[float("1.5p20x8")])),
            float("15e-1p20x8")
        );
        assert_eq!(
            value(evaluate("FLOAT.abs", &[float("-1.5p20x8")])),
            float("15e-1p20x8")
        );
        assert_eq!(
            value(evaluate("FLOAT.neg", &[float("1.5p20x8")])),
            float("-15e-1p20x8")
        );
        for (hook, left, right, holds) in [
            ("FLOAT.eq", "1.5p20x8", "1.5", true),
            ("FLOAT.lt", "1.5p20x8", "1.75p20x8", true),
            ("FLOAT.le", "-0.0p20x8", "0.0p20x8", true),
            ("FLOAT.gt", "0.1p20x8", "0.1", true),
            ("FLOAT.ge", "1.0p20x8", "2.0f", false),
            ("FLOAT.eq", "NaNp20x8", "NaNp20x8", false),
        ] {
            assert_eq!(
                value(evaluate(hook, &[float(left), float(right)])),
                bool_term(holds),
                "{hook}({left}, {right})"
            );
        }
        // The points of the binary path are read here too: absFloat of a zero is abs-zero, and a
        // comparison at an infinity token float-infinity-token-order.
        for arguments in [
            vec![float("0.0p20x8")],
            vec![float("Infinityp20x8")],
            vec![float("NaNp20x8")],
        ] {
            let evaluation = || evaluate("FLOAT.abs", &arguments);
            assert!(
                in_mode(ReadingMode::Strict, evaluation).is_err(),
                "{arguments:?}"
            );
            let (result, readings) =
                in_mode(ReadingMode::Default, evaluation).expect("a default-mode run");
            // abs-nan gives a NaN of the format whose datum it does not name: the application
            // left unevaluated at the point (moved: it was the format's NaN literal's element).
            if nan_datum(&arguments[0]) {
                assert!(
                    matches!(
                                            &result,
                                            BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                                                defined_at_defined_arguments: true,
                    at_a_silence: false,
                                                point: Some(at),
                                                ..
                                            }) if *at == OpenPoint::FLOAT_ABS_NAN
                                        ),
                    "{arguments:?}: {result:?}"
                );
            } else {
                assert!(matches!(result, BuiltinResult::Value(_)), "{arguments:?}");
            }
            assert!(!readings.is_empty(), "{arguments:?}");
        }
        let evaluation = || evaluate("FLOAT.lt", &[float("1.0p20x8"), float("Infinityp20x8")]);
        assert!(in_mode(ReadingMode::Strict, evaluation).is_err());
        assert!(matches!(
            in_mode(ReadingMode::Default, evaluation),
            Ok((BuiltinResult::Value(_), _))
        ));
    }

    /// kk:t844-float-root-special-operands at N >= 1, every format the evaluator reads. At a NaN,
    /// row float-root-nan-operand's `nan-propagates`: a NaN of the radicand's format, which datum
    /// not named, the application left unevaluated and defined, `isNaN` of it true at that
    /// reading; a strict run stops at the row. At `Infinity`, or `-Infinity` at an odd N, row
    /// float-root-infinite-operand's `infinity-limit`, the operand itself, stated under row
    /// float-infinity-token-order's `ends`: a default-mode run records both rows, a strict run
    /// stops at the premise first. Moved: both were the declaration reading (kk:t468's `rest`,
    /// its strict stop). The contrast `rootFloat(-Infinity, 2)` (t844 (6)) stays a silence,
    /// pinned with `rootFloat`'s other silences.
    #[test]
    fn root_at_a_nan_or_an_infinity_reads_t844s_rows() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{
            ENDS, INFINITY_LIMIT, NAN_PROPAGATES, ParameterReading, ReadingMode,
        };
        let degree = |degree: i64| int_term(BigInt::from(degree));
        let nan_point = OpenPoint::FLOAT_ROOT_NAN_OPERAND;
        for (radicand, n) in [("NaN", 2), ("NaNf", 3), ("NaNp11x5", 1)] {
            let arguments = [float(radicand), degree(n)];
            let evaluation = || evaluate("FLOAT.root", &arguments);
            let result = in_mode(ReadingMode::Default, evaluation);
            assert!(
                matches!(
                    &result,
                    Ok((
                        BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                            point: Some(at),
                            defined_at_defined_arguments: true,
                            ..
                        }),
                        readings,
                    )) if *at == nan_point
                        && *readings == vec![ParameterReading::of(nan_point, NAN_PROPAGATES)]
                ),
                "rootFloat({radicand}, {n}): {result:?}"
            );
            assert_eq!(
                in_mode(ReadingMode::Strict, evaluation),
                Err(nan_point),
                "rootFloat({radicand}, {n})"
            );
            let application = float_application("FLOAT.root", arguments.to_vec());
            assert!(some_nan(&application).unwrap().is_some(), "{radicand}");
            assert_eq!(
                in_mode(ReadingMode::Default, || evaluate(
                    "FLOAT.isNaN",
                    std::slice::from_ref(&application)
                )),
                Ok((
                    BuiltinResult::Value(bool_term(true)),
                    vec![ParameterReading::of(nan_point, NAN_PROPAGATES)]
                )),
                "isNaN(rootFloat({radicand}, {n}))"
            );
        }
        let infinite_point = OpenPoint::FLOAT_ROOT_INFINITE_OPERAND;
        let mut both = vec![
            ParameterReading::of(OpenPoint::FLOAT_INFINITY_TOKEN_ORDER, ENDS),
            ParameterReading::of(infinite_point, INFINITY_LIMIT),
        ];
        both.sort_by_key(|reading| reading.parameter);
        for (radicand, n) in [
            ("Infinity", 2),
            ("-Infinity", 3),
            ("Infinityf", 2),
            ("Infinityp11x5", 4),
        ] {
            let arguments = [float(radicand), degree(n)];
            let evaluation = || evaluate("FLOAT.root", &arguments);
            assert_eq!(
                in_mode(ReadingMode::Default, evaluation),
                Ok((datum(radicand), both.clone())),
                "rootFloat({radicand}, {n})"
            );
            assert_eq!(
                in_mode(ReadingMode::Strict, evaluation),
                Err(OpenPoint::FLOAT_INFINITY_TOKEN_ORDER),
                "rootFloat({radicand}, {n})"
            );
        }
    }

    /// kk:t819-float-root-off-domain (5), row float-root-zero-sign, decided `operand-sign`: the
    /// root of a zero at N >= 1 is the operand itself. At a negative zero the readings part
    /// (`exact-value-sign` gives the positive zero), so a default-mode run gives the negative
    /// zero and records the row, beside float-zero-literal-sign's `written-sign` where the
    /// operand is a zero token (the result rests on which zero it names); a strict run stops at
    /// the row. `sqrtFloat(-0.0)` is `rootFloat(-0.0, 2)` by its rule (domains.md:1671). At the
    /// positive zero both readings give the positive zero: the row is not read, only the token's
    /// sign. Moved: `rootFloat(-0.0, 2)` was the positive zero, IEEE `rootn`'s, reading only
    /// float-zero-literal-sign, and `rootFloat(-0.0, 3)` read no root row (cause: FLOATROOT).
    #[test]
    fn a_root_of_a_zero_is_that_zero_reading_float_root_zero_sign() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{OPERAND_SIGN, ParameterReading, ReadingMode, WRITTEN_SIGN};
        let degree = |degree: i64| int_term(BigInt::from(degree));
        let token_sign = ParameterReading::of(OpenPoint::FLOAT_ZERO_LITERAL_SIGN, WRITTEN_SIGN);
        let mut both = vec![
            ParameterReading::of(OpenPoint::FLOAT_ROOT_ZERO_SIGN, OPERAND_SIGN),
            token_sign,
        ];
        both.sort_by_key(|reading| reading.parameter);
        for (radicand, n) in [("-0.0", 2), ("-0.0", 3), ("-0.0f", 2), ("-0.0f", 5)] {
            let arguments = [float(radicand), degree(n)];
            let evaluation = || evaluate("FLOAT.root", &arguments);
            assert_eq!(
                in_mode(ReadingMode::Default, evaluation),
                Ok((datum(radicand), both.clone())),
                "rootFloat({radicand}, {n})"
            );
            assert_eq!(
                in_mode(ReadingMode::Strict, evaluation),
                Err(OpenPoint::FLOAT_ROOT_ZERO_SIGN),
                "rootFloat({radicand}, {n})"
            );
        }
        for (radicand, n) in [("0.0", 2), ("0.0", 3), ("0.0f", 2)] {
            let arguments = [float(radicand), degree(n)];
            let evaluation = || evaluate("FLOAT.root", &arguments);
            assert_eq!(
                in_mode(ReadingMode::Default, evaluation),
                Ok((datum(radicand), vec![token_sign])),
                "rootFloat({radicand}, {n})"
            );
            assert_eq!(
                in_mode(ReadingMode::Strict, evaluation),
                Err(OpenPoint::FLOAT_ZERO_LITERAL_SIGN),
                "rootFloat({radicand}, {n})"
            );
        }
    }

    /// The nan-operand rows of kk:t846-float-max-min-special-operands (maxFloat, minFloat at one
    /// format), kk:t847-float-round-special-operands (roundFloat at positive fields, a NaN of the
    /// target format) and kk:t848-float-log-tan-asin-acos-special-operands (logFloat, tanFloat,
    /// asinFloat, acosFloat at a NaN of binary64), each decided `nan-propagates`: a NaN, which
    /// datum not named, the application left unevaluated and defined, `isNaN` of it true at that
    /// reading; a strict run stops at the row. Moved: each was a silence, withheld, nothing read
    /// (cause: FLOATROWS-5). The contrasts, differing only in what the rows leave out, stay
    /// silences, withheld with no point: a NaN at two formats (t821 (7)), a NaN of binary32 at
    /// logFloat (t848 rules binary64), a round to a format with a field of 1 (t141's question),
    /// and expFloat at a NaN (no row).
    #[test]
    fn a_nan_operand_reads_the_max_min_round_and_log_rows() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{NAN_PROPAGATES, ParameterReading, ReadingMode};
        let int = |value: i64| int_term(BigInt::from(value));
        let max_min = OpenPoint::FLOAT_MAX_MIN_NAN_OPERAND;
        let round = OpenPoint::FLOAT_ROUND_NAN_OPERAND;
        let transcendental = OpenPoint::FLOAT_TRANSCENDENTAL_NAN_OPERAND;
        let cases = [
            ("FLOAT.max", vec![float("NaN"), float("1.0")], max_min),
            ("FLOAT.max", vec![float("1.0"), float("NaN")], max_min),
            ("FLOAT.min", vec![float("-0.0"), float("NaN")], max_min),
            ("FLOAT.max", vec![float("NaN"), float("Infinity")], max_min),
            ("FLOAT.min", vec![float("NaN"), float("NaN")], max_min),
            ("FLOAT.max", vec![float("NaNf"), float("1.0f")], max_min),
            (
                "FLOAT.max",
                vec![float("NaNp11x5"), float("1.0p11x5")],
                max_min,
            ),
            ("FLOAT.round", vec![float("NaN"), int(24), int(8)], round),
            ("FLOAT.round", vec![float("NaNf"), int(53), int(11)], round),
            ("FLOAT.round", vec![float("NaN"), int(2), int(3)], round),
            ("FLOAT.log", vec![float("NaN")], transcendental),
            ("FLOAT.tan", vec![float("NaN")], transcendental),
            ("FLOAT.asin", vec![float("NaN")], transcendental),
            ("FLOAT.acos", vec![float("NaNp53x11")], transcendental),
        ];
        for (hook, arguments, point) in cases {
            let evaluation = || evaluate(hook, &arguments);
            let result = in_mode(ReadingMode::Default, evaluation);
            assert!(
                matches!(
                    &result,
                    Ok((
                        BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                            point: Some(at),
                            defined_at_defined_arguments: true,
                            at_a_silence: false,
                            ..
                        }),
                        readings,
                    )) if *at == point
                        && *readings == vec![ParameterReading::of(point, NAN_PROPAGATES)]
                ),
                "{hook}{arguments:?}: {result:?}"
            );
            assert_eq!(
                in_mode(ReadingMode::Strict, evaluation),
                Err(point),
                "{hook}{arguments:?}"
            );
            let application = float_application(hook, arguments.clone());
            assert!(
                some_nan(&application).unwrap().is_some(),
                "{hook}{arguments:?}"
            );
            assert_eq!(
                in_mode(ReadingMode::Default, || evaluate(
                    "FLOAT.isNaN",
                    std::slice::from_ref(&application)
                )),
                Ok((
                    BuiltinResult::Value(bool_term(true)),
                    vec![ParameterReading::of(point, NAN_PROPAGATES)]
                )),
                "isNaN({hook}{arguments:?})"
            );
        }
        for (hook, operands) in [
            ("FLOAT.max", &["NaNf", "1.0"][..]),
            ("FLOAT.min", &["1.0f", "NaN"][..]),
            ("FLOAT.log", &["NaNf"][..]),
            ("FLOAT.exp", &["NaN"][..]),
        ] {
            assert_withheld_at_a_silence_at(hook, operands);
            let application = float_application(
                hook,
                operands.iter().map(|operand| float(operand)).collect(),
            );
            assert!(
                some_nan(&application).unwrap().is_none(),
                "{hook}{operands:?}"
            );
        }
        let thin = [float("NaN"), int(1), int(3)];
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            assert!(
                matches!(
                    in_mode(mode, || evaluate("FLOAT.round", &thin)),
                    Ok((
                        BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                            at_a_silence: true,
                            point: None,
                            ..
                        }),
                        readings,
                    )) if readings.is_empty()
                ),
                "roundFloat(NaN, 1, 3) {mode:?}"
            );
        }
        assert!(
            some_nan(&float_application("FLOAT.round", thin.to_vec()))
                .unwrap()
                .is_none()
        );
    }

    /// The infinity rows of kk:t846-float-max-min-special-operands (maxFloat, minFloat at one
    /// format, no NaN: `order-extends`, the operand higher or lower in the order the ends extend,
    /// as written), kk:t847-float-round-special-operands (roundFloat at positive fields:
    /// `infinity-kept`, the infinity of the operand's sign in the target format) and
    /// kk:t848-float-log-tan-asin-acos-special-operands (logFloat at Infinity of binary64:
    /// `infinity-limit`, Infinity), each stated under kk:t144-float-comparisons's `ends`: a
    /// default-mode run gives the value and records both rows, a strict run stops at the premise
    /// first. Moved: roundFloat gave the infinity reading nothing in every mode, a silent pick;
    /// maxFloat and minFloat at one format and logFloat(Infinity) were withheld as silences
    /// (cause: FLOATROWS-6). The contrasts stay silences, withheld, nothing read: an infinity at
    /// two formats (t821 (7)), logFloat(-Infinity), tanFloat, asinFloat and acosFloat at either
    /// infinity (t848 (5)), logFloat of an infinity of binary32 (t848 rules binary64); and a round
    /// to a format with a field of 1 reads nothing and gives no value.
    #[test]
    fn an_infinite_operand_reads_the_max_min_round_and_log_rows() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{
            ENDS, INFINITY_KEPT, INFINITY_LIMIT, ORDER_EXTENDS, ParameterReading, ReadingMode,
        };
        let int = |value: i64| int_term(BigInt::from(value));
        let rows = |point: OpenPoint, reading: &'static str| {
            let mut both = vec![
                ParameterReading::of(OpenPoint::FLOAT_INFINITY_TOKEN_ORDER, ENDS),
                ParameterReading::of(point, reading),
            ];
            both.sort_by_key(|reading| reading.parameter);
            both
        };
        let max_min = rows(OpenPoint::FLOAT_MAX_MIN_INFINITE_OPERAND, ORDER_EXTENDS);
        let round = rows(OpenPoint::FLOAT_ROUND_INFINITE_OPERAND, INFINITY_KEPT);
        let log = rows(OpenPoint::FLOAT_LOG_INFINITY, INFINITY_LIMIT);
        let max_min_cases = [
            ("FLOAT.max", ["Infinity", "1.0"], "Infinity"),
            ("FLOAT.min", ["Infinity", "1.0"], "1.0"),
            ("FLOAT.max", ["-Infinity", "1.0"], "1.0"),
            ("FLOAT.min", ["-Infinity", "-0.0"], "-Infinity"),
            ("FLOAT.min", ["-0.0", "Infinity"], "-0.0"),
            ("FLOAT.max", ["Infinity", "-Infinity"], "Infinity"),
            ("FLOAT.min", ["Infinity", "-Infinity"], "-Infinity"),
            ("FLOAT.max", ["Infinity", "Infinity"], "Infinity"),
            ("FLOAT.max", ["Infinityf", "1.0f"], "Infinityf"),
            ("FLOAT.max", ["1.0p20x4", "Infinityp20x4"], "Infinityp20x4"),
        ];
        let mut cases: Vec<(&str, Vec<Term>, Term, &Vec<ParameterReading>)> = max_min_cases
            .iter()
            .map(|(hook, operands, expected)| {
                (
                    *hook,
                    operands.iter().map(|operand| float(operand)).collect(),
                    float(expected),
                    &max_min,
                )
            })
            .collect();
        for (operand, precision, exponent_bits, expected) in [
            ("Infinity", 24, 8, "Infinityf"),
            ("-Infinity", 24, 8, "-Infinityf"),
            ("Infinity", 53, 11, "Infinity"),
            ("Infinityf", 53, 11, "Infinity"),
            ("-Infinity", 2, 3, "-Infinityp2x3"),
            ("Infinityp11x5", 24, 8, "Infinityf"),
        ] {
            let BuiltinResult::Value(expected) = datum(expected) else {
                unreachable!()
            };
            cases.push((
                "FLOAT.round",
                vec![float(operand), int(precision), int(exponent_bits)],
                expected,
                &round,
            ));
        }
        let BuiltinResult::Value(infinity) = datum("Infinity") else {
            unreachable!()
        };
        cases.push(("FLOAT.log", vec![float("Infinity")], infinity.clone(), &log));
        cases.push(("FLOAT.log", vec![float("Infinityp53x11")], infinity, &log));
        for (hook, arguments, expected, readings) in cases {
            let evaluation = || evaluate(hook, &arguments);
            assert_eq!(
                in_mode(ReadingMode::Default, evaluation),
                Ok((BuiltinResult::Value(expected), readings.clone())),
                "{hook}{arguments:?}"
            );
            assert_eq!(
                in_mode(ReadingMode::Strict, evaluation),
                Err(OpenPoint::FLOAT_INFINITY_TOKEN_ORDER),
                "{hook}{arguments:?}"
            );
        }
        for (hook, operands) in [
            ("FLOAT.max", &["Infinityf", "1.0"][..]),
            ("FLOAT.min", &["-Infinity", "-Infinityf"][..]),
            ("FLOAT.log", &["-Infinity"][..]),
            ("FLOAT.log", &["Infinityf"][..]),
            ("FLOAT.tan", &["Infinity"][..]),
            ("FLOAT.asin", &["-Infinity"][..]),
            ("FLOAT.acos", &["Infinity"][..]),
        ] {
            assert_withheld_at_a_silence_at(hook, operands);
        }
        let thin = [float("Infinity"), int(1), int(3)];
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let result = in_mode(mode, || evaluate("FLOAT.round", &thin));
            assert!(
                matches!(
                    &result,
                    Ok((BuiltinResult::Unsupported(_), readings)) if readings.is_empty()
                ),
                "roundFloat(Infinity, 1, 3) {mode:?}: {result:?}"
            );
        }
    }

    /// `rootFloat` at a format other than binary32 and binary64 is refused with the ticket
    /// krust-float-arbitrary-format-arithmetic, the one inexact operation not computed there; at
    /// binary64 it is computed, and so is `+Float` at that same format (re-pinned: `+Float`,
    /// `*Float` and `/Float` were refused there too before they were computed at every format).
    #[test]
    fn root_at_a_generic_format_names_the_ticket() {
        let hook = "FLOAT.root";
        match evaluate(hook, &[float("2.0p20x8"), int_term(BigInt::from(2))]) {
            Ok(BuiltinResult::Unsupported(UnsupportedHookReason::ArgumentOutOfRange {
                detail,
            })) => {
                assert!(
                    detail.contains("krust-float-arbitrary-format-arithmetic")
                        && detail.contains(hook),
                    "{hook}: {detail}"
                )
            }
            other => panic!("{hook}: {other:?}"),
        }
        assert_eq!(
            evaluate(hook, &[float("4.0"), int_term(BigInt::from(2))]),
            Ok(BuiltinResult::Value(float_term(KFloat::Binary64(2.0))))
        );
        assert_eq!(
            evaluate("FLOAT.add", &[float("1.5p20x8"), float("1.5p20x8")]),
            Ok(datum("3.0p20x8"))
        );
    }

    /// `rootFloat(F, N)` at a finite nonzero `F` and `N >= 1` where the real root exists
    /// (kk:t522-float-root (3), kk:t819-float-root-off-domain (3)). Where the root is a datum it is
    /// that datum in both modes, nothing recorded: `rootFloat(-8.0, 3)` is -2.0. Where it is no
    /// datum, the point of kk:t843-float-root-inexact, row float-root-inexact-rounding: a
    /// default-mode run takes `nearest-even`, the datum nearest the root, and records it; a strict
    /// run stops there. `rootFloat(2.0, 2)` (and `sqrtFloat(2.0)`, that application by
    /// domains.md:1671) differs from `rootFloat(4.0, 2)` only in the root being no datum. A
    /// negative operand at an even `N` (`sqrtFloat(-4.0)`) and `N <= 0` are given no value, not a
    /// NaN (t819 (4), (6)): the declaration's reading, read exactly as at a NaN operand, where no
    /// sentence states a value either.
    #[test]
    fn an_inexact_root_reads_its_rounding_row_and_an_exact_root_nothing() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::{NEAREST_EVEN, ParameterReading, ReadingMode};
        let int = |value: i64| int_term(BigInt::from(value));
        let root = |radicand: &str, degree: i64| {
            let arguments = [float(radicand), int(degree)];
            move || evaluate("FLOAT.root", &arguments)
        };
        let value = |value: KFloat| BuiltinResult::Value(float_term(value));
        let rounded = ParameterReading::of(OpenPoint::FLOAT_ROOT_INEXACT_ROUNDING, NEAREST_EVEN);
        for (radicand, degree, nearest) in [
            ("2.0", 2, KFloat::Binary64(2.0_f64.sqrt())),
            ("-2.0", 3, KFloat::Binary64(-1.2599210498948732)),
            // cbrt(2) = 1.25992104989...: between the binary32 neighbours 1.25992095 and
            // 1.25992107, nearer the second.
            ("2.0f", 3, KFloat::Binary32(1.2599210498948732_f64 as f32)),
        ] {
            assert_eq!(
                in_mode(ReadingMode::Default, root(radicand, degree)),
                Ok((value(nearest), vec![rounded])),
                "rootFloat({radicand}, {degree})"
            );
            assert_eq!(
                in_mode(ReadingMode::Strict, root(radicand, degree)),
                Err(OpenPoint::FLOAT_ROOT_INEXACT_ROUNDING),
                "rootFloat({radicand}, {degree})"
            );
        }
        for (radicand, degree, exact) in [
            ("-8.0", 3, KFloat::Binary64(-2.0)),
            ("4.0", 2, KFloat::Binary64(2.0)),
            ("0.25", 2, KFloat::Binary64(0.5)),
            ("-32.0f", 5, KFloat::Binary32(-2.0)),
            ("7.0", 1, KFloat::Binary64(7.0)),
            ("1.0", 1000, KFloat::Binary64(1.0)),
        ] {
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                assert_eq!(
                    in_mode(mode, root(radicand, degree)),
                    Ok((value(exact), vec![])),
                    "rootFloat({radicand}, {degree}) {mode:?}"
                );
            }
        }
        // Off the domain (kk:t819-float-root-off-domain (4), (6)), and N <= 0 or an even N at
        // -Infinity at the special operands (kk:t844-float-root-special-operands (3), (6)): a
        // silence no row reads, withheld in both modes, no value, nothing recorded, no stop.
        // The contrast `rootFloat(-2.0, 3)` above differs from `rootFloat(-2.0, 2)` only in the
        // degree's parity, and reads its rounding row (a strict run stops there).
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            for (radicand, degree) in [
                ("-2.0", 2),
                ("-4.0", 2),
                ("-2.0f", 4),
                ("-2.0p11x5", 2),
                ("-Infinityp11x5", 4),
                ("-Infinity", 2),
                ("2.0", 0),
                ("2.0", -1),
                ("0.0", 0),
                ("NaN", 0),
                ("Infinity", 0),
                ("-Infinity", -2),
            ] {
                let outcome = in_mode(mode, root(radicand, degree));
                assert!(
                    matches!(
                        outcome,
                        Ok((
                            BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                                point: None,
                                defined: false,
                                ..
                            }),
                            ref readings,
                        )) if readings.is_empty()
                    ),
                    "rootFloat({radicand}, {degree}) {mode:?}: {outcome:?}"
                );
            }
        }
    }

    /// `+Float`, `-Float`, `*Float` and `/Float` at one format other than binary32 and binary64:
    /// the sentences name no format (kk:t141-float-thin-formats (3)), so each is the exact result
    /// where that is a datum, read at the same points as at binary64, and else the exact result
    /// rounded once, nearest, ties to even, which float-inexact-arithmetic-rounding's
    /// `nearest-even` states. Every value is derived from IEEE 754's encoding of `pNxM`
    /// (`emax = 2^(M-1) - 1`, `emin = 1 - emax`, `N` significant bits, subnormals below `2^emin`):
    /// binary16 (`p11x5`: largest value 65504, ulp 32 there, least subnormal 2^-24) and `p3x4`
    /// (values `1.xx` times `2^e`, largest value `1.11b * 2^7 = 224`, ulp 32 there).
    #[test]
    fn arithmetic_at_a_generic_format_is_the_exact_result_rounded_once() {
        use crate::builtin::open_point_scopes::{assert_reads, in_mode};
        use crate::open_point::{NEAREST_EVEN, ReadingMode};
        let point = OpenPoint::FLOAT_INEXACT_ARITHMETIC_ROUNDING;
        let inexact = [
            // 1 + 2^-11 is midway between 1 and 1 + 2^-10 (ulp 2^-10): the even 1.
            ("FLOAT.add", ["1.0p11x5", "0.00048828125p11x5"], "1.0p11x5"),
            // 1 + 3 * 2^-11 is midway between 1 + 2^-10 and the even 1 + 2^-9.
            (
                "FLOAT.add",
                ["1.0p11x5", "0.00146484375p11x5"],
                "1.001953125p11x5",
            ),
            // 1/3 in [1/4, 1/2) has ulp 2^-12: 4096/3 = 1365.33..., so 1365 * 2^-12.
            ("FLOAT.div", ["1.0p11x5", "3.0p11x5"], "0.333251953125p11x5"),
            // 65504 + 16 is MAX plus half its ulp: the tie's even neighbour 2^16 exceeds MAX, an
            // overflow to the infinity.
            ("FLOAT.add", ["65504.0p11x5", "16.0p11x5"], "Infinityp11x5"),
            // 65504 + 15 is below that midpoint: MAX.
            ("FLOAT.add", ["65504.0p11x5", "15.0p11x5"], "65504.0p11x5"),
            // 2^-24 / 2 is midway between 0 and the least subnormal: the even zero, of the
            // product's sign.
            (
                "FLOAT.mul",
                ["0.000000059604644775390625p11x5", "0.5p11x5"],
                "0.0p11x5",
            ),
            (
                "FLOAT.mul",
                ["-0.000000059604644775390625p11x5", "0.5p11x5"],
                "-0.0p11x5",
            ),
            // p3x4: 2.25 is midway between 2.0 (1.00b * 2) and 2.5 (1.01b * 2): the even 2.0.
            ("FLOAT.add", ["1.0p3x4", "1.25p3x4"], "2.0p3x4"),
            // 1.5625 lies between 1.5 and 1.75 (ulp 1/4), nearer 1.5.
            ("FLOAT.mul", ["1.25p3x4", "1.25p3x4"], "1.5p3x4"),
            // 224 + 16 is MAX plus half its ulp: an overflow.
            ("FLOAT.add", ["224.0p3x4", "16.0p3x4"], "Infinityp3x4"),
            ("FLOAT.sub", ["-224.0p3x4", "16.0p3x4"], "-Infinityp3x4"),
            // 1/3 in [1/4, 1/2) has ulp 1/16: 16/3 = 5.33..., so 5/16.
            ("FLOAT.div", ["1.0p3x4", "3.0p3x4"], "0.3125p3x4"),
        ];
        for (hook, [left, right], expected) in inexact {
            let arguments = [float(left), float(right)];
            assert_reads(point, NEAREST_EVEN, &datum(expected), || {
                evaluate(hook, &arguments)
            });
        }
        // Exact: the datum itself, in every mode, reading nothing.
        let exact = [
            ("FLOAT.add", ["1.5p20x8", "1.5p20x8"], "3.0p20x8"),
            ("FLOAT.mul", ["1.5p20x8", "2.0p20x8"], "3.0p20x8"),
            ("FLOAT.mul", ["3.0p11x5", "0.5p11x5"], "1.5p11x5"),
            ("FLOAT.div", ["7.0p3x4", "2.0p3x4"], "3.5p3x4"),
            ("FLOAT.sub", ["1.0p3x4", "1.75p3x4"], "-0.75p3x4"),
            // Moved (FLOATINF): `Infinityp3x4 +Float 1.0p3x4` was here, reading nothing; it
            // reads kk:t849's infinite-operand under t144's `ends` (pinned at p30x8 in
            // arithmetic_at_an_infinite_operand_reads_t849s_value_rows).
            ("FLOAT.div", ["1.0p113x15", "4.0p113x15"], "0.25p113x15"),
            // Moved: a NaN operand of maxFloat and minFloat gave the other operand, IEEE 754's
            // value, which no sentence states; it takes the declaration reading now
            // (`max_min_unruled`; backend test
            // a_float_hook_where_no_sentence_states_a_value_takes_its_declaration_reading).
            // minFloat and maxFloat of two values that differ are below.
        ];
        for (hook, [left, right], expected) in exact {
            let arguments = [float(left), float(right)];
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                assert_eq!(
                    in_mode(mode, || evaluate(hook, &arguments)),
                    Ok((datum(expected), Vec::new())),
                    "{hook}({left}, {right}) {mode:?}"
                );
            }
        }
        // `minFloat` and `maxFloat` of two values that differ are the operand itself, as written
        // (kk:t523-float-max-min (2), kk:t814-float-max-min-zero (3)), at this format as at
        // binary64.
        for (hook, index) in [("FLOAT.min", 1), ("FLOAT.max", 0)] {
            let arguments = [float("1.5p3x4"), float("-2.0p3x4")];
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                assert_eq!(
                    in_mode(mode, || evaluate(hook, &arguments)),
                    Ok((BuiltinResult::Value(arguments[index].clone()), Vec::new())),
                    "{hook}(1.5p3x4, -2.0p3x4) {mode:?}"
                );
            }
        }
        // An exact zero sum, a zero divisor and a zero factor read their own points, as at
        // binary64; the default readings give the positive zero, the infinity of the quotient's
        // sign and the zero of the product's sign at the written signs.
        for (hook, [left, right], own, expected) in [
            (
                "FLOAT.sub",
                ["1.0p3x4", "1.0p3x4"],
                OpenPoint::FLOAT_ZERO_RESULT_SIGN,
                "0.0p3x4",
            ),
            (
                "FLOAT.div",
                ["1.0p11x5", "0.0p11x5"],
                OpenPoint::FLOAT_ZERO_DIVISOR,
                "Infinityp11x5",
            ),
            (
                "FLOAT.mul",
                ["0.0p11x5", "-2.0p11x5"],
                OpenPoint::FLOAT_ZERO_LITERAL_SIGN,
                "-0.0p11x5",
            ),
        ] {
            let arguments = [float(left), float(right)];
            let (result, readings) = in_mode(ReadingMode::Default, || evaluate(hook, &arguments))
                .unwrap_or_else(|stop| panic!("{hook}({left}, {right}) stopped at {stop}"));
            assert_eq!(result, datum(expected), "{hook}({left}, {right})");
            assert!(
                readings
                    .iter()
                    .all(|reading| reading.parameter != point.parameter_name())
                    && readings
                        .iter()
                        .any(|reading| reading.parameter == own.parameter_name()),
                "{hook}({left}, {right}): {readings:?}"
            );
            assert_eq!(
                in_mode(ReadingMode::Strict, || evaluate(hook, &arguments)),
                Err(own),
                "{hook}({left}, {right}) strict"
            );
        }
        // minFloat of the two zeros of a format: a zero whose sign the text does not state
        // (kk:t814-float-max-min-zero (4)), left unevaluated, defined, with no point, in every
        // mode, as at binary32 and binary64; of one zero token twice it is that operand, one datum
        // whichever zero the token names (t814 (4), (5)), reading nothing.
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            match in_mode(mode, || {
                evaluate("FLOAT.min", &[float("0.0p3x4"), float("-0.0p3x4")])
            }) {
                Ok((
                    BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                        detail,
                        defined: true,
                        point: None,
                        ..
                    }),
                    readings,
                )) => {
                    assert!(
                        detail.contains("kk:t814-float-max-min-zero (4)"),
                        "{detail}"
                    );
                    assert!(readings.is_empty(), "{readings:?}");
                }
                other => panic!("min of the two zeros {mode:?}: {other:?}"),
            }
        }
        // Contrast differing only in the cause: a zero beside a nonzero value is that operand,
        // as written, reading nothing.
        let arguments = [float("0.0p3x4"), float("1.0p3x4")];
        assert_eq!(
            in_mode(ReadingMode::Strict, || evaluate("FLOAT.min", &arguments)),
            Ok((BuiltinResult::Value(arguments[0].clone()), Vec::new()))
        );
        // Re-expected from the zero read at its token's sign under float-zero-literal-sign's
        // `written-sign`: one term twice needs no reading.
        let arguments = [float("-0.0p3x4"), float("-0.0p3x4")];
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            assert_eq!(
                in_mode(mode, || evaluate("FLOAT.min", &arguments)),
                Ok((BuiltinResult::Value(arguments[0].clone()), Vec::new())),
                "{mode:?}"
            );
        }
    }

    /// `floorFloat`, `ceilFloat` and `truncFloat` at a format other than binary32 and binary64:
    /// IEEE 754's roundToIntegral in each direction (`docs/amendments.md`, AM-6), an integer
    /// result of value 0 a zero of unstated sign (kk:t247-float-round-integral (4)), read at the
    /// same points as at binary64.
    /// Where the integer lies past the format's finite range (`ceilFloat(3.5p11x2)` names 4, above
    /// `p11x2`'s largest value 2047/512, its `emax` being 1), the operations round it into the
    /// format (domains.md:1655-1658), kk:t537-rat2float-nearest's point `above-range`: a strict
    /// run stops, and a default-mode run takes `overflow-to-infinity`, records it, and gives the
    /// infinity of the integer's sign. The contrasts differ only in the cause: at the same
    /// operands `truncFloat`, `floorFloat` of 3.5 and `ceilFloat` of -3.5 name 3 and -3, within
    /// the range, and `ceilFloat(2.5p11x2)` names 3; each reads nothing.
    #[test]
    fn integral_roundings_at_a_generic_format_have_values() {
        use crate::builtin::open_point_scopes::{assert_reads, in_mode};
        use crate::open_point::{OVERFLOW_TO_INFINITY, ReadingMode};
        for (hook, operand, expected) in [
            ("FLOAT.floor", "2.5p3x4", "2.0p3x4"),
            ("FLOAT.ceil", "2.5p3x4", "3.0p3x4"),
            ("FLOAT.trunc", "-2.5p3x4", "-2.0p3x4"),
            ("FLOAT.floor", "-0.25p3x4", "-1.0p3x4"),
            ("FLOAT.floor", "1000.5p11x5", "1000.0p11x5"),
            ("FLOAT.ceil", "1.0p11x5", "1.0p11x5"),
            ("FLOAT.ceil", "Infinityp3x4", "Infinityp3x4"),
            // Moved: truncFloat(NaNp3x4) gave NaNp3x4, IEEE 754's value, which no sentence
            // states; it takes the declaration reading now (`unary`).
            ("FLOAT.ceil", "2.5p11x2", "3.0p11x2"),
            ("FLOAT.trunc", "3.5p11x2", "3.0p11x2"),
            ("FLOAT.floor", "3.5p11x2", "3.0p11x2"),
            ("FLOAT.ceil", "-3.5p11x2", "-3.0p11x2"),
            ("FLOAT.trunc", "-3.5p11x2", "-3.0p11x2"),
        ] {
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                assert_eq!(
                    in_mode(mode, || evaluate(hook, &[float(operand)])),
                    Ok((datum(expected), Vec::new())),
                    "{hook}({operand}) {mode:?}"
                );
            }
        }
        // Moved: `ceilFloat(-0.25p3x4)` and `truncFloat(0.75p11x5)` gave -0.0p3x4 and 0.0p11x5,
        // the zero of the operand's sign (AM-6). kk:t247-float-round-integral (4) states the
        // value 0 and names neither zero: a zero of unstated sign, reading nothing in either mode.
        for (hook, operand) in [
            ("FLOAT.ceil", "-0.25p3x4"),
            ("FLOAT.trunc", "0.75p11x5"),
            ("FLOAT.floor", "0.0p3x4"),
        ] {
            assert_reads_nothing(hook, operand, a_zero_of_unstated_sign);
        }
        for (hook, operand, expected) in [
            ("FLOAT.ceil", "3.5p11x2", "Infinityp11x2"),
            ("FLOAT.floor", "-3.5p11x2", "-Infinityp11x2"),
        ] {
            assert_reads(
                OpenPoint::RAT2FLOAT_ABOVE_RANGE,
                OVERFLOW_TO_INFINITY,
                &datum(expected),
                || evaluate(hook, &[float(operand)]),
            );
        }
        // Moved: `floorFloat(0.0p3x4)` read float-zero-literal-sign here; its zero result is a
        // zero of unstated sign now, reading nothing (with the zeros above).
        let arguments = [float("Infinityp3x4")];
        assert_eq!(
            in_mode(ReadingMode::Strict, || evaluate("FLOAT.floor", &arguments)),
            Err(OpenPoint::FLOAT_FLOOR_INFINITY),
        );
        let (result, _) = in_mode(ReadingMode::Default, || evaluate("FLOAT.floor", &arguments))
            .unwrap_or_else(|stop| panic!("floorFloat(Infinityp3x4) stopped at {stop}"));
        assert_eq!(result, datum("Infinityp3x4"));
    }

    /// The exact path computes IEEE 754's operations: at binary32 and binary64, where the
    /// evaluator computes with Rust's `f32` and `f64` (IEEE 754 arithmetic under
    /// roundTiesToEven), [`generic::arithmetic`] gives the same value at every pair of a sample
    /// that covers ties, subnormals, underflow, overflow, signed zeros, infinities and NaN, and
    /// calls a result exact exactly where [`keeps_the_exact_result`] does. `minFloat` and
    /// `maxFloat` agree too, but at the two zeros, which it leaves to binary32 and binary64.
    /// (The evaluator's binary32 and binary64 path is unchanged; this checks the generic one.)
    #[test]
    fn generic_arithmetic_agrees_with_binary32_and_binary64() {
        use BinaryOperation::{Add, Div, Max, Min, Mul, Sub};
        let epsilon = f64::EPSILON;
        let doubles = [
            0.0,
            -0.0,
            1.0,
            -1.0,
            0.5,
            0.1,
            0.2,
            1.0 / 3.0,
            3.0,
            1.0 + epsilon,
            epsilon / 2.0,
            1.5 * epsilon,
            f64::from_bits(1),
            -f64::from_bits(1),
            f64::from_bits(3),
            f64::MIN_POSITIVE,
            f64::MAX,
            -f64::MAX,
            1.0e300,
            1.0e-300,
            f64::INFINITY,
            f64::NEG_INFINITY,
            f64::NAN,
        ];
        let floats = doubles.map(|value| value as f32);
        let floats = floats
            .into_iter()
            .chain([
                f32::from_bits(1),
                f32::MAX,
                1.0 + f32::EPSILON,
                f32::EPSILON / 2.0,
            ])
            .collect::<Vec<_>>();
        let check = |operation: BinaryOperation, left: KFloat, right: KFloat| {
            let native = left.binary(right, operation);
            let computed = generic::arithmetic(operation, &left.exact(), &right.exact())
                .expect("within the bound");
            let two_zeros = left.as_f64() == 0.0
                && right.as_f64() == 0.0
                && left.is_sign_negative() != right.is_sign_negative();
            let what = format!("{:?} {left:?} {right:?}", operation as u8);
            match computed {
                None => assert!(two_zeros && matches!(operation, Min | Max), "{what}"),
                Some(computed) => {
                    assert!(!(two_zeros && matches!(operation, Min | Max)), "{what}");
                    assert_eq!(computed.value, native.exact(), "{what}");
                    assert_eq!(
                        computed.exact,
                        keeps_the_exact_result(operation, left, right, native),
                        "{what}"
                    );
                }
            }
        };
        for operation in [Add, Sub, Mul, Div, Min, Max] {
            for &left in &doubles {
                for &right in &doubles {
                    check(operation, KFloat::Binary64(left), KFloat::Binary64(right));
                }
            }
            for &left in &floats {
                for &right in &floats {
                    check(operation, KFloat::Binary32(left), KFloat::Binary32(right));
                }
            }
        }
    }

    /// A value whose canonical text is beyond `MAX_FLOAT_CANONICAL_BITS` exists: the bound is the
    /// build's memory guard (ruling a8), so the hooks that meet it report a result above a size
    /// bound, never an invalid or out-of-range argument, nor `\bottom`.
    #[test]
    fn a_value_beyond_the_canonical_text_bound_is_a_resource_bound_hit() {
        let resource_bound = |result: HookResult<BuiltinResult>, what: &str| match result {
            Ok(BuiltinResult::Unsupported(UnsupportedHookReason::ResultTooLarge { detail })) => {
                assert!(
                    detail.contains("MAX_FLOAT_CANONICAL_BITS"),
                    "{what}: {detail}"
                );
            }
            other => panic!("{what}: a resource-bound outcome, got {other:?}"),
        };
        // String2Float of a literal of Float's syntax whose value's text is beyond the bound.
        for text in ["1e-1000000p53x32", "1e1000000p53x32", "0.1p99999999999x8"] {
            resource_bound(evaluate("STRING.string2float", &[string(text)]), text);
        }
        // minValueFloat at a format whose least positive value has a text beyond the bound: at 32
        // exponent bits, emin is about -2^31, so `2^(emin - 52)` has a decimal of about
        // 2.32 * 2^31 bits, decided from the exponent width before any power is built.
        let int = |value: i64| int_term(BigInt::from(value));
        resource_bound(
            evaluate("FLOAT.minValue", &[int(53), int(32)]),
            "minValueFloat(53, 32)",
        );
        // A field of 1 stays the uncomputed format's outcome, not a resource bound.
        assert!(matches!(
            evaluate("STRING.string2float", &[string("1.0p1x8")]),
            Ok(BuiltinResult::Unsupported(
                UnsupportedHookReason::ArgumentOutOfRange { .. }
            ))
        ));
    }

    /// `String2Float` reads every string of Float's syntax as the literal reader reads it, at
    /// every format, and `Float2String` writes the canonical text, which reads back as the value.
    #[test]
    fn string_and_float_round_trip_at_every_format() {
        let value = |result| match result {
            Ok(BuiltinResult::Value(term)) => term,
            other => panic!("a value: {other:?}"),
        };
        for (text, canonical) in [
            ("1.5", "1.5000000000000000e+00p53x11"),
            ("0.1f", "1.00000001e-01p24x8"),
            ("1e3", "1.0000000000000000e+03p53x11"),
            ("2.5e-1d", "2.5000000000000000e-01p53x11"),
            ("-Infinityf", "-Infinityp24x8"),
            ("NaN", "NaNp53x11"),
            ("1.5p20x8", "15e-1p20x8"),
            ("0.1p11x5", "999755859375e-13p11x5"),
            ("Infinityp11x5", "Infinityp11x5"),
            // Midway between 1 and 1 + 2^-10 in binary16: the even one.
            ("1.00048828125p11x5", "1e0p11x5"),
        ] {
            let float_value = value(evaluate("STRING.string2float", &[string(text)]));
            assert_eq!(float_value, float(canonical), "{text}");
            let written = value(evaluate(
                "STRING.float2string",
                std::slice::from_ref(&float_value),
            ));
            assert_eq!(written, string(canonical), "{text}");
            assert_eq!(
                value(evaluate("STRING.string2float", &[written])),
                float_value,
                "{text}"
            );
        }
        // A string above range names what the literal names: its above-range term.
        assert_eq!(
            value(evaluate("STRING.string2float", &[string("1.0e400")])),
            float("1.e400p53x11")
        );
        // kk:t470-string2float-off-syntax's eight strings, and `1.0x8` (kk:t90-float-literal-forms
        // (4)), are of Float's syntax under neither the productions nor the prose's form, where
        // String2Float has no value: `\bottom` in every model, in every reading mode, recording no
        // reading. Moved: a default-mode evaluation recorded krust's pick `unspecified` at the
        // row string2float-off-syntax and left the application unevaluated, and a strict one
        // stopped there (cause: KCore's rel51 dropped the row, its entry settled at no value).
        {
            use crate::builtin::{Undefinedness, open_point_scopes::in_mode};
            use crate::open_point::ReadingMode;
            for text in [
                "abc", "", " 1.0", "1,5", "+NaN", "1.0p24", "inf", "nan", "1.0x8",
            ] {
                let arguments = [string(text)];
                for mode in [ReadingMode::Default, ReadingMode::Strict] {
                    assert_eq!(
                        in_mode(mode, || evaluate("STRING.string2float", &arguments)),
                        Ok((BuiltinResult::Bottom(Undefinedness::Stated), Vec::new())),
                        "{text:?} in {mode:?}"
                    );
                }
            }
            // A signed point-led mantissa is the prose's form only, row float-literal-forms's
            // point, whose policy this build has no rule for: refused, never `\bottom`.
            for text in ["+.5", "-.5", "-.5e2f"] {
                let arguments = [string(text)];
                for mode in [ReadingMode::Default, ReadingMode::Strict] {
                    assert!(
                        matches!(
                            in_mode(mode, || evaluate("STRING.string2float", &arguments)),
                            Ok((
                                BuiltinResult::Unsupported(
                                    UnsupportedHookReason::ArgumentOutOfRange { .. }
                                ),
                                ref readings,
                            )) if readings.is_empty()
                        ),
                        "{text:?} in {mode:?}"
                    );
                }
            }
        }
        // A suffix with a field of 0 or 1 is refused.
        for text in ["1.0p0x8", "1.0p2x1"] {
            assert!(
                matches!(
                    evaluate("STRING.string2float", &[string(text)]),
                    Ok(BuiltinResult::Unsupported(
                        UnsupportedHookReason::ArgumentOutOfRange { .. }
                    ))
                ),
                "{text:?}"
            );
        }
    }

    /// `Float2String` of a zero token rests on which zero the token names: float-zero-literal-sign.
    #[test]
    fn float_to_string_of_a_zero_token_reads_the_zero_literal_sign() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::open_point::ReadingMode;
        for token in ["0.0", "-0.0p20x8"] {
            let arguments = [float(token)];
            let evaluation = || evaluate("STRING.float2string", &arguments);
            assert!(in_mode(ReadingMode::Strict, evaluation).is_err(), "{token}");
            assert!(matches!(
                in_mode(ReadingMode::Default, evaluation),
                Ok((BuiltinResult::Value(_), readings)) if !readings.is_empty()
            ));
        }
    }

    /// A definition whose Floats are the sort `SortF`, hooked `FLOAT.Float`, with no sort named
    /// `SortFloat`, and the arithmetic and a comparison declared over it (c505 and c510's shape).
    const RENAMED_FLOAT: &str = r#"[]
module MAIN
  hooked-sort SortF{} [hook{}("FLOAT.Float"), hasDomainValues{}()]
  hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
  hooked-symbol add{}(SortF{}, SortF{}) : SortF{} [function{}(), hook{}("FLOAT.add")]
  hooked-symbol sub{}(SortF{}, SortF{}) : SortF{} [function{}(), hook{}("FLOAT.sub")]
  hooked-symbol mul{}(SortF{}, SortF{}) : SortF{} [function{}(), hook{}("FLOAT.mul")]
  hooked-symbol div{}(SortF{}, SortF{}) : SortF{} [function{}(), hook{}("FLOAT.div")]
  hooked-symbol neg{}(SortF{}) : SortF{} [function{}(), total{}(), hook{}("FLOAT.neg")]
  hooked-symbol lt{}(SortF{}, SortF{}) : SortBool{} [function{}(), hook{}("FLOAT.lt")]
endmodule []"#;

    /// kk:t405-hook-attribute: a sort hooked `FLOAT.Float` is the Floats whatever it is named, as
    /// a sort hooked `INT.Int` is the integers. The `FLOAT` hooks read a `\dv` of `SortF` as the
    /// Float it writes and give their value at the application's declared sort, `SortF`, so that
    /// c510's four exact results are data of `SortF`, c505's inexact `0.1 + 0.2` asks
    /// float-inexact-arithmetic-rounding as at `SortFloat` (a default-mode run records
    /// `nearest-even`, a strict one stops), an above-range operand is the infinity of its sort,
    /// and a comparison of two `SortF` values is a Boolean.
    #[test]
    fn float_hooks_read_and_write_a_float_sort_of_another_name() {
        use crate::builtin::open_point_scopes::in_mode;
        use crate::evaluation::EvaluationMode;
        use crate::open_point::{NEAREST_EVEN, ParameterReading, ReadingMode};
        use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

        let syntax = parse_definition(RENAMED_FLOAT).expect("the definition parses");
        let definition = crate::definition::BackendDefinition::internalize(&syntax, "MAIN")
            .expect("the definition loads");
        let term = |pattern: &str| {
            definition
                .internalize_term(&parse_pattern(pattern).expect("the pattern parses"), &[])
                .unwrap_or_else(|error| panic!("{pattern}: {error}"))
        };
        let f = |text: &str| term(&format!(r#"\dv{{SortF{{}}}}("{text}")"#));
        let sort_f = Sort::simple("SortF");
        let facts = &definition;
        let evaluation = |hook: &'static str, arguments: Vec<Term>, result: Sort| {
            move || -> HookResult<BuiltinResult> {
                match super::super::evaluate_declared(
                    hook,
                    &arguments,
                    &result,
                    false,
                    facts,
                    EvaluationMode::Execution,
                    None,
                ) {
                    Ok(Ok(result)) => Ok(result),
                    Ok(Err(failure)) => Err(failure.into()),
                    Err(stop) => Err(stop.into()),
                }
            }
        };
        for (hook, [left, right], expected) in [
            ("FLOAT.add", ["1.5", "2.25"], "3.75"),
            ("FLOAT.sub", ["1.0", "3.5"], "-2.5"),
            ("FLOAT.mul", ["3.0f", "0.5f"], "1.5f"),
            ("FLOAT.div", ["1.0", "4.0"], "0.25"),
        ] {
            let evaluate = evaluation(hook, vec![f(left), f(right)], sort_f);
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                assert_eq!(
                    in_mode(mode, &evaluate),
                    Ok((BuiltinResult::Value(f(expected)), Vec::new())),
                    "{hook}({left}, {right}) {mode:?}"
                );
            }
        }
        let inexact = evaluation("FLOAT.add", vec![f("0.1"), f("0.2")], sort_f);
        assert_eq!(
            in_mode(ReadingMode::Default, &inexact),
            Ok((
                BuiltinResult::Value(f("0.3000000000000000444089209850062616169452667236328125")),
                vec![ParameterReading::of(
                    OpenPoint::FLOAT_INEXACT_ARITHMETIC_ROUNDING,
                    NEAREST_EVEN
                )]
            ))
        );
        assert_eq!(
            in_mode(ReadingMode::Strict, &inexact),
            Err(OpenPoint::FLOAT_INEXACT_ARITHMETIC_ROUNDING)
        );
        let (above, _) = in_mode(
            ReadingMode::Default,
            evaluation("FLOAT.add", vec![f("1.0e400"), f("1.0")], sort_f),
        )
        .expect("an above-range operand overflows");
        assert_eq!(above, BuiltinResult::Value(f("Infinity")));
        let (negated, _) = in_mode(
            ReadingMode::Default,
            evaluation("FLOAT.neg", vec![f("2.5")], sort_f),
        )
        .expect("a negation");
        assert_eq!(negated, BuiltinResult::Value(f("-2.5")));
        let (less, _) = in_mode(
            ReadingMode::Default,
            evaluation(
                "FLOAT.lt",
                vec![f("1.0"), f("2.0")],
                Sort::builtin(BuiltinSort::Bool),
            ),
        )
        .expect("a comparison");
        assert_eq!(less, BuiltinResult::Value(bool_term(true)));
    }

    /// kk:t537-rat2float-nearest and the owner's ruling of its (4): `#Rat2Float(Num, Dem, P, E)`
    /// is `Num / Dem` rounded once to nearest at P and E. The settled cases are values outside any
    /// reading mode, so they read no point: the entry's four points; e5's worked values; a tie each
    /// way; just below max + ½ulp, max; half the least subnormal, `+0`, and a subnormal tie, the
    /// even one; a tiny negative, `-0`; 0, `+0`; a pair not in lowest terms; p11x5. At or above
    /// max + ½ulp the value is the point [`RAT2FLOAT_ABOVE_RANGE`]. A field that is not positive
    /// is float-format-nonpositive-field. A denominator that is not positive is
    /// `rat2float_reads_the_pair_as_its_quotient`'s.
    #[test]
    fn rat2float_rounds_the_rational_to_nearest_even() {
        let int = |value: i64| int_term(BigInt::from(value));
        let n = |value: i64| BigInt::from(value);
        let pow2 = |exponent: usize| BigInt::from(1) << exponent;
        let apply = |numerator: BigInt, denominator: BigInt, precision: i64, exponent_bits: i64| {
            evaluate(
                "FLOAT.rat2float",
                &[
                    int_term(numerator),
                    int_term(denominator),
                    int(precision),
                    int(exponent_bits),
                ],
            )
            .expect("an evaluation")
        };
        let r2f = |numerator: BigInt, denominator: BigInt, precision: i64, exponent_bits: i64| {
            match apply(numerator, denominator, precision, exponent_bits) {
                BuiltinResult::Value(value) => value,
                other => panic!("a value: {other:?}"),
            }
        };
        let b32 = |numerator: BigInt, denominator: BigInt| match computed(&r2f(
            numerator,
            denominator,
            24,
            8,
        )) {
            KFloat::Binary32(value) => value.to_bits(),
            other => panic!("binary32: {other:?}"),
        };
        let b64 = |numerator: BigInt, denominator: BigInt| match computed(&r2f(
            numerator,
            denominator,
            53,
            11,
        )) {
            KFloat::Binary64(value) => value.to_bits(),
            other => panic!("binary64: {other:?}"),
        };

        // t537's points.
        assert_eq!(b64(n(1), n(2)), 0.5_f64.to_bits());
        assert_eq!(b32(n(3), n(1)), 3.0_f32.to_bits());
        assert_eq!(b32(n(7), n(4)), 1.75_f32.to_bits());
        assert_eq!(b32(n(1), n(3)), 0.333_333_34_f32.to_bits());
        assert_eq!(
            b32(n(1), n(3)),
            (11_184_811.0_f32 * 2.0_f32.powi(-25)).to_bits()
        );

        // (1) Ties to even: 1 + 2^-24 between 1 and 1 + 2^-23 (odd), 1 + 3 * 2^-24 between
        // 1 + 2^-23 (odd) and 1 + 2^-22; likewise at binary64; e5's 16777217.
        assert_eq!(b32(pow2(24) + 1, pow2(24)), 1.0_f32.to_bits());
        assert_eq!(
            b32(pow2(24) + 3, pow2(24)),
            (1.0_f32 + 2.0_f32.powi(-22)).to_bits()
        );
        assert_eq!(b64(pow2(53) + 1, pow2(53)), 1.0_f64.to_bits());
        assert_eq!(
            b64(pow2(53) + 3, pow2(53)),
            (1.0_f64 + 2.0_f64.powi(-51)).to_bits()
        );
        assert_eq!(b32(n(16_777_217), n(1)), 16_777_216.0_f32.to_bits());

        // (2) Just below max + ½ulp, max: settled, every reading gives it.
        let threshold32: BigInt = (pow2(25) - 1) * pow2(103);
        let threshold64: BigInt = (pow2(54) - 1) * pow2(970);
        assert_eq!(b32(threshold32.clone() - 1, n(1)), f32::MAX.to_bits());
        assert_eq!(b64(threshold64.clone() - 1, n(1)), f64::MAX.to_bits());
        // At and above it (max + ½ulp, -(max + ½ulp), e5's 2^128): the point
        // rat2float-above-range. A strict run stops there; a default-mode run takes the decided
        // default overflow-to-infinity, records it and gives the infinity of r's sign; a run
        // granted nearest-finite takes it, records it and gives the largest finite float of r's
        // sign, in either mode; work in no scope leaves the application unevaluated.
        {
            use crate::builtin::open_point_scopes::{assert_reads, in_mode};
            use crate::open_point::{
                NEAREST_FINITE, NamedReadings, OVERFLOW_TO_INFINITY, ParameterReading, ReadingMode,
                ReadingScope,
            };
            let point = RAT2FLOAT_ABOVE_RANGE;
            let binary32 = |value: f32| BuiltinResult::Value(float_term(KFloat::Binary32(value)));
            let binary64 = |value: f64| BuiltinResult::Value(float_term(KFloat::Binary64(value)));
            // The entry has a point, so the id names it.
            let id = point.parameter().reading_id(NEAREST_FINITE);
            let granted = NamedReadings::from_ids(&[id.as_str()])
                .unwrap_or_else(|error| panic!("{id}: {error}"));
            for (numerator, precision, exponent_bits, infinity, max) in [
                (
                    threshold32.clone(),
                    24,
                    8,
                    binary32(f32::INFINITY),
                    binary32(f32::MAX),
                ),
                (
                    -threshold32,
                    24,
                    8,
                    binary32(f32::NEG_INFINITY),
                    binary32(-f32::MAX),
                ),
                (
                    pow2(128),
                    24,
                    8,
                    binary32(f32::INFINITY),
                    binary32(f32::MAX),
                ),
                (
                    threshold64,
                    53,
                    11,
                    binary64(f64::INFINITY),
                    binary64(f64::MAX),
                ),
            ] {
                let arguments = [
                    int_term(numerator),
                    int(1),
                    int(precision),
                    int(exponent_bits),
                ];
                let evaluation = || evaluate("FLOAT.rat2float", &arguments);
                assert_reads(point, OVERFLOW_TO_INFINITY, &infinity, evaluation);
                for mode in [ReadingMode::Default, ReadingMode::Strict] {
                    let _run = ReadingScope::enter_named(mode, granted.clone());
                    assert_eq!(
                        in_mode(mode, evaluation),
                        Ok((
                            max.clone(),
                            vec![ParameterReading::of(point, NEAREST_FINITE)]
                        )),
                        "{arguments:?} granted nearest-finite, {mode:?}"
                    );
                }
                let result = evaluation().expect("work in no scope");
                assert!(
                    matches!(
                        result,
                        BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified { .. })
                    ),
                    "{arguments:?} in no scope: {result:?}"
                );
            }
        }

        // (3) Underflow: half the least subnormal is a tie, to 0 (e5's 1/2^150); 3/2 of it a tie
        // between the least subnormal (odd) and twice it.
        assert_eq!(b32(n(1), pow2(150)), 0.0_f32.to_bits());
        assert_eq!(b64(n(1), pow2(1075)), 0.0_f64.to_bits());
        assert_eq!(b32(n(3), pow2(150)), f32::from_bits(2).to_bits());
        assert_eq!(b64(n(3), pow2(1075)), f64::from_bits(2).to_bits());

        // (4) The sign of the exact value: a tiny negative is -0 (e5's -1/2^151); 0 is +0 (e5's
        // Rat2Float(0, 53, 11)), whatever the denominator.
        assert_eq!(b32(n(-1), pow2(150)), (-0.0_f32).to_bits());
        assert_eq!(b32(n(-1), pow2(151)), (-0.0_f32).to_bits());
        assert_eq!(b64(n(-1), pow2(1075)), (-0.0_f64).to_bits());
        assert_eq!(b32(n(0), n(1)), 0.0_f32.to_bits());
        assert_eq!(b64(n(0), n(1)), 0.0_f64.to_bits());
        assert_eq!(b64(n(0), n(5)), 0.0_f64.to_bits());

        // A pair not in lowest terms names the same rational.
        assert_eq!(b64(n(2), n(4)), 0.5_f64.to_bits());

        // p11x5: 1/3 lies 1365.33 spacings of 2^-12 above 0, so 1365 * 2^-12.
        match read_float("test", &r2f(n(1), n(3), 11, 5)) {
            Ok(Some(Operand::Generic { value, .. })) => {
                assert_eq!(
                    value.ratio(),
                    Some((false, 1365_u32.into(), 4096_u32.into()))
                );
            }
            other => panic!("a p11x5 value: {other:?}"),
        }

        // A field not positive: float-format-nonpositive-field, whatever the rational.
        assert_eq!(
            evaluate("FLOAT.rat2float", &[int(1), int(0), int(0), int(8)]).expect("an evaluation"),
            nonpositive_field(&int(0), &int(8)).expect("an evaluation")
        );
    }

    /// kk:t827-rat2float-nonpositive-denominator (settled): `#Rat2Float(Num, Dem, P, E)` at a
    /// nonzero `Dem` is Rat2Float of the quotient `Num / Dem`, whatever `Dem`'s sign and whether
    /// or not the pair is in lowest terms. Its points: (1, -2, 53, 11) is -0.5, (0, -2, 53, 11)
    /// is 0.0 (the rational 0 has no sign), (-3, -1, 24, 8) is 3.0f and (2, 4, 53, 11) is 0.5;
    /// also (1, -3, 24, 8) is -0.33333334f, t537's inexact point negated. A zero denominator
    /// names no rational and t827 rules nothing there (its (7)): the unsupported-hook outcome,
    /// with no value, at (1, 0) and (0, 0), against (1, -2) and (0, -2), which differ only in the
    /// denominator and have values.
    #[test]
    fn rat2float_reads_the_pair_as_its_quotient() {
        let int = |value: i64| int_term(BigInt::from(value));
        let apply = |numerator: i64, denominator: i64, precision: i64, exponent_bits: i64| {
            evaluate(
                "FLOAT.rat2float",
                &[
                    int(numerator),
                    int(denominator),
                    int(precision),
                    int(exponent_bits),
                ],
            )
            .expect("an evaluation")
        };
        let b64 = |numerator: i64, denominator: i64| match apply(numerator, denominator, 53, 11) {
            BuiltinResult::Value(value) => match computed(&value) {
                KFloat::Binary64(value) => value.to_bits(),
                other => panic!("binary64: {other:?}"),
            },
            other => panic!("a value: {other:?}"),
        };
        let b32 = |numerator: i64, denominator: i64| match apply(numerator, denominator, 24, 8) {
            BuiltinResult::Value(value) => match computed(&value) {
                KFloat::Binary32(value) => value.to_bits(),
                other => panic!("binary32: {other:?}"),
            },
            other => panic!("a value: {other:?}"),
        };

        // t827's points.
        assert_eq!(b64(1, -2), (-0.5_f64).to_bits());
        assert_eq!(b64(0, -2), 0.0_f64.to_bits());
        assert_eq!(b32(-3, -1), 3.0_f32.to_bits());
        assert_eq!(b64(2, 4), 0.5_f64.to_bits());
        // The quotient's sign at an inexact rational, and a negative pair not in lowest terms.
        assert_eq!(b32(1, -3), (-0.333_333_34_f32).to_bits());
        assert_eq!(b64(-2, -4), 0.5_f64.to_bits());

        // A zero denominator: no value, the cause being the zero alone (the contrast above).
        for numerator in [1, 0] {
            let result = apply(numerator, 0, 53, 11);
            assert!(
                matches!(
                    &result,
                    BuiltinResult::Unsupported(UnsupportedHookReason::ArgumentOutOfRange { .. })
                ),
                "({numerator}, 0): {result:?}"
            );
        }
    }
}
