//! The `MINT` hooks: machine integers of a fixed width `W` (`domains.md`, "MInt").
//!
//! `MInt{W}` is "machine integers of arbitrary bit width represented in 2's complement": its
//! elements are the `2^W` bit patterns of width `W`, with no sign of their own. An operation reads
//! a pattern as its unsigned residue `u` in `[0, 2^W)`, or in two's complement as `s = u` when
//! `u < 2^(W-1)` and `s = u - 2^W` otherwise. A total operation on patterns that agrees with
//! `MInt2Unsigned` is arithmetic modulo `2^W`, which is what the declared `smt-hook`s (`bvadd`,
//! `bvmul`, `bvult`, `bvslt`, `bv2int`, `int2bv`, ...) describe. The backend's solver does not
//! interpret `MInt` (only `Int` and `Bool`), so it never applies these hooks: an `MInt`
//! application at a solver-visible position is an opaque value of its sort (`smt.rs`,
//! `hook_is_well_sorted`). The evaluator is therefore the only reading of these operations.
//!
//! Division and remainder are partial, and at a zero divisor K's text states neither a value nor
//! its absence (kk:t441-mint-division-by-zero): the open point mint-division-by-zero
//! ([`by_zero`]). SMT-LIB gives `bvudiv`, `bvurem`, `bvsdiv` and `bvsrem` values at a zero
//! divisor, but that totalization is never read as a K value: a partial symbol's translation is
//! approximate, and every solver decision over a partial term is taken under its `\ceil`. Where a
//! quotient exists the `smt-hook`s fix its rounding: signed division truncates toward zero and
//! the remainder (`bvsrem`, not `bvsmod`) has the dividend's sign. `MIN /sMInt -1` has a value,
//! `MIN`: the quotient `2^(W-1)` has the pattern of `MIN`, and the result carries no sign. The
//! shifts read their amount unsigned and have a value for every amount: a shift by `W` or more
//! moves every bit out, giving 0, or all sign bits for `>>aMInt` (`bvshl`, `bvlshr`, `bvashr`).
//!
//! A domain value of `MInt{W}` holds its canonical text `<u>p<D>`, `D` the digits of the sort's
//! width argument (`Term::domain_value_of`), so the hooks read the residue from that text and
//! write their results in it, from the residue itself (`Term::mint_of_residue`).

use super::{Stated, Undefinedness};
use std::cmp::Ordering;

use num_bigint::{BigInt, BigUint, Sign};
use num_traits::{One, ToPrimitive, Zero};

use super::{
    BuiltinError, BuiltinResult, HookResult, MAX_INT_RESULT_BITS, UnsupportedHookReason, bool_term,
    describe_int, expect_arity, int_term, read_int, result_size_limit,
};
use crate::open_point::{self, OpenPoint};
use crate::term::{MIntWidth, Sort, Term, TermKind, mint_width, mint_width_digits};

/// `total`: the application's symbol is declared `total`, which the conversions read at a sort
/// that names no width ([`no_width_conversion`]), at width 0 ([`width_zero`]) and where no sentence
/// names the value ([`unnamed`]): only there does the answer depend on it, so only there is it
/// read ([`declared`]).
pub(super) fn evaluate(
    hook: &str,
    arguments: &[Term],
    result_sort: Option<&Sort>,
    total: super::Totality,
) -> HookResult<BuiltinResult> {
    match hook {
        "MINT.integer" => integer(arguments, result_sort, total),
        "MINT.bitwidth" => bitwidth(arguments, total),
        "MINT.svalue" => reading(hook, arguments, |word| word.signed()),
        "MINT.uvalue" => reading(hook, arguments, |word| BigInt::from(word.residue.clone())),
        "MINT.add" => wrapping(hook, "+MInt", arguments, |left, right| left + right),
        "MINT.sub" => wrapping(hook, "-MInt", arguments, |left, right| left - right),
        "MINT.mul" => wrapping(hook, "*MInt", arguments, |left, right| left * right),
        "MINT.neg" => wrapping_unary(hook, "--MInt", arguments, |value| -value),
        "MINT.not" => wrapping_unary(hook, "~MInt", arguments, |value| -value - 1),
        "MINT.and" => bitwise(hook, arguments, |left, right| left & right),
        "MINT.or" => bitwise(hook, arguments, |left, right| left | right),
        "MINT.xor" => bitwise(hook, arguments, |left, right| left ^ right),
        "MINT.eq" => equality(hook, arguments, true),
        "MINT.ne" => equality(hook, arguments, false),
        "MINT.ult" => order(hook, arguments, Reading::Unsigned, Ordering::is_lt),
        "MINT.ule" => order(hook, arguments, Reading::Unsigned, Ordering::is_le),
        "MINT.ugt" => order(hook, arguments, Reading::Unsigned, Ordering::is_gt),
        "MINT.uge" => order(hook, arguments, Reading::Unsigned, Ordering::is_ge),
        "MINT.slt" => order(hook, arguments, Reading::Signed, Ordering::is_lt),
        "MINT.sle" => order(hook, arguments, Reading::Signed, Ordering::is_le),
        "MINT.sgt" => order(hook, arguments, Reading::Signed, Ordering::is_gt),
        "MINT.sge" => order(hook, arguments, Reading::Signed, Ordering::is_ge),
        "MINT.udiv" => unsigned_division(hook, arguments, |left, right| left / right),
        "MINT.urem" => unsigned_division(hook, arguments, |left, right| left % right),
        "MINT.sdiv" => signed_division(hook, "/sMInt", arguments, |left, right| left / right),
        "MINT.srem" => signed_division(hook, "%sMInt", arguments, |left, right| left % right),
        "MINT.shl" => shift_left(arguments),
        "MINT.lshr" => shift_right(hook, ">>lMInt", arguments, Reading::Unsigned),
        "MINT.ashr" => shift_right(hook, ">>aMInt", arguments, Reading::Signed),
        "MINT.smax" => extremum(hook, arguments, Reading::Signed, Ordering::is_gt),
        "MINT.smin" => extremum(hook, arguments, Reading::Signed, Ordering::is_lt),
        "MINT.umax" => extremum(hook, arguments, Reading::Unsigned, Ordering::is_gt),
        "MINT.umin" => extremum(hook, arguments, Reading::Unsigned, Ordering::is_lt),
        "MINT.pow" => power(arguments, total),
        "MINT.round" => round(arguments, result_sort, total),
        "MINT.MInt2bytes" => to_bytes(arguments, total),
        _ => Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::NotImplemented,
        )),
    }
}

/// A literal of a machine-integer sort with a width: the sort, its width (`None` beyond `u64`),
/// and the unsigned residue in `[0, 2^W)`.
#[derive(Debug)]
pub(super) struct Word {
    pub(super) sort: Sort,
    pub(super) width: Option<u64>,
    pub(super) residue: BigUint,
}

impl Word {
    /// The width `W`, also beyond `u64`, where it is read from the sort's width digits.
    fn width_value(&self) -> BigUint {
        self.width.map_or_else(
            || {
                mint_width_digits(&self.sort)
                    .and_then(|digits| digits.parse().ok())
                    .expect("a literal's sort has a numeral width")
            },
            BigUint::from,
        )
    }

    /// The two's-complement reading: the residue, less `2^W` when its top bit (bit `W - 1`) is
    /// set. The single element of `MInt{0}` reads 0.
    pub(super) fn signed(&self) -> BigInt {
        match self.width {
            Some(width) if width > 0 && self.residue.bits() == width => {
                BigInt::from(self.residue.clone()) - (BigInt::one() << width)
            }
            _ => BigInt::from(self.residue.clone()),
        }
    }
}

/// The width of a machine-integer sort as a literal's sort reads it: `Some(Some(w))` for `w`
/// bits, `Some(None)` beyond `u64`, and `None` when the sort has no literals (no numeral width,
/// a sort variable, or no machine-integer sort).
fn literal_width(sort: &Sort) -> Option<Option<u64>> {
    match mint_width(sort)? {
        MIntWidth::Bits(width) => Some(Some(width)),
        MIntWidth::Unrepresentable => Some(None),
        MIntWidth::NoWidth => None,
    }
}

/// The machine integer `term` denotes, when it is a domain value of a machine-integer sort with a
/// width in its canonical text: the decimal residue without a leading zero, `p`, and the digits
/// of the sort's width. A machine-integer sort holds each element in that one text, so another
/// text (`01p8`) is no element of it but a token of a sort that only shares its name, whose
/// texts are distinct elements; reading it as the residue it spells would make two such tokens
/// one machine integer.
pub(super) fn read_mint(term: &Term) -> Option<Word> {
    let TermKind::DomainValue { sort, value } = term.kind() else {
        return None;
    };
    let width = literal_width(sort)?;
    let (residue, digits) = value.as_utf8().ok()?.split_once('p')?;
    if digits != mint_width_digits(sort)?
        || residue.is_empty()
        || !residue.bytes().all(|byte| byte.is_ascii_digit())
        || (residue.len() > 1 && residue.starts_with('0'))
    {
        return None;
    }
    let residue: BigUint = residue.parse().ok()?;
    if width.is_some_and(|width| residue.bits() > width) {
        return None;
    }
    Some(Word {
        sort: *sort,
        width,
        residue,
    })
}

/// Both operands of a binary hook, when both are literals; literals of two sorts are an
/// ill-sorted application, which no loaded definition holds.
fn read_pair(hook: &str, arguments: &[Term]) -> HookResult<Option<(Word, Word)>> {
    expect_arity(hook, arguments, 2)?;
    let (Some(left), Some(right)) = (read_mint(&arguments[0]), read_mint(&arguments[1])) else {
        return Ok(None);
    };
    if left.sort != right.sort {
        return Err(BuiltinError::UnexpectedSort {
            hook: hook.into(),
            expected: left.sort,
            actual: right.sort,
        }
        .into());
    }
    Ok(Some((left, right)))
}

/// The literal of `sort` whose residue is `residue`, in canonical text: the one route by which
/// a hook writes an `MInt` value (the `BYTES` MInt variants' results included).
pub(super) fn word_term(sort: &Sort, residue: &BigUint) -> Term {
    Term::mint_of_residue(*sort, residue)
}

/// The residue of `value` modulo `2^width` (no `width`: beyond `u64`), or `None` when computing
/// it needs `2^width` and `width` exceeds `limit` bits: a negative value wraps to `2^W` less its
/// magnitude's residue, a decimal of about `W` bits.
fn wrap(value: &BigInt, width: Option<u64>, limit: u64) -> Option<BigUint> {
    let magnitude = value.magnitude();
    let residue = match width {
        Some(width) if magnitude.bits() > width => magnitude & ((BigUint::one() << width) - 1u8),
        _ => magnitude.clone(),
    };
    if value.sign() != Sign::Minus || residue.is_zero() {
        return Some(residue);
    }
    let width = width.filter(|&width| width <= limit)?;
    Some((BigUint::one() << width) - residue)
}

/// The refusal of a result that wraps to a decimal of about `W` bits, above `limit`.
fn too_large(operation: &str, sort: &Sort, limit: u64) -> BuiltinResult {
    let digits = mint_width_digits(sort).unwrap_or("?");
    BuiltinResult::Unsupported(UnsupportedHookReason::ResultTooLarge {
        detail: format!("{operation} at width {digits} needs more than {limit} bits"),
    })
}

/// The bound on a result computed from operands of `bits` bits in all.
fn limit(bits: u64) -> u64 {
    result_size_limit(super::bounded_floor(MAX_INT_RESULT_BITS), bits)
}

/// Whether the symbol of the application under evaluation is declared `total`, `total` its
/// totality, read at the step whose answer depends on it (kk:t400's rule: a reading is asked
/// only where the answer changes with it). A totality that rests on `functional{}()` alone is
/// asked through the application's scope (`super::declared_total`), which [`evaluate`]'s
/// dispatch enters with this totality, so the application's other sites and its provider's
/// record read the same answer.
fn declared(total: super::Totality) -> bool {
    match total {
        super::Totality::Stated(total) => total,
        super::Totality::RestsOnFunctionalAttribute => super::declared_total(),
    }
}

/// The ticket under which a hook whose width comes from a machine-integer sort that names no
/// width is withheld ([`no_width`]).
pub(super) const NO_WIDTH_TICKET: &str = "KK-KRUST-L3-MINT-NO-WIDTH";

/// The outcome of `operation` at a machine-integer sort whose argument names no width
/// (`MInt{Foo}`), withheld under [`NO_WIDTH_TICKET`]: the application is left unevaluated, and
/// nothing is claimed of its definedness, whatever its declaration says.
///
/// No entry answers the case. kk:t800-mint-kore-width (8) gives such a sort no width under any
/// reading and leaves what a hook gives there to kk:t207-hook-result-sort (7). The row
/// hook-at-declared-sort decides (7) `hook-carries`, the library operation at the declared
/// sorts, whose scope gives no value where the library operation's stated value at the arguments
/// is no element of the declared sort, or an argument is no element of the operation's. Here
/// the library states no value at all: each `MINT` hook's description is in terms of the width.
/// And the instance fails kk:t454-sort-parametric-hook-signature's test (it passes a `MINT` hook
/// only where the width sort writes a width, kk:t800-mint-kore-width (3)), which the same row
/// sends to kk:t405-hook-attribute B's third kind as "no answer of this row's". Each entry sends
/// the case to the other, so neither its value nor its definedness is read here.
pub(super) fn no_width(operation: &str) -> BuiltinResult {
    BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
        detail: format!(
            "{operation} at a machine-integer sort whose argument names no width: no entry \
             answers it (kk:t800-mint-kore-width (8), kk:t207-hook-result-sort (7)); ticket \
             {NO_WIDTH_TICKET}"
        ),
        defined: false,
        defined_at_defined_arguments: false,
        point: None,
    })
}

/// `operation`, one of `Int2MInt`, `roundMInt` and `bitwidthMInt`, at an instance where a
/// position the library's signature holds `MInt{Width}` at is a sort that names no width
/// (kk:t823-mint-no-width, settled). The hook states nothing there. Where the symbol is declared
/// `total`, its functional axiom gives the application exactly one value, which no sentence names
/// (kk:t296-total-silent-hook's form): left unevaluated, defined at defined arguments, and no
/// reading is taken. Where it is not, whether it has a value is kk:t468-rand-uuid-results' point
/// (t823 (9)), read at `at` ([`undescribed_rest`]).
///
/// Where the totality rests on `functional{}()` alone and a strict run takes no reading of
/// kk:t397-functional-attribute-alone, the run lacks that point first: t468's point is asked only
/// under t397's readings other than `functional-axiom`, so the run stops at t397's point, at `at`,
/// and asks nothing of t468 (a8's ruling, 2026-12-02; once a stop names a set of points, it is
/// {t397, t468}).
pub(super) fn no_width_conversion(
    operation: &str,
    total: super::Totality,
    at: &Term,
) -> HookResult<BuiltinResult> {
    let stops = open_point::stops();
    if !declared(total) {
        if let Some(point) = open_point::stopped_since(&stops) {
            return Err(super::BuiltinError::OpenPoint {
                point,
                term: at.clone(),
            }
            .into());
        }
        return undescribed_rest(at);
    }
    Ok(unnamed(
        format!(
            "{operation} at a machine-integer sort whose argument names no width: the hook states \
             nothing, and the functional axiom gives one value no sentence names \
             (kk:t823-mint-no-width)"
        ),
        true,
    ))
}

/// An application of a hooked symbol declared `function` and not `total`, at an instance whose
/// signature K's text describes nowhere: here a `MINT` or MInt-variant hook whose value K's text
/// states through a width, at a sort that names no width (kk:t823-mint-no-width (3), (9)). The
/// hook states nothing there, the function declaration bounds the application to at most one
/// value, and whether it has one is kk:t468-rand-uuid-results' point, to which
/// kk:t405-hook-attribute (14) routes such a hook (a8's ruling, 2026-11-30): registry row
/// random-and-uuid-results, decided `rest`, which states the application's own value or none in
/// each interpretation. That is the application left unevaluated, its definedness unknown, so a
/// default-mode run takes `rest` and records it, a strict run stops at `at`, and work in no scope
/// withholds ([`super::at_open_point`]). krust computes nothing under the other readings
/// (`closure-none`, `any-member`).
pub(super) fn undescribed_rest(at: &Term) -> HookResult<BuiltinResult> {
    let point = OpenPoint::RANDOM_AND_UUID_RESULTS;
    // The row is decided `rest` by its default, which reads no fact of the instance.
    let reading = open_point::chosen_reading(point, false);
    super::at_open_point(point, &[reading], at, || {
        (reading? == open_point::REST).then_some(Stated::Nothing)
    })
}

/// `Int2MInt`: its argument modulo `2^W`, `W` the width of the application's sort. Without a
/// declared result sort there is no width, and at a sort whose width is a sort variable it is
/// not fixed yet; a sort `MInt{Foo}` has no width at all, so the description gives no value
/// there ([`no_width_conversion`]).
fn integer(
    arguments: &[Term],
    result_sort: Option<&Sort>,
    total: super::Totality,
) -> HookResult<BuiltinResult> {
    expect_arity("MINT.integer", arguments, 1)?;
    let Some(sort) = result_sort else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let width = match mint_width(sort) {
        None => return Ok(BuiltinResult::NotApplicable),
        Some(MIntWidth::NoWidth) => {
            return no_width_conversion("Int2MInt", total, &arguments[0]);
        }
        Some(MIntWidth::Bits(width)) => Some(width),
        Some(MIntWidth::Unrepresentable) => None,
    };
    let Some(value) = read_int(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let limit = limit(value.bits());
    match wrap(&value, width, limit) {
        // The width is the result sort's, which no literal reaches.
        Some(residue) => by_name(
            &arguments[0],
            BuiltinResult::Value(word_term(sort, &residue)),
        ),
        None => Ok(too_large(
            &format!("Int2MInt({})", describe_int(&value)),
            sort,
            limit,
        )),
    }
}

/// `bitwidthMInt`: the width of its argument's sort, which every element of the sort has, so
/// any argument of a sort with a numeral width gives it. A sort `MInt{Foo}` has no width, so the
/// description gives no value there ([`no_width_conversion`]). A literal argument marks its
/// sort's width under every reading (kk:t800-mint-kore-width (3a)); over any other argument the
/// width is the one the sort's name writes, the reading `by-name` ([`by_name`]).
fn bitwidth(arguments: &[Term], total: super::Totality) -> HookResult<BuiltinResult> {
    expect_arity("MINT.bitwidth", arguments, 1)?;
    let sort = arguments[0].sort();
    let result = match mint_width(&sort) {
        None => return Ok(BuiltinResult::NotApplicable),
        Some(MIntWidth::NoWidth) => {
            return no_width_conversion("bitwidthMInt", total, &arguments[0]);
        }
        Some(MIntWidth::Bits(width)) => BuiltinResult::Value(int_term(BigInt::from(width))),
        Some(MIntWidth::Unrepresentable) => {
            let digits = mint_width_digits(&sort).expect("a numeral width has digits");
            BuiltinResult::Value(int_term(
                digits.parse().expect("width digits are a decimal numeral"),
            ))
        }
    };
    if read_mint(&arguments[0]).is_some() {
        return Ok(result);
    }
    by_name(&arguments[0], result)
}

/// `MInt2Signed` and `MInt2Unsigned`: a reading of a literal as an `Int`.
fn reading(
    hook: &str,
    arguments: &[Term],
    read: impl FnOnce(&Word) -> BigInt,
) -> HookResult<BuiltinResult> {
    expect_arity(hook, arguments, 1)?;
    Ok(read_mint(&arguments[0])
        .map(|word| int_term(read(&word)))
        .into())
}

/// A binary operation on the residues, reduced modulo `2^W`.
fn wrapping(
    hook: &str,
    operation: &str,
    arguments: &[Term],
    apply: impl FnOnce(BigInt, BigInt) -> BigInt,
) -> HookResult<BuiltinResult> {
    let Some((left, right)) = read_pair(hook, arguments)? else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let limit = limit(left.residue.bits().saturating_add(right.residue.bits()));
    let value = apply(left.residue.into(), right.residue.into());
    Ok(match wrap(&value, left.width, limit) {
        Some(residue) => BuiltinResult::Value(word_term(&left.sort, &residue)),
        None => too_large(operation, &left.sort, limit),
    })
}

/// A unary operation on the residue, reduced modulo `2^W`.
fn wrapping_unary(
    hook: &str,
    operation: &str,
    arguments: &[Term],
    apply: impl FnOnce(BigInt) -> BigInt,
) -> HookResult<BuiltinResult> {
    expect_arity(hook, arguments, 1)?;
    let Some(word) = read_mint(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let limit = limit(word.residue.bits());
    let value = apply(word.residue.into());
    Ok(match wrap(&value, word.width, limit) {
        Some(residue) => BuiltinResult::Value(word_term(&word.sort, &residue)),
        None => too_large(operation, &word.sort, limit),
    })
}

/// A quotient or a modulus at the zero divisor `divisor`, the open point mint-division-by-zero
/// (kk:t441-mint-division-by-zero): K's text states neither a value nor its absence there, for
/// any of `/sMInt`, `%sMInt`, `/uMInt` and `%uMInt` ((3), (4)). The registry's default is
/// `no-value`: none of the four has a value at a zero divisor, as `/Int` and `%Int`, whose machine
/// counterparts they are, have none. The reading is taken as `super::at_open_point` says (a
/// default-mode run takes and records it, a strict run stops, work that holds in every reading
/// leaves the application unevaluated).
fn by_zero(divisor: &Term) -> HookResult<BuiltinResult> {
    let point = OpenPoint::MINT_DIVISION_BY_ZERO;
    // The parameter has a default, which reads no fact of the instance.
    let reading = open_point::chosen_reading(point, false);
    super::at_open_point(point, &[reading], divisor, || match reading? {
        open_point::NO_VALUE => Some(Stated::Answer(BuiltinResult::Bottom(Undefinedness::Stated))),
        // No other reading reaches this site: mint-division-by-zero is not among the parameters
        // whose sites compute by a named reading (`open_point::ALTERNATIVE_READINGS`), so the
        // reading is the registry's default. Were one to, krust computes no value for it.
        _ => None,
    })
}

/// kk:t800-mint-kore-width's reading `by-name`: the width of `SortMInt{X}` is the numeral `X`'s
/// name writes after `Sort` (`Sort64` writes 64), the registry's default (row mint-kore-width).
pub(super) const BY_NAME: open_point::ParameterReading =
    open_point::parameter_reading!(OpenPoint::MINT_KORE_WIDTH, "by-name");

/// `result`, computed at a machine-integer sort's width where no literal of that sort reaches the
/// application (the result sort of `Int2MInt`, `roundMInt`, `lengthMInt` and `size(L)`, the
/// argument sort of `bitwidthMInt` over a term that is no literal), the open point
/// mint-kore-width (kk:t800-mint-kore-width (5)). Its registry row is decided `by-name`, the width
/// the sort's name writes, but the entry is not settled: a default-mode run takes that reading
/// and records it, a strict run stops, and work in no scope withholds
/// ([`super::at_open_point`]). Where a literal of the sort reaches the application its width is
/// the sort's under every reading ((3a), (4)), and no site calls this.
pub(super) fn by_name(at: &Term, result: BuiltinResult) -> HookResult<BuiltinResult> {
    let point = OpenPoint::MINT_KORE_WIDTH;
    // The parameter has a default, which reads no fact of the instance.
    let reading = open_point::chosen_reading(point, false);
    super::at_open_point(point, &[reading], at, || {
        // Only `by-name` is computed: krust reads no width from `nat` (`by-nat`), and `rest`
        // gives the sort no width at all.
        (reading? == BY_NAME.reading).then_some(Stated::Answer(result))
    })
}

/// `/uMInt` and `%uMInt` (`apply`): floor division and remainder of the residues; a zero
/// divisor is the open point [`by_zero`]. Both results are below the dividend, so below `2^W`.
fn unsigned_division(
    hook: &str,
    arguments: &[Term],
    apply: impl FnOnce(&BigUint, &BigUint) -> BigUint,
) -> HookResult<BuiltinResult> {
    let Some((left, right)) = read_pair(hook, arguments)? else {
        return Ok(BuiltinResult::NotApplicable);
    };
    if right.residue.is_zero() {
        return by_zero(&arguments[1]);
    }
    Ok(BuiltinResult::Value(word_term(
        &left.sort,
        &apply(&left.residue, &right.residue),
    )))
}

/// `/sMInt` and `%sMInt` (`apply`): the quotient truncated toward zero, and the remainder with
/// the dividend's sign, of the two's-complement readings, reduced modulo `2^W`; a zero divisor is
/// the open point [`by_zero`]. `MIN /sMInt -1` is the quotient `2^(W-1)` reduced, `MIN`.
fn signed_division(
    hook: &str,
    operation: &str,
    arguments: &[Term],
    apply: impl FnOnce(BigInt, BigInt) -> BigInt,
) -> HookResult<BuiltinResult> {
    let Some((left, right)) = read_pair(hook, arguments)? else {
        return Ok(BuiltinResult::NotApplicable);
    };
    if right.residue.is_zero() {
        return by_zero(&arguments[1]);
    }
    // A negative quotient or remainder needs a negative operand, whose residue has `W` bits, so
    // the bound is at least `2W` and its wrap is always computed; `wrap` checks it all the same.
    let limit = limit(left.residue.bits().saturating_add(right.residue.bits()));
    let value = apply(left.signed(), right.signed());
    Ok(match wrap(&value, left.width, limit) {
        Some(residue) => BuiltinResult::Value(word_term(&left.sort, &residue)),
        None => too_large(operation, &left.sort, limit),
    })
}

/// `<<MInt`: the residue times `2^amount`, modulo `2^W`, the amount read unsigned. Only the bits
/// below `W - amount` stay, so an amount of `W` or more gives 0 without computing `2^amount`. A
/// result wider than the bound on the integers the backend computes is refused before it is
/// built, as `<<Int`'s is.
fn shift_left(arguments: &[Term]) -> HookResult<BuiltinResult> {
    let Some((value, amount)) = read_pair("MINT.shl", arguments)? else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let zero = || {
        Ok(BuiltinResult::Value(word_term(
            &value.sort,
            &BigUint::zero(),
        )))
    };
    // The bits that stay are those below `W - amount`: none for an amount of `W` or more.
    let width = value.width_value();
    if amount.residue >= width {
        return zero();
    }
    let room = width - &amount.residue;
    let kept = match room.to_u64() {
        Some(room) if value.residue.bits() > room => {
            &value.residue & ((BigUint::one() << room) - 1u8)
        }
        _ => value.residue.clone(),
    };
    if kept.is_zero() {
        return zero();
    }
    let limit = limit(value.residue.bits().saturating_add(amount.residue.bits()));
    let Some(shift) = amount
        .residue
        .to_u64()
        .filter(|shift| kept.bits().saturating_add(*shift) <= limit)
    else {
        return Ok(too_large("<<MInt", &value.sort, limit));
    };
    Ok(BuiltinResult::Value(word_term(
        &value.sort,
        &(kept << shift),
    )))
}

/// `>>lMInt` (`Unsigned`) and `>>aMInt` (`Signed`): the reading of the value divided by
/// `2^amount` and rounded down, modulo `2^W`, the amount read unsigned. An amount at least the
/// reading's bit length gives 0, or -1 (all sign bits) for a negative reading, without computing
/// `2^amount`.
fn shift_right(
    hook: &str,
    operation: &str,
    arguments: &[Term],
    reading: Reading,
) -> HookResult<BuiltinResult> {
    let Some((value, amount)) = read_pair(hook, arguments)? else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let read = match reading {
        Reading::Unsigned => BigInt::from(value.residue.clone()),
        Reading::Signed => value.signed(),
    };
    let shifted = match amount.residue.to_u64() {
        Some(shift) if shift < read.bits() => read >> shift,
        _ if read.sign() == Sign::Minus => -BigInt::one(),
        _ => BigInt::zero(),
    };
    // Only a negative reading wraps, and its residue has `W` bits, so the bound is at least `2W`
    // and the wrap is always computed; `wrap` checks it all the same.
    let limit = limit(value.residue.bits().saturating_add(amount.residue.bits()));
    Ok(match wrap(&shifted, value.width, limit) {
        Some(residue) => BuiltinResult::Value(word_term(&value.sort, &residue)),
        None => too_large(operation, &value.sort, limit),
    })
}

/// A bitwise operation on the residues, whose result has no bit at or above `W`.
fn bitwise(
    hook: &str,
    arguments: &[Term],
    apply: impl FnOnce(&BigUint, &BigUint) -> BigUint,
) -> HookResult<BuiltinResult> {
    Ok(read_pair(hook, arguments)?
        .map(|(left, right)| word_term(&left.sort, &apply(&left.residue, &right.residue)))
        .into())
}

/// `==MInt` (`equal`) and `=/=MInt`: two literals are one element exactly when their residues
/// are equal, and an argument is equal to itself whatever it denotes.
fn equality(hook: &str, arguments: &[Term], equal: bool) -> HookResult<BuiltinResult> {
    if let Some((left, right)) = read_pair(hook, arguments)? {
        return Ok(BuiltinResult::Value(bool_term(
            (left.residue == right.residue) == equal,
        )));
    }
    Ok(if arguments[0] == arguments[1] {
        BuiltinResult::Value(bool_term(equal))
    } else {
        BuiltinResult::NotApplicable
    })
}

/// How an ordering reads a pattern: as its residue `u`, or in two's complement as `s`.
#[derive(Clone, Copy)]
enum Reading {
    Unsigned,
    Signed,
}

/// An ordering of two literals, comparing `u` or `s` by `reading`.
fn order(
    hook: &str,
    arguments: &[Term],
    reading: Reading,
    holds: fn(Ordering) -> bool,
) -> HookResult<BuiltinResult> {
    Ok(read_pair(hook, arguments)?
        .map(|(left, right)| {
            bool_term(holds(match reading {
                Reading::Unsigned => left.residue.cmp(&right.residue),
                Reading::Signed => left.signed().cmp(&right.signed()),
            }))
        })
        .into())
}

/// `sMaxMInt`, `sMinMInt`, `uMaxMInt` and `uMinMInt` (kk:t560-mint-min-max): the operand whose
/// value under `reading` is the greater (`wins` is `is_gt`) or the lesser (`is_lt`). Each reading
/// is one-to-one from the bits, so at one value the operands are one machine integer, which is
/// the result; the result is always an operand, so no value lies outside the width.
fn extremum(
    hook: &str,
    arguments: &[Term],
    reading: Reading,
    wins: fn(Ordering) -> bool,
) -> HookResult<BuiltinResult> {
    Ok(read_pair(hook, arguments)?
        .map(|(left, right)| {
            let order = match reading {
                Reading::Unsigned => right.residue.cmp(&left.residue),
                Reading::Signed => right.signed().cmp(&left.signed()),
            };
            let kept = if wins(order) { right } else { left };
            word_term(&kept.sort, &kept.residue)
        })
        .into())
}

/// The bound on the work of a power modulo `2^W`: the product of the width and the exponent's
/// bit length, each step of square-and-multiply costing about one product of `W`-bit numbers.
const POWER_WORK_BITS: u64 = MAX_INT_RESULT_BITS;

/// `^MInt` (kk:t561-mint-pow): both operands read unsigned, so the exponent is never negative,
/// and the result is the machine integer congruent modulo `2^W` to the integer power `u(m)^u(n)`,
/// its residue, also where the power is `2^W` or more. At exponent 0 the power is the empty
/// product 1, at base 0 too. A base whose factor `2^k` reaches `2^W` within the exponent gives 0
/// without computing. Elsewhere the residue is computed by square-and-multiply modulo `2^W`,
/// refused where the width times the exponent's bit length exceeds [`POWER_WORK_BITS`], and at a
/// width beyond `u64`. A width of 0 is refused ([`width_zero`]).
fn power(arguments: &[Term], total: super::Totality) -> HookResult<BuiltinResult> {
    let Some((base, exponent)) = read_pair("MINT.pow", arguments)? else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let sort = base.sort;
    let value = |residue: BigUint| Ok(BuiltinResult::Value(word_term(&sort, &residue)));
    let width = base.width;
    if width == Some(0) {
        return Ok(width_zero("^MInt at width 0", declared(total)));
    }
    if exponent.residue.is_zero() || base.residue.is_one() {
        return value(BigUint::one());
    }
    if base.residue.is_zero() {
        return value(BigUint::zero());
    }
    let Some(width) = width else {
        return Ok(too_large("^MInt", &sort, POWER_WORK_BITS));
    };
    // `base = 2^k * odd`: the power has the factor `2^(k * exponent)`, so 0 modulo `2^W` once
    // `k * exponent >= W`.
    let twos = base.residue.trailing_zeros().unwrap_or(0);
    if BigUint::from(twos) * &exponent.residue >= BigUint::from(width) {
        return value(BigUint::zero());
    }
    if width.saturating_mul(exponent.residue.bits()) > POWER_WORK_BITS {
        return Ok(too_large("^MInt", &sort, POWER_WORK_BITS));
    }
    let modulus = BigUint::one() << width;
    value(base.residue.modpow(&exponent.residue, &modulus))
}

/// The width of a machine-integer sort with a numeral width, also beyond `u64`; `None` at a sort
/// without one.
fn numeral_width(sort: &Sort) -> Option<BigUint> {
    match mint_width(sort)? {
        MIntWidth::Bits(width) => Some(BigUint::from(width)),
        MIntWidth::Unrepresentable => mint_width_digits(sort)?.parse().ok(),
        MIntWidth::NoWidth => None,
    }
}

/// The application left unevaluated where `total` gives it exactly one value that no sentence
/// names (kk:t14-total-no-equation's shape): defined where the symbol is declared `total` and
/// every argument is defined, its definedness unknown elsewhere.
fn unnamed(detail: String, total: bool) -> BuiltinResult {
    BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
        detail,
        defined: total && super::arguments_defined(),
        defined_at_defined_arguments: total,
        point: None,
    })
}

/// The ticket under which a `MINT` or `LIST` MInt hook refuses a width of 0.
pub(super) const WIDTH_ZERO_TICKET: &str = "MINTLIST-WIDTH-ZERO";

/// The refusal of `application` at a machine-integer sort of width 0, left unevaluated as
/// [`unnamed`] leaves it. No entry rules that width: kk:t800-mint-kore-width (8) leaves the width
/// sort `Sort0{}` unruled, and kk:t562-mint-round (6) the width 0 of `roundMInt`, so a value
/// computed there, `0p0` among them, would rest on a width the text does not give the sort.
pub(super) fn width_zero(application: &str, total: bool) -> BuiltinResult {
    unnamed(
        format!(
            "{application}: a width of 0 is not ruled (kk:t800-mint-kore-width (8)); ticket \
             {WIDTH_ZERO_TICKET}"
        ),
        total,
    )
}

/// `roundMInt` (kk:t562-mint-round) from `MInt{N2}`, its operand's sort, to `MInt{N1}`, the
/// application's sort (kk:t454-sort-parametric-hook-signature (3)). At `N1 < N2` the result keeps
/// the low `N1` bits, unsigned value `u(m) mod 2^N1`; at `N1 > N2` it is zero-extended, unsigned
/// value `u(m)`, whatever the operand's top bit. At `N1 = N2` neither sentence speaks: the text
/// states exactly one value and names none (t562 (4)), so the application is left unevaluated,
/// not read as the identity. A width of 0 at either side is not ruled (t562 (6)): refused
/// ([`width_zero`]), left unevaluated likewise.
fn round(
    arguments: &[Term],
    result_sort: Option<&Sort>,
    total: super::Totality,
) -> HookResult<BuiltinResult> {
    expect_arity("MINT.round", arguments, 1)?;
    let Some(sort) = result_sort else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let target = match mint_width(sort) {
        None => return Ok(BuiltinResult::NotApplicable),
        Some(MIntWidth::NoWidth) => {
            return no_width_conversion("roundMInt", total, &arguments[0]);
        }
        Some(_) => numeral_width(sort).expect("a numeral width"),
    };
    // A source sort that names no width (`roundMInt{Sort8, SortW}(Y)`) is kk:t823-mint-no-width's
    // too: the operand is no machine integer K's text describes, so it is never read as one, and
    // the application at any operand of that sort is what [`no_width_conversion`] gives.
    if let Some(MIntWidth::NoWidth) = mint_width(&arguments[0].sort()) {
        return no_width_conversion("roundMInt", total, &arguments[0]);
    }
    let Some(word) = read_mint(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let source = word.width_value();
    if target.is_zero() || source.is_zero() {
        return Ok(width_zero(
            &format!("roundMInt from width {source} to width {target} (kk:t562-mint-round (6))"),
            declared(total),
        ));
    }
    if target == source {
        return Ok(unnamed(
            format!(
                "roundMInt at one width, {target}: the text states one value and names none \
                 (kk:t562-mint-round (4))"
            ),
            declared(total),
        ));
    }
    // Narrower: the low `N1` bits. A residue of more than `N1` bits has at most `N2` bits, so
    // `N1` is then below a `u64` bit count.
    let residue = match target.to_u64() {
        Some(target) if word.residue.bits() > target => {
            &word.residue & ((BigUint::one() << target) - 1u8)
        }
        _ => word.residue,
    };
    // The target width is the result sort's, which no literal reaches.
    by_name(
        &arguments[0],
        BuiltinResult::Value(word_term(sort, &residue)),
    )
}

/// The one width, in bits, at which `MInt2Bytes`'s value is stated: 256, written as 32 bytes.
const MINT2BYTES_WIDTH: u64 = 256;

/// `MInt2Bytes` (kk:t473-mint-bytes-conversion): at width 256, the 32 bytes of the operand's
/// bits, most significant byte first. At every other width the symbol, declared `total`, has
/// exactly one value and no sentence names it, so the application is left unevaluated.
fn to_bytes(arguments: &[Term], total: super::Totality) -> HookResult<BuiltinResult> {
    expect_arity("MINT.MInt2bytes", arguments, 1)?;
    let Some(word) = read_mint(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    if word.width != Some(MINT2BYTES_WIDTH) {
        return Ok(unnamed(
            format!(
                "MInt2Bytes at width {}: the text names a value at width 256 only \
                 (kk:t473-mint-bytes-conversion)",
                word.width_value()
            ),
            declared(total),
        ));
    }
    let length = usize::try_from(MINT2BYTES_WIDTH / 8).expect("32 fits");
    // At least one byte, 0 for the zero residue, and at most 32: the residue has 256 bits.
    let digits = word.residue.to_bytes_be();
    let mut bytes = vec![0_u8; length - digits.len()];
    bytes.extend_from_slice(&digits);
    Ok(BuiltinResult::Value(super::bytes::bytes_term(&bytes)))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Only a machine integer's canonical text is read as one, also without a definition: `01p8`
    /// is no text a sort hooked `MINT.MInt` holds, so `==MInt` and `MInt2Unsigned` do not read it
    /// as the residue 1 it spells, while `0p8` and `1p8` read as 0 and 1.
    #[test]
    fn only_a_canonical_literal_is_read_as_a_machine_integer() {
        let sort = Sort::application(k_rust_kore::names::MINT_SORT, vec![Sort::simple("Sort8")]);
        let literal = |text: &str| Term::raw_domain_value(sort, text);
        for text in ["01p8", "00p8", "001p8"] {
            assert!(read_mint(&literal(text)).is_none(), "{text}");
        }
        for (text, residue) in [("0p8", 0_u32), ("1p8", 1), ("255p8", 255)] {
            assert_eq!(
                read_mint(&literal(text)).map(|word| word.residue),
                Some(BigUint::from(residue)),
                "{text}"
            );
        }
        assert_eq!(
            evaluate(
                "MINT.eq",
                &[literal("01p8"), literal("1p8")],
                None,
                crate::builtin::Totality::Stated(true)
            )
            .unwrap(),
            BuiltinResult::NotApplicable
        );
        assert_eq!(
            evaluate(
                "MINT.uvalue",
                &[literal("01p8")],
                None,
                crate::builtin::Totality::Stated(true)
            )
            .unwrap(),
            BuiltinResult::NotApplicable
        );
    }

    /// kk:t441-mint-division-by-zero: each of `/sMInt`, `%sMInt`, `/uMInt` and `%uMInt` at a zero
    /// divisor is the open point mint-division-by-zero. A strict run stops there; a default-mode
    /// run takes the default `no-value` and records it: none of the four has a value
    /// (`7p8 %uMInt 0p8` and `255p8 %sMInt 0p8` have none, as `7p8 /uMInt 0p8` has none).
    #[test]
    fn a_division_by_zero_is_the_point_mint_division_by_zero() {
        use crate::builtin::open_point_scopes::assert_reads;
        use crate::open_point::NO_VALUE;
        let sort = Sort::application(k_rust_kore::names::MINT_SORT, vec![Sort::simple("Sort8")]);
        let literal = |text: &str| Term::raw_domain_value(sort, text);
        let point = OpenPoint::MINT_DIVISION_BY_ZERO;
        for dividend in ["7p8", "255p8", "0p8"] {
            let operands = [literal(dividend), literal("0p8")];
            for hook in ["MINT.urem", "MINT.srem", "MINT.udiv", "MINT.sdiv"] {
                assert_reads(
                    point,
                    NO_VALUE,
                    &BuiltinResult::Bottom(Undefinedness::Stated),
                    || {
                        evaluate(
                            hook,
                            &operands,
                            None,
                            crate::builtin::Totality::Stated(false),
                        )
                    },
                );
            }
        }
    }

    /// A totality that rests on `functional{}()` alone (kk:t397-functional-attribute-alone) is
    /// read only where the answer depends on it (kk:t400's rule). `bitwidthMInt` at a sort whose
    /// width is 8 is 8 whatever the declaration, so a strict run opens nothing there. The
    /// contrast differs only in the sort's width: at `MInt{SortFoo}`, which names none, the
    /// application is left unevaluated, defined at defined arguments exactly where the symbol is
    /// total (kk:t823-mint-no-width), so the strict run opens kk:t397's point there and, taking
    /// no reading, stops there: whether the application has a value is
    /// kk:t468-rand-uuid-results' point (t823 (9), kk:t405-hook-attribute (14)) only under t397's
    /// readings other than `functional-axiom`, so t397's is the point the run lacks first, and
    /// t468's is not asked (a8's ruling, 2026-12-02).
    #[test]
    fn a_functional_attribute_alone_is_read_only_where_the_machine_integer_answer_depends_on_it() {
        use crate::builtin::{Application, Totality};
        use crate::open_point::{OpenPoint, ReadingMode, ReadingScope};
        use crate::stop::Unwind;
        let rests = Totality::RestsOnFunctionalAttribute;
        let bitwidth = |width: &str| {
            let sort = Sort::application(k_rust_kore::names::MINT_SORT, vec![Sort::simple(width)]);
            let arguments = [Term::raw_domain_value(sort, "1p8")];
            let scope = ReadingScope::enter(ReadingMode::Strict);
            let result = {
                let _application = Application::enter(rests, &arguments);
                evaluate("MINT.bitwidth", &arguments, None, rests)
            };
            (result, scope.opened())
        };
        let (result, opened) = bitwidth("Sort8");
        assert!(
            matches!(&result, Ok(BuiltinResult::Value(value)) if *value == int_term(BigInt::from(8))),
            "{result:?}"
        );
        assert_eq!(opened, None);
        let (result, opened) = bitwidth("SortFoo");
        // The stop names t397's point alone until a stop can name a set of points (STOPSET);
        // then it is {functional-attribute-meaning, random-and-uuid-results}.
        assert!(
            matches!(
                &result,
                Err(Unwind::Fail(error)) if matches!(
                    &**error,
                    BuiltinError::OpenPoint { point, .. }
                        if *point == OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING
                )
            ),
            "{result:?}"
        );
        assert_eq!(opened, Some(OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING));
    }
}
