//! Open points: the named parameters of KCore's registry (`kcore/open-points.toml`), each a
//! place where K's text admits several readings of a step, and how a run reads one.
//!
//! Each such place is a [`Parameter`]: a stable name, the catalogue entry that rules on it
//! (provenance only), and its [`Choice`]: a default reading, a policy
//! that picks one reading per instance, or undecided. The readings themselves are the entry's
//! `[[reading]]` tables (`krs/semantics/kore/texts/<dir>/entry.toml`); [`PARAMETERS`] mirrors
//! the registry and names none but those.
//!
//! The crate's build script generates [`PARAMETERS`] from those files in the workspace, so
//! packaging the crate (`cargo package`) is unsupported until someone needs it. After editing the
//! readings of an entry a registry row names, or the registry, run `cargo check -p
//! k-rust-backend --tests`: a row, reading or policy that the edit dropped and krust's code names
//! fails it, in one line naming the row, its entry file and the reading or policy. Every point is
//! made by [`OpenPoint::at`], and every reading krust's code names by a point constant and a
//! reading constant is the value of a named constant of [`ParameterReading::at`] (directly, or
//! through `parameter_reading!`), which the check evaluates (without `--tests`, the tests' are
//! left out). `ParameterReading::of`, for a point or reading chosen at run time, checks its
//! reading at run time only; the few literal [`ParameterReading`]s left build a reading from a
//! name found at run time, or no row's name on purpose (a test).
//!
//! A run reads its parameters in a [`ReadingMode`]:
//!
//! - [`ReadingMode::Default`] (the default) takes a decided parameter's default, or its policy's
//!   pick, where the parameter decides a step, and records the `(parameter, reading)` pair it
//!   used ([`ParameterReading`]) on every leaf whose path the step is on. A default is no part of
//!   the text's theory: it is one named reading, a hypothesis, and the record says which.
//! - [`ReadingMode::Strict`] takes none: a run stops at a step whose successors depend on the
//!   parameter, taking no reading of it (the `open(<parameter>)` halt); the step gives no
//!   successors, which holds in every reading, and what lies past it may or may not differ
//!   between the readings.
//!
//! A run stops so at an undecided parameter in strict and default mode. The mode is the innermost
//! open [`ReadingScope`] on the thread; with none open a step stops so too, so that no step runs
//! on a reading no one records. One point reads otherwise there: hook-at-declared-sort, at a
//! collection hook of a sort of kind `Other`, is read as a default-mode run reads it, in a scope
//! opened for it (`builtin::outside_every_scope_as_default`, a8's ruling (3), 2026-12-04), where
//! the route collects what it reads there ([`read_outside_scopes`]); elsewhere it is withheld
//! (a8's ruling (b), 2026-12-04).

use std::{cell::RefCell, collections::BTreeSet, marker::PhantomData};

/// A place where a step depends on one of KCore's named parameters ([`PARAMETERS`]). Its one
/// constructor is [`OpenPoint::at`], which checks the row, so every point names a registry row.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct OpenPoint {
    /// The parameter's registry name ([`Parameter::name`], read by
    /// [`OpenPoint::parameter_name`]); private, so that no point bypasses [`OpenPoint::at`].
    parameter: &'static str,
}

/// Defines the point constants, each through [`OpenPoint::at`], and names each in a free constant
/// of its own. Every build evaluates a free constant, `cargo check` included, but an associated
/// one only where code generation needs its value, and an unused one never; the free constants are
/// what make `cargo check -p k-rust-backend` run every point's check, and report every failing
/// one, not only the first.
macro_rules! open_points {
    ($($(#[$doc:meta])* pub const $name:ident: Self = Self::at($row:literal);)*) => {
        impl OpenPoint {
            $($(#[$doc])* pub const $name: Self = Self::at($row);)*
        }

        $(const _: OpenPoint = OpenPoint::$name;)*
    };
}

open_points! {
    /// kk:t03-applied-rule-blocks: whether a rule whose left side matches and whose `requires`
    /// holds, but whose right side (read without its `ensures`) has no value there, blocks the
    /// rules of a larger priority number. Where such an application is the only one its priority
    /// group has at some instances and a rule of a larger number could apply there, the
    /// instances have no successor under `applied-blocks` and that rule's under
    /// `undefined-rhs-does-not-block` (`rewrite::step`).
    pub const RULE_BLOCKS_WITH_UNDEFINED_RESULT: Self =
        Self::at("rule-blocks-with-undefined-result");

    /// kk:t207-hook-result-sort: what a collection hook gives at a sort other than its library
    /// sort. At a cell `Set` collection's sort ((5)) and at any other `SET.Set` sort that is not
    /// the library's ((7)), the concatenation of two sets with an element in common is no value
    /// under one reading and a value under another.
    pub const HOOK_AT_DECLARED_SORT: Self = Self::at("hook-at-declared-sort");

    /// kk:t410-two-priority-attributes: the number of a rewrite axiom whose priority attributes
    /// state two or more numbers, where the order of the rewrite axioms at the run's sort differs
    /// between them (`rule_order`).
    pub const RULE_WITH_TWO_PRIORITIES: Self = Self::at("rule-with-two-priorities");

    /// kk:t424-rewrite-owise-beside-another-priority: the number of a rewrite axiom marked
    /// `owise{}()` beside a priority of another number, where the order of the rewrite axioms at
    /// the run's sort differs between the two (`rule_order`).
    pub const RULE_OWISE_BESIDE_PRIORITY: Self = Self::at("rule-owise-beside-priority");

    /// kk:t125-req-or: whether a rewrite rule's `requires` that denotes two values, `true` and
    /// `false`, holds. Met where the condition slot's encoding `\equals{Bool, S}(P, true)` holds
    /// a connective `P` with a term in a predicate position that may denote several values
    /// (`\or(X >Int 0, X <Int -5)`), which krust reads as "`P` holds", `true` among its values
    /// (`rule::RequiresReads`, `rewrite::apply`).
    pub const REQUIRES_OF_SEVERAL_VALUES_OR: Self = Self::at("requires-of-several-values-or");

    /// kk:t307-req-predicate-at-bool: whether a rewrite rule's `requires` that is a predicate at
    /// Bool, denoting nothing or both Booleans, holds where it denotes both. Met where the
    /// condition slot's encoding `\equals{Bool, S}(P, true)` holds such a `P` (`#Ceil`, `#Top`,
    /// an equality), which krust reads as "`P` holds" (`rule::RequiresReads`, `rewrite::apply`).
    pub const REQUIRES_PREDICATE_AT_BOOL: Self = Self::at("requires-predicate-at-bool");

    /// kk:t439-kompiled-start: the content of a kompiled start's `<generatedCounter>`, which is
    /// one value only under `initializer-value` (what the written initGeneratedCounterCell
    /// equation states); under `counter-unstated` the start is a set of states. A run whose start
    /// writes that content itself answers the point before its first step
    /// ([`unread_start_reading`]).
    pub const START_COUNTER: Self = Self::at("start-counter");

    /// kk:t230-claim-reading, point claim-modality: the claim type of a claim written with
    /// neither `one-path` nor `all-path`, on it or on its module. The frontend writes the
    /// claim's modality into its KORE and lists the reading it took there on the claim
    /// (`k_rust_kore::names::KoreAttribute::ClaimReadings`); the claim states what it states
    /// under that reading only, so its proof answers the point before its first step
    /// ([`crate::claim::ReachabilityClaim::frontend_readings`]).
    pub const CLAIM_WITHOUT_PATH_ATTRIBUTE: Self = Self::at("claim-without-path-attribute");

    /// kk:t230-claim-reading, point unmentioned-counter: the generated counter on the right side
    /// of a claim that does not mention it. The frontend writes the claim's counter into its
    /// KORE, bound by an existential, and lists the reading it took there on the claim, beside
    /// [`Self::CLAIM_WITHOUT_PATH_ATTRIBUTE`]'s; the proof answers it before its first step
    /// ([`crate::claim::ReachabilityClaim::frontend_readings`]).
    pub const CLAIM_UNMENTIONED_COUNTER: Self = Self::at("claim-unmentioned-counter");

    /// kk:t425-eq-owise-beside-another-priority: the number of a function equation marked
    /// `owise{}()` beside a priority of another number N, where at an application it and an
    /// equation of its function whose number lies between N and 200 both may apply
    /// (`simplify::scan`). Its policy `least-candidate` gives it the less of the two.
    pub const EQUATION_OWISE_BESIDE_PRIORITY: Self = Self::at("equation-owise-beside-priority");

    /// kk:t427-mint-literal-width: the element of a machine-integer literal whose integer the
    /// width cannot hold, outside `[-2^(W-1), 2^W)` (`literal`, `term::mint_literal_open`).
    pub const MINT_LITERAL_OUT_OF_RANGE: Self = Self::at("mint-literal-out-of-range");

    /// kk:t214-eq-nonexec-owise: whether a non-executable function equation takes part in the
    /// order of its function's equations beside an `owise` one. Where an `owise` equation
    /// applies to an application that a non-executable sibling its premise does not exclude
    /// may match, whether the `owise` equation states its value there rests on this point: a
    /// default-mode run takes `in-order` and records it, so the `owise` equation states nothing
    /// there, and a strict run stops (`rule::NonexecutableSiblings`, `simplify::scan`).
    pub const EQUATION_NONEXECUTABLE_BESIDE_OWISE: Self =
        Self::at("equation-nonexecutable-beside-owise");

    /// kk:t202-int-pow-negative: `A ^Int B` at `B < 0`, for every base. The text states no value
    /// there and no absence of one; at `|A| = 1` it is read either way (`builtin::int_pow`, and
    /// the symbolic readers of the power's domain and value).
    pub const INT_POW_NEGATIVE: Self = Self::at("int-pow-negative");

    /// kk:t208-int-powmod-negative: `A ^%Int B C` at `B < 0` and `C` not 0, which is
    /// `(A ^Int B) %Int C` and so carries [`Self::INT_POW_NEGATIVE`]'s question; its policy picks
    /// as that parameter's does at the same `A` and `B` (`builtin::int_powmod`).
    pub const INT_POWMOD_NEGATIVE: Self = Self::at("int-powmod-negative");

    /// kk:t541-decodebytes-ill-formed: `decodeBytes(E, B)` at one of the five encodings and Bytes
    /// of whole code units whose code unit sequence is ill-formed in E's form. Read at the
    /// evaluator (`builtin::bytes`) at every declaration: the entry rules the point at
    /// `decodeBytes` declared `function` and not `total`, and where a declaration claims one
    /// value the decided `no-value` meets it (ruling REACH).
    pub const DECODEBYTES_ILL_FORMED_INPUT: Self = Self::at("decodebytes-ill-formed-input");

    /// kk:t542-decodebytes-partial-code-unit: `decodeBytes(E, B)` at a UTF-16 or UTF-32 name and
    /// Bytes whose length is no whole number of E's code units. Read as
    /// [`Self::DECODEBYTES_ILL_FORMED_INPUT`] is.
    pub const DECODEBYTES_PARTIAL_CODE_UNIT: Self = Self::at("decodebytes-partial-code-unit");

    /// kk:t356-list-off-range: a `LIST` operation off the indices its prose describes:
    /// `range` past the list or at a negative count, `L[i]` off the list, `L[i <- v]` and
    /// `updateList` at an index off the list or at a negative one (counted from the end or
    /// not, (4)), `makeList` at a negative length (`builtin::list`, and the symbolic reader of
    /// `L[i]`'s domain).
    pub const LIST_OFF_RANGE: Self = Self::at("list-off-range");

    /// kk:t456-list-mint-variants-off-range: `L[m]` and `L[m <- v]` at an `MInt` index whose
    /// unsigned value is off the list, `L[m <- v]` at an index whose top bit is 1, and `size(L)`
    /// at `MInt{W}` beyond `2^W - 1` (`builtin::list`). Its policy `unsigned-index-else-none`
    /// takes `unsigned-index` at an update whose top-bit-1 index lies in the list, and `no-value`
    /// at every other instance.
    pub const LIST_MINT_VARIANTS_OFF_RANGE: Self = Self::at("list-mint-variants-off-range");

    /// kk:t441-mint-division-by-zero: `/sMInt`, `%sMInt`, `/uMInt` and `%uMInt` at a zero
    /// divisor (`builtin::mint`).
    pub const MINT_DIVISION_BY_ZERO: Self = Self::at("mint-division-by-zero");

    /// kk:t800-mint-kore-width: the width a machine-integer sort `SortMInt{X}` has where no
    /// literal reaches it, read from `X`'s name (`by-name`, the registry's default): `Int2MInt`,
    /// `roundMInt`, `lengthMInt` and `size(L)` at their result sort, and `bitwidthMInt` over an
    /// argument that is no literal (`builtin::mint::by_name`). The entry is not settled, so a
    /// run records the reading in a default-mode scope and stops at it in a strict one.
    pub const MINT_KORE_WIDTH: Self = Self::at("mint-kore-width");

    /// kk:t468-rand-uuid-results: whether an application of a hooked symbol declared `function`
    /// and not `total`, at which K's text states no value, has one (decided `rest`). Besides the
    /// hooks the entry names, kk:t405-hook-attribute (14) routes here a hook K's text describes
    /// nowhere at the instance's signature: krust reads it at `Int2MInt`, `roundMInt`,
    /// `bitwidthMInt`, `lengthMInt` and `size(L)` at a sort that names no width
    /// (`builtin::mint::undescribed_rest`, kk:t823-mint-no-width (9)), and where a `FLOAT` hook's
    /// sentence has no referent at the operands (a NaN is no number, `domains.md`:1541), so that
    /// only the declaration constrains the application (`builtin::declaration_reading`): a
    /// default-mode run records `rest` and leaves the application unevaluated, its definedness
    /// unknown; a strict run stops. At a symbol declared `total` the point is not met: the
    /// application has exactly one value no sentence names (kk:t296-total-silent-hook).
    pub const RANDOM_AND_UUID_RESULTS: Self = Self::at("random-and-uuid-results");

    /// kk:t466-string-int-conversions-off-syntax, point base2string-letter-case: the case of the
    /// letters `Base2String` writes at a radix in `11..=36`, read where its result holds a digit
    /// from 10 up (`builtin::string`). A result of the digits 0 to 9 alone reads the same in
    /// either case and is no instance.
    pub const BASE2STRING_LETTER_CASE: Self = Self::at("base2string-letter-case");

    /// kk:t206-collection-order-choice (4): `choice` of an empty `Set` or `Map`
    /// (`builtin::set`, `builtin::map`).
    pub const COLLECTION_ORDER_AND_CHOICE: Self = Self::at("collection-order-and-choice");

    /// kk:t451-collection-member-order (kk:t206-collection-order-choice (3) and (5)): the member
    /// `choice` gives of a `Set` or a `Map` of two or more items, and the order (and, for
    /// `values`, the multiplicity) in which `Set2List`, `keys_list` and `values` list two or more
    /// items (`builtin`'s `member_order`), where every evaluation leaves the application
    /// unevaluated, reading none of the parameter's readings.
    pub const COLLECTION_MEMBER_ORDER: Self = Self::at("collection-member-order");

    /// kk:t355-rangemap-off-domain: `M [ K ]` and `find_range(M, K)` at a key `M` does not
    /// bind, and the concatenation of two range maps whose ranges overlap (`builtin::rangemap`).
    pub const RANGEMAP_OFF_DOMAIN: Self = Self::at("rangemap-off-domain");

    /// kk:t469-rangemap-element-choice-writings (3): `R r|-> V` at a range that holds no key,
    /// empty or reversed (`builtin::rangemap`).
    pub const RANGEMAP_EMPTY_RANGE_ELEMENT: Self = Self::at("rangemap-empty-range-element");

    /// kk:t469-rangemap-element-choice-writings (4): whether `choice(M)` gives a key or a range
    /// (`builtin::rangemap`).
    pub const RANGEMAP_CHOICE_KEY_OR_RANGE: Self = Self::at("rangemap-choice-key-or-range");

    /// kk:t469-rangemap-element-choice-writings (4): `choice(.RangeMap)` (`builtin::rangemap`).
    pub const RANGEMAP_CHOICE_EMPTY: Self = Self::at("rangemap-choice-empty");

    /// kk:t716-rangemap-choice-which-key: which key `choice(M)` gives, under
    /// rangemap-choice-key-or-range's `choice-key`, at a map that binds two or more keys
    /// (`builtin::rangemap`), decided `rest`.
    pub const RANGEMAP_CHOICE_WHICH_KEY: Self = Self::at("rangemap-choice-which-key");

    /// kk:t717-rangemap-update-improper-range: `M [ R <- V ]` at a range `R` that holds no key,
    /// empty or reversed (`builtin::rangemap`), decided `update-no-value`.
    pub const RANGEMAP_UPDATE_IMPROPER_RANGE: Self = Self::at("rangemap-update-improper-range");

    /// kk:t736-rangemap-keys-size: whether a range an update inserts and a contiguous range of
    /// the map it updates, of one value, are one range of the result (`builtin::rangemap`'s
    /// `updateRng` and `updateAll`), decided `merged`.
    pub const RANGEMAP_ADJACENT_KEYS_AND_SIZE: Self = Self::at("rangemap-adjacent-keys-and-size");

    /// kk:t733-string-count-overlap: `countAllOccurrences(S, N)` where the occurrences of `N` at
    /// every index of `S` outnumber those found left to right, each search resuming after the
    /// previous match (`builtin::string`), decided `left-to-right`.
    pub const STRING_COUNT_OVERLAPPING_OCCURRENCES: Self =
        Self::at("string-count-overlapping-occurrences");

    /// kk:t469-rangemap-element-choice-writings (5): whether contiguous ranges of one value,
    /// written apart, are one range, as `size` and `find_range` observe (`builtin::rangemap`).
    pub const RANGEMAP_CONTIGUOUS_SPLIT_WRITING: Self =
        Self::at("rangemap-contiguous-split-writing");

    /// kk:t442-float-nonpositive-format-field: `roundFloat`, `Int2Float`, `maxValueFloat` and
    /// `minValueFloat` at a precision or an exponent width that is not positive
    /// (`builtin::float`).
    pub const FLOAT_FORMAT_NONPOSITIVE_FIELD: Self = Self::at("float-format-nonpositive-field");

    /// kk:t525-float-bounds-no-positive-datum, point min-no-positive-datum: `minValueFloat(1, 1)`,
    /// the smallest positive finite value of `p1x1`, whose finite data are its two zeros
    /// (`builtin::float`).
    pub const FLOAT_MIN_VALUE_OFF_DOMAIN: Self = Self::at("float-min-value-off-domain");

    /// kk:t525-float-bounds-no-positive-datum, point thin-format-finite-data: which finite data
    /// a format with a field of 1 has, the encoding premise of (3). Read by a two-format
    /// arithmetic hook wherever a least format with a field of 1 holding both operands takes part
    /// in finding the one-format result a datum of every format holding both
    /// (`builtin::float`'s `EveryHoldingFormat::through_a_thin_format`; a8's rulings (1) and (2),
    /// 2026-12-02).
    pub const FLOAT_THIN_FORMAT_FINITE_DATA: Self = Self::at("float-thin-format-finite-data");

    /// kk:t144-float-comparisons: `<Float`, `<=Float`, `>Float`, `>=Float` and `==Float` with an
    /// operand that is the token `Infinity` or `-Infinity` and no NaN operand, but `<Float` and
    /// `>Float` of a token with itself: which value the token names (`builtin::float`).
    /// `isInfinite`, which has no hook, reaches the point only through the comparisons of its
    /// equation (kk:t147-float-defined-ops, the row float-isinfinite-at-infinity-tokens, whose
    /// readings are this entry's).
    pub const FLOAT_INFINITY_TOKEN_ORDER: Self = Self::at("float-infinity-token-order");

    /// kk:t290-float-literal-neg-zero: which zero a Float token of value 0 names, where an answer
    /// rests on it: `signFloat` of a zero token, and a hook result whose datum differs between
    /// the two zeros an operand token may name (`builtin::float`, `at_zero_operand_signs`).
    /// Comparisons with `==Float` and the orders at a zero, and the value 0, are stated under
    /// every reading and read nothing.
    pub const FLOAT_ZERO_LITERAL_SIGN: Self = Self::at("float-zero-literal-sign");

    /// kk:t764-array-sort: whether `makeArray(2, 0)` and `makeArray(2, 0) [ 0 <- 0 ]`, the arr
    /// terms `arr(.List, 2, 0)` and `arr(ListItem(0), 2, 0)`, are one element of `Array`, where
    /// an answer rests on it (`term::head::ReadingPair::ArrayRepresentations`: `==K`, the
    /// apartness search, and so matching and unification). The registry decides `rest`: the
    /// pair is apart in no answer, and a default-mode run records the reading there
    /// ([`separates_array_pair`]).
    pub const ARRAY_VALUE_IDENTITY: Self = Self::at("array-value-identity");

    /// kk:t90-float-literal-forms, point `out-of-range-literal`: a Float literal above range
    /// (IEEE 754 overflows at its exact value) is a value the text does not name, so an answer
    /// that computes with it, or compares, identifies or separates it with another value, rests
    /// on the row (`builtin::float`, `term::float_class`). The registry decides the row's default
    /// [`OVERFLOW_TO_INFINITY`]: a default-mode run takes it at each such step and records it, a
    /// strict run stops there, and work that holds in every reading withholds.
    pub const FLOAT_LITERAL_ABOVE_RANGE: Self = Self::at("float-literal-above-range");

    /// kk:t142-float-inexact-rounding: `Int2Float(I, P, E)` and `roundFloat(F, P, E)` where the
    /// integer or the value is no datum of the target format, so that the conversion changes the
    /// number (a tie, any other inexact value, an overflow, a nonzero value that rounds to a zero)
    /// (`builtin::float`). The registry decides the row's default [`NEAREST_EVEN`]. An exact
    /// conversion is the input itself under every reading and reads nothing.
    pub const FLOAT_INEXACT_CONVERSION: Self = Self::at("float-inexact-conversion");

    /// kk:t537-rat2float-nearest, point `above-range`: an exact value put into a format where its
    /// magnitude is at or above the format's largest finite value plus half a unit in its last
    /// place. krust reads it at `ceilFloat` of a positive float and `floorFloat` of a negative
    /// one whose integer lies past the operand's format's finite range (`ceilFloat(3.5p11x2)`
    /// names 4, past `p11x2`'s largest value 3.998046875), which round that integer into the
    /// format (domains.md:1655-1658) (`builtin::float`). The registry decides the row's default
    /// [`OVERFLOW_TO_INFINITY`]. `FLOAT.rat2float` itself is not evaluated.
    pub const RAT2FLOAT_ABOVE_RANGE: Self = Self::at("rat2float-above-range");

    /// kk:t472-floatformat-mpfr-precision (6), point `input-precision`: the precision of the
    /// MPFR number carrying a Float to `mpfr_printf`, on which the digits of a conversion `e` or
    /// `E` with no precision written depend (`Float2String(F, format)`, `STRING.floatFormat`).
    pub const FLOATFORMAT_INPUT_PRECISION: Self = Self::at("floatformat-input-precision");

    /// kk:t472-floatformat-mpfr-precision (5)(d), point `exponent-digits`: how many digits write
    /// the exponent of a conversion `e` or `E`, or `g` or `G` in `e` style, at an exponent of one
    /// digit (`two-digit`, printf's sentence, against `minimal`, MPFR's instance).
    pub const FLOATFORMAT_EXPONENT_DIGITS: Self = Self::at("floatformat-exponent-digits");

    /// kk:t472-floatformat-mpfr-precision (5)(e), point `zero-sign`: whether a conversion of a
    /// negative zero with no `+` flag begins with a minus sign (`negative-sign`, C23's sentence,
    /// against `negative-value`, C11's read alone).
    pub const FLOATFORMAT_NEGATIVE_ZERO_SIGN: Self = Self::at("floatformat-negative-zero-sign");

    /// kk:t445-bytes2int-empty: `Bytes2Int` at `.Bytes` (`builtin::bytes`).
    pub const BYTES_TO_INT_EMPTY: Self = Self::at("bytes-to-int-empty");

    /// kk:t538-bytes-mint-signedness: which integer an `MInt` argument of `getMInt`,
    /// `updateMInt`, `substrMInt`, `replaceAtMInt`, `padLeftMInt` or `padRightMInt` stands for,
    /// at a machine integer whose top bit is 1, where its unsigned and signed values differ
    /// (`builtin::bytes`).
    pub const BYTES_MINT_ARGUMENT_SIGNEDNESS: Self = Self::at("bytes-mint-argument-signedness");

    /// kk:t178-replaceat-end-bound: `replaceAtBytes(DEST, INDEX, SRC)` at `0 <= INDEX` with
    /// `INDEX + N` the length of `DEST` (`N` that of `SRC`) (`builtin::bytes`).
    pub const REPLACEAT_END_BOUND: Self = Self::at("replaceat-end-bound");

    /// kk:t181-pad-at-least: how many bytes `padLeftBytes(B, LEN, VAL)` and `padRightBytes` add,
    /// at `0 <= LEN` and `0 <= VAL < 256`, where every reading gives a padding of `B` with `VAL`
    /// to at least `LEN` bytes and only `fewest` fixes its length, `B` itself where `B` already
    /// has `LEN` bytes (`builtin::bytes`, and the `MInt` pads through it).
    pub const BYTES_PAD_ADDED_LENGTH: Self = Self::at("bytes-pad-added-length");

    /// kk:t447-replaceat-memset-negative-start: `replaceAtBytes(DEST, INDEX, SRC)` at `N >= 1`
    /// with `INDEX < 0` and `0 <= INDEX + N < L` (`N` the length of `SRC`, `L` that of `DEST`)
    /// (`builtin::bytes`), where a default-mode run takes `no-value` and records it. The entry's
    /// `memsetBytes` half meets no point: `memsetBytes` evaluates only where its value is stated
    /// and refuses there.
    pub const BYTES_NEGATIVE_START: Self = Self::at("bytes-negative-start");

    /// kk:t448-replaceat-empty-off-range: `replaceAtBytes(DEST, INDEX, SRC)` at an empty `SRC`
    /// with `INDEX < 0` or `INDEX > L` (`L` the length of `DEST`) (`builtin::bytes`). Its default
    /// `description` reads the `#False` sentence of the replaced positions, of which an empty
    /// `SRC` has none: a default-mode run takes it, records it, and gives `DEST`; a strict run
    /// stops.
    pub const REPLACEAT_EMPTY_OFF_RANGE: Self = Self::at("replaceat-empty-off-range");

    /// kk:t440-hookless-token-dv: what a domain value of a sort declared with
    /// `hasDomainValues{}()`, no `hook{}()` and no sort parameter denotes: whether two of
    /// different texts are apart ((a)) and whether each is exactly one element ((b)). A step
    /// whose outcome rests on either reads it (`crate::hookless`).
    pub const HOOKLESS_TOKEN_LITERAL: Self = Self::at("hookless-token-literal");

    /// kk:t529-string2token-hooked-sort: `String2Token(S)` where `S` names no element of the
    /// application's result sort, a sort with a hook (`"abc"` at a sort hooked `INT.Int`), read at
    /// the evaluator (`builtin::string`). Under the default `unnamed-element` the application of
    /// a `total` declaration is one element of the sort that no sentence names: a default-mode
    /// run takes it, records it, and leaves the application unevaluated as defined; a strict run
    /// stops.
    pub const STRING_TO_TOKEN_NO_ELEMENT: Self = Self::at("string-to-token-no-element");
    /// kk:t443-hookless-token-beyond-regex: whether `#token(t, S)`, at a hookless token sort `S`
    /// whose token productions match no text `t` at its full length, still names an element of
    /// `S`. The KORE writes the token as a domain value and no longer shows the point, so the
    /// frontend lists the reading it took on the axiom that holds the token
    /// (`k_rust_kore::names::KoreAttribute::AxiomReadings`), and each step or equation
    /// application by that axiom answers it (`crate::rule::RuleAttributes::frontend_readings`).
    pub const HOOKLESS_TOKEN_BEYOND_REGEX: Self = Self::at("hookless-token-beyond-regex");

    /// kk:t104-kseq-attributes: whether K's sequences are free, and in particular (c), whether
    /// every element of `SortK{}` is a finite sequence. The written KORE carries (b), kseq's
    /// injectivity and its distinctness from dotk, through `constructor{}()` under every reading
    /// of kk:t396-ctor-attribute-alone wherever no sentence equates their terms, and no attribute
    /// carries (c) ([ruling.kore]). A step that refutes `X = t` by a rigid cycle through a `kseq`
    /// application (`term::head::RigidCycle::through_k_sequence`) rests on (c), and reads it
    /// ([`K_SEQUENCE_FREE_SEQUENCES`]): alone where the path passes `kseq` only, and beside
    /// [`Self::CONSTRUCTOR_TERMS_FINITE`]'s `generated` where it also passes another free
    /// constructor. A cycle through no `kseq` reads that one alone; no rigid cycle refutes
    /// without a reading (`term::head::RigidCycle::refutes`).
    pub const K_SEQUENCE_FREENESS: Self = Self::at("k-sequence-freeness");

    /// kk:t710-ctor-terms-finite: whether being constructors for a sort states that every
    /// element of the family is a finite term of its constructors (`generated`, the decided
    /// default) or only the one-step no junk its patterns state (`one-step`), under which an
    /// element `e = s(e)` may exist. A step that refutes `X = c(..., X, ...)` by a rigid cycle
    /// through a free constructor other than `kseq` (`term::head::RigidCycle::refutes`) rests on
    /// `generated`, and reads it ([`CONSTRUCTOR_TERMS_GENERATED`]).
    pub const CONSTRUCTOR_TERMS_FINITE: Self = Self::at("constructor-terms-finite");

    /// kk:t464-total-attribute-alone: what `total{}()` on a symbol without `function{}()`,
    /// `functional{}()` or `constructor{}()` states of its applications. krust takes the weakest
    /// reading, `states-nothing` (`definition::symbol_attributes`), which claims nothing the
    /// default `at-least-one` does not; a definition with such a symbol records it once, at load
    /// ([`crate::definition::BackendDefinition::load_readings`]). No step stops at it
    /// ([`load_reading_withholds_only`]).
    pub const TOTAL_ATTRIBUTE_MEANING: Self = Self::at("total-attribute-meaning");

    /// kk:t396-ctor-attribute-alone: what `constructor{}()` states of a symbol's applications.
    /// krust takes the default `constructors-unless-equated` (ruling a8, 2026-11-29): a
    /// constructor that heads the left side of no equation of the theory is a free constructor
    /// (`term::SymbolAttributes::constructor_equated`). Every site that separates two terms by
    /// a free constructor's no confusion (the matcher, the unifier, the deferred definedness of
    /// a set literal, `definedness`'s apartness) asks the reading
    /// ([`rests_on_constructors_unless_equated`]) where the separation's route rests on the
    /// attribute alone (`term::head::ConstructorGround::AttributeOnly`), and a site that cannot
    /// record it (a pre-filter keyed on roots) leaves such a pair to one that does: a default
    /// run records it, a strict run stops there, and work no run answers with withholds the
    /// separation. Where the default states nothing of the pair, at a constructor that carries
    /// `unit{}()` or heads an equation's left side
    /// (`term::head::ConstructorGround::DefaultStatesNothing`, ruling a8 2026-12-01), the same
    /// ask is made ([`constructors_unless_equated_states_nothing`]) and the pair is never
    /// separated. A clash or decomposition a written sentence states (ruling a8, 2026-11-30),
    /// or one every reading states (`term::head::ConstructorGround::ReadingFree`), asks nothing.
    /// The reading's no junk (t396 (11), (13), at every symbol that carries the attribute) is
    /// asked where `definedness` shows an equation's value by a split with one case per
    /// constructor of a variable's sort that no written no-junk sentence of the sort covers
    /// (ruling a8 2026-12-04, Q64).
    pub const CONSTRUCTOR_ATTRIBUTE_MEANING: Self = Self::at("constructor-attribute-meaning");

    /// kk:t493-injective-attribute-alone: what `injective{}()` states of a symbol's applications
    /// at a symbol written without `function{}()` or with `anywhere{}()` (ruling a8,
    /// 2026-11-28; `term::SymbolAttributes::injective_in_attribute_row_scope`); at a
    /// `function{}()` without `anywhere{}()` the row does not reach the attribute. krust takes
    /// the default `injectivity-unless-equated` (ruling a8, 2026-11-29): at a symbol that heads
    /// the left side of no equation of the theory
    /// (`term::SymbolAttributes::one_way_rests_on_injective_attribute`) two applications are
    /// equal only at equal arguments, and a step that uses it asks the reading
    /// ([`rests_on_injectivity_unless_equated`]); elsewhere the attribute states nothing beyond
    /// the equations, and krust reads nothing from it.
    pub const INJECTIVE_ATTRIBUTE_MEANING: Self = Self::at("injective-attribute-meaning");

    /// kk:t397-functional-attribute-alone: what `functional{}()` states of a symbol's
    /// applications where no written sentence states it. krust takes the default
    /// `functional-axiom`, exactly one value at every argument. Where that one value rests on
    /// the attribute alone (no written one-value sentence, no constructed role, not
    /// `function{}()` beside `total{}()`) the symbol's attributes state none
    /// (`term::SymbolAttributes::one_value_rests_on_functional_axiom`), and the step that
    /// discharges such an application's definedness asks the reading
    /// ([`rests_on_functional_axiom`]): a default-mode run records it on that step's results, a
    /// strict run stops there, taking no reading (the `open(functional-attribute-meaning)`
    /// halt). A run that never uses that one value records nothing (a8 ruling 2026-11-28).
    pub const FUNCTIONAL_ATTRIBUTE_MEANING: Self = Self::at("functional-attribute-meaning");

    /// kk:t400-ctor-functional: whether a constructor term denotes exactly one value
    /// (`one-value`, the decided default) or at least one (`at-least-one`). Both give a
    /// constructor term a value, so definedness asks nothing; at most one value is the reading's
    /// alone where no written sentence states it
    /// (`term::SymbolAttributes::one_value_rests_on_constructor_reading`), and a step that uses
    /// it asks the reading there ([`rests_on_constructor_one_value`]): a variable bound twice to
    /// one such term on a left side, a variable bound to one used more than once outside it, and
    /// a functional-pattern test. A default-mode run records it on the result that rests on it,
    /// a strict run stops there (the `open(constructor-term-value-count)` halt), and work that
    /// must hold in every reading answers as if the term might denote several elements.
    pub const CONSTRUCTOR_TERM_VALUE_COUNT: Self = Self::at("constructor-term-value-count");

    /// kk:t491-anywhere-production-value: whether an application of a `value-production`
    /// symbol that no equation reduces denotes a value of its sort (`is-value`) or may denote
    /// nothing (`may-denote-nothing`). The definedness discharge of such an application at a
    /// head whose definedness no written sentence states reads `is-value`
    /// (`BackendDefinition::irreducible_application_is_defined`); a definition with such a head
    /// records the reading once, at load ([`crate::definition::BackendDefinition::load_readings`]),
    /// and every default-mode run over it carries it ([`take_load_readings`]). A strict run stops
    /// at it where a step rests on it: a
    /// run-time use of the discharge, or a step by a rule whose definedness the load discharged
    /// through it ([`rests_on_load_reading`]). `is-value` is the registry's decided default.
    pub const ANYWHERE_PRODUCTION_VALUE: Self = Self::at("anywhere-production-value");

    /// kk:t409-priority-not-numeral: the number of an axiom whose `priority` attribute states no
    /// decimal numeral of digits only. The policy `nonnegative-numeral-else-unstated` picks
    /// `as-integer` at a sign and digits naming a non-negative integer, which the load reads
    /// ([`priority_numeral_digits`], [`PRIORITY_AS_INTEGER`]); under `unstated` the number is
    /// any natural, so the order of such an axiom against every other axiom of its group (a
    /// rewrite axiom of its sort, an equation of its function) rests on the pick. A step that
    /// uses such an order asks it (`rule_order`): a default-mode run records it, a strict run
    /// stops there (the `open(priority-not-a-numeral)` halt).
    pub const PRIORITY_NOT_A_NUMERAL: Self = Self::at("priority-not-a-numeral");

    /// kk:t143-float-special-operands, point abs-zero: `absFloat` of `0.0` or `-0.0`, of either
    /// format krust computes (`builtin::float`).
    pub const FLOAT_ABS_ZERO: Self = Self::at("float-abs-zero");

    /// kk:t143-float-special-operands, point neg-zero: `--Float` of a zero other than binary64's
    /// `0.0`, whose negation `domains.md`:1554 states (`builtin::float`).
    pub const FLOAT_NEG_ZERO: Self = Self::at("float-neg-zero");

    /// kk:t143-float-special-operands, point float2int-non-finite: `Float2Int` of a NaN or an
    /// infinity (`builtin::float`), decided `rest`. `FLOAT.float2int` is `total` (the row cites
    /// kk:t296, a total hooked symbol having exactly one value), so the application there is an
    /// integer the definition does not name, left unevaluated and named by this point: a
    /// default-mode run records it as krust's pick [`UNSPECIFIED`], and a strict run stops.
    pub const FLOAT_TO_INT_NON_FINITE: Self = Self::at("float-to-int-non-finite");

    /// kk:t143-float-special-operands, point abs-infinity: `absFloat` of `Infinity` or
    /// `-Infinity`, of either format krust computes (`builtin::float`).
    pub const FLOAT_ABS_INFINITY: Self = Self::at("float-abs-infinity");

    /// kk:t143-float-special-operands, point abs-nan: `absFloat` of a NaN, of either format krust
    /// computes (`builtin::float`).
    pub const FLOAT_ABS_NAN: Self = Self::at("float-abs-nan");

    /// kk:t143-float-special-operands, point neg-infinity: `--Float` of `Infinity` or
    /// `-Infinity`, of either format krust computes (`builtin::float`).
    pub const FLOAT_NEG_INFINITY: Self = Self::at("float-neg-infinity");

    /// kk:t143-float-special-operands, point neg-nan: `--Float` of a NaN, of either format krust
    /// computes (`builtin::float`).
    pub const FLOAT_NEG_NAN: Self = Self::at("float-neg-nan");

    /// kk:t143-float-special-operands, point nan-sign-after-negation: which NaN `--Float` of a
    /// NaN is, of either format krust computes (`builtin::float`), read with neg-nan, which
    /// decides only that it is a NaN of the operand's format. Its sign, and whether it is the
    /// element the format's NaN literal names (kk:t90-float-literal-forms (3)), are the
    /// interpretation's (`rest`, the entry's one reading). A default-mode run takes `rest` and
    /// records it, the application left unevaluated, a NaN no sentence names
    /// (`builtin::Stated::Unnamed`); a strict run stops, and work in no scope withholds. Moved:
    /// krust's own pick `sign-kept`, the element the format's NaN literal names, was taken here
    /// until a8's ruling of 2026-12-01 (a NaN whose datum the row leaves unnamed is given
    /// unnamed), and nothing takes it now: it is no pick of krust's.
    pub const FLOAT_NAN_SIGN_AFTER_NEGATION: Self = Self::at("float-nan-sign-after-negation");

    /// kk:t90-float-literal-forms, point nan-literal-sign: the sign of the NaN a NaN literal
    /// names, read at `signFloat` of a NaN of any format (`builtin::float`), the NaN
    /// `0.0 /Float 0.0` gives included. A format has one NaN, which every occurrence and every
    /// spelling of its NaN literal names (settled by the entry, (3)); its sign bit is the point.
    /// The decided default `one-positive-nan` gives that NaN a positive sign, so `signFloat` of
    /// it is `false`: a default-mode run takes it and records it, a strict run stops, and work in
    /// no scope withholds.
    pub const FLOAT_NAN_LITERAL_IDENTITY: Self = Self::at("float-nan-literal-identity");

    /// kk:t143-float-special-operands, point zero-result-sign: the sign of a zero result of
    /// `+Float` or `-Float` over two finite operands of one format krust computes, but binary64's
    /// `0.0 -Float 0.0`, whose positive zero `domains.md`:1553 states (`builtin::float`).
    pub const FLOAT_ZERO_RESULT_SIGN: Self = Self::at("float-zero-result-sign");

    /// kk:t143-float-special-operands, point zero-divisor: `/Float` at `0.0` or `-0.0`, both
    /// operands of one format krust computes (`builtin::float`).
    pub const FLOAT_ZERO_DIVISOR: Self = Self::at("float-zero-divisor");

    /// kk:t804-float-inexact-arithmetic: `+Float`, `-Float`, `*Float` and `/Float` at two finite
    /// operands of one format krust computes whose exact sum, difference, product or quotient is
    /// nonzero and no datum of that format, so that the operation changes the number (a tie, any
    /// other inexact value, an overflow, a nonzero result that rounds to a zero)
    /// (`builtin::float`). The registry decides the row's default [`NEAREST_EVEN`]. An exact
    /// result is that datum under every reading and reads nothing; an exact zero result's sign
    /// is [`Self::FLOAT_ZERO_RESULT_SIGN`]'s, and a zero divisor [`Self::FLOAT_ZERO_DIVISOR`]'s.
    pub const FLOAT_INEXACT_ARITHMETIC_ROUNDING: Self =
        Self::at("float-inexact-arithmetic-rounding");

    /// kk:t725-float-exp-sin-cos-atan, (4)'s point: `expFloat`, `sinFloat`, `cosFloat` and
    /// `atanFloat` at a finite nonzero operand of a format krust reads, whose real value is
    /// irrational and so the value of no datum (`builtin::float`). The registry decides the row's
    /// default [`NEAREST_EVEN`], the datum nearest that value, which krust has no evaluator for:
    /// a default-mode run records it and leaves the application unevaluated, defined, as the
    /// unsupported hook (`builtin::UnsupportedHookReason::ValueUncomputed`); `unnamed` gives the
    /// one value a `total` declaration gives, which no text names, and states none at a symbol
    /// declared a function alone.
    pub const FLOAT_EXP_SIN_COS_ATAN_ROUNDING: Self = Self::at("float-exp-sin-cos-atan-rounding");

    /// kk:t824-float-log-tan-asin-acos-operands, (4)'s point: `logFloat`, `tanFloat`,
    /// `asinFloat` and `acosFloat` at a finite binary64 operand where the function has a real
    /// value that is not 0, which is irrational and so the value of no datum (`builtin::float`).
    /// The registry decides the row's default [`NEAREST_EVEN`], the datum nearest that value,
    /// which the correctly rounded evaluator computes: a default-mode run records it and the
    /// application is that datum (left unevaluated, defined, as the unsupported hook
    /// `builtin::UnsupportedHookReason::ValueUncomputed`, only past the evaluator's ceiling);
    /// `unnamed-or-none` gives some value or none.
    pub const FLOAT_TRANSCENDENTAL_ROUNDING: Self = Self::at("float-transcendental-rounding");

    /// kk:t843-float-root-inexact's point: `rootFloat(F, N)` (and `sqrtFloat(F)`, its
    /// application at 2) at a finite nonzero `F` and `N >= 1` where the real Nth root exists (a
    /// positive `F`, or a negative one at an odd `N`) and is the value of no datum of `F`'s
    /// format (`builtin::float`). The registry decides the row's default [`NEAREST_EVEN`], the
    /// datum nearest the root, which the correctly rounded evaluator computes: a default-mode run
    /// records it and gives that datum, a strict run stops; `unnamed-or-none` gives some value or
    /// none.
    pub const FLOAT_ROOT_INEXACT_ROUNDING: Self = Self::at("float-root-inexact-rounding");

    /// kk:t844-float-root-special-operands, point nan-operand: `rootFloat(F, N)` (and
    /// `sqrtFloat(F)`) at a NaN `F` and `N >= 1` (`builtin::float`). The registry decides the
    /// row's default [`NAN_PROPAGATES`], a NaN of the operand's format, which datum not named:
    /// the application stays, a NaN; [`NAN_NO_VALUE`] gives no value.
    pub const FLOAT_ROOT_NAN_OPERAND: Self = Self::at("float-root-nan-operand");

    /// kk:t844-float-root-special-operands, point infinite-operand: `rootFloat(F, N)` at
    /// `Infinity` and `N >= 1`, or at `-Infinity` and an odd `N >= 1`, of any format
    /// (`builtin::float`). The registry decides the row's default [`INFINITY_LIMIT`], the
    /// operand itself, stated under row float-infinity-token-order's `ends`
    /// ([`Self::stated_under`]); `unnamed-or-none` gives some value or none.
    pub const FLOAT_ROOT_INFINITE_OPERAND: Self = Self::at("float-root-infinite-operand");

    /// kk:t819-float-root-off-domain, point (5): which zero `rootFloat(F, N)` (and
    /// `sqrtFloat(F)`) is at a zero `F` and `N >= 1` (`builtin::float`). The readings part only
    /// at a negative zero: the registry decides the row's default [`OPERAND_SIGN`], the operand
    /// itself, a negative zero; `exact-value-sign` gives the positive zero of the format.
    pub const FLOAT_ROOT_ZERO_SIGN: Self = Self::at("float-root-zero-sign");

    /// kk:t846-float-max-min-special-operands, point nan-operand: `maxFloat` and `minFloat` at
    /// two operands of one format, one at least a NaN (`builtin::float`). The registry decides
    /// the row's default [`NAN_PROPAGATES`], a NaN of the operands' format, which datum not
    /// named: the application stays, a NaN; [`NAN_NO_VALUE`] gives no value; `number-operand`
    /// the operand that is a number, which krust does not compute.
    pub const FLOAT_MAX_MIN_NAN_OPERAND: Self = Self::at("float-max-min-nan-operand");

    /// kk:t847-float-round-special-operands, point nan-operand: `roundFloat(F, P, E)` at a NaN
    /// `F` and positive fields (`builtin::float`). The registry decides the row's default
    /// [`NAN_PROPAGATES`], a NaN of the target format, which datum not named: the application
    /// stays, a NaN; [`NAN_NO_VALUE`] gives no value.
    pub const FLOAT_ROUND_NAN_OPERAND: Self = Self::at("float-round-nan-operand");

    /// kk:t848-float-log-tan-asin-acos-special-operands, point nan-operand: `logFloat`,
    /// `tanFloat`, `asinFloat` and `acosFloat` at a NaN of binary64 (`builtin::float`). The
    /// registry decides the row's default [`NAN_PROPAGATES`], a NaN of binary64, which datum not
    /// named: the application stays, a NaN; [`NAN_NO_VALUE`] gives no value.
    pub const FLOAT_TRANSCENDENTAL_NAN_OPERAND: Self = Self::at("float-transcendental-nan-operand");

    /// kk:t846-float-max-min-special-operands, point infinite-operand: `maxFloat` and `minFloat`
    /// at two operands of one format, no NaN, one at least an infinity (`builtin::float`). The
    /// registry decides the row's default [`ORDER_EXTENDS`], the operand higher (lower) in the
    /// order, stated under row float-infinity-token-order's `ends` ([`Self::stated_under`]);
    /// `unnamed-or-none` gives some value or none.
    pub const FLOAT_MAX_MIN_INFINITE_OPERAND: Self = Self::at("float-max-min-infinite-operand");

    /// kk:t847-float-round-special-operands, point infinite-operand: `roundFloat(F, P, E)` at an
    /// infinite `F` and positive fields (`builtin::float`). The registry decides the row's
    /// default [`INFINITY_KEPT`], the infinity of `F`'s sign in the target format, stated under
    /// row float-infinity-token-order's `ends` ([`Self::stated_under`]); `unnamed-or-none` gives
    /// some value or none.
    pub const FLOAT_ROUND_INFINITE_OPERAND: Self = Self::at("float-round-infinite-operand");

    /// kk:t848-float-log-tan-asin-acos-special-operands, point log-infinity: `logFloat` at
    /// `Infinity` of binary64 (`builtin::float`). The registry decides the row's default
    /// [`INFINITY_LIMIT`], Infinity, stated under row float-infinity-token-order's `ends`
    /// ([`Self::stated_under`]); `unnamed-or-none` gives some value or none.
    pub const FLOAT_LOG_INFINITY: Self = Self::at("float-log-infinity");

    /// kk:t849-float-arith-infinite-operand, point infinite-operand: `+Float`, `-Float`,
    /// `*Float` or `/Float` over two operands of one format, no NaN, an infinity among them,
    /// where the real operation tends to an end of the order (`Infinity +Float 1.0`,
    /// `Infinity *Float -2.0`, `Infinity /Float 2.0`; the entry's (3), (4); `builtin::float`).
    /// The registry decides the row's default [`INFINITY_LIMIT`], the infinity of the limit's
    /// sign, stated under row float-infinity-token-order's `ends` ([`Self::stated_under`]);
    /// `unnamed-or-none` gives some value or none.
    pub const FLOAT_ARITH_INFINITE_OPERAND: Self = Self::at("float-arith-infinite-operand");

    /// kk:t849-float-arith-infinite-operand, point infinite-divisor: a finite dividend, a zero
    /// included, `/Float` an infinity of its format (the entry's (5)). The registry decides the
    /// row's default [`LIMIT_SIGNED_ZERO`], the zero of the product of the operands' signs,
    /// stated under float-infinity-token-order's `ends`.
    pub const FLOAT_ARITH_INFINITE_DIVISOR: Self = Self::at("float-arith-infinite-divisor");

    /// kk:t849-float-arith-infinite-operand, point zero-times-infinity: `*Float` of a zero and an
    /// infinity of one format, either order (the entry's (6)). The registry decides the row's
    /// default [`INDETERMINATE_NAN`], a NaN of the format, which datum not named, stated under
    /// float-infinity-token-order's `ends`.
    pub const FLOAT_ZERO_TIMES_INFINITY: Self = Self::at("float-zero-times-infinity");

    /// kk:t849-float-arith-infinite-operand, point indeterminate: two infinities of one format
    /// whose sum, difference or quotient approaches every value (`Infinity +Float -Infinity`,
    /// `Infinity -Float Infinity`, `Infinity /Float -Infinity`; the entry's (7)). The registry
    /// decides the row's default [`INDETERMINATE_NAN`], stated under
    /// float-infinity-token-order's `ends`.
    pub const FLOAT_ARITH_INDETERMINATE: Self = Self::at("float-arith-indeterminate");

    /// kk:t532-float-atan2, point argument-order: which operand of `atan2Float` is the ordinate,
    /// asked at two finite operands of one format, not negative and not both zero, whose angle
    /// differs between the two orders (`builtin::float`). The registry decides the row's default
    /// [`ORDINATE_FIRST`].
    pub const ATAN2_ARGUMENT_ORDER: Self = Self::at("atan2-argument-order");

    /// kk:t532-float-atan2, point irrational-angle: `atan2Float` where the angle the order names
    /// at two finite operands of one format, not negative and not both zero, is irrational, so
    /// the value of no datum (`builtin::float`). The registry decides the row's default
    /// [`NEAREST_EVEN`], the datum nearest the angle, which krust has no evaluator for: a
    /// default-mode run records it and leaves the application unevaluated, defined, as the
    /// unsupported hook (`builtin::UnsupportedHookReason::ValueUncomputed`); `rest` gives some
    /// value or none.
    pub const FLOAT_ATAN2_IRRATIONAL_ROUNDING: Self = Self::at("float-atan2-irrational-rounding");

    /// kk:t809-float-rem-special-operands, point zero-result-sign: `%Float` over a finite
    /// dividend and a finite nonzero divisor of one format krust reads exactly whose remainder
    /// `f - n*g` is 0 (`6.0 %Float 3.0`, `0.0 %Float 3.0`), which both zeros have
    /// (`builtin::float`): [`POSITIVE_ZERO`] gives the positive zero, [`DIVIDEND_SIGN`] the
    /// zero of the dividend's sign.
    pub const FLOAT_REM_ZERO_RESULT_SIGN: Self = Self::at("float-rem-zero-result-sign");

    /// kk:t809-float-rem-special-operands, point zero-divisor: `%Float` at a zero divisor, the
    /// quotient no real number (`builtin::float`): [`ZERO_DIVISOR_NO_VALUE`] gives no value,
    /// [`ZERO_DIVISOR_NAN`] the format's NaN.
    pub const FLOAT_REM_ZERO_DIVISOR: Self = Self::at("float-rem-zero-divisor");

    /// kk:t809-float-rem-special-operands, point infinite-dividend: `%Float` of `Infinity` or
    /// `-Infinity`, by a nonzero divisor or another infinity (`builtin::float`):
    /// [`INFINITE_DIVIDEND_NO_VALUE`] gives no value, [`INFINITE_DIVIDEND_NAN`] the format's NaN.
    pub const FLOAT_REM_INFINITE_DIVIDEND: Self = Self::at("float-rem-infinite-dividend");

    /// kk:t809-float-rem-special-operands, point infinite-divisor: `%Float` of a finite dividend
    /// by `Infinity` or `-Infinity` (`builtin::float`): [`INFINITE_DIVISOR_NO_VALUE`] gives no
    /// value, [`INFINITE_DIVISOR_DIVIDEND`] the dividend itself.
    pub const FLOAT_REM_INFINITE_DIVISOR: Self = Self::at("float-rem-infinite-divisor");

    /// kk:t809-float-rem-special-operands, point nan-operand: `%Float` with a NaN operand
    /// (`builtin::float`): [`NAN_OPERAND_NO_VALUE`] gives no value, [`NAN_OPERAND_NAN`] the
    /// format's NaN.
    pub const FLOAT_REM_NAN_OPERAND: Self = Self::at("float-rem-nan-operand");

    /// kk:t837-float-arith-nan-operand: `+Float`, `-Float`, `*Float`, `/Float` and `^Float` with
    /// a NaN operand, two operands of one format, but `NaN /Float 0.0` and `NaN /Float -0.0`,
    /// which stay [`Self::FLOAT_ZERO_DIVISOR`]'s (the entry's (5)) (`builtin::float`). No
    /// sentence names a value there or writes its absence: [`NAN_PROPAGATES`], the registry's
    /// default, gives a NaN of the operands' format, [`NAN_NO_VALUE`] no value, and
    /// [`UNIT_POWER_ONE`] 1.0 of the format at `^Float`'s unit pairs. At two formats the
    /// application reads this point and [`Self::FLOAT_ARITH_MIXED_FORMATS`] for the result's
    /// format (a8's ruling, 2026-12-01).
    pub const FLOAT_ARITH_NAN_OPERAND: Self = Self::at("float-arith-nan-operand");

    /// kk:t145-float-arith-two-formats: a hook its ruling names (`builtin::MIXED_FORMAT_HOOKS`,
    /// `+Float`, `-Float`, `*Float`, `/Float`, `%Float`, `^Float`, `atan2Float`) at two operands of different formats, which no sentence gives a result
    /// format, nor says have no value (`builtin::float`). The registry decides the row's default
    /// [`SOME_VALUE`]: a Float
    /// of a format the text does not name, so the application has a value no text names and is
    /// left unevaluated, defined wherever its arguments are.
    pub const FLOAT_ARITH_MIXED_FORMATS: Self = Self::at("float-arith-mixed-formats");

    /// kk:t143-float-special-operands, point floor-infinity: `floorFloat` of `Infinity` or
    /// `-Infinity`, of either format krust computes (`builtin::float`).
    pub const FLOAT_FLOOR_INFINITY: Self = Self::at("float-floor-infinity");

    /// kk:t411-rewrite-free-set-variable: a step through a rewrite axiom whose left side holds a
    /// set variable. Every model has the diagonal step, the set variable bound to the matched
    /// singleton; under `model-condition` a model may add cross edges, witnessed by a larger set,
    /// so the step's successor set is not complete (`rewrite::apply`, `rewrite::step`).
    pub const REWRITE_FREE_SET_VARIABLE: Self = Self::at("rewrite-free-set-variable");

    /// kk:t170-substr-invalid-indices: `substrString(S, START, END)` at `START > END`, every such
    /// pair, below 0 or past the length included (`builtin::string`).
    pub const SUBSTR_START_AFTER_END: Self = Self::at("substr-start-after-end");

    /// kk:t171-substr-empty-range: `substrString(S, I, I)` at every `I` but `0` and
    /// `lengthString(S)`: an empty range strictly inside the string, and one below 0 or past the
    /// length, which kk:t182-substr-past-length and kk:t183-substr-negative-start leave to this
    /// entry (both take `START < END`), its reading `empty-range` speaking of every empty range.
    /// At `0` and at the length the value is `""` in every reading (`builtin::string`).
    pub const SUBSTR_EMPTY_RANGE_INSIDE: Self = Self::at("substr-empty-range-inside");

    /// kk:t182-substr-past-length: `substrString(S, START, END)` at `0 <= START < END` with
    /// `END > lengthString(S)` (`builtin::string`).
    pub const SUBSTR_END_PAST_LENGTH: Self = Self::at("substr-end-past-length");

    /// kk:t183-substr-negative-start: `substrString(S, START, END)` at `START < 0` and
    /// `START < END`, whatever `END` is (`builtin::string`). Its pairs and
    /// [`Self::SUBSTR_END_PAST_LENGTH`]'s are disjoint, so an instance meets one of the two.
    pub const SUBSTR_NEGATIVE_START: Self = Self::at("substr-negative-start");

    /// kk:t176-count-empty-needle: `countAllOccurrences(S, "")`, every `S`. A departure whose
    /// default is `description`, `n + 1`, coupled to [`Self::SEARCH_AT_LENGTH`]; LLVM counts `n`
    /// (`builtin::string`).
    pub const COUNT_EMPTY_NEEDLE: Self = Self::at("count-empty-needle");

    /// kk:t186-replace-empty-needle: `replace(S, "", R, K)` at `K >= 2`, the empty `S` included
    /// (the entry's (7)), and `replaceAll(S, "", R)`, which is `replace` at the count
    /// (`domains.md`:1917). A departure whose default is `description`: `R` before each of the
    /// first `min(K, n + 1)` indices, coupled to [`Self::SEARCH_AT_LENGTH`] (`builtin::string`).
    pub const REPLACE_EMPTY_NEEDLE: Self = Self::at("replace-empty-needle");

    /// kk:t245-rfind-direction, point `direction`: `rfindString(S, N, I)` where the last
    /// occurrence at or before `I` and the last at or after it differ (`builtin::string`).
    pub const RFIND_DIRECTION: Self = Self::at("rfind-direction");

    /// kk:t245-rfind-direction, point `length`: whether `""` occurs at index `lengthString(S)`,
    /// one shared choice: `findString(S, "", n)`, `rfindString(S, "", I)` at `I >= n`, and,
    /// through them, `countAllOccurrences`, `replaceAll`, `replace` past the length and
    /// `replaceFirst("", "", R)` at the empty needle (`builtin::string`).
    pub const SEARCH_AT_LENGTH: Self = Self::at("search-at-length");

    /// kk:t494-rfind-out-of-range, point `below-zero`: `rfindString(S, N, I)` at `I < 0`;
    /// `rfindChar` reaches it through its equations (`builtin::string`).
    pub const RFIND_BELOW_ZERO: Self = Self::at("rfind-below-zero");

    /// kk:t802-string-surrogate-characters: whether the surrogate code points U+D800 to U+DFFF
    /// are characters of a String. krust reads it at `chrChar(N)` of a surrogate's number,
    /// `0xD800 <= N <= 0xDFFF` (`builtin::string`), and at a symbolic `N` the path does not keep
    /// off those numbers (`STRING.chr`'s row of `builtin::HOST_HOOK_DOMAINS`,
    /// `builtin::open_span_region`), kk:t712-chrchar-surrogate, whose readings
    /// are this entry's (same_as). Its default is `scalar-values-only`, under which no character
    /// has that number; at a symbol not declared `total` (the library's `chrChar`) a
    /// default-mode run takes it and records it.
    pub const STRING_SURROGATE_CODE_POINTS: Self = Self::at("string-surrogate-code-points");

    /// kk:t407-overload-uncovered: whether an application of a production of an overload family
    /// of constructor productions shares an element with a term of another root (another
    /// production of the family, a constructor outside it, an injection) at the arguments no more
    /// specific production covers. The overload equations equate the productions at covered
    /// arguments in every reading; separating them is `overload-equal`'s distinctness, which the
    /// policy `meet-closed-family` picks for a family closed under meets
    /// ([`crate::definition::OverloadGraph::family`]), and `overload-equal-covered-only`, which
    /// states nothing there, picks otherwise (`matching`, `unification`).
    pub const OVERLOAD_UNCOVERED_ARGUMENTS: Self = Self::at("overload-uncovered-arguments");

    /// kk:t197-overload-ctor: whether an application of a constructor production is the
    /// application of the constructor production it overloads at the arguments it covers, as the
    /// overload equation states (`overload-equal`), or another element (`distinct`). Work that
    /// lifts a term to a greater production of its family, or lowers one to a lesser
    /// constructor, through that equation takes `overload-equal` (`matching`'s overload
    /// resolution and lowering, [`covered_overload_point`]). A definition with a constructor
    /// production overloading a constructor production records the reading once, at load
    /// ([`OVERLOAD_COVERED_EQUAL`]), so that work outside a run's own scope lifts and lowers
    /// there too ([`takes_overload_equations`]).
    pub const OVERLOAD_COVERED_ARGUMENTS: Self = Self::at("overload-covered-arguments");

    /// kk:t330-ovl-fun-ctor: a constructor production overloading a function production: whether
    /// the constructor takes the function's value at the arguments the overload covers, its
    /// constructor sentences holding elsewhere (`overload-equal`), or builds terms of its own
    /// everywhere (`distinct`). Work that equates the two through the overload equation, or
    /// separates a subject's application of the constructor by its root, takes `overload-equal`
    /// ([`covered_overload_point`], `matching`).
    pub const CONSTRUCTOR_OVERLOADING_FUNCTION: Self = Self::at("constructor-overloading-function");

    /// kk:t818-kore-anywhere-apart, decided `congruence-apart`: whether, at a symbol with neither
    /// `function{}()` nor `constructor{}()` heading the left side of equations that carry the
    /// axiom attribute `anywhere{}()` (`term::SymbolAttributes::anywhere_production`), two
    /// ground terms the congruence of those equations does not relate share no element, as K's
    /// text states of the production kompile wrote it from (kk:t816-anywhere-production-apart,
    /// settled), or whether only the written sentences hold (`written-only`). Work that refutes
    /// a free constructor's application against such a production's normal form takes
    /// `congruence-apart` ([`rests_on_congruence_apart`]).
    pub const KORE_ANYWHERE_APART: Self = Self::at("kore-anywhere-apart");

    /// kk:t332-ovl-fun-lhs-int, a departure whose default is `terms-only` (rel51): whether a
    /// left side's application of a constructor production that overloads a function production
    /// matches a term of another root, which turns on whether some element of an argument sort
    /// the text leaves unconfined is taken by the constructor to it. Under `terms-only` every
    /// element there is built by the sort's terms, so the pair is the function's own question,
    /// whether it takes some covered argument to the subject's: `run(dblExp(V))` matches
    /// `run(inj(4))` and not `run(inj(3))`. krust computes that nowhere, since no step inverts
    /// the function (a left side written already lowered, `run(inj(dblInt(I)))`, halts
    /// `Instantiation` at both), and refuting the pair by its roots would give `done(1)` at
    /// `run(4)` too, the backends' departing answer. So the matcher neither refutes nor matches
    /// such a pair and names the point, a stop in every mode
    /// ([`separates_overloading_constructor_pattern`]; ticket
    /// krust-rel51-pending-overloading-constructor-in-left-side).
    pub const OVERLOADING_CONSTRUCTOR_IN_LEFT_SIDE: Self =
        Self::at("overloading-constructor-in-left-side");

    /// kk:t790-hook-constant-recognition, whose default is `by-id` (rel51): which mark of a
    /// symbol declaration, its name or its `symbol'Kywd'` attribute, makes it one of `BYTES`'
    /// constants `LE`, `BE`, `Signed` and `Unsigned` at `BYTES.bytes2int` and `BYTES.int2bytes`.
    /// The marks part only in a written text (the load keeps a parting symbol's keywords,
    /// `SymbolAttributes::parted_constant_keywords`). `builtin::bytes` recognises the constants
    /// by id, the default `by-id`; where an argument's marks part it reads the point there
    /// (`by_id_where_marks_part`): a default-mode run takes `by-id` and records it, a strict run
    /// stops, and work in no scope leaves the application unevaluated. Where the marks agree
    /// nothing rests on the row and nothing is recorded.
    pub const HOOK_CONSTANT_RECOGNITION: Self = Self::at("hook-constant-recognition");

    /// kk:t795-json2string-non-json-term, decided `converted`: `JSON2String` at a term JSON's
    /// syntax has no string for, an infinite or NaN Float or an entry standing alone. Under
    /// `converted` the application has one string no sentence names, which krust writes and
    /// marks as its implementation-chosen value `json-text` (`builtin::json`).
    pub const JSON2STRING_NON_JSON_TERM: Self = Self::at("json2string-non-json-term");

    /// kk:t803-json-sort-subsort-only, decided `own-sort-productions`: whether a text whose JSON
    /// sort a subsort production of its own extends (`syntax JSON ::= Foo`) has extended the
    /// sort "with their own constructors" (json.md:35-36). Under `own-sort-productions` it has
    /// not, so `JSON2String` has a value at every term of the sort there, an injected `foo()` at
    /// kk:t795-json2string-non-json-term's point; `JSON2String` in such a text reads it
    /// (`builtin::json`).
    pub const JSON_SUBSORT_EXTENSION: Self = Self::at("json-subsort-extension");
}

impl OpenPoint {
    /// The registry's parameter this point names.
    ///
    /// The `expect` is unreachable by construction: the name is private, and every point is made
    /// by [`OpenPoint::at`] (no literal is written, in this module either), which returns a point
    /// only for a row of [`PARAMETERS`] (in a constant a missing row fails the build, and called at
    /// run time it panics itself), or by [`OpenPoint::listed`] or [`OpenPoint::of_listed`], for a
    /// row of either table.
    pub fn parameter(self) -> &'static Parameter {
        Parameter::listed(self.parameter).expect("an open point names a registry parameter")
    }

    /// The row, and its reading, under which this point's readings are stated, where its entry
    /// states them only under another row's reading. kk:t809-float-rem-special-operands (5), (6)
    /// state infinite-dividend and infinite-divisor under kk:t144-float-comparisons's `ends` (the
    /// tokens `Infinity` and `-Infinity` name the ends of the order), and under its `rest` the
    /// point does not arise as stated; the rows float-rem-infinite-dividend and
    /// float-rem-infinite-divisor rest on row float-infinity-token-order so, and so does
    /// float-root-infinite-operand (kk:t844-float-root-special-operands's infinity-limit, "under
    /// kk:t144-float-comparisons's reading ends"), and so do the four rows of
    /// kk:t849-float-arith-infinite-operand (each row's reason: "The default holds under
    /// kk:t144-float-comparisons's reading ends, and Default records row
    /// float-infinity-token-order with it"), and so do float-max-min-infinite-operand,
    /// float-round-infinite-operand and float-log-infinity (kk:t846, kk:t847 and kk:t848: each
    /// reading is stated "under kk:t144-float-comparisons's reading ends", and each row's reason
    /// says the same of its default). An answer at such a
    /// point rests on both readings: a site reads the premise's beside its own
    /// (`builtin::float`), a default-mode run records both, and a run granted neither stops at
    /// the premise first, the question the point's own presupposes ([`halt_point`]).
    pub(crate) fn stated_under(self) -> Option<(Self, &'static str)> {
        const UNDER_INFINITY_TOKEN_ORDER: [OpenPoint; 10] = [
            OpenPoint::FLOAT_REM_INFINITE_DIVIDEND,
            OpenPoint::FLOAT_REM_INFINITE_DIVISOR,
            OpenPoint::FLOAT_ROOT_INFINITE_OPERAND,
            OpenPoint::FLOAT_ARITH_INFINITE_OPERAND,
            OpenPoint::FLOAT_ARITH_INFINITE_DIVISOR,
            OpenPoint::FLOAT_ZERO_TIMES_INFINITY,
            OpenPoint::FLOAT_ARITH_INDETERMINATE,
            OpenPoint::FLOAT_MAX_MIN_INFINITE_OPERAND,
            OpenPoint::FLOAT_ROUND_INFINITE_OPERAND,
            OpenPoint::FLOAT_LOG_INFINITY,
        ];
        UNDER_INFINITY_TOKEN_ORDER
            .contains(&self)
            .then_some((Self::FLOAT_INFINITY_TOKEN_ORDER, ENDS))
    }

    /// The point of a reading a KORE list carries (`kRustAxiomReadings`, `kRustClaimReadings`, a
    /// start's readings), asked where the listing axiom applies, the listing claim's proof
    /// starts or the listing start is taken: a row of [`PARAMETERS`] or of
    /// [`FRONTEND_PARAMETERS`] ([`Parameter::listed`]). It and [`Self::of_listed`] are the
    /// constructors of a frontend row's point, and such a point is only answered ([`answer`]) or
    /// named: no step compares it with a point constant, since none names a frontend row. Panics
    /// where `reading` names no row, which the lists' readers refuse before
    /// (`rule::axiom_readings`, `claim::frontend_readings`, k-rust's `request_start_readings`).
    pub(crate) fn listed(reading: &ParameterReading) -> Self {
        Self::of_listed(reading.parameter)
            .unwrap_or_else(|| panic!("{} is no registry row", reading.parameter))
    }

    /// The point of the row named `name` that a list of readings may carry, a row of
    /// [`PARAMETERS`] or of [`FRONTEND_PARAMETERS`] ([`Parameter::listed`]), or `None` where
    /// neither table has a row of that name. For a reader of a result's readings that names the
    /// points of the readings no row's choice takes, as a set ([`OpenPoints::of`]), in the
    /// registry's row order.
    #[must_use]
    pub fn of_listed(name: &str) -> Option<Self> {
        Parameter::listed(name).map(|parameter| Self {
            parameter: parameter.name,
        })
    }

    /// The registry name of the parameter this point names ([`Parameter::name`]).
    #[must_use]
    pub const fn parameter_name(self) -> &'static str {
        self.parameter
    }
}

impl std::fmt::Display for OpenPoint {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(self.parameter)
    }
}

/// Triples `(dependent, under, reading)` of points and a reading of `under` where, at a stop open
/// at both points, `dependent` bears only where `under` takes another reading than `reading`: the
/// stop lists `under` first ([`OpenPoints::iter`]), a caller that names one point of the stop
/// names `under` ([`OpenPoints::first`]), and a joint stop at both is conditional
/// ([`OpenPointsKind::Conditional`]).
///
/// - rule-blocks-with-undefined-result under hook-at-declared-sort: a step stops at both where
///   the right-hand side's definedness is the opaque `\ceil` of a set whose value rests on the
///   reading `hook-carries` (kk:t207-hook-result-sort). Under `hook-carries` the right-hand side
///   is defined and the rule applies; only under the other reading may it have no value, and only
///   there does kk:t03-applied-rule-blocks decide whether the application blocks the larger
///   priority numbers (a8 Q61, 2026-12-04; `rewrite::step`'s `blocking_answer`).
const BEARS_UNDER: &[(OpenPoint, OpenPoint, &str)] = &[(
    OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT,
    OpenPoint::HOOK_AT_DECLARED_SORT,
    HOOK_CARRIES,
)];

/// How a stop open at several points rests on them ([`OpenPoints::kind`]); a stop at one point
/// has none.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum OpenPointsKind {
    /// A reading of any one of the points suffices ([`OpenPoints::of`], [`answer_either`]).
    Alternatives,
    /// The step needs a reading of every one of the points ([`OpenPoints::joint`]).
    Joint,
    /// The step needs a reading of some of the points outright and of each other one only where
    /// a point it bears under takes another reading than a named one ([`OpenPoints::conditions`]):
    /// a joint stop at a point and at one that bears under it ([`BEARS_UNDER`]).
    Conditional,
}

/// The rows a set of points ranges over: those of [`PARAMETERS`], then those of
/// [`FRONTEND_PARAMETERS`] ([`OpenPoint::listed`]).
const POINT_ROWS: usize = PARAMETERS.len() + FRONTEND_PARAMETERS.len();

/// The words of [`OpenPoints`]' bits, one bit per row of [`POINT_ROWS`].
const POINT_WORDS: usize = POINT_ROWS.div_ceil(64);

/// The points at which work stopped, taking no reading of any: a nonempty set. A stop names
/// points, never readings. An end's open set is a set of points (an end's `open` list), and the
/// answer at a stop may rest on several at once, in one of two ways that a set of several keeps
/// apart ([`Self::is_joint`]):
///
/// - alternatives ([`Self::of`]): the answer parts only where every one of them takes another
///   reading than the one that restores it ([`answer_either`]), so a reading of any one suffices
///   and no single point is what the answer is open at;
/// - a joint stop ([`Self::joint`]): the step needs a reading of every one of them, and a
///   reading of some alone leaves it open; it is conditional where one of them bears only under
///   some readings of another ([`Self::kind`], [`Self::conditions`]).
///
/// A stop at one point is a set of one ([`From<OpenPoint>`]), whose writing is the point's, and
/// which is neither.
///
/// A set of rows of the registry's tables, one bit each, in row order, and whether it is joint,
/// so that it is `Copy` and holds every point exactly, whatever its size. Two sets are equal
/// where they hold the same points in the same way. Its order ([`Ord`]) is a total order on the
/// sets, which no meaning rests on.
#[derive(Clone, Copy, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct OpenPoints {
    rows: [u64; POINT_WORDS],
    /// Whether the step needs a reading of every point ([`Self::joint`]); `false` for
    /// alternatives and for a set of one.
    joint: bool,
}

impl OpenPoints {
    /// The row of `point` in [`POINT_ROWS`]: its row of [`PARAMETERS`] ([`Parameter::named`]),
    /// or past them, its row of [`FRONTEND_PARAMETERS`].
    fn row(point: OpenPoint) -> usize {
        named_row(point.parameter)
            .or_else(|| {
                FRONTEND_PARAMETERS
                    .iter()
                    .position(|row| row.name == point.parameter)
                    .map(|row| PARAMETERS.len() + row)
            })
            .expect("an open point names a registry parameter")
    }

    /// The point of row `row` of [`POINT_ROWS`].
    fn point(row: usize) -> OpenPoint {
        let parameter = PARAMETERS
            .get(row)
            .unwrap_or_else(|| &FRONTEND_PARAMETERS[row - PARAMETERS.len()]);
        OpenPoint {
            parameter: parameter.name,
        }
    }

    /// The set of `points` as alternatives (a reading of any one suffices, [`answer_either`]);
    /// `None` where there are none, since a stop is at some point.
    pub fn of(points: impl IntoIterator<Item = OpenPoint>) -> Option<Self> {
        let mut rows = [0; POINT_WORDS];
        for point in points {
            let row = Self::row(point);
            rows[row / 64] |= 1 << (row % 64);
        }
        (rows != [0; POINT_WORDS]).then_some(Self { rows, joint: false })
    }

    /// The joint stop at `points`: the step needs a reading of every one. `None` where there
    /// are none; a set of one where they are one point, which no combination qualifies. The
    /// points are listed as every set's are ([`Self::iter`]).
    pub fn joint(points: impl IntoIterator<Item = OpenPoint>) -> Option<Self> {
        Self::of(points).map(|set| Self {
            joint: set.single().is_none(),
            ..set
        })
    }

    /// Whether the set is a joint stop of several points ([`Self::joint`]): the step needs a
    /// reading of every one. `false` for alternatives and for a set of one.
    #[must_use]
    pub fn is_joint(self) -> bool {
        self.joint
    }

    /// How the stop rests on its points: `None` for a set of one; alternatives where a reading of
    /// any one suffices; at a joint stop, conditional where a point of it bears under another of
    /// it ([`Self::conditions`]), so that the step needs it only under some readings of that
    /// other, and joint otherwise.
    #[must_use]
    pub fn kind(self) -> Option<OpenPointsKind> {
        if self.single().is_some() {
            None
        } else if !self.joint {
            Some(OpenPointsKind::Alternatives)
        } else if self.conditions().next().is_some() {
            Some(OpenPointsKind::Conditional)
        } else {
            Some(OpenPointsKind::Joint)
        }
    }

    /// The conditions of a joint stop, each `(dependent, under, reading)`: the step needs a
    /// reading of `dependent` only where `under` takes another reading than `reading`
    /// ([`BEARS_UNDER`]), both points of the set. None at alternatives, where no point is needed.
    pub fn conditions(self) -> impl Iterator<Item = (OpenPoint, OpenPoint, &'static str)> {
        BEARS_UNDER
            .iter()
            .copied()
            .filter(move |&(dependent, under, _)| {
                self.joint && dependent != under && self.contains(dependent) && self.contains(under)
            })
    }

    /// The points of a joint stop the step needs a reading of outright, in the set's order
    /// ([`Self::iter`]): those no condition qualifies ([`Self::conditions`]).
    pub fn needed_outright(self) -> impl Iterator<Item = OpenPoint> {
        self.iter().filter(move |&point| {
            !self
                .conditions()
                .any(|(dependent, _, _)| dependent == point)
        })
    }

    /// Whether `point` is one of the set.
    #[must_use]
    pub fn contains(self, point: OpenPoint) -> bool {
        let row = Self::row(point);
        self.rows[row / 64] & (1 << (row % 64)) != 0
    }

    /// The points of the set in dependency order: a point listed after each point of the set it
    /// bears under ([`BEARS_UNDER`]), the registry's row order the stable tie-break among the
    /// rest. The order is a listing of the set, which its identity ([`Eq`]) does not read.
    pub fn iter(self) -> impl Iterator<Item = OpenPoint> {
        let mut left: Vec<OpenPoint> = (0..POINT_ROWS)
            .filter(|row| self.rows[row / 64] & (1 << (row % 64)) != 0)
            .map(Self::point)
            .collect();
        let mut listed = Vec::with_capacity(left.len());
        while !left.is_empty() {
            // The first point in row order none of whose points it bears under is left; the
            // relation has no cycle (`bears_under_has_no_cycle`), so one always is.
            let next = left
                .iter()
                .position(|&point| {
                    !BEARS_UNDER.iter().any(|&(dependent, under, _)| {
                        dependent == point && under != point && left.contains(&under)
                    })
                })
                .expect("bears-under is acyclic");
            listed.push(left.remove(next));
        }
        listed.into_iter()
    }

    /// The point, where the set is of one point; `None` where it holds several.
    #[must_use]
    pub fn single(self) -> Option<OpenPoint> {
        let mut points = self.iter();
        match (points.next(), points.next()) {
            (Some(point), None) => Some(point),
            _ => None,
        }
    }

    /// The dependency-first point of the set ([`Self::iter`]): the one a caller that names a
    /// single point of a stop names, the others beside it. It is not "the" point of a stop open
    /// at several ([`Self::single`] is `None` there): a decision that reads which points a stop
    /// is open at reads [`Self::contains`] or [`Self::single`].
    #[must_use]
    pub fn first(self) -> OpenPoint {
        self.iter()
            .next()
            .expect("a set of open points is nonempty")
    }
}

impl From<OpenPoint> for OpenPoints {
    fn from(point: OpenPoint) -> Self {
        Self::of([point]).expect("a point makes a nonempty set")
    }
}

/// A set equals a point where it is the set of that point alone: a stop open at several points
/// is at no one of them.
impl PartialEq<OpenPoint> for OpenPoints {
    fn eq(&self, point: &OpenPoint) -> bool {
        self.single() == Some(*point)
    }
}

impl std::fmt::Debug for OpenPoints {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.is_joint() {
            formatter.write_str("joint ")?;
        }
        formatter.debug_set().entries(self.iter()).finish()
    }
}

/// The points' names in dependency order ([`OpenPoints::iter`]), separated by `", "`: a set of
/// one is written as its point is. Whether a set of several is joint, the text around it says
/// ([`OpenPoints::is_joint`]).
impl std::fmt::Display for OpenPoints {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for (index, point) in self.iter().enumerate() {
            if index > 0 {
                formatter.write_str(", ")?;
            }
            formatter.write_str(point.parameter)?;
        }
        Ok(())
    }
}

impl OpenPoint {
    /// The point of the registry row named `parameter`, checked when the constant it defines is
    /// evaluated, at compile time: the row is one of [`PARAMETERS`] (so a registry release that
    /// drops or renames a row krust's code names fails the build there), and its choice is no
    /// policy this build does not know ([`KNOWN_POLICIES`]), since a step at the point reads the
    /// choice. A failure is one line naming the row, its entry file and the policy ([`Check`]).
    /// It is the one constructor of a point of [`PARAMETERS`] a step names ([`Self::listed`] and
    /// [`Self::of_listed`] make the point of a row a reading list carries); called at run time
    /// (the point of a [`ParameterReading`]'s name) it checks the same and panics with that line.
    pub const fn at(parameter: &'static str) -> Self {
        let row = row(parameter);
        if let Choice::Policy { name, .. } = &row.choice
            && !contains(KNOWN_POLICIES, name)
        {
            Check::at_row(row)
                .push(": policy ")
                .push(name)
                .push(" is none this build of krust knows (open_point::KNOWN_POLICIES)")
                .fail();
        }
        Self { parameter }
    }
}

/// The one-line message a compile-time check of a name krust's code uses fails with, so that
/// whoever edited the registry or a catalogue entry reads which row, which entry file and which
/// reading or policy without reading this crate. A constant's panic cannot format its message,
/// so it is built here, in a fixed buffer (a longer text is cut).
struct Check {
    bytes: [u8; 512],
    length: usize,
}

impl Check {
    const fn new(text: &str) -> Self {
        Self {
            bytes: [0; 512],
            length: 0,
        }
        .push(text)
    }

    /// The message's start, naming `row`: `registry row <name> (kcore/open-points.toml), entry
    /// <CATALOGUE><dir>/entry.toml`, and ` at point <point>` at a row of an entry of several points.
    const fn at_row(row: &Parameter) -> Self {
        let entry = row.entry.as_bytes();
        let directory =
            if entry.len() > 3 && entry[0] == b'k' && entry[1] == b'k' && entry[2] == b':' {
                entry.split_at(3).1
            } else {
                entry
            };
        let check = Self::new("registry row ")
            .push(row.name)
            .push(" (kcore/open-points.toml), entry ")
            .push(CATALOGUE)
            .push_bytes(directory)
            .push("/entry.toml");
        match row.point {
            Some(point) => check.push(" at point ").push(point),
            None => check,
        }
    }

    const fn push(self, text: &str) -> Self {
        self.push_bytes(text.as_bytes())
    }

    const fn push_bytes(mut self, text: &[u8]) -> Self {
        let mut index = 0;
        while index < text.len() && self.length < self.bytes.len() {
            self.bytes[self.length] = text[index];
            self.length += 1;
            index += 1;
        }
        self
    }

    const fn fail(&self) -> ! {
        match core::str::from_utf8(self.bytes.split_at(self.length).0) {
            Ok(text) => panic!("{}", text),
            Err(_) => panic!("a registry name krust's code uses fails its compile-time check"),
        }
    }
}

/// The directory of the catalogue's entries, from the repository's root: `kk:<dir>`'s file is
/// `<CATALOGUE><dir>/entry.toml`.
const CATALOGUE: &str = "krs/semantics/kore/texts/";

/// Whether `left` and `right` are the same text, at compile time.
const fn same(left: &str, right: &str) -> bool {
    let (left, right) = (left.as_bytes(), right.as_bytes());
    if left.len() != right.len() {
        return false;
    }
    let mut index = 0;
    while index < left.len() {
        if left[index] != right[index] {
            return false;
        }
        index += 1;
    }
    true
}

/// Whether `names` contains `name`, at compile time.
const fn contains(names: &[&str], name: &str) -> bool {
    let mut index = 0;
    while index < names.len() {
        if same(names[index], name) {
            return true;
        }
        index += 1;
    }
    false
}

/// The row of [`PARAMETERS`] named `name`; evaluated in a constant, a missing row fails the build.
const fn row(name: &str) -> &'static Parameter {
    let mut index = 0;
    while index < PARAMETERS.len() {
        if same(PARAMETERS[index].name, name) {
            return &PARAMETERS[index];
        }
        index += 1;
    }
    Check::new("kcore/open-points.toml has no registry row ")
        .push(name)
        .push(", which krust's code names (open_point::PARAMETERS leaves out the frontend rows)")
        .fail()
}

/// Whether `row` names `reading`: one of its entry's readings, its default or a policy pick,
/// or, on a departure row, one of its columns' mutant ids. At compile time.
const fn names_reading(row: &Parameter, reading: &str) -> bool {
    let chosen = match &row.choice {
        Choice::Default(default) => same(default, reading),
        Choice::Policy { picks, .. } => contains(picks, reading),
        Choice::Undecided => false,
    };
    let departure = match row.kind {
        RowKind::Departure { mutants } => contains(mutants, reading),
        RowKind::Choice => false,
    };
    contains(row.readings, reading) || chosen || departure
}

/// The policies this build's steps know how to apply: [`chosen_reading`]'s and
/// [`per_case_reading`]'s, `least-candidate`, whose pick `rule_order` takes per instance from
/// the priorities it compares, and `nonnegative-numeral-else-unstated`, whose pick the load
/// takes per priority attribute ([`priority_numeral_digits`]). A point constant (each is defined
/// through [`OpenPoint::at`]) whose row's policy is none of these fails the build, `cargo check`
/// included.
pub(crate) const KNOWN_POLICIES: &[&str] = &[
    PER_CASE,
    STATED_VALUE_ELSE_NONE,
    UNSIGNED_INDEX_ELSE_NONE,
    MEET_CLOSED_FAMILY,
    DESCRIPTION_WITHIN_LENGTH_ELSE_REST,
    LEAST_CANDIDATE,
    NONNEGATIVE_NUMERAL_ELSE_UNSTATED,
];

/// The policy `least-candidate` (kk:t424-rewrite-owise-beside-another-priority,
/// kk:t425-eq-owise-beside-another-priority): per instance, the pick whose number is the least.
const LEAST_CANDIDATE: &str = "least-candidate";

/// The policy `nonnegative-numeral-else-unstated` (kk:t409-priority-not-numeral, the registry
/// row priority-not-a-numeral): at a `priority` attribute whose one string argument is a sign
/// followed by one or more of the digits 0 to 9 naming a non-negative integer (`"+5"`, `"+05"`,
/// `"+0"`, `"-0"`), [`AS_INTEGER`], the axiom's number being that integer; at every other form
/// the row covers (`"-1"`, `""`, `"x1"`, a lone sign), `unstated`.
const NONNEGATIVE_NUMERAL_ELSE_UNSTATED: &str = "nonnegative-numeral-else-unstated";

/// kk:t409-priority-not-numeral's reading `as-integer`: a priority attribute whose argument is an
/// optional sign followed by digits states the integer they name.
pub(crate) const AS_INTEGER: &str = "as-integer";

/// `as-integer` of `priority-not-a-numeral` ([`AS_INTEGER`]), the pick of the row's policy that
/// the load takes at a priority written as a sign and digits naming a non-negative integer
/// (`rule::RuleNumbers::as_integer`). A definition whose load reads a priority so, beside
/// another axiom whose order against it the number decides, records it at load
/// (`definition::load_readings`), and each step whose order rests on such a number asks it
/// (`rule_order`).
pub(crate) const PRIORITY_AS_INTEGER: ParameterReading =
    ParameterReading::at(OpenPoint::PRIORITY_NOT_A_NUMERAL, AS_INTEGER);

/// The digits of the number a `priority` attribute's one string argument `text` states, read in
/// decimal: `text` itself where it is one or more of the digits 0 to 9 and nothing else (no
/// point of the registry; kk:t420-priority-numerals), and, where it is a `+` or `-` followed by
/// one or more such digits, the digits after the sign where the registry row
/// priority-not-a-numeral's choice takes [`AS_INTEGER`] there. Its policy
/// `nonnegative-numeral-else-unstated` takes it exactly where the integer is non-negative: a
/// priority is a place in an order that starts at 0 (user_manual.md 1726-1730), and `"+5"` names
/// the place `"5"` names, `"-0"` the place `"0"` names. `None` at every other text, where the
/// policy takes `unstated` (`"-1"` names an integer before the order's start; `""`, `"x1"`, a
/// lone sign, `"+-5"` name none), and at every signed text under a choice that is not this
/// policy with that pick.
///
/// The load reads an axiom's number through it (`rule::priority_number`) and refuses the axiom
/// at `None`, naming the row (ticket krust-priority-unstated-follows: krust does not compute what
/// `unstated` leaves fixed); the frontend's check of a sentence's priority reads it too. The
/// pick is taken exactly where the digits given back are not `text` itself (a signed text), and
/// the load marks such an axiom (`rule::RuleNumbers::as_integer`): it records the reading where
/// an order rests on it (`definition::load_readings`), and each step whose order rests on it asks
/// it ([`PRIORITY_AS_INTEGER`], `rule_order`), so a strict run stops there.
pub fn priority_numeral_digits(text: &str) -> Option<&str> {
    let digits = |text: &str| !text.is_empty() && text.bytes().all(|byte| byte.is_ascii_digit());
    if digits(text) {
        return Some(text);
    }
    let (negative, unsigned) = match text.as_bytes().first() {
        Some(b'+') => (false, &text[1..]),
        Some(b'-') => (true, &text[1..]),
        _ => return None,
    };
    if !digits(unsigned) {
        return None;
    }
    let nonnegative = !negative || unsigned.bytes().all(|byte| byte == b'0');
    let row = Parameter::named(crate::registry_rows::PRIORITY_NOT_A_NUMERAL)?;
    let takes = match &row.choice {
        Choice::Policy { name, picks } if *name == NONNEGATIVE_NUMERAL_ELSE_UNSTATED => {
            nonnegative && picks.contains(&AS_INTEGER)
        }
        Choice::Default(_) | Choice::Policy { .. } | Choice::Undecided => false,
    };
    takes.then_some(unsigned)
}

/// One of KCore's open-point parameters, as `kcore/open-points.toml` states it.
#[derive(Debug, Eq, PartialEq)]
pub struct Parameter {
    /// The stable descriptive name: the identifier a run's answer and record use.
    pub name: &'static str,
    /// The catalogue entry that rules on the point, `kk:<dir>`. Nothing a run answers or
    /// records names it; a comparison of the readings' ends names the entries its ends differ
    /// at by it.
    pub entry: &'static str,
    /// The registry's `point`: at an entry of several open points (the catalogue's
    /// `[[default]]`, krs/semantics/kore/SCHEMA.md 2.4 "Several points"), the entry's name of
    /// the point this parameter decides, lower-case words joined by hyphens; `None` at an entry
    /// of one point, whose one registry row carries no `point`. A reading of a parameter with a
    /// point is cited `kk:<dir>/<point>#<reading>` ([`Self::reading_id`]).
    pub point: Option<&'static str>,
    /// The entry's readings at the point: the names of the entry's `[[reading]]` tables, or, at
    /// an entry of several points, of those whose `points` name [`Self::point`]. They are a set;
    /// their order here means nothing.
    pub readings: &'static [&'static str],
    /// The registry's `kind`, with what krust records of its `columns`: [`RowKind::Choice`] for
    /// a row without `kind`, [`RowKind::Departure`] for `kind = "depart"`.
    pub kind: RowKind,
    /// The registry's `default`, or its `policy` and `picks`; [`Choice::Undecided`] exactly when
    /// its `status` is `undecided`.
    pub choice: Choice,
}

/// What a registry row's decision stands against.
#[derive(Debug, Eq, PartialEq)]
pub enum RowKind {
    /// A row without `kind`: the decision picks among the entry's readings, so its default
    /// and every policy pick is one of [`Parameter::readings`].
    Choice,
    /// A row of `kind = "depart"`: the decision departs from the text or from an
    /// implementation, which the registry's `columns` report, one source each. Its default and
    /// every policy pick are readings of the entry, as at any row (the build fails otherwise),
    /// `rest` included: where the decision is that each interpretation gives its own value or
    /// none, the entry states that as its reading `rest` (kcore/open-points.toml's header; a8,
    /// 2026-11-30). `mutants` are the distinct mutant ids of the row's departing columns, in the
    /// registry's order; the columns' outcomes, relations and evidence are the registry's and
    /// krust carries none of them.
    Departure { mutants: &'static [&'static str] },
}

/// How a parameter's reading is chosen.
#[derive(Debug, Eq, PartialEq)]
pub enum Choice {
    /// One of the entry's readings, everywhere, on a departure row as on any row.
    Default(&'static str),
    /// A stated rule that picks one of `picks`, each one of the entry's readings, per instance.
    Policy {
        name: &'static str,
        picks: &'static [&'static str],
    },
    /// No reading is chosen: a run stops at a step depending on the parameter, taking no
    /// reading of it, in both modes.
    Undecided,
}

impl Choice {
    /// Whether a run in [`ReadingMode::Default`] may read `reading` under this choice.
    pub fn admits(&self, reading: &str) -> bool {
        match self {
            Self::Default(default) => *default == reading,
            Self::Policy { picks, .. } => picks.contains(&reading),
            Self::Undecided => false,
        }
    }
}

/// The slots of [`PARAMETERS_BY_NAME`]: a power of two at least twice the rows, so that a probe
/// meets an empty slot after few steps.
const NAME_SLOTS: usize = (2 * PARAMETERS.len()).next_power_of_two();

/// An empty slot of [`PARAMETERS_BY_NAME`].
const NO_ROW: usize = usize::MAX;

/// The rows of [`PARAMETERS`] by name, an open-addressing table with linear probing from
/// [`name_hash`], built at compile time, so that it takes no allocation or initialization at run
/// time. A name holds the slot of its first row in row order; a later row of the same name is
/// left out, as a scan in row order never reaches it.
static PARAMETERS_BY_NAME: [usize; NAME_SLOTS] = parameters_by_name();

/// FNV-1a of `name`'s bytes, a function of the text alone that compile-time code can compute.
const fn name_hash(name: &str) -> usize {
    let bytes = name.as_bytes();
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    let mut index = 0;
    while index < bytes.len() {
        hash ^= bytes[index] as u64;
        hash = hash.wrapping_mul(0x0100_0000_01b3);
        index += 1;
    }
    hash as usize
}

/// Whether two names are one text, at compile time.
const fn same_name(left: &str, right: &str) -> bool {
    let (left, right) = (left.as_bytes(), right.as_bytes());
    if left.len() != right.len() {
        return false;
    }
    let mut index = 0;
    while index < left.len() {
        if left[index] != right[index] {
            return false;
        }
        index += 1;
    }
    true
}

const fn parameters_by_name() -> [usize; NAME_SLOTS] {
    let mut slots = [NO_ROW; NAME_SLOTS];
    let mut row = 0;
    while row < PARAMETERS.len() {
        let name = PARAMETERS[row].name;
        let mut slot = name_hash(name) & (NAME_SLOTS - 1);
        loop {
            if slots[slot] == NO_ROW {
                slots[slot] = row;
                break;
            }
            if same_name(PARAMETERS[slots[slot]].name, name) {
                break;
            }
            slot = (slot + 1) & (NAME_SLOTS - 1);
        }
        row += 1;
    }
    slots
}

/// The index in [`PARAMETERS`] of the first row named `name`, looked up in
/// [`PARAMETERS_BY_NAME`].
fn named_row(name: &str) -> Option<usize> {
    let mut slot = name_hash(name) & (NAME_SLOTS - 1);
    loop {
        let row = PARAMETERS_BY_NAME[slot];
        if row == NO_ROW {
            return None;
        }
        if PARAMETERS[row].name == name {
            return Some(row);
        }
        slot = (slot + 1) & (NAME_SLOTS - 1);
    }
}

impl Parameter {
    /// The parameter of the registry named `name`: the first row of [`PARAMETERS`] of that name,
    /// the row a scan in row order finds, looked up in [`PARAMETERS_BY_NAME`].
    pub fn named(name: &str) -> Option<&'static Self> {
        named_row(name).map(|row| &PARAMETERS[row])
    }

    /// The row named `name` that a KORE list of readings may carry: a parameter of
    /// [`PARAMETERS`] ([`Self::named`]), or a frontend row of [`FRONTEND_PARAMETERS`], whose
    /// reading only the frontend's parse takes and only such a list carries. Read by the lists'
    /// readers, the grants ([`NamedReadings::from_ids`]) and the answer and record of a listed
    /// reading; a step resolves a point by [`Self::named`], which finds no frontend row.
    pub fn listed(name: &str) -> Option<&'static Self> {
        Self::named(name).or_else(|| FRONTEND_PARAMETERS.iter().find(|row| row.name == name))
    }

    /// Whether this build knows the rule of this row's choice: a default, no choice, or a
    /// policy of [`KNOWN_POLICIES`]. Only such a row is a point a run can ask
    /// ([`OpenPoint::at`]), so a reading named at run time (a request's start readings) of a
    /// row whose policy krust has no rule for is refused before any run.
    pub fn choice_known(&self) -> bool {
        !matches!(&self.choice, Choice::Policy { name, .. } if !KNOWN_POLICIES.contains(name))
    }

    /// The full id of `reading`, a reading of this parameter, the spelling
    /// `kcore/open-points.toml` and the catalogue cite a reading in: `kk:<dir>#<reading>` at an
    /// entry of one point (`kk:t260-cell-collection-subsort#one-cell-collection`), and
    /// `kk:<dir>/<point>#<reading>` at an entry of several, where a reading name alone does not
    /// say which point it answers.
    pub fn reading_id(&self, reading: &str) -> String {
        match self.point {
            None => format!("{}#{reading}", self.entry),
            Some(point) => format!("{}/{point}#{reading}", self.entry),
        }
    }

    /// Whether a run may record `reading` of this parameter: one of its entry's readings, `rest`
    /// as any other (a row's `rest` is its entry's reading, on a departure row too:
    /// [`RowKind::Departure`]).
    ///
    /// At a row whose choice gives `rest` ([`Self::gives_rest`]), a departure row's own column
    /// mutant ids are recordable too: they are names of values krust may pick for itself there
    /// ([`Self::krust_pick`]), each naming an existing mutant and claiming no reading of the
    /// entry.
    pub fn records(&self, reading: &str) -> bool {
        self.readings.contains(&reading) || self.column_mutant(reading)
    }

    /// Whether this row's choice gives `rest` at some instance: a default of `rest`, or a policy
    /// with `rest` among its picks.
    pub fn gives_rest(&self) -> bool {
        match &self.choice {
            Choice::Default(default) => *default == REST,
            Choice::Policy { picks, .. } => picks.contains(&REST),
            Choice::Undecided => false,
        }
    }

    /// Whether `reading` names a value krust picks for itself where this row's choice gives
    /// `rest` (owner ruling, relayed by a8, 2026-11-28): a departure row's column mutant id its
    /// choice does not admit, or a name of krust's own at the row ([`KRUST_OWN_PICKS`]:
    /// [`UNSPECIFIED`] at every such row), at a row whose choice gives `rest`. A default-mode run
    /// takes such a pick and records it ([`answer`]); being no registry decision, it is not
    /// decided (`k_rust::backend::proving::is_decided`). A strict run stops there, and work that
    /// must hold in every reading withholds, as at any `rest`.
    ///
    /// A reading of the entry other than the ones the choice admits is no pick: it is an
    /// alternative reading, whose models the `rest` row's own include, and a value it alone
    /// gives is falsified by some model of the default reading, so a default-mode run that took
    /// it would answer a wrong value (a8's ruling, 2026-12-04, at rangemap-choice-which-key's
    /// `least-first`). Such a reading is recorded only where a run names it.
    pub fn krust_pick(&self, reading: &str) -> bool {
        self.gives_rest()
            && !self.choice.admits(reading)
            && (self.column_mutant(reading) || self.own_pick(reading))
    }

    /// Whether `reading` is a name of krust's own at this row ([`KRUST_OWN_PICKS`]): no reading
    /// of the entry, so no Explore assignment takes it.
    fn own_pick(&self, reading: &str) -> bool {
        KRUST_OWN_PICKS
            .iter()
            .any(|pick| pick.name == reading && pick.row.is_none_or(|row| row == self.name))
    }

    /// Whether `reading` is the mutant id of one of this departure row's own columns, at a row
    /// whose choice gives `rest`.
    fn column_mutant(&self, reading: &str) -> bool {
        let RowKind::Departure { mutants } = self.kind else {
            return false;
        };
        self.gives_rest() && mutants.contains(&reading)
    }
}

/// kk:t03-applied-rule-blocks' reading `applied-blocks`: whether a rule applies is decided by
/// its left side and its `requires`, so an application whose result has no value still blocks
/// the rules of a larger priority number.
pub(crate) const APPLIED_BLOCKS: &str = "applied-blocks";
/// kk:t207-hook-result-sort's reading `hook-carries`: a collection hook is one operation at
/// every sort it is declared at, the library's, so at a cell `Set` collection's sort and at any
/// other `SET.Set` sort the concatenation of two sets with an element in common has no value, as
/// it has none at the library's `Set`.
pub(crate) const HOOK_CARRIES: &str = "hook-carries";
/// kk:t207-hook-result-sort's reading `dedup`: at a cell `Set` collection's shared instance the
/// de-duplicated collection; at (6) and (7), `hook-carries`' answer.
pub(crate) const DEDUP: &str = "dedup";
/// kk:t410-two-priority-attributes' reading `priority-smaller`: the least stated number holds.
pub(crate) const SMALLER_PRIORITY: &str = "priority-smaller";
/// kk:t424-rewrite-owise-beside-another-priority's reading `priority-attribute`: the priority
/// attribute's number holds.
pub(crate) const PRIORITY_ATTRIBUTE: &str = "priority-attribute";
/// kk:t424-rewrite-owise-beside-another-priority's reading `priority-owise`: owise's 200 holds.
pub(crate) const PRIORITY_OWISE: &str = "priority-owise";
/// kk:t427-mint-literal-width's reading `residue`: a machine-integer literal names its numeral
/// modulo 2^N, whatever its magnitude or sign.
pub(crate) const RESIDUE: &str = "residue";
/// kk:t440-hookless-token-dv's reading `distinct-elements`: each domain value of a hookless sort
/// is one element, and two of different decoded strings are different elements.
pub const DISTINCT_ELEMENTS: &str = "distinct-elements";
/// kk:t443-hookless-token-beyond-regex's reading `element`: `#token(t, S)` at a hookless sort
/// names the token of `S` whose text is `t` whatever the sort's token productions match, the
/// reading the frontend takes in writing it as a domain value and lists on the axiom
/// ([`crate::rule::RuleAttributes::frontend_readings`]).
pub const HOOKLESS_TOKEN_ELEMENT: ParameterReading =
    ParameterReading::at(OpenPoint::HOOKLESS_TOKEN_BEYOND_REGEX, "element");
/// kk:t439-kompiled-start's reading `initializer-value`: the start's `<generatedCounter>` holds
/// what the equation of the counter cell's initializer states, reached through the equation of
/// the symbol `topCellInitializer` names. A start that writes that content itself (the
/// constructor start of a kompiled definition) has taken this reading there, and a run from it
/// answers the point at its start ([`unread_start_reading`]).
pub const START_COUNTER_INITIALIZER_VALUE: ParameterReading =
    ParameterReading::at(OpenPoint::START_COUNTER, "initializer-value");
/// kk:t230-claim-reading's reading `claim-all-path`: a claim with no path attribute, on it or its
/// module, is an all-path claim, which the frontend writes with the all-path modality and lists
/// on the claim ([`crate::claim::ReachabilityClaim::frontend_readings`]).
pub const CLAIM_ALL_PATH: ParameterReading =
    ParameterReading::at(OpenPoint::CLAIM_WITHOUT_PATH_ATTRIBUTE, "claim-all-path");
/// kk:t230-claim-reading's reading `counter-any`: the generated counter a claim does not mention
/// ends its path with any value, which the frontend writes as the right side's counter bound by an
/// existential and lists on the claim ([`crate::claim::ReachabilityClaim::frontend_readings`]).
pub const CLAIM_COUNTER_ANY: ParameterReading =
    ParameterReading::at(OpenPoint::CLAIM_UNMENTIONED_COUNTER, "counter-any");
/// kk:t411-rewrite-free-set-variable's reading `model-condition`: a step is an instance of a rule
/// at some valuation, set variables included, so a rewrite axiom's left-side set variable bound
/// to the matched element gives a successor, and the closure admits others the text does not
/// name.
pub(crate) const MODEL_CONDITION: &str = "model-condition";
/// kk:t125-req-or's reading `can-evaluate-to-true`, which kk:t307-req-predicate-at-bool's names
/// alike: a `requires` holds where `true` is among the values it denotes.
pub(crate) const CAN_EVALUATE_TO_TRUE: &str = "can-evaluate-to-true";
/// kk:t202-int-pow-negative's and kk:t208-int-powmod-negative's reading `integer-power`: at
/// `B < 0` the power is stated where it is an integer, at `|A| = 1`.
pub(crate) const INTEGER_POWER: &str = "integer-power";
/// The reading `no-value` of kk:t202-int-pow-negative, kk:t208-int-powmod-negative,
/// kk:t356-list-off-range, kk:t456-list-mint-variants-off-range, kk:t441-mint-division-by-zero,
/// kk:t442-float-nonpositive-format-field, kk:t447-replaceat-memset-negative-start and
/// kk:t525-float-bounds-no-positive-datum: the application has no value at the point.
pub(crate) const NO_VALUE: &str = "no-value";
/// kk:t802-string-surrogate-characters' reading `scalar-values-only`: a String is a sequence of
/// Unicode scalar values, so no String holds a surrogate code point, and `chrChar` at a
/// surrogate's number names no character (kk:t712-chrchar-surrogate's `no-value`, an alias of
/// this reading).
pub(crate) const SCALAR_VALUES_ONLY: &str = "scalar-values-only";
/// kk:t795-json2string-non-json-term's reading `converted`: `JSON2String` has one string, no
/// sentence naming it, at every term of the unextended JSON sort.
pub(crate) const CONVERTED: &str = "converted";
/// kk:t803-json-sort-subsort-only's reading `own-sort-productions`: a subsort production of the
/// text's own adds no constructor production of the JSON sort, so the text is unextended.
pub(crate) const OWN_SORT_PRODUCTIONS: &str = "own-sort-productions";
/// kk:t214-eq-nonexec-owise's reading `in-order`: a non-executable equation counts among the
/// equations an `owise` one waits on, so where it may apply the `owise` equation states nothing.
pub(crate) const IN_ORDER: &str = "in-order";
/// The reading `rest` of an entry (kk:t13-fn-no-equation, kk:t170-substr-invalid-indices,
/// among others): the text does not choose, each interpretation
/// gives its own value or none, and only what holds under every choice is a consequence. It names
/// no value, so no step computes one from it; an application a hook's evaluator leaves
/// unevaluated under it, its definedness unknown, is its answer. A row chooses it only where its
/// entry has it as a `[[reading]]`, on a departure row as on any row ([`RowKind::Departure`]).
pub(crate) const REST: &str = "rest";
/// krust's answer at a row whose choice gives `rest` where the symbol is declared `total` and
/// krust computes no value the declaration gives (owner ruling, relayed by a8, 2026-11-28): the
/// application left unevaluated, defined at defined arguments, a value no reading names. It is
/// no reading of the row's entry ([`Parameter::records`]), and no registry choice admits it: a krust pick ([`Parameter::krust_pick`]), recorded by this
/// name so that an explanation names the row: float-to-int-non-finite (`builtin::float`).
/// Moved: replaceat-empty-off-range and kk:t712-chrchar-surrogate's former row at a `total`
/// symbol (`builtin::at_open_points`) were such rows; neither gives `rest` now (cause: KCore's
/// rel44a and rel51; the latter is no row since CHRROWS, t712 reading as t802).
pub(crate) const UNSPECIFIED: &str = "unspecified";
/// kk:t90-float-literal-forms' reading `one-positive-nan` (point nan-literal-sign): the one NaN
/// of a format, which every NaN literal of it names whatever its spelling (settled by the entry,
/// (3)), has a positive sign.
pub(crate) const ONE_POSITIVE_NAN: &str = "one-positive-nan";
/// A name of krust's own at a row whose choice gives `rest` ([`KRUST_OWN_PICKS`]).
#[derive(Clone, Copy, Debug)]
struct OwnPick {
    /// The row it is krust's pick at; `None` at every row whose choice gives `rest`.
    row: Option<&'static str>,
    /// The name krust records it by.
    name: &'static str,
}
/// krust's own picks that are no reading of an entry and no departure column's mutant: the
/// names by which a default-mode run records the value krust computes for itself at a row whose
/// choice gives `rest` where nothing the registry row states names that value (owner ruling,
/// relayed by a8, 2026-11-28). Each is krust's, not the registry's: [`Parameter::records`] is
/// false of it, so no Explore assignment takes it, and no registry choice admits it
/// ([`Parameter::krust_pick`]). The picks a row records (a reading of its entry its choice does
/// not admit, a departure column's mutant) are no entry here.
const KRUST_OWN_PICKS: &[OwnPick] = &[
    // At every such row: a `total` symbol's application left unevaluated, a value no reading
    // names.
    OwnPick {
        row: None,
        name: UNSPECIFIED,
    },
    // Moved: `sign-kept` at float-nan-sign-after-negation, `--Float` of a NaN as the format's
    // NaN literal's element, was one; nothing takes it since a8's ruling of 2026-12-01.
];
/// The registry's decided default at float-literal-above-range (kk:t90-float-literal-forms,
/// `out-of-range-literal`), the entry's reading `overflow-to-infinity`: a Float literal above
/// range is read as the infinity of its format and sign, IEEE 754's overflow of a conversion
/// under roundTiesToEven (`k_rust_domain::float::above_range_overflow_text`). The literal stays
/// its own term; a step that computes with it, or compares or matches it with a value of another
/// text, reads it so and records the reading. The row was decided `rest` before, when this was
/// krust's own pick; it is no pick now ([`Parameter::krust_pick`]).
pub(crate) const OVERFLOW_TO_INFINITY: &str = "overflow-to-infinity";
/// The reading `nearest-finite` of rat2float-above-range (kk:t537-rat2float-nearest, point
/// `above-range`), the alternative to its decided default `overflow-to-infinity`: "nearest" read
/// as least distance over the finite floats, so a rational at or past the overflow threshold
/// converts to the largest finite float of its sign.
pub(crate) const NEAREST_FINITE: &str = "nearest-finite";
/// The reading `nearest-even`, the registry's default at two rows:
/// - float-inexact-conversion (kk:t142-float-inexact-rounding): an inexact `Int2Float` or
///   `roundFloat` is the input rounded to nearest, ties to even, in the target format, IEEE
///   754's roundTiesToEven with an overflow to the infinity and an underflow to the zero of the
///   input's sign;
/// - float-inexact-arithmetic-rounding (kk:t804-float-inexact-arithmetic): an inexact `+Float`,
///   `-Float`, `*Float` or `/Float` of two operands of one format is the exact result rounded the
///   same way in that format, the overflow and underflow taking the exact result's sign;
/// - float-exp-sin-cos-atan-rounding (kk:t725-float-exp-sin-cos-atan): `expFloat`, `sinFloat`,
///   `cosFloat` and `atanFloat` at a finite nonzero operand are the datum of its format nearest
///   the irrational real value;
/// - float-transcendental-rounding (kk:t824-float-log-tan-asin-acos-operands): `logFloat`,
///   `tanFloat`, `asinFloat` and `acosFloat` at a finite binary64 operand whose real value is
///   irrational are the datum of binary64 nearest it;
/// - float-atan2-irrational-rounding (kk:t532-float-atan2, point irrational-angle): `atan2Float`
///   at an irrational angle is the datum of the operands' format nearest it.
pub(crate) const NEAREST_EVEN: &str = "nearest-even";
/// kk:t525-float-bounds-no-positive-datum's reading `ieee-encoding`, the registry's default at
/// float-thin-format-finite-data: a thin format's finite data are those of IEEE 754's binary
/// encoding at its widths (p1x1's its zeros, p2x1's its zeros and ±1).
pub(crate) const IEEE_ENCODING: &str = "ieee-encoding";
/// kk:t532-float-atan2's reading `ordinate-first`, the registry's default at
/// atan2-argument-order: `atan2Float(Y, X)` is the angle of the point `(X, Y)`, the first
/// operand the ordinate (`builtin::float`, `beside_a_zero` and the evaluator's coordinates).
pub(crate) const ORDINATE_FIRST: &str = "ordinate-first";
/// kk:t532-float-atan2's reading `abscissa-first`, of atan2-argument-order: `atan2Float(X, Y)`
/// is the angle of the point `(X, Y)`, the first operand the abscissa.
pub(crate) const ABSCISSA_FIRST: &str = "abscissa-first";
/// kk:t725-float-exp-sin-cos-atan's reading `unnamed`: at a finite nonzero operand each of the
/// four has the one value its total declaration gives, which no sentence names.
pub(crate) const UNNAMED: &str = "unnamed";
/// kk:t809-float-rem-special-operands' reading `positive-zero`, of zero-result-sign: "Every zero
/// remainder is the positive zero of the operands' format".
pub(crate) const POSITIVE_ZERO: &str = "positive-zero";
/// kk:t809-float-rem-special-operands' reading `dividend-sign`, of zero-result-sign: "a zero
/// remainder has the sign of the dividend".
pub(crate) const DIVIDEND_SIGN: &str = "dividend-sign";
/// kk:t809-float-rem-special-operands' reading `zero-divisor-no-value`: `%Float` has no value
/// at a zero divisor.
pub(crate) const ZERO_DIVISOR_NO_VALUE: &str = "zero-divisor-no-value";
/// kk:t809-float-rem-special-operands' reading `zero-divisor-nan`: "the remainder by a zero is
/// a NaN of the operands' format".
pub(crate) const ZERO_DIVISOR_NAN: &str = "zero-divisor-nan";
/// kk:t809-float-rem-special-operands' reading `infinite-dividend-no-value`: `%Float` has no
/// value at an infinite dividend.
pub(crate) const INFINITE_DIVIDEND_NO_VALUE: &str = "infinite-dividend-no-value";
/// kk:t809-float-rem-special-operands' reading `infinite-dividend-nan`: "the remainder of an
/// infinite dividend is a NaN of the operands' format".
pub(crate) const INFINITE_DIVIDEND_NAN: &str = "infinite-dividend-nan";
/// kk:t809-float-rem-special-operands' reading `infinite-divisor-no-value`: `%Float` has no
/// value at a finite dividend and an infinite divisor.
pub(crate) const INFINITE_DIVISOR_NO_VALUE: &str = "infinite-divisor-no-value";
/// kk:t809-float-rem-special-operands' reading `infinite-divisor-dividend`: "the remainder of a
/// finite dividend by an infinite divisor is the dividend itself".
pub(crate) const INFINITE_DIVISOR_DIVIDEND: &str = "infinite-divisor-dividend";
/// kk:t809-float-rem-special-operands' reading `nan-operand-no-value`: `%Float` has no value
/// with a NaN operand.
pub(crate) const NAN_OPERAND_NO_VALUE: &str = "nan-operand-no-value";
/// kk:t809-float-rem-special-operands' reading `nan-operand-nan`: "the remainder with a NaN
/// operand is a NaN of the operands' format".
pub(crate) const NAN_OPERAND_NAN: &str = "nan-operand-nan";
/// kk:t837-float-arith-nan-operand's reading `nan-propagates`, the registry's default at
/// float-arith-nan-operand: at a NaN operand, two operands of one format, `+Float`, `-Float`,
/// `*Float`, `/Float` and `^Float` give "a NaN of the operands' format", which NaN datum not said.
pub(crate) const NAN_PROPAGATES: &str = "nan-propagates";
/// kk:t837-float-arith-nan-operand's reading `nan-no-value`: at a NaN operand the five
/// "denote nothing".
pub(crate) const NAN_NO_VALUE: &str = "nan-no-value";
/// kk:t837-float-arith-nan-operand's reading `unit-power-one`: as [`NAN_PROPAGATES`] but at the
/// unit pairs of `^Float`, so a NaN at `+Float`, `-Float`, `*Float` and `/Float`.
pub(crate) const UNIT_POWER_ONE: &str = "unit-power-one";
/// kk:t844-float-root-special-operands's reading `infinity-limit`, the registry's default at
/// float-root-infinite-operand, under kk:t144-float-comparisons's `ends`: the root at an end of
/// the order is the limit of the root toward that end, `rootFloat(Infinity, N)` Infinity and
/// `rootFloat(-Infinity, N)` at an odd N -Infinity, of the operand's format. Also
/// kk:t849-float-arith-infinite-operand's reading `infinity-limit`, the default at
/// float-arith-infinite-operand: `+Float`, `-Float`, `*Float` and `/Float` at a pair of that
/// point give the infinity of the limit's sign, of the operands' format. Also
/// kk:t848-float-log-tan-asin-acos-special-operands's reading `infinity-limit`, the default at
/// float-log-infinity: `logFloat(Infinity)` is Infinity, the logarithm's limit at the top of the
/// order.
pub(crate) const INFINITY_LIMIT: &str = "infinity-limit";
/// kk:t846-float-max-min-special-operands's reading `order-extends`, the registry's default at
/// float-max-min-infinite-operand, under kk:t144-float-comparisons's `ends`: the maximum
/// (minimum) of two floats of one format, one at least infinite, is the operand higher (lower)
/// in the order the two ends extend, the datum itself.
pub(crate) const ORDER_EXTENDS: &str = "order-extends";
/// kk:t847-float-round-special-operands's reading `infinity-kept`, the registry's default at
/// float-round-infinite-operand, under kk:t144-float-comparisons's `ends`: `roundFloat` of an
/// infinity is the infinity of the operand's sign in the target format.
pub(crate) const INFINITY_KEPT: &str = "infinity-kept";
/// kk:t849-float-arith-infinite-operand's reading `limit-signed-zero`, the default at
/// float-arith-infinite-divisor: a finite dividend by an infinity is the zero of the product of
/// the operands' signs (`-2.0 /Float Infinity` is `-0.0`).
pub(crate) const LIMIT_SIGNED_ZERO: &str = "limit-signed-zero";
/// kk:t849-float-arith-infinite-operand's reading `indeterminate-nan`, the default at
/// float-zero-times-infinity and float-arith-indeterminate: a NaN of the operands' format, which
/// NaN datum not named.
pub(crate) const INDETERMINATE_NAN: &str = "indeterminate-nan";
/// kk:t145-float-arith-two-formats' reading `some-value`, the registry's default at
/// float-arith-mixed-formats: a hook of `builtin::MIXED_FORMAT_HOOKS` (`+Float` and the six
/// other operations kk:t145-float-arith-two-formats names) over two
/// operands of different formats has a value, a Float of a format the text does not name, so one
/// value that no text names (the entry's `value = "some"`).
pub(crate) const SOME_VALUE: &str = "some-value";
/// kk:t144-float-comparisons' reading `ends`: the token `Infinity` names the value above every
/// other Float value, of every format, and `-Infinity` the value below every other.
pub(crate) const ENDS: &str = "ends";
/// kk:t290-float-literal-neg-zero's reading `written-sign`: a Float token of value 0 names the
/// zero of its written sign, `-0.0` the negative zero and `0.0` the positive one.
pub(crate) const WRITTEN_SIGN: &str = "written-sign";
/// kk:t819-float-root-off-domain's reading `operand-sign`, the registry's default at
/// float-root-zero-sign: the root of a zero at `N >= 1` is the operand itself, the zero of its
/// sign (`rootFloat(-0.0, 2)` is `-0.0`).
pub(crate) const OPERAND_SIGN: &str = "operand-sign";
/// kk:t170-substr-invalid-indices' reading `empty-string`: `substrString(S, START, END)` at
/// `START > END` is `""`, the interval `[START..END)` holding no index.
pub(crate) const EMPTY_STRING: &str = "empty-string";
/// kk:t171-substr-empty-range's reading `empty-range`: every empty range is `""`, strictly
/// inside the string or off it.
pub(crate) const EMPTY_RANGE: &str = "empty-range";
/// kk:t529-string2token-hooked-sort's reading `unnamed-element`: `String2Token` of a text that
/// names no element of its hooked sort, at a `total` declaration, is one element of the sort that
/// no sentence names.
pub(crate) const UNNAMED_ELEMENT: &str = "unnamed-element";
/// The reading `characters-in-range` of kk:t182-substr-past-length and
/// kk:t183-substr-negative-start: `substrString(S, START, END)` is the code points of `S` whose
/// indices fall in `[START..END)`, in their order; an index below 0 or at or past the length
/// names no code point and gives none.
pub(crate) const CHARACTERS_IN_RANGE: &str = "characters-in-range";
/// kk:t245-rfind-direction's reading `at-or-before` (point `direction`): `rfindString(S, N, I)`
/// is the last occurrence of `N` at a position at most `I`, or -1.
pub(crate) const AT_OR_BEFORE: &str = "at-or-before";
/// kk:t356-list-off-range's reading `from-back-update`: one from-end count holds for every
/// index-taking sentence, so a negative index `i` with `-size <= i` and `i + n <= 0` (`n` the
/// replaced length) replaces from the end; of the other points the reading states nothing.
pub(crate) const FROM_BACK_UPDATE: &str = "from-back-update";
/// kk:t206-collection-order-choice's reading `empty-no-value`: `choice` of an empty collection
/// has no value; of the order and the member chosen at two or more it states nothing.
pub(crate) const EMPTY_NO_VALUE: &str = "empty-no-value";
/// kk:t445-bytes2int-empty's reading `zero`: `Bytes2Int(.Bytes, E, S)` is 0.
pub(crate) const ZERO: &str = "zero";
/// kk:t790-hook-constant-recognition's reading `by-id`: a symbol is `LE`, `BE`, `Signed` or
/// `Unsigned` by its KORE id, whatever its `symbol'Kywd'` writes.
pub(crate) const BY_ID: &str = "by-id";
/// kk:t466-string-int-conversions-off-syntax's reading `lowercase` (point
/// base2string-letter-case): every letter `Base2String` writes is lower case.
pub(crate) const LOWERCASE: &str = "lowercase";
/// kk:t466-string-int-conversions-off-syntax's reading `uppercase` (point
/// base2string-letter-case): every letter `Base2String` writes is upper case.
pub(crate) const UPPERCASE: &str = "uppercase";
/// kk:t538-bytes-mint-signedness's reading `unsigned`: each `MInt` argument of the six `BYTES`
/// `MInt` variants stands for its unsigned value (`MInt2Unsigned`).
pub(crate) const UNSIGNED: &str = "unsigned";
/// kk:t456-list-mint-variants-off-range's reading `unsigned-index`: `L[m <- v]` reads its `MInt`
/// index unsigned, as `L[m]` does, so at an index whose top bit is 1 and whose unsigned value lies
/// in the list the update sets that offset; its other points are as `rest` leaves them.
pub(crate) const UNSIGNED_INDEX: &str = "unsigned-index";
/// kk:t538-bytes-mint-signedness's reading `signed`: each such argument stands for its signed
/// value (`MInt2Signed`).
pub(crate) const SIGNED: &str = "signed";
/// kk:t178-replaceat-end-bound's reading `description`: the description holds where each
/// replaced position is a valid index, so a replacement that ends at the length of `DEST` is
/// `DEST` with its last `N` bytes replaced. kk:t176-count-empty-needle's and
/// kk:t186-replace-empty-needle's reading of the same name: the prose holds at the empty
/// needle, so `countAllOccurrences(S, "")` counts the occurrences of `""` and
/// `replace(S, "", R, K)` puts `R` before each of the first `K`; whether `""` occurs at the
/// length is search-at-length's.
pub(crate) const DESCRIPTION: &str = "description";
/// kk:t491-anywhere-production-value's reading `is-value`: an application of a
/// `value-production` symbol that no equation reduces is a value of its sort, so it is defined
/// wherever its arguments are; it need not be a value apart from the others (no freeness). It is
/// the registry's decided default of `anywhere-production-value`.
pub(crate) const IS_VALUE: &str = "is-value";
/// `is-value` of `anywhere-production-value` ([`IS_VALUE`]), the reading the definedness
/// discharge of an irreducible `value-production` application rests on at a head whose
/// definedness no written sentence states ([`rests_on_load_reading`]).
pub(crate) const ANYWHERE_PRODUCTION_IS_VALUE: ParameterReading =
    ParameterReading::at(OpenPoint::ANYWHERE_PRODUCTION_VALUE, IS_VALUE);
/// `overload-equal` of `overload-covered-arguments` (kk:t197-overload-ctor#overload-equal), the
/// registry's decided default: an application of a constructor production is the application
/// of the constructor production it overloads at the arguments it covers. A definition whose
/// signature has such an overload, of a constructor production by a constructor production,
/// records it at load (`definition::load_readings`), so that the load's verdicts and a client's
/// analyses outside a run (`BackendDefinition::data_heads`) may lift and lower through those
/// equations ([`takes_overload_equations`]); every default-mode run over it lists it. This is
/// interim: ticket krust-load-claims-carry-readings replaces it with readings carried by each
/// load claim and asked again in the run's scope.
pub(crate) const OVERLOAD_COVERED_EQUAL: ParameterReading =
    ParameterReading::at(OpenPoint::OVERLOAD_COVERED_ARGUMENTS, OVERLOAD_EQUAL);
/// kk:t104-kseq-attributes's reading `free-sequences`, the registry's default of
/// `k-sequence-freeness`: the elements of `SortK{}` are the finite sequences of KItems, so no
/// sequence holds itself below a `kseq` (its sentence (c)).
pub(crate) const K_SEQUENCE_FREE_SEQUENCES: ParameterReading =
    ParameterReading::at(OpenPoint::K_SEQUENCE_FREENESS, "free-sequences");
/// kk:t710-ctor-terms-finite's reading `generated`, the registry's default of
/// `constructor-terms-finite`: every element of a constructor family is the value of a finite
/// term of its constructors, so with no confusion no element is a proper subterm of itself.
pub(crate) const CONSTRUCTOR_TERMS_GENERATED: ParameterReading =
    ParameterReading::at(OpenPoint::CONSTRUCTOR_TERMS_FINITE, "generated");
/// kk:t464-total-attribute-alone's reading `states-nothing`: `total{}()` without `function{}()`
/// states nothing of a symbol's applications. It is not the registry's default (`at-least-one`);
/// krust takes it because it is the weakest reading, common to every other.
pub(crate) const TOTAL_ALONE_STATES_NOTHING: ParameterReading =
    ParameterReading::at(OpenPoint::TOTAL_ATTRIBUTE_MEANING, "states-nothing");
/// kk:t493-injective-attribute-alone's reading `injectivity-unless-equated`, the registry's
/// decided default of `injective-attribute-meaning` (ruling a8, 2026-11-29): `injective{}()`
/// states the no confusion of the symbol with itself, except where a sentence of the theory
/// equates the symbol's terms, where it states nothing beyond those sentences; it states no
/// value count. Asked where a step uses that one way
/// ([`rests_on_injectivity_unless_equated`]), never at load.
pub(crate) const INJECTIVITY_UNLESS_EQUATED: ParameterReading = ParameterReading::at(
    OpenPoint::INJECTIVE_ATTRIBUTE_MEANING,
    "injectivity-unless-equated",
);
/// kk:t396-ctor-attribute-alone's reading `constructors-unless-equated`, the registry's
/// decided default of `constructor-attribute-meaning` (ruling a8, 2026-11-29): `constructor{}()`
/// states the no confusion of its symbol (injectivity, and distinctness from the other
/// constructors of its sort), except at a symbol that heads the left side of an equation of the
/// theory; and its no junk, every element of the sort the value of one of its constructors, at
/// every symbol that carries the attribute (t396 (11), (13)). Asked where the deferred
/// definedness of a set literal rests on it ([`rests_on_constructors_unless_equated`]), and
/// where `definedness`'s split covers a variable's sort by one case per constructor that no
/// written no-junk sentence states (ruling a8 2026-12-04, Q64).
pub(crate) const CONSTRUCTORS_UNLESS_EQUATED: ParameterReading = ParameterReading::at(
    OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING,
    "constructors-unless-equated",
);
/// kk:t397-functional-attribute-alone's reading `functional-axiom`, the registry's decided
/// default: `functional{}()` states the pattern ∀x̄ ∃y. f(x̄) = y, exactly one value at every
/// argument, as though that sentence were written. Asked where a step uses the one value of a
/// symbol whose one value rests on the attribute alone ([`rests_on_functional_axiom`]).
pub(crate) const FUNCTIONAL_AXIOM: ParameterReading =
    ParameterReading::at(OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING, "functional-axiom");
/// kk:t400-ctor-functional's reading `one-value`, the registry's decided default: a constructor
/// term denotes exactly one element. Asked where a step uses the at most one value of a
/// constructor no written sentence states one value of ([`rests_on_constructor_one_value`]).
pub(crate) const ONE_VALUE: ParameterReading =
    ParameterReading::at(OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT, "one-value");
/// kk:t400-ctor-functional's reading `at-least-one`, the alternative to [`ONE_VALUE`]: a
/// constructor term denotes at least one element, and may denote several (the entry's
/// [ruling.kore] (4)). Taken only where a scope's named readings name it
/// ([`reads_constructor_at_least_one`]). No run can name it yet: krust's other sites at the
/// point compute by [`ONE_VALUE`], so [`NamedReadings::from_ids`] refuses it (`NoCodePath`).
/// Only the solver's query reads it, so it exists with the solver.
#[cfg(feature = "z3")]
pub(crate) const AT_LEAST_ONE: ParameterReading =
    ParameterReading::at(OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT, "at-least-one");
/// kk:t442-float-nonpositive-format-field's reading `productions`: a zero field names a format
/// of the literal syntax, of which the value at a zero field is to be a datum; the value at a
/// zero or a negative field is as `rest` leaves it.
pub(crate) const PRODUCTIONS: &str = "productions";
/// kk:t442-float-nonpositive-format-field's reading `prose-form`: a field that is not positive
/// names no format, and the value there is as `rest` leaves it.
pub(crate) const PROSE_FORM: &str = "prose-form";
/// kk:t143-float-special-operands' reading `abs-positive-zero` (point abs-zero): `absFloat` of
/// either zero is the datum without its sign, the positive zero of the operand's format.
pub(crate) const ABS_POSITIVE_ZERO: &str = "abs-positive-zero";
/// kk:t143-float-special-operands' reading `keeps-zero` (point abs-zero): `absFloat` gives back
/// each zero itself, neither being below 0.
pub(crate) const KEEPS_ZERO: &str = "keeps-zero";
/// kk:t143-float-special-operands' reading `neg-flip-zero` (point neg-zero): `--Float` of a zero
/// is the zero of the other sign of its format.
pub(crate) const NEG_FLIP_ZERO: &str = "neg-flip-zero";
/// kk:t143-float-special-operands' reading `neg-keeps-zero` (point neg-zero): `--Float` gives
/// back the zero itself where the text does not state its negation.
pub(crate) const NEG_KEEPS_ZERO: &str = "neg-keeps-zero";
/// kk:t143-float-special-operands' reading `abs-infinity` (point abs-infinity): `absFloat` of
/// either infinity is the infinity the token `Infinity` of the operand's format writes.
pub(crate) const ABS_INFINITY: &str = "abs-infinity";
/// kk:t143-float-special-operands' reading `abs-nan` (point abs-nan): `absFloat` of a NaN is a NaN
/// of the operand's format.
pub(crate) const ABS_NAN: &str = "abs-nan";
/// kk:t143-float-special-operands' reading `neg-infinity` (point neg-infinity): `--Float` of
/// either infinity is the infinity of the other sign of the operand's format.
pub(crate) const NEG_INFINITY: &str = "neg-infinity";
/// kk:t143-float-special-operands' reading `neg-nan` (point neg-nan): `--Float` of a NaN is a NaN
/// of the operand's format.
pub(crate) const NEG_NAN: &str = "neg-nan";
/// kk:t143-float-special-operands' reading `signed-limits` (points zero-result-sign,
/// zero-divisor, floor-infinity): a zero divisor gives the infinity of the quotient's sign, an
/// infinite operand of `floorFloat` gives itself, and a zero result of `+Float` or `-Float` is
/// positive zero.
pub(crate) const SIGNED_LIMITS: &str = "signed-limits";
/// kk:t143-float-special-operands' reading `nan-and-negative-zero` (points zero-result-sign,
/// zero-divisor, floor-infinity): a zero divisor and an infinite operand of `floorFloat` give
/// NaN, and a zero result of `+Float` or `-Float` is negative zero.
pub(crate) const NAN_AND_NEGATIVE_ZERO: &str = "nan-and-negative-zero";
/// The policy `per-case` (kk:t143-float-special-operands, points zero-result-sign and
/// zero-divisor): per instance, the one pick the instance's case names. The site that computes
/// the instance names the case's pick ([`per_case_reading`]).
const PER_CASE: &str = "per-case";
/// The policy `stated-value-else-none` (kk:t202-int-pow-negative, kk:t208-int-powmod-negative):
/// the reading that states a value where one of its picks states one at the instance, and
/// `no-value` elsewhere.
const STATED_VALUE_ELSE_NONE: &str = "stated-value-else-none";
/// The policy `unsigned-index-else-none` (kk:t456-list-mint-variants-off-range): `unsigned-index`
/// where it states a value at the instance, an update `L[m <- v]` whose index has its top bit set
/// and whose unsigned value lies in the list, and `no-value` elsewhere (an index off the list, a
/// size beyond the width's bound), where `unsigned-index` is as `rest` leaves them.
const UNSIGNED_INDEX_ELSE_NONE: &str = "unsigned-index-else-none";
/// kk:t407-overload-uncovered's reading `overload-equal`: the overload equations hold at covered
/// arguments, and each production of a family is distinct, from the other productions, the
/// constructors of its sort outside every family and the injections into it, at the arguments no
/// more specific production covers.
pub(crate) const OVERLOAD_EQUAL: &str = "overload-equal";
/// kk:t407-overload-uncovered's reading `overload-equal-covered-only`: the overload equations
/// hold at covered arguments, and nothing is stated of a family's terms at uncovered arguments
/// beyond what holds of every element.
pub(crate) const OVERLOAD_EQUAL_COVERED_ONLY: &str = "overload-equal-covered-only";
/// The policy `meet-closed-family` (kk:t407-overload-uncovered): `overload-equal` for a family
/// closed under meets, which has a model of it, and `overload-equal-covered-only` otherwise.
const MEET_CLOSED_FAMILY: &str = "meet-closed-family";

/// The policy `description-within-length-else-rest` (kk:t186-replace-empty-needle):
/// `description` where it states a value at the instance (`replace(S, "", R, K)` at
/// `1 <= K <= n`, the occurrences replaced being those at `0` to `K - 1` whether or not `""`
/// occurs at the length), and `rest` elsewhere (past the length, and `replaceAll` at the empty
/// needle, whose count is rest), coupled to search-at-length.
const DESCRIPTION_WITHIN_LENGTH_ELSE_REST: &str = "description-within-length-else-rest";

/// The reading a step at `point` reads where `stated` is the fact of the instance its
/// parameter's policy reads (read only by a policy that asks): for `stated-value-else-none`,
/// `unsigned-index-else-none` and `description-within-length-else-rest`, whether a reading among
/// its picks states a value at the instance; for `meet-closed-family`, whether the instance's
/// overload family is closed under meets.
///
/// The reading the parameter's choice takes, in every mode: its default;
/// `stated-value-else-none`'s and `unsigned-index-else-none`'s pick (the pick other than
/// `no-value` where `stated`, `no-value` elsewhere); `description-within-length-else-rest`'s (`description` where `stated`, `rest`
/// elsewhere); `None` for an undecided parameter or a policy this build does not know, which no
/// step reads.
///
/// Under named readings that name the parameter, at a parameter whose sites compute by the
/// reading given ([`ALTERNATIVE_READINGS`]), it is the named reading, at every instance. At
/// every other parameter a named reading is one the code takes without them ([`code_takes`]),
/// and the registry's choice is given, which [`answer`] checks against them.
pub(crate) fn chosen_reading(point: OpenPoint, stated: bool) -> Option<&'static str> {
    if ALTERNATIVE_READINGS.contains(&point.parameter)
        && let Some(named) = named_reading(point)
    {
        return Some(named);
    }
    match &point.parameter().choice {
        Choice::Default(reading) => Some(reading),
        // Both take the pick other than `no-value` where it states a value at the instance.
        Choice::Policy { name, picks }
            if *name == STATED_VALUE_ELSE_NONE || *name == UNSIGNED_INDEX_ELSE_NONE =>
        {
            picks
                .iter()
                .copied()
                .find(|pick| (*pick == NO_VALUE) != stated)
        }
        Choice::Policy { name, picks } if *name == DESCRIPTION_WITHIN_LENGTH_ELSE_REST => {
            picks.iter().copied().find(|pick| (*pick == REST) != stated)
        }
        Choice::Policy { name, picks } if *name == MEET_CLOSED_FAMILY => {
            let pick = if stated {
                OVERLOAD_EQUAL
            } else {
                OVERLOAD_EQUAL_COVERED_ONLY
            };
            picks.contains(&pick).then_some(pick)
        }
        Choice::Policy { .. } | Choice::Undecided => None,
    }
}

/// The reading a step at `point` passes to its open point where krust's own value there is the
/// one `pick` names ([`Parameter::krust_pick`]): `pick` where the choice gives `rest` at the
/// instance (`stated`, as at [`chosen_reading`]) and the innermost scope is a default-mode one,
/// which takes it and records it ([`answer`]); [`chosen_reading`] everywhere else, so that a
/// strict run stops there and work that must hold in every reading withholds, as at any `rest`.
pub(crate) fn chosen_or_picked(
    point: OpenPoint,
    stated: bool,
    pick: &'static str,
) -> Option<&'static str> {
    let chosen = chosen_reading(point, stated);
    if chosen == Some(REST) && reads_in_default_mode() {
        debug_assert!(
            point.parameter().krust_pick(pick),
            "{pick} is no pick of {point}"
        );
        return Some(pick);
    }
    chosen
}

/// Whether `reading`, given at `point` by [`chosen_or_picked`], is krust's own pick there rather
/// than a reading the registry's choice gives.
pub(crate) fn is_krust_pick(point: OpenPoint, reading: Option<&'static str>) -> bool {
    reading.is_some_and(|reading| point.parameter().krust_pick(reading))
}

/// Whether `reading` of the row named `parameter`, recorded by work whose reading scope was in
/// `mode`, is krust's own pick ([`Parameter::krust_pick`]) rather than a reading the registry's
/// choice gives: what a readings report marks as a pick, by the row's name and the pick's. A row
/// the registry does not name has no pick.
///
/// Only a default-mode scope takes a pick ([`chosen_or_picked`]), so [`is_krust_pick`] at the
/// point reduces to [`Parameter::krust_pick`] of the recorded pair: at a row whose choice gives
/// `rest`, a name the choice does not admit, so a decided reading of the same name at another row
/// (`no-value` at int-pow-negative) is never one. A strict scope records no pick.
pub fn is_recorded_krust_pick(mode: ReadingMode, parameter: &str, reading: &str) -> bool {
    mode == ReadingMode::Default
        && Parameter::listed(parameter).is_some_and(|parameter| parameter.krust_pick(reading))
}

/// The reading a step at `point` reads where the instance's case names `pick` under a `per-case`
/// policy: `pick` where the parameter's choice is `per-case` with `pick` among its picks, and
/// otherwise what [`chosen_reading`] gives (a default, or `None`, which no step reads).
pub(crate) fn per_case_reading(point: OpenPoint, pick: &'static str) -> Option<&'static str> {
    match &point.parameter().choice {
        Choice::Policy { name, picks } if *name == PER_CASE => {
            picks.iter().copied().find(|candidate| *candidate == pick)
        }
        _ => chosen_reading(point, false),
    }
}

/// Every parameter of KCore's registry, `kcore/open-points.toml`, in its order, but the frontend
/// rows (`registry_rows::FRONTEND_ROWS`), which no backend step reads: generated at build time
/// from the registry and the catalogue (the crate's `build.rs`), so krust carries no copy of
/// either. Each row is the registry row's name, entry, point and choice, the readings of its
/// entry at its point, and a departure's column mutant ids.
pub const PARAMETERS: &[Parameter] = REGISTRY_TABLES.0;

/// The frontend rows of KCore's registry (`registry_rows::FRONTEND_ROWS`), each as
/// [`PARAMETERS`] states a row, generated with it. A frontend row's point is met in krust's K
/// frontend alone, at the kompile-time parse of a rule, context, claim or configuration, whose
/// emitted KORE lists the reading it took (`kRustAxiomReadings`, `kRustClaimReadings`, a start's
/// readings). A row here is a reading such a list may carry ([`Parameter::listed`]) and nothing
/// else: no point constant names one ([`OpenPoint::at`] and `parameter_reading!` take a row of
/// [`PARAMETERS`] only), so no step resolves or branches on it. A run asks, records, stops at and
/// grants a listed reading of one as it does any listed reading ([`OpenPoint::listed`]), where
/// the listing axiom applies, the listing claim's proof starts or the listing start is taken.
pub const FRONTEND_PARAMETERS: &[Parameter] = REGISTRY_TABLES.1;

/// [`PARAMETERS`] and [`FRONTEND_PARAMETERS`], as the build script writes them.
const REGISTRY_TABLES: (&[Parameter], &[Parameter]) =
    include!(concat!(env!("OUT_DIR"), "/registry_parameters.rs"));

/// How a run reads the parameters it meets (module documentation).
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub enum ReadingMode {
    /// Take a decided parameter's default, or its policy's pick, and record it on the leaves.
    #[default]
    Default,
    /// Take no reading: stop at a step depending on a parameter (the `open(<parameter>)` halt).
    Strict,
}

/// A reading a step of a run took for a parameter: `reading` is one of the readings of the
/// parameter's catalogue entry, the one its default or policy gave there, or krust's own pick
/// ([`Parameter::krust_pick`]).
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ParameterReading {
    /// The parameter's registry name ([`Parameter::name`]).
    pub parameter: &'static str,
    pub reading: &'static str,
}

/// `ParameterReading::at(point, reading)`, checked at compile time wherever it is written, for a
/// point constant and a reading constant: the call is the value of a named constant, which every
/// build evaluates, `cargo check` included (with `--tests` for a test's), where a plain call or an
/// inline `const { }` block is not evaluated by `cargo check`. A failure is
/// [`ParameterReading::at`]'s one line.
macro_rules! parameter_reading {
    ($point:expr, $reading:expr $(,)?) => {{
        const CHECKED_PARAMETER_READING: $crate::open_point::ParameterReading =
            $crate::open_point::ParameterReading::at($point, $reading);
        CHECKED_PARAMETER_READING
    }};
}
pub(crate) use parameter_reading;

impl ParameterReading {
    /// `reading` of the parameter `point` names, checked when the constant it defines is
    /// evaluated, at compile time: the row names `reading` (one of its entry's readings, its
    /// default or a policy pick, `rest` among them only as its entry's reading, or a departure's
    /// column mutant id), so a registry or
    /// catalogue release that drops a reading krust's code names fails the build there, in one
    /// line naming the row, its entry file and the reading ([`Check`]).
    pub const fn at(point: OpenPoint, reading: &'static str) -> Self {
        let row = row(point.parameter);
        if !names_reading(row, reading) {
            Check::at_row(row)
                .push(": krust's code names the reading ")
                .push(reading)
                .push(", which neither the entry's [[reading]] names there")
                .push(" nor the row's choice or columns name")
                .fail();
        }
        Self {
            parameter: point.parameter,
            reading,
        }
    }

    /// `reading` of the parameter `point` names, checked at run time only: a `debug_assert`
    /// that the row's choice takes `reading` or krust picks it ([`Parameter::krust_pick`]), which
    /// a release build leaves out. It is for a point or a reading chosen at run time:
    /// [`answer_readings_of`]'s (a reading [`chosen_reading`] gave), [`takes_overload_equations`]'
    /// and `rule::RequiresReads::readings`' (a point among several), and
    /// `term::head::ReadingPair`'s float-zero read (the pair's point); and in tests, where it
    /// runs as the test does. Where both are constants, name the reading through
    /// `parameter_reading!`, which checks it at compile time. Its point's row is always checked,
    /// as every point's is ([`OpenPoint::at`]). In a release build a reading the choice neither
    /// takes nor krust picks is read by [`answer`] as undecided there, so a run stops rather than
    /// record it.
    pub(crate) fn of(point: OpenPoint, reading: &'static str) -> Self {
        debug_assert!(
            point.parameter().choice.admits(reading)
                || point.parameter().krust_pick(reading)
                || named_reading(point) == Some(reading),
            "{reading} is no reading {point}'s choice takes, krust picks or the run names"
        );
        Self {
            parameter: point.parameter,
            reading,
        }
    }

    /// Whether this reading is decided: its parameter's registry choice takes it (its default,
    /// or one of its policy's picks; [`Choice::admits`]), so it is the semantics' answer at the
    /// point. Not krust's own pick at a row whose choice gives `rest`
    /// ([`Parameter::krust_pick`]), an Explore assignment's other reading, or a reading of a
    /// parameter this registry does not hold.
    #[must_use]
    pub fn is_decided(&self) -> bool {
        Parameter::listed(self.parameter)
            .is_some_and(|parameter| parameter.choice.admits(self.reading))
    }
}

/// Named readings: a set of hypotheses `H`, each one reading of one parameter, under which a run
/// is asked for its end ([`ReadingScope::enter_named`]). A run under `H` takes `H`'s reading at
/// every point `H` names, in either mode, even where it is not the registry's choice, and
/// records it; at a point `H` does not name it reads as its mode says. Every reading of `H` is
/// recorded on every path before the run's first step ([`take_load_readings`]), so the record of
/// any answer under `H` lists `H` whole: the answer holds under `H` whether or not a path meets
/// the point.
///
/// A set is built from reading ids ([`Self::from_ids`]), each `kk:<dir>#<reading>` at an entry
/// of one point and `kk:<dir>/<point>#<reading>` at an entry of several, the spelling
/// [`Parameter::reading_id`] writes. An id that names no parameter or no reading of it, two
/// readings of one parameter, and a reading krust's code has no path for are refused there,
/// before any run ([`NamedReadingError`]).
#[derive(Clone, Debug, Default, Eq, Hash, PartialEq)]
pub struct NamedReadings(std::sync::Arc<[ParameterReading]>);

/// Why a list of reading ids is no set of named readings krust can run under
/// ([`NamedReadings::from_ids`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NamedReadingError {
    /// The id is not `kk:<dir>[/<point>]#<reading>`.
    Malformed { id: String },
    /// No row of the registry, a parameter or a frontend row ([`Parameter::listed`]), is the
    /// id's entry (and point): an unknown entry, or a point the entry's rows do not carry.
    UnknownPoint { id: String },
    /// The id names an entry of several points without its point: each of `ids` is one of its
    /// points' spelling of the reading.
    AmbiguousPoint { id: String, points: Vec<String> },
    /// The id writes a point at an entry of one point, whose id has none: `expected` is the id.
    UnexpectedPoint { id: String, expected: String },
    /// The parameter has no reading of that name: `readings` are its readings' ids.
    UnknownReading { id: String, readings: Vec<String> },
    /// Two readings of one parameter, at most one of which a run can take.
    TwoReadings { first: String, second: String },
    /// krust's code has no path that takes this reading of `parameter`: where the run meets the
    /// point it would compute by another reading, so it cannot apply the hypothesis
    /// ([`NamedReadings::from_ids`]). A could-not-apply, not a malformed request.
    NoCodePath { id: String, parameter: &'static str },
}

impl NamedReadingError {
    /// Whether the refusal is a could-not-apply of a well-formed hypothesis
    /// ([`Self::NoCodePath`]) rather than a malformed request.
    #[must_use]
    pub fn could_not_apply(&self) -> bool {
        matches!(self, Self::NoCodePath { .. })
    }
}

impl std::fmt::Display for NamedReadingError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Malformed { id } => write!(
                formatter,
                "the reading id {id:?} is not kk:<entry>#<reading> or kk:<entry>/<point>#<reading>"
            ),
            Self::UnknownPoint { id } => write!(
                formatter,
                "the reading id {id} names no open point of krust's registry \
                 (kcore/open-points.toml)"
            ),
            Self::AmbiguousPoint { id, points } => write!(
                formatter,
                "the reading id {id} names an entry of several points without its point: write \
                 one of {}",
                points.join(", ")
            ),
            Self::UnexpectedPoint { id, expected } => write!(
                formatter,
                "the reading id {id} writes a point at an entry of one point: write {expected}"
            ),
            Self::UnknownReading { id, readings } => write!(
                formatter,
                "the reading id {id} names no reading of its point: its readings are {}",
                readings.join(", ")
            ),
            Self::TwoReadings { first, second } => write!(
                formatter,
                "the readings {first} and {second} are two readings of one point, at most one of \
                 which a run takes"
            ),
            Self::NoCodePath { id, parameter } => write!(
                formatter,
                "krust cannot apply the hypothesis {id}: its code has no path that takes this \
                 reading of {parameter} (open_point::NamedReadings::from_ids)"
            ),
        }
    }
}

impl std::error::Error for NamedReadingError {}

/// The parameters at which every site that reads the parameter computes by the reading it is
/// given ([`chosen_reading`]), for each of the readings krust can take there: a run under named
/// readings takes any of them. At every other parameter a run takes only the reading its code
/// takes without `H` ([`code_takes`]), and refuses another.
///
/// - bytes-mint-argument-signedness (kk:t538-bytes-mint-signedness): `builtin::bytes`'
///   `mint_integers` computes the integers of both readings, `unsigned` and `signed`, and takes
///   those of the reading it is given; the Int operation then answers at them, reading its own
///   points in their own right.
/// - the five points of kk:t809-float-rem-special-operands (float-rem-zero-result-sign,
///   float-rem-zero-divisor, float-rem-infinite-dividend, float-rem-infinite-divisor,
///   float-rem-nan-operand): `%Float`'s one evaluator (`builtin::float`'s `remainder_at_point`)
///   gives the answer of each of the entry's readings, `positive-zero` and `dividend-sign`'s
///   zeros, each `nan` reading's NaN, `infinite-divisor-dividend`'s dividend, and each
///   `no-value` reading's `\bottom`, and takes that of the reading it is given. No other site
///   reads these rows: the SMT translation leaves every `FLOAT` hook opaque.
/// - rat2float-above-range (kk:t537-rat2float-nearest, point `above-range`): `FLOAT.rat2float`'s
///   one evaluator (`builtin::float`'s `rat_to_float`) gives the answer of both of the entry's
///   readings past the overflow threshold, `overflow-to-infinity`'s infinity and
///   `nearest-finite`'s largest finite float, each of the rational's sign, and takes that of the
///   reading it is given. No other site reads the row.
const ALTERNATIVE_READINGS: &[&str] = &[
    "bytes-mint-argument-signedness",
    "rat2float-above-range",
    "float-rem-zero-result-sign",
    "float-rem-zero-divisor",
    "float-rem-infinite-dividend",
    "float-rem-infinite-divisor",
    "float-rem-nan-operand",
];

/// The decided readings, picks of a policy rather than a default, that every site meeting their
/// parameter takes where it computes at all: a run under named readings takes each.
///
/// - `as-integer` of priority-not-a-numeral ([`PRIORITY_AS_INTEGER`]): the load reads a priority
///   written as a sign and digits naming a non-negative integer by it ([`priority_numeral_digits`])
///   and records it where an order rests on it (`definition::load_readings`), and each step whose
///   order rests on it asks it (`rule_order`). No site reads the row by `unstated`: a priority
///   whose number the pick does not give (`"-1"`, `"abc"`) is refused at load in every mode, as
///   is a signed one on an axiom no step can record it for (`rule::AxiomError`), and macro
///   expansion takes digits only (k-rust's `expand_macros`), so naming the pick leaves no site
///   computing by another reading. Its other pick, `unstated`, stays refused (krust does not
///   compute it, ticket krust-priority-unstated-follows).
const POLICY_PICKS_TAKEN: &[ParameterReading] = &[PRIORITY_AS_INTEGER];

/// Whether krust's code takes `reading` of `parameter` wherever a run meets the parameter, so
/// that a run under named readings naming it computes by it: a reading of a parameter of
/// [`ALTERNATIVE_READINGS`]; the default of a parameter (hook-constant-recognition's `by-id`
/// among them, which `builtin::bytes` computes by at every site, recording it where a constant's
/// two marks part); a policy pick of [`POLICY_PICKS_TAKEN`]; or a reading a definition's load
/// records that only withholds ([`load_reading_withholds_only`]), which a run takes where the
/// load records it and the load's verdicts rest on (a load that records another reading of the
/// parameter is refused at the run, [`NamedReadings::load_conflict`]).
fn code_takes(parameter: &Parameter, reading: &'static str) -> bool {
    if ALTERNATIVE_READINGS.contains(&parameter.name) {
        return true;
    }
    let taken = ParameterReading {
        parameter: parameter.name,
        reading,
    };
    matches!(parameter.choice, Choice::Default(default) if default == reading)
        || POLICY_PICKS_TAKEN.contains(&taken)
        || load_reading_withholds_only(taken)
}

impl NamedReadings {
    /// The named readings of `ids`, each a reading id ([`NamedReadings`]); an empty list is the
    /// empty set, under which a run reads as its mode says everywhere.
    ///
    /// # Errors
    /// [`NamedReadingError`] for the first id that names no parameter or reading, the second of
    /// two readings of one parameter, or a reading krust's code has no path for
    /// ([`NamedReadingError::NoCodePath`]).
    pub fn from_ids<S: AsRef<str>>(ids: &[S]) -> Result<Self, NamedReadingError> {
        let mut readings: Vec<ParameterReading> = Vec::new();
        for id in ids {
            let id = id.as_ref();
            let (parameter, reading) = resolve_reading_id(id)?;
            if let Some(first) = readings
                .iter()
                .find(|taken| taken.parameter == parameter.name)
            {
                return Err(NamedReadingError::TwoReadings {
                    first: parameter.reading_id(first.reading),
                    second: id.to_owned(),
                });
            }
            if !code_takes(parameter, reading) {
                return Err(NamedReadingError::NoCodePath {
                    id: id.to_owned(),
                    parameter: parameter.name,
                });
            }
            readings.push(ParameterReading {
                parameter: parameter.name,
                reading,
            });
        }
        readings.sort();
        Ok(Self(readings.into()))
    }

    /// The named readings `readings`, one per parameter, without asking whether krust's code
    /// takes each ([`Self::from_ids`] refuses one it has no path for): for a unit test of a
    /// site prepared for a reading no run can name yet (only the solver's tests do).
    #[cfg(all(test, feature = "z3"))]
    pub(crate) fn unchecked(readings: &[ParameterReading]) -> Self {
        let mut readings = readings.to_vec();
        readings.sort();
        Self(readings.into())
    }

    /// The readings, sorted, one per parameter.
    #[must_use]
    pub fn readings(&self) -> &[ParameterReading] {
        &self.0
    }

    /// Whether the set names no reading.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// The reading the set names of the parameter named `parameter`, if any.
    #[must_use]
    pub fn reading_of(&self, parameter: &str) -> Option<&'static str> {
        self.0
            .iter()
            .find(|named| named.parameter == parameter)
            .map(|named| named.reading)
    }

    /// The first reading of the set that a definition's load, which recorded `load_readings`
    /// ([`crate::definition::BackendDefinition::load_readings`]), contradicts, with the load's
    /// reading of that parameter: the load computed its verdicts under the load's reading, so a
    /// run over the definition cannot take the set's. A run under the set is refused there,
    /// before its first step, naming the parameter (`total-attribute-meaning`'s `at-least-one`
    /// where the load read a `total{}()` alone as `states-nothing`).
    #[must_use]
    pub fn load_conflict(
        &self,
        load_readings: &[ParameterReading],
    ) -> Option<(ParameterReading, ParameterReading)> {
        load_readings.iter().find_map(|load| {
            let named = self.reading_of(load.parameter)?;
            (named != load.reading).then_some((
                ParameterReading {
                    parameter: load.parameter,
                    reading: named,
                },
                *load,
            ))
        })
    }
}

/// The parameter and reading the reading id `id` names ([`NamedReadings`]): its entry and point
/// pick one registry row, and its reading one of that row's readings, `rest` only where the
/// row's entry has it, on a departure row as on any row ([`RowKind::Departure`]). krust's own
/// picks are no reading of the text, and no hypothesis names one.
fn resolve_reading_id(id: &str) -> Result<(&'static Parameter, &'static str), NamedReadingError> {
    let malformed = || NamedReadingError::Malformed { id: id.to_owned() };
    let (place, reading) = id.split_once('#').ok_or_else(malformed)?;
    let (entry, point) = match place.split_once('/') {
        Some((entry, point)) => (entry, Some(point)),
        None => (place, None),
    };
    if !entry.starts_with("kk:")
        || entry.len() == 3
        || reading.is_empty()
        || reading.contains('#')
        || point.is_some_and(|point| point.is_empty() || point.contains('/'))
    {
        return Err(malformed());
    }
    // A frontend row's reading is granted as any listed reading is: a run takes it where a list
    // carries it ([`FRONTEND_PARAMETERS`]).
    let rows: Vec<&'static Parameter> = PARAMETERS
        .iter()
        .chain(FRONTEND_PARAMETERS)
        .filter(|parameter| parameter.entry == entry)
        .collect();
    let parameter = match (point, rows.as_slice()) {
        (_, []) => return Err(NamedReadingError::UnknownPoint { id: id.to_owned() }),
        (Some(_), [row]) if row.point.is_none() => {
            return Err(NamedReadingError::UnexpectedPoint {
                id: id.to_owned(),
                expected: row.reading_id(reading),
            });
        }
        (Some(point), rows) => rows
            .iter()
            .copied()
            .find(|row| row.point == Some(point))
            .ok_or_else(|| NamedReadingError::UnknownPoint { id: id.to_owned() })?,
        (None, [row]) if row.point.is_none() => *row,
        (None, rows) => {
            return Err(NamedReadingError::AmbiguousPoint {
                id: id.to_owned(),
                points: rows.iter().map(|row| row.reading_id(reading)).collect(),
            });
        }
    };
    let known = parameter
        .readings
        .iter()
        .copied()
        .find(|known| *known == reading);
    let Some(reading) = known else {
        let mut readings: Vec<String> = parameter
            .readings
            .iter()
            .map(|known| parameter.reading_id(known))
            .collect();
        readings.sort();
        return Err(NamedReadingError::UnknownReading {
            id: id.to_owned(),
            readings,
        });
    };
    Ok((parameter, reading))
}

/// The readings of the innermost open [`ReadingScope`]: its mode, whether a step depending on a
/// parameter it takes no reading of stops the work there (a run's scope) or is withheld undecided (work that must hold in every
/// reading, inside or outside a run), and what its steps took.
struct Record {
    mode: ReadingMode,
    answers_open: bool,
    /// The mode of the innermost run's scope this scope is, or is opened inside: its own mode
    /// for a run's scope, the enclosing run's for a withholding one, `None` for withholding work
    /// no run encloses (the load). Read only by [`rests_on_load_reading`].
    run: Option<ReadingMode>,
    used: BTreeSet<ParameterReading>,
    /// The points of the first stop of the work inside, taking no reading ([`Answer::Open`]).
    opened: Option<OpenPoints>,
    /// Whether the scope is a request's ([`read_request`]) whose own out-of-range literals it
    /// has read (default mode): its admissions take them as written.
    request_literals_read: bool,
    /// The named readings this scope's work takes ([`NamedReadings`]): a run's own, inherited by
    /// a scope that reads in the run's mode ([`read_apart`], a run's scope opened inside it);
    /// empty in a withholding scope, which takes no reading.
    named: NamedReadings,
    /// The named readings of the innermost run's scope this scope is, or is opened inside: what
    /// a withholding scope inside a strict run answers by where it answers as the run does
    /// ([`rests_on_load_reading`], [`answers_by_load_reading_apart`]).
    run_named: NamedReadings,
    /// The asks of work done provisionally ([`provisionally`]), each once, in the order met;
    /// `None` in every other scope. Such a scope notes no path fact of a reading it takes: the
    /// asks are the caller's to put to the enclosing scope ([`PendingReads::record`]).
    provisional: Option<Vec<Ask>>,
}

/// What provisional work ([`provisionally`]) asked of its scope, for the enclosing scope to
/// answer once the caller has its answer ([`PendingReads::record`]).
#[derive(Clone, Debug, Eq, PartialEq)]
enum Ask {
    /// A point, as [`answer`] put it to the scope: whether what the work decides there rests on
    /// readings the registry's choices (or named readings) take, and those readings.
    Point {
        point: OpenPoint,
        decided: bool,
        readings: Vec<ParameterReading>,
    },
    /// Alternatives, as [`answer_either`] put them to the scope.
    Either(Vec<Alternative>),
    /// The one reading of the definition's load the work answered by
    /// ([`rests_on_load_reading`]).
    Load(ParameterReading),
    /// Whether the scope reads in default mode ([`reads_in_default_mode`]): what the work took
    /// there no registry row reads (krust's own pick, a value no row names), so it rests on the
    /// scope's mode itself.
    DefaultMode,
}

thread_local! {
    static SCOPE: RefCell<Option<Record>> = const { RefCell::new(None) };
}

/// The named readings of the innermost run's scope enclosing this point of the thread, empty
/// where none is open.
fn enclosing_run_named() -> NamedReadings {
    SCOPE.with_borrow(|scope| {
        scope
            .as_ref()
            .map(|record| record.run_named.clone())
            .unwrap_or_default()
    })
}

/// The reading the innermost scope's named readings take of `point`'s parameter, if they name
/// it: what every site at the point reads in place of the registry's choice ([`chosen_reading`]).
fn named_reading(point: OpenPoint) -> Option<&'static str> {
    SCOPE.with_borrow(|scope| {
        scope
            .as_ref()
            .and_then(|record| record.named.reading_of(point.parameter))
    })
}

/// Whether the innermost scope's named readings ([`NamedReadings`]) name each of `readings`,
/// taking and recording nothing: `true` for none. A strict proof asks it of a circularity that
/// rests on readings ([`crate::claim::ReachabilityClaim::frontend_readings`]) to decide whether
/// the claim is an assumption there.
pub(crate) fn names_readings(readings: &[ParameterReading]) -> bool {
    readings
        .iter()
        .all(|reading| named_reading(OpenPoint::listed(reading)) == Some(reading.reading))
}

/// An open reading mode: steps on this thread read their parameters in its mode until it is
/// dropped, or until a scope opened inside it is open. Each reading a step takes inside it is
/// recorded in it, and, once an inner scope is dropped, in the scope it was opened in.
///
/// Every run that steps (an execution, a search, a proof) opens one with the mode its options
/// ask for. Scopes must be dropped innermost first, as local guards are. The guard is not `Send`,
/// since the scope belongs to the thread that entered it.
#[must_use = "the mode holds only while the scope is alive"]
pub struct ReadingScope {
    previous: Option<Record>,
    _thread: PhantomData<*const ()>,
}

impl ReadingScope {
    /// The scope of a run (an execution, a search, a proof) in `mode`: in strict mode its work
    /// stops at a step depending on a parameter, taking no reading of it ([`Answer::Open`]).
    /// A run's scope opened inside another run's takes that run's named readings.
    pub fn enter(mode: ReadingMode) -> Self {
        Self::enter_named(mode, enclosing_run_named())
    }

    /// The scope of a run in `mode` under the named readings `named` ([`NamedReadings`]): at a
    /// point `named` names its work takes `named`'s reading there, in either mode, and records
    /// it; elsewhere it reads as [`Self::enter`]'s does. The run's paths take `named` whole
    /// before their first step ([`take_load_readings`]).
    pub fn enter_named(mode: ReadingMode, named: NamedReadings) -> Self {
        Self::open(Record {
            mode,
            answers_open: true,
            run: Some(mode),
            used: BTreeSet::new(),
            opened: None,
            request_literals_read: false,
            named: named.clone(),
            run_named: named,
            provisional: None,
        })
    }

    /// The scope of work that must hold in every reading and is no run's answer (the load, a
    /// judgement in `Proof` evaluation mode inside a run, a probe's, an observer's, a chain
    /// match's, or a strict run's state match): it takes no reading, and a point it meets is
    /// withheld undecided ([`Answer::Withhold`]), as outside every scope. A default
    /// run's state match reads in the run's mode apart from the run ([`read_apart`]).
    pub fn withholding() -> Self {
        let run = SCOPE.with_borrow(|scope| scope.as_ref().and_then(|record| record.run));
        Self::open(Record {
            mode: ReadingMode::Strict,
            answers_open: false,
            run,
            used: BTreeSet::new(),
            opened: None,
            request_literals_read: false,
            named: NamedReadings::default(),
            run_named: enclosing_run_named(),
            provisional: None,
        })
    }

    /// A [`Self::withholding`] scope for work whose answers are facts of a definition, kept
    /// past whatever run it happens to be computed in (the load, its critical-pair check): it
    /// answers as with no run around it, whatever scope it is opened in, so a load reading it
    /// rests on is answered by, and marked, as at any other load ([`rests_on_load_reading`]).
    pub(crate) fn withholding_outside_runs() -> Self {
        let scope = Self::withholding();
        SCOPE.with_borrow_mut(|scope| {
            if let Some(record) = scope {
                record.run = None;
                record.run_named = NamedReadings::default();
            }
        });
        scope
    }

    fn open(record: Record) -> Self {
        Self {
            previous: SCOPE.with_borrow_mut(|scope| scope.replace(record)),
            _thread: PhantomData,
        }
    }

    /// The readings the steps inside this scope took so far, sorted, each once.
    pub fn readings(&self) -> Vec<ParameterReading> {
        SCOPE.with_borrow(|scope| {
            scope
                .as_ref()
                .map(|record| record.used.iter().copied().collect())
                .unwrap_or_default()
        })
    }

    /// The points of the first stop of the work inside this scope, taking no reading, so far
    /// (a set of one where the work stopped at a point, [`OpenPoints`]); `None` when it stopped
    /// at none.
    pub fn opened(&self) -> Option<OpenPoints> {
        SCOPE.with_borrow(|scope| scope.as_ref().and_then(|record| record.opened))
    }
}

impl Drop for ReadingScope {
    fn drop(&mut self) {
        SCOPE.with_borrow_mut(|scope| {
            let inner = std::mem::replace(scope, self.previous.take());
            if let (Some(inner), Some(outer)) = (inner, scope.as_mut()) {
                if !inner.used.is_empty() || inner.opened.is_some() {
                    record_written();
                }
                if inner.opened.is_some() {
                    stop_recorded();
                }
                outer.used.extend(inner.used);
                outer.opened = outer.opened.or(inner.opened);
            }
        });
    }
}

/// The answer of a request that is no run (a simplification, an implication) in a reading mode
/// ([`read_request`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RequestAnswer<T> {
    /// The work's value, and the readings it took (default mode), sorted, each once.
    Answered {
        value: T,
        readings: Vec<ParameterReading>,
    },
    /// The work stopped at these points and takes no reading of them (strict mode, or an
    /// undecided parameter): the request's answer is `open(<parameter>)` at them, whatever the
    /// work produced.
    Open(OpenPoints),
}

impl<T> RequestAnswer<T> {
    /// The work's value and its readings where every reading it took is decided
    /// ([`ParameterReading::is_decided`]) or is a load reading that only withholds
    /// ([`load_reading_withholds_only`]: the weakest reading of its row, common ground of every
    /// other, which decides no answer, so an answer taken under it holds under each of the
    /// row's readings); `None` where one is neither (krust's own pick at a row whose choice
    /// gives `rest`) or where the work met a point it takes no reading of ([`Self::Open`]). A
    /// judgement that must not rest on an open choice (an end of one definition compared with
    /// the ends of another) takes only such a value.
    #[must_use]
    pub fn decided(self) -> Option<(T, Vec<ParameterReading>)> {
        match self {
            Self::Answered { value, readings }
                if readings.iter().all(|reading| {
                    reading.is_decided() || load_reading_withholds_only(*reading)
                }) =>
            {
                Some((value, readings))
            }
            Self::Answered { .. } | Self::Open(_) => None,
        }
    }
}

/// Run `action`, the work of a request that is no run (a simplification, an implication) over
/// `definition`, in reading mode `mode`, as a run is: `request_literals` are the out-of-range
/// machine-integer literals the request holds as written (`definition::RequestLiterals`,
/// collected by admitting its patterns `for_execution`). In default mode the request reads them
/// as their residue, records the reading, and its admissions inside `action` take them; equations
/// holding such literals are taken with the residue too. In strict mode a request holding one
/// stops without running `action`, taking no reading of its literals, and so does one whose
/// work stopped at a step depending on a parameter. The readings `definition`'s load rests on
/// are the request's too ([`take_load_readings`]); a strict request stops before `action` at one
/// the load's verdicts rest on unasked ([`unread_load_verdict_reading`]).
pub fn read_request<T>(
    mode: ReadingMode,
    definition: &crate::definition::BackendDefinition,
    request_literals: &[std::sync::Arc<str>],
    action: impl FnOnce() -> T,
) -> RequestAnswer<T> {
    let scope = ReadingScope::enter(mode);
    take_load_readings(definition.load_readings());
    if let Some(point) = unread_load_verdict_reading(definition.load_readings()) {
        return RequestAnswer::Open(point.into());
    }
    if !crate::literal::note_request_literals(request_literals) {
        return RequestAnswer::Open(OpenPoint::MINT_LITERAL_OUT_OF_RANGE.into());
    }
    SCOPE.with_borrow_mut(|scope| {
        if let Some(record) = scope {
            record.request_literals_read = true;
        }
    });
    let value = action();
    match scope.opened() {
        Some(points) => RequestAnswer::Open(points),
        None => RequestAnswer::Answered {
            value,
            readings: scope.readings(),
        },
    }
}

/// Whether the innermost scope is a request's that has read its own out-of-range literals
/// ([`read_request`] in default mode), so that an admission inside it takes them as written.
pub(crate) fn request_literals_read() -> bool {
    SCOPE.with_borrow(|scope| {
        scope
            .as_ref()
            .is_some_and(|record| record.request_literals_read)
    })
}

/// Run `action`, work whose answer must hold in every reading (a judgement in `Proof`
/// evaluation mode inside a run, an observer's or a probe's isolated work), in a strict scope:
/// it takes no reading, whatever scope it runs in.
pub(crate) fn reading_free<R>(action: impl FnOnce() -> R) -> R {
    let _withholding = ReadingScope::withholding();
    action()
}

thread_local! {
    /// Where work in no reading scope that is answered as a default-mode run's
    /// ([`read_outside_scopes`]) puts the readings it took: `None` where no caller collects them.
    static OUTSIDE_SCOPES: RefCell<Option<BTreeSet<ParameterReading>>> =
        const { RefCell::new(None) };
}

/// Run `action`, work of a public route that opens no reading scope (a plain simplification),
/// and return the readings its work took outside every scope, sorted, each once, for the route
/// to give with its answer.
///
/// A point that work in no scope answers as a default-mode run does (a8's ruling (3) on
/// kk:t207-hook-result-sort: `builtin::outside_every_scope_as_default`) is answered so only
/// inside such a collection: a decision with nothing recorded beside it would show a value
/// without the reading it rests on (a8 Q-C3). Elsewhere it is withheld, which is never a wrong
/// value (a8's ruling (b), 2026-12-04). A collection inside another gives what it took to the
/// enclosing one as well. Work inside a scope reads in that scope and records there, never here.
pub fn read_outside_scopes<T>(action: impl FnOnce() -> T) -> (T, Vec<ParameterReading>) {
    struct Restore(Option<BTreeSet<ParameterReading>>);
    impl Drop for Restore {
        fn drop(&mut self) {
            let previous = self.0.take();
            OUTSIDE_SCOPES.with_borrow_mut(|sink| {
                let inner = std::mem::replace(sink, previous);
                if let (Some(inner), Some(outer)) = (inner, sink.as_mut()) {
                    outer.extend(inner);
                }
            });
        }
    }
    let _restore = Restore(OUTSIDE_SCOPES.with_borrow_mut(|sink| sink.replace(BTreeSet::new())));
    let value = action();
    let readings = OUTSIDE_SCOPES.with_borrow(|sink| {
        sink.as_ref()
            .map(|readings| readings.iter().copied().collect())
            .unwrap_or_default()
    });
    (value, readings)
}

/// Whether work in no scope on this thread runs inside a [`read_outside_scopes`] collection.
pub(crate) fn outside_scopes_collected() -> bool {
    OUTSIDE_SCOPES.with_borrow(Option::is_some)
}

/// Put `readings`, taken by work in no scope, into the innermost [`read_outside_scopes`]
/// collection; nothing where none is open.
pub(crate) fn collect_outside_scopes(readings: impl IntoIterator<Item = ParameterReading>) {
    OUTSIDE_SCOPES.with_borrow_mut(|sink| {
        if let Some(sink) = sink {
            sink.extend(readings);
        }
    });
}

/// Run `action`, work that answers in a run's reading mode `mode` but is no step of the run (a
/// state match, `rewrite::state_match`), in a scope apart, and return the readings it took,
/// sorted, each once. In default mode it takes a decided parameter's default or its policy's
/// pick, and in strict mode none. A point it takes no reading of leaves its work undecided: the
/// scope withholds where a run's scope would stop. Nothing reaches the enclosing scope: its
/// readings, the points it stopped at, and the stops an enclosing attempt polls
/// ([`stopped_since`]) are as they were before. The readings are the caller's to report with the work's answer; the path facts the
/// work notes are the caller's to isolate (`coverage::isolated_on_the_clock`).
pub(crate) fn read_apart<T>(
    mode: ReadingMode,
    action: impl FnOnce() -> T,
) -> (T, Vec<ParameterReading>) {
    /// Restores the enclosing scope and the stop count, even when `action` unwinds.
    struct Apart {
        previous: Option<Option<Record>>,
        stopped: (u64, Option<OpenPoints>),
    }
    impl Drop for Apart {
        fn drop(&mut self) {
            if let Some(previous) = self.previous.take() {
                SCOPE.with_borrow_mut(|scope| *scope = previous);
            }
            STOPPED.set(self.stopped);
        }
    }
    let named = enclosing_run_named();
    let apart = Apart {
        stopped: STOPPED.get(),
        previous: Some(SCOPE.with_borrow_mut(|scope| {
            scope.replace(Record {
                named: named.clone(),
                run_named: named,
                mode,
                answers_open: false,
                // The work answers in the run's mode, inside the run: a point a reading of the
                // definition's load decides is answered as a withholding scope inside the run
                // answers it (`rests_on_load_reading`), and the run, which took that reading
                // before its first step, lists it, not the work.
                run: Some(mode),
                used: BTreeSet::new(),
                opened: None,
                request_literals_read: false,
                provisional: None,
            })
        })),
    };
    let value = action();
    let readings = SCOPE.with_borrow(|scope| {
        scope
            .as_ref()
            .map(|record| record.used.iter().copied().collect())
            .unwrap_or_default()
    });
    drop(apart);
    (value, readings)
}

/// The points work done provisionally ([`provisionally`]) met, not yet put to the enclosing
/// scope: what the work gave rests on them, and they are asked only where the caller has its
/// answer ([`Self::record`]). Dropped unrecorded, nothing is asked: no reading is recorded and
/// nothing stops.
#[must_use = "the readings are asked only by `record`"]
pub(crate) struct PendingReads(Vec<Ask>);

impl PendingReads {
    /// No point met: what nothing provisional gave.
    pub(crate) fn none() -> Self {
        Self(Vec::new())
    }

    /// Add the points `other`'s work met to these, each once, in the order met: the caller's
    /// answer rests on both pieces of work, and [`Self::record`] then asks them all or none.
    pub(crate) fn absorb(&mut self, other: Self) {
        for ask in other.0 {
            if !self.0.contains(&ask) {
                self.0.push(ask);
            }
        }
    }

    /// The ask of `point` at `readings` as [`answer`] would put it to the innermost scope, not
    /// yet put: for a step that needs a reading of `point` beside the points its provisional
    /// work met, so that it stops at them together ([`Self::stop_jointly`]).
    pub(crate) fn of_point(point: OpenPoint, readings: &[ParameterReading]) -> Self {
        let decided = decided_at(point, readings, |parameter| {
            SCOPE.with_borrow(|scope| {
                scope
                    .as_ref()
                    .and_then(|record| record.named.reading_of(parameter))
            })
        });
        Self(vec![Ask::Point {
            point,
            decided,
            readings: readings.to_vec(),
        }])
    }

    /// Whether the work met no point: what it gave rests on no reading, in any scope.
    pub(crate) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Ask every point the work met, in the order met, in the innermost scope, where it takes
    /// each reading the work took (a default-mode scope whose choices take them): each is then
    /// recorded there, and noted as a fact of the path, as it would have been had the work asked
    /// it there itself, and `true` is given. Where the scope would take not every one (a strict
    /// run's, which stops; a withholding one; an ask the work found undecided), nothing is asked
    /// and `false` is given: the caller computes its work again in the scope, which asks each
    /// point as it meets it, so a strict run stops at the first and work that holds in every
    /// reading withholds it, as the work always did.
    pub(crate) fn record(self) -> bool {
        let takes = SCOPE.with_borrow(|scope| {
            self.0.iter().all(|ask| match (ask, scope) {
                (
                    Ask::Point {
                        decided, readings, ..
                    },
                    Some(record),
                ) => takes_in(record.mode, *decided, readings, &record.named),
                (Ask::Either(alternatives), Some(record)) => matches!(
                    either_in(record.mode, &record.named, alternatives),
                    EitherStand::Takes(_)
                ),
                // Where `rests_on_load_reading` answers by the reading without a stop:
                // a default-mode run (or work inside one), or work no run encloses.
                (Ask::Load(_), Some(record)) => matches!(
                    dispatch(record),
                    (true, Some(ReadingMode::Default)) | (false, Some(ReadingMode::Default) | None)
                ),
                (Ask::Load(_), None) => true,
                (Ask::DefaultMode, Some(record)) => record.mode == ReadingMode::Default,
                // No scope takes a reading or reads in default mode.
                (Ask::Point { .. } | Ask::Either(_) | Ask::DefaultMode, None) => false,
            })
        });
        if !takes {
            return false;
        }
        for ask in &self.0 {
            let taken = match ask {
                Ask::Point {
                    point,
                    decided,
                    readings,
                } => answer_decided(*point, *decided, readings) == Answer::Read,
                Ask::Either(alternatives) => answer_either_decided(alternatives) == Answer::Read,
                Ask::Load(reading) => rests_on_load_reading(*reading),
                // Asked again, so that provisional work enclosing this scope notes it in turn.
                Ask::DefaultMode => reads_in_default_mode(),
            };
            debug_assert!(taken, "{ask:?} was found taken");
        }
        true
    }

    /// The asks of `self`, then those of `later` not among them: what one step asked, in the
    /// order met, where its work was done provisionally in two parts, `self`'s first.
    pub(crate) fn join(mut self, later: Self) -> Self {
        for ask in later.0 {
            if !self.0.contains(&ask) {
                self.0.push(ask);
            }
        }
        self
    }

    /// Where the innermost scope is a strict run's and every ask is a point's: stop the run
    /// once, at the joint set ([`OpenPoints::joint`]) of the points it does not take, and give
    /// `true`. The step needs a
    /// reading of every point it asked, so it is open at all of them together, not at whichever
    /// it met first; a later step's points are no ask of this one and are not named. The stop
    /// names points, never readings, and takes none: a point the run's named readings take is
    /// left out of the set and not recorded, since the step does not go on. Elsewhere (a
    /// default-mode scope, a withholding one, no scope, or an ask that is not a point's) nothing
    /// is asked and `false` is given: the caller computes its work again in the scope, as after
    /// [`Self::record`], to which these asks are then put. Where the run's named readings take
    /// every point, nothing stops, `false` is given, and [`Self::record`] takes them.
    pub(crate) fn stop_jointly(&self) -> bool {
        let stopped = SCOPE.with_borrow_mut(|scope| {
            let Some(record) = scope else {
                return false;
            };
            if record.mode != ReadingMode::Strict || !record.answers_open {
                return false;
            }
            let mut points = Vec::with_capacity(self.0.len());
            for ask in &self.0 {
                let Ask::Point {
                    point,
                    decided,
                    readings,
                } = ask
                else {
                    return false;
                };
                if !takes_in(record.mode, *decided, readings, &record.named) {
                    points.push(halt_point(record.mode, *point, readings, &record.named));
                }
            }
            let Some(points) = OpenPoints::joint(points) else {
                return false;
            };
            stop(record, points);
            true
        });
        if stopped {
            ANSWERED.set(ANSWERED.get().wrapping_add(1));
        }
        stopped
    }
}

/// Run `action` provisionally, in a scope apart that reads as a default-mode scope does, and
/// return what it gives with the points it met ([`PendingReads`]), none of which is put to the
/// enclosing scope: no reading is recorded there or noted as a path fact, and nothing stops.
/// The caller asks them ([`PendingReads::record`]) only where its answer rests on them, so that
/// a hook whose work leaves it no answer (a later pair of a decider's loop undecided, a result
/// refused) records nothing and stops nowhere, in every mode (ruling a8), and the work is done
/// once where it answers.
///
/// The scope takes what a default-mode run takes (a decided parameter's default or its policy's
/// pick, krust's own pick under `rest`, `chosen_or_picked`), under the enclosing run's named
/// readings; a point it takes no reading of (an undecided parameter, a contradicted named
/// reading) it withholds, so the work leaves it undecided. A reading of the definition's load
/// it answers as a default run's work does, which took it before its first step
/// (`rests_on_load_reading`). Work that would branch on the scope's mode asks it
/// ([`reads_in_default_mode`]) and reads it as default; [`current`] is never read inside.
/// Only those asks and [`answer`]'s are noted; every other effect of the work
/// (its count of answered points, which keeps caches from keeping it, and the facts it notes
/// otherwise) is the enclosing work's, as the work is.
pub(crate) fn provisionally<T>(action: impl FnOnce() -> T) -> (T, PendingReads) {
    /// Restores the enclosing scope, even when `action` unwinds.
    struct Restore(Option<Option<Record>>);
    impl Drop for Restore {
        fn drop(&mut self) {
            if let Some(previous) = self.0.take() {
                SCOPE.with_borrow_mut(|scope| *scope = previous);
            }
        }
    }
    let named = enclosing_run_named();
    let request_literals_read = request_literals_read();
    let restore = Restore(Some(SCOPE.with_borrow_mut(|scope| {
        scope.replace(Record {
            named: named.clone(),
            run_named: named,
            mode: ReadingMode::Default,
            answers_open: false,
            run: Some(ReadingMode::Default),
            used: BTreeSet::new(),
            opened: None,
            request_literals_read,
            provisional: Some(Vec::new()),
        })
    })));
    let value = action();
    let asks = SCOPE.with_borrow_mut(|scope| {
        scope
            .as_mut()
            .and_then(|record| record.provisional.take())
            .unwrap_or_default()
    });
    drop(restore);
    (value, PendingReads(asks))
}

/// What a piece of an SMT prelude's construction rested on ([`read_for_prelude`]).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct PreludeReadings {
    /// The readings it took, sorted, each once; where it answered by a reading of the
    /// definition's load, those of the load's readings a default-mode run takes besides.
    pub(crate) readings: Vec<ParameterReading>,
    /// Whether what it built rests on a reading: it took one, or answered by a reading of the
    /// definition's load ([`rests_on_load_reading`]). Where it does not, every point it met it
    /// left undecided (a stop or a withheld answer), whose weaker statement holds in every
    /// reading, so what it built is the same in every scope.
    pub(crate) rests: bool,
}

/// Run `action`, a piece of the construction of an SMT prelude (the translation of one
/// `smt-lemma`, `smt::lemma_assertions`), in a default-mode run's scope of its own, under no
/// named readings, and return what it rested on ([`PreludeReadings`]). `load_readings` are the
/// readings of the definition's load ([`crate::definition::BackendDefinition::load_readings`]).
///
/// A prelude outlives the request whose first query builds it and serves every later one, of
/// either mode. So the construction reads in neither the builder's scope nor any other: its
/// readings reach neither the enclosing scope nor its paths (the notes are made aside,
/// `path_facts::aside`), and its stops neither the enclosing scope nor the count an enclosing
/// attempt polls ([`stopped_since`]). What it rested on is kept with the prelude, which states a
/// lemma that rests on a reading only to work that takes it ([`takes_prelude_readings`]).
///
/// In a default-mode run's scope a point a reading of the load decides is answered by it
/// without recording it, as the run took it before its first step ([`rests_on_load_reading`]);
/// the work that answers so is counted ([`RestedMark::rested`]), and the load's readings that a
/// default-mode run takes are given back with it. The readings that only withhold
/// ([`load_reading_withholds_only`]) decide nothing, so nothing rests on them.
///
/// Every point the work answers counts ([`answered`]), so no cache keeps enclosing work that
/// built a prelude.
pub(crate) fn read_for_prelude<T>(
    load_readings: &[ParameterReading],
    action: impl FnOnce() -> T,
) -> (T, PreludeReadings) {
    /// Restores the enclosing scope and the stop count, even when `action` unwinds.
    struct Apart {
        previous: Option<Option<Record>>,
        stopped: (u64, Option<OpenPoints>),
    }
    impl Drop for Apart {
        fn drop(&mut self) {
            if let Some(previous) = self.previous.take() {
                SCOPE.with_borrow_mut(|scope| *scope = previous);
            }
            STOPPED.set(self.stopped);
        }
    }
    let apart = Apart {
        stopped: STOPPED.get(),
        previous: Some(SCOPE.with_borrow_mut(|scope| {
            scope.replace(Record {
                mode: ReadingMode::Default,
                answers_open: true,
                run: Some(ReadingMode::Default),
                used: BTreeSet::new(),
                opened: None,
                request_literals_read: false,
                named: NamedReadings::default(),
                run_named: NamedReadings::default(),
                provisional: None,
            })
        })),
    };
    let mark = rested_mark();
    let value = crate::path_facts::aside(action);
    let rested = mark.rested();
    let mut readings = SCOPE.with_borrow(|scope| {
        scope
            .as_ref()
            .map(|record| record.used.clone())
            .unwrap_or_default()
    });
    drop(apart);
    let rests = rested || !readings.is_empty();
    if rested {
        readings.extend(load_readings.iter().copied().filter(|reading| {
            !load_reading_withholds_only(*reading)
                && OpenPoint::at(reading.parameter)
                    .parameter()
                    .choice
                    .admits(reading.reading)
        }));
    }
    (
        value,
        PreludeReadings {
            readings: readings.into_iter().collect(),
            rests,
        },
    )
}

/// Whether work in the innermost scope may use an SMT prelude whose lemmas rest on `readings`
/// (`smt::ScopedPrelude`), and, where it may, take them as that scope takes any reading: each is
/// recorded in the scope and noted on the paths, and counts as an answered point ([`answered`]),
/// so that no cache keeps work that used the prelude and serves it to work that would not
/// record them.
///
/// Only a default-mode scope under no named readings may ([`scope_key`]): the prelude was built
/// in the registry's default readings ([`read_for_prelude`]), which such a scope takes wherever
/// they are decided. A strict scope, a withholding one, work in no scope, and a scope under named
/// readings (which may name another reading of a parameter the prelude rests on) use the
/// prelude without those lemmas, which holds in every reading; nothing is recorded then.
#[cfg(feature = "z3")]
pub(crate) fn takes_prelude_readings(readings: &[ParameterReading]) -> bool {
    if !matches!(scope_key(), Some((ReadingMode::Default, _, 0))) {
        return false;
    }
    for reading in readings {
        let taken = answer(OpenPoint::listed(reading), std::slice::from_ref(reading));
        debug_assert_eq!(
            taken,
            Answer::Read,
            "{reading:?} was taken where the prelude was built, in the same readings"
        );
    }
    true
}

/// Take, in the innermost scope, the readings `readings` that a definition's load rests on
/// ([`crate::definition::BackendDefinition::load_readings`]), and give back those taken: every
/// answer over the definition may rest on what its load decided under them, so a run takes them
/// before its first step, on every path, as it takes its request's own out-of-range literals.
/// It is coarse: a run that never meets an application the reading decides still records it.
///
/// - Default mode takes each and records it in the scope: the registry's default, or a reading
///   weaker than the default that only withholds ([`load_reading_withholds_only`]).
/// - Strict mode, a withholding scope and no scope take none and stop nowhere here. A strict run
///   stops instead at each step that rests on the reading ([`rests_on_load_reading`]): a
///   run-time use of the discharge the reading decides, or a step by a rule whose definedness
///   the load discharged through it. A run that meets neither is not affected by the reading.
///
/// Neither a stop nor an answered point is counted here ([`answered`]): the readings are taken
/// before any work of the run, so no cache of its work compares across them.
///
/// A run's scope under named readings ([`ReadingScope::enter_named`]) takes each of its named
/// readings here too, in either mode, and records it, so every path lists them. A load reading
/// of a parameter the named readings name is taken where they name that reading; where they
/// name another ([`NamedReadings::load_conflict`], which a caller refuses before the run), it is
/// not taken and the run stops at its point, taking no reading of it.
pub(crate) fn take_load_readings(readings: &[ParameterReading]) -> Vec<ParameterReading> {
    SCOPE.with_borrow_mut(|scope| {
        let Some(record) = scope else {
            return Vec::new();
        };
        let mut taken = Vec::new();
        if record.answers_open {
            for named in record.named.readings() {
                record.used.insert(*named);
                taken.push(*named);
            }
        }
        for reading in readings {
            let point = OpenPoint::at(reading.parameter);
            if let Some(named) = record.named.reading_of(reading.parameter) {
                if named != reading.reading && record.answers_open {
                    stop(record, point.into());
                }
                continue;
            }
            let takes = match record.mode {
                ReadingMode::Default => {
                    record.answers_open
                        && (point.parameter().choice.admits(reading.reading)
                            || load_reading_withholds_only(*reading))
                }
                ReadingMode::Strict => false,
            };
            if takes {
                record.used.insert(*reading);
                taken.push(*reading);
            }
        }
        if !taken.is_empty() {
            record_written();
        }
        taken
    })
}

/// Whether `reading`, a reading a definition's load records, only withholds: the weakest reading
/// of its entry, common ground of every other, so no verdict of the load or step of a run is
/// decided by it. This is `kk:t464-total-attribute-alone#states-nothing`
/// ([`TOTAL_ALONE_STATES_NOTHING`]), weaker than its row's default.
///
/// This is the one place that decides how a run treats such a reading:
///
/// - A default-mode run takes it, though the registry's choice does not admit it, and records it
///   on every answer ([`take_load_readings`]): krust's answers over the definition are those of
///   the weakest reading, and the record says so.
/// - A strict run takes none and halts nowhere for it (orchestrator ruling 2026-11-27): nothing
///   is discharged by a reading that states nothing, so there is no site where a step rests on
///   it, and [`rests_on_load_reading`] is never asked of it. The load still records it
///   ([`crate::definition::BackendDefinition::load_readings`]), in every mode.
///
/// A stronger reading krust may take later (ticket krust-total-alone-at-least-one, which would
/// read `total{}()` alone as `at-least-one`) discharges definedness by it, and so must bring its
/// halts at the sites that use it, through [`rests_on_load_reading`], and leave this list.
pub(crate) fn load_reading_withholds_only(reading: ParameterReading) -> bool {
    reading == TOTAL_ALONE_STATES_NOTHING
}

/// [`take_load_readings`], noting each reading taken as a fact of the paths
/// ([`crate::path_facts::PathFact::ParameterReading`]): called inside the collection of a run's
/// initial state, whose diagnostics every leaf of the state's paths inherits.
pub(crate) fn note_load_readings(readings: &[ParameterReading]) {
    for reading in take_load_readings(readings) {
        crate::path_facts::note(crate::path_facts::PathFact::ParameterReading(reading));
    }
}

/// Answer the readings `readings` that a run's start rests on: its own content is what each
/// gives, and another reading of its parameter gives another start
/// (`rewrite::ExecutionOptions::start_readings`; the start of a kompiled definition writes its
/// `<generatedCounter>` content under [`START_COUNTER_INITIALIZER_VALUE`]). Called inside the
/// collection of a run's initial state, so each reading taken is a fact of every path from it.
/// The state itself is the start under that reading only, so it is the first work that rests on
/// it: a default-mode run takes each reading its parameter's choice admits and records it; a
/// strict run takes none and stops there, before any step, except a reading its named readings
/// grant ([`NamedReadings`]), which it takes and steps on. The point of the first reading not
/// taken is given back (`None` where every one is taken); a state that holds it stops at
/// `open(<parameter>)`.
pub(crate) fn unread_start_reading(readings: &[ParameterReading]) -> Option<OpenPoint> {
    readings.iter().find_map(|reading| {
        let point = OpenPoint::listed(reading);
        (!takes_readings(point, &[*reading])).then_some(point)
    })
}

/// Whether the verdicts of a definition's load that record `reading`
/// ([`crate::definition::BackendDefinition::load_readings`]) are asked of no step of a run, so
/// that a run's first work already rests on them: `as-integer` of priority-not-a-numeral
/// ([`PRIORITY_AS_INTEGER`]), on which the load's own order-dependent verdicts (a `next`
/// axiom's competitors, an `owise` premise's discharge) rest coarsely; no step of a run asks
/// the reading for them (`rule_order` asks it only of the steps whose own order rests on it).
fn load_verdicts_rest_on(reading: ParameterReading) -> bool {
    reading == PRIORITY_AS_INTEGER
}

/// Answer, in a strict run's scope, the readings among `readings`, a definition's load readings
/// ([`crate::definition::BackendDefinition::load_readings`]), that the load's verdicts rest on
/// unasked by any step ([`load_verdicts_rest_on`]): the run's first work stands on those
/// verdicts, so a strict run takes no such reading and stops before its first step, as at a
/// reading its start rests on ([`unread_start_reading`]), unless its named readings grant it:
/// naming `kk:t409-priority-not-numeral#as-integer` ([`POLICY_PICKS_TAKEN`]) takes the load's
/// record as named, so the run neither stops here nor at a step whose order rests on the pick
/// (`rule_order`), and every answer lists the reading ([`take_load_readings`]). The point of the
/// first not taken is given back. A default-mode
/// run took them before its first step ([`take_load_readings`]), so nothing is asked there; nor
/// in a withholding scope or none, where no run starts.
///
/// It is coarse, as the load's record is (ticket krust-priority-as-integer-load-precision): a
/// strict run stops though none of the load's verdicts its work meets rested on the reading.
pub(crate) fn unread_load_verdict_reading(readings: &[ParameterReading]) -> Option<OpenPoint> {
    let strict = SCOPE.with_borrow(|scope| {
        scope
            .as_ref()
            .is_some_and(|record| record.answers_open && record.mode == ReadingMode::Strict)
    });
    if !strict {
        return None;
    }
    readings
        .iter()
        .filter(|reading| load_verdicts_rest_on(**reading))
        .find_map(|reading| {
            let point = OpenPoint::at(reading.parameter);
            (!takes_readings(point, &[*reading])).then_some(point)
        })
}

thread_local! {
    /// How often work on this thread rested on a reading of a definition's load
    /// ([`rests_on_load_reading`]): the times it answered by the reading, and the times it
    /// counted that as an answered point ([`answered`]) outside a run's scope.
    static RESTED: std::cell::Cell<(u64, u64)> = const { std::cell::Cell::new((0, 0)) };
}

/// Whether work at a place that the reading `reading` of a definition's load decides
/// ([`crate::definition::BackendDefinition::load_readings`]) answers by it, and so rests on it.
/// The one such place today is the definedness discharge of an irreducible `value-production`
/// application at a head whose definedness no written sentence states
/// (`BackendDefinition::irreducible_application_is_defined`, [`ANYWHERE_PRODUCTION_IS_VALUE`]);
/// a step by a rule whose definedness the load discharged through it asks too, since the step
/// rests on that discharge.
///
/// - A default-mode run's scope answers by it and records nothing more: the run took the
///   reading before its first step ([`take_load_readings`]), so every answer of the run already
///   names it.
/// - A strict run's scope answers as at any other point of the registry ([`answer`]): it stops
///   there, taking no reading (the `open(<parameter>)` halt, which a rule attempt reports as its
///   own, `rewrite::apply`).
/// - A withholding scope inside a strict run answers as that run's scope does (the scope carries
///   the run's mode, `Record::run`): the work does not rest on the reading, so what it concludes
///   holds in every reading, and it stops there, naming the parameter, as the run would. It
///   counts as an answered point ([`answered`]), so that no cache serves work done inside one
///   run's mode to another's.
/// - No scope, the load's, and a withholding scope no run encloses or a default-mode run
///   encloses answer by it. The load computes its verdicts under the default reading and marks
///   each rule whose discharge rested on it ([`RestedMark`]), which a run reads at each step by
///   that rule.
///
/// Outside a run's scope the answer counts as an answered point ([`answered`]), so that no
/// cache keeps work that rested on it and serves it to work the load would then not see rest
/// on it; [`RestedMark::answered_otherwise`] tells those counts apart from other points'.
pub(crate) fn rests_on_load_reading(reading: ParameterReading) -> bool {
    debug_assert!(
        !load_reading_withholds_only(reading),
        "{reading:?} withholds only: no work rests on it"
    );
    let point = OpenPoint::at(reading.parameter);
    if contradicted_by_run(reading) {
        return answer(point, &[reading]) == Answer::Read;
    }
    let rests = match load_dispatch() {
        Some((true, Some(ReadingMode::Default))) => {
            if note_provisional_load_reading(point, reading) {
                return true;
            }
            true
        }
        Some((true, _)) => answer(point, &[reading]) == Answer::Read,
        // A withholding scope inside a strict run answers as the run does: what it concludes
        // holds in every reading only if it does not rest on this one.
        Some((false, Some(run @ ReadingMode::Strict))) => {
            ANSWERED.set(ANSWERED.get().wrapping_add(1));
            let answer = SCOPE.with_borrow_mut(|scope| {
                let record = scope.as_mut().expect("the scope just read");
                let named = record.run_named.clone();
                answer_in(record, run, true, point, true, &[reading], &named)
            });
            answer == Answer::Read
        }
        Some((false, Some(ReadingMode::Default) | None)) | None => {
            ANSWERED.set(ANSWERED.get().wrapping_add(1));
            let (rested, answered) = RESTED.get();
            RESTED.set((rested, answered.wrapping_add(1)));
            true
        }
    };
    if rests {
        let (rested, answered) = RESTED.get();
        RESTED.set((rested.wrapping_add(1), answered));
    }
    rests
}

/// How work answering by a reading of the definition's load ([`rests_on_load_reading`],
/// [`answers_by_load_reading_apart`], [`rests_on_functional_axiom`]) sees the innermost scope:
/// whether it is a run's own scope, which stops at a point, and the mode of the run it is, or
/// is opened inside. Provisional work ([`provisionally`]) answers as a default-mode run's own
/// scope does, though it stops nowhere: its asks are put to the enclosing scope afterwards,
/// which answers each as it answers any point ([`PendingReads::record`]).
fn load_dispatch() -> Option<(bool, Option<ReadingMode>)> {
    SCOPE.with_borrow(|scope| scope.as_ref().map(dispatch))
}

fn dispatch(record: &Record) -> (bool, Option<ReadingMode>) {
    if record.provisional.is_some() {
        (true, Some(ReadingMode::Default))
    } else {
        (record.answers_open, record.run)
    }
}

/// Where the innermost scope is provisional ([`provisionally`]), note that its work answered
/// by `reading`, a reading of the definition's load, at `point`, as a default-mode run's own
/// scope answers by it, asking nothing, and give `true`; the ask is put to the enclosing scope
/// only by [`PendingReads::record`]. It counts as an answered point, so that no cache keeps
/// work done under it, and as one answered outside a run's scope, not as one resting
/// ([`RestedMark`]): the enclosing scope's answer, once asked, is what marks.
fn note_provisional_load_reading(point: OpenPoint, reading: ParameterReading) -> bool {
    let noted = SCOPE.with_borrow_mut(|scope| {
        let Some(asks) = scope
            .as_mut()
            .and_then(|record| record.provisional.as_mut())
        else {
            return false;
        };
        debug_assert_eq!(point, OpenPoint::at(reading.parameter));
        let ask = Ask::Load(reading);
        if !asks.contains(&ask) {
            asks.push(ask);
        }
        true
    });
    if noted {
        record_written();
        ANSWERED.set(ANSWERED.get().wrapping_add(1));
        let (rested, answered) = RESTED.get();
        RESTED.set((rested, answered.wrapping_add(1)));
    }
    noted
}

thread_local! {
    /// How often the load's work on this thread answered by [`FUNCTIONAL_AXIOM`]
    /// ([`rests_on_functional_axiom`]), apart from [`RESTED`]'s count of kk:t491's reading.
    static FUNCTIONAL_RESTED: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// How many [`marking_functional_axiom`] calls enclose the work on this thread.
    static MARKING_FUNCTIONAL: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}

/// Run `action`, work outside every run whose result records what rests on
/// [`FUNCTIONAL_AXIOM`] (the load's discharge of a rule's definedness, which marks the rule;
/// `BackendDefinition::data_heads`, which lists the reading), and say whether it rested on it:
/// inside it, work outside a run answers [`rests_on_functional_axiom`] by the reading and counts
/// it, where elsewhere it withholds, since nothing would record the reading.
pub(crate) fn marking_functional_axiom<R>(action: impl FnOnce() -> R) -> (R, bool) {
    let mark = rested_mark();
    MARKING_FUNCTIONAL.set(MARKING_FUNCTIONAL.get() + 1);
    let result = action();
    MARKING_FUNCTIONAL.set(MARKING_FUNCTIONAL.get() - 1);
    (result, mark.rested_on_functional_axiom())
}

/// Whether work that uses the one value of a symbol whose one value rests on `functional{}()`
/// alone (`term::SymbolAttributes::one_value_rests_on_functional_axiom`) answers by the reading
/// [`FUNCTIONAL_AXIOM`], the default of kk:t397-functional-attribute-alone, and so rests on it.
/// The reading is recorded where it is used (a8 ruling 2026-11-28), as a point of the registry;
/// every step that concludes from such a symbol's value count asks it through
/// `term::SymbolAttributes::has_one_value`:
///
/// - A run's scope answers as at any other point ([`answer`]): default mode takes it and records
///   it on the path, strict mode stops there, taking no reading (the
///   `open(functional-attribute-meaning)` halt). A scope apart in a run's mode ([`read_apart`])
///   answers in that mode and gives its readings back.
/// - A withholding scope inside a strict run answers as that run does, as
///   [`rests_on_load_reading`] does there.
/// - A withholding scope inside a default-mode run (a `Proof` judgement, a probe's or an
///   observer's work) withholds: its answer must hold in every reading, and nothing would record
///   the reading on the run's results.
/// - No scope, and a withholding scope no run encloses (the load), answer by it and count it
///   ([`RestedMark::rested_on_functional_axiom`]) only inside [`marking_functional_axiom`],
///   whose caller records it: the load's discharge of a rule's definedness marks each rule whose
///   discharge rested on it, and a step by that rule asks again here, inside the run
///   (`rewrite::apply`). Elsewhere they withhold: a fact of the definition kept past every run
///   (the load's critical-pair check behind the value claims) must hold in every reading.
///
/// Where the answer is no, the caller keeps the weaker statement, which holds in every reading:
/// the application's definedness stays an obligation.
pub(crate) fn rests_on_functional_axiom() -> bool {
    functional_axiom_answer() == Answer::Read
}

/// Whether [`functional_axiom_answer`] would stop the run here, asking nothing: the innermost
/// scope is a strict run's own, which stops at a point, and its named readings do not take
/// [`FUNCTIONAL_AXIOM`]. A step that would stop there may first gather the other points its
/// answer rests on, to stop at them all together ([`PendingReads::stop_jointly`]).
pub(crate) fn functional_axiom_would_stop() -> bool {
    let point = OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING;
    let readings = [FUNCTIONAL_AXIOM];
    SCOPE.with_borrow(|scope| {
        scope.as_ref().is_some_and(|record| {
            let decided = decided_at(point, &readings, |parameter| {
                record.named.reading_of(parameter)
            });
            record.provisional.is_none()
                && record.answers_open
                && record.mode == ReadingMode::Strict
                && !takes_in(record.mode, decided, &readings, &record.named)
        })
    })
}

/// How work answers [`rests_on_functional_axiom`]'s point, by the same rules: [`Answer::Read`]
/// where it takes the reading, [`Answer::Open`] where the run stops there (a strict run), and
/// [`Answer::Withhold`] where it takes none and stops nowhere. A site whose outcome a stop
/// recorded inside a refutation would leave silent (the stop is withdrawn there, [`polled`])
/// raises the point itself on [`Answer::Open`].
pub(crate) fn functional_axiom_answer() -> Answer {
    let point = OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING;
    let reading = FUNCTIONAL_AXIOM;
    match load_dispatch() {
        Some((false, Some(run @ ReadingMode::Strict))) => {
            ANSWERED.set(ANSWERED.get().wrapping_add(1));
            SCOPE.with_borrow_mut(|scope| {
                let record = scope.as_mut().expect("the scope just read");
                let named = record.run_named.clone();
                answer_in(record, run, true, point, true, &[reading], &named)
            })
        }
        Some((false, None)) | None if MARKING_FUNCTIONAL.get() == 0 => {
            ANSWERED.set(ANSWERED.get().wrapping_add(1));
            Answer::Withhold
        }
        Some((false, None)) | None => {
            ANSWERED.set(ANSWERED.get().wrapping_add(1));
            let (rested, answered) = RESTED.get();
            RESTED.set((rested, answered.wrapping_add(1)));
            FUNCTIONAL_RESTED.set(FUNCTIONAL_RESTED.get().wrapping_add(1));
            Answer::Read
        }
        Some((true, _) | (false, Some(ReadingMode::Default))) => answer(point, &[reading]),
    }
}

/// The reading a decision that rests on how many elements an application of a symbol denotes
/// records, where one does ([`value_count_reading`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ValueCountReading {
    /// kk:t400-ctor-functional's [`ONE_VALUE`] (`constructor-term-value-count`).
    ConstructorOneValue,
    /// kk:t397-functional-attribute-alone's [`FUNCTIONAL_AXIOM`]
    /// (`functional-attribute-meaning`).
    FunctionalAxiom,
}

impl ValueCountReading {
    /// The point the reading answers.
    #[must_use]
    pub(crate) fn point(self) -> OpenPoint {
        match self {
            Self::ConstructorOneValue => OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT,
            Self::FunctionalAxiom => OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING,
        }
    }

    /// The reading itself.
    #[must_use]
    pub(crate) fn reading(self) -> ParameterReading {
        match self {
            Self::ConstructorOneValue => ONE_VALUE,
            Self::FunctionalAxiom => FUNCTIONAL_AXIOM,
        }
    }
}

/// The written facts of a symbol that decide which entry governs how many elements its
/// application denotes ([`value_count_reading`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct WrittenCountFacts {
    /// kk:t400-ctor-functional's reader's test selects the symbol
    /// (`term::SymbolAttributes::t400_selected`).
    pub(crate) selected: bool,
    /// The symbol is a declared constructor (`constructor{}()`, a constructor's type).
    pub(crate) constructor: bool,
    /// A written sentence of form F1 states the symbol's one value
    /// (`term::StatedSymbolFacts::one_value`).
    pub(crate) one_value_written: bool,
    /// The symbol's sentence writes `functional{}()`.
    pub(crate) functional_written: bool,
}

/// Which reading a decision that uses an application's at most one value records, read from the
/// symbol's written facts alone (ruling a8, which entry governs): the one choice every site
/// that concludes from such a count makes, the count a rewrite step's successor owes
/// (`rewrite::step::introduced_count`), the collection hooks, unification and matching
/// (`term::SymbolAttributes::constructor_one_value_answer`), so that a strict run that names
/// one reading passes or stops at each of them alike.
///
/// - A symbol the reader's test selects with a written F1 sentence: [`ONE_VALUE`]. Under
///   `at-least-one` that sentence states its at-least part alone ([ruling.kore] (1), (4)), so
///   the at most one value is t400's point.
/// - A symbol in t400's reach (selected, or a declared constructor) written `functional{}()`
///   with no F1 sentence: [`FUNCTIONAL_AXIOM`]. No sentence speaks of it, so the attribute is
///   kk:t397's, which reads it as the sentence `∀x̄ ∃y. f(x̄) = y`, exactly one value.
///
/// Where the symbol is in t400's reach and written `functional{}()` (either of the first two),
/// the reading chosen here is not asked alone: t400's `one-value` and t397's `functional-axiom`
/// each give the at most one value, so the decision rests on the pair, either sufficing
/// ([`value_count_pair`]; ruling a8, 2026-12-02, at every site that asks t400's at-most part).
/// The reading chosen here is then the point a strict stop names.
/// - A symbol in t400's reach written neither: [`ONE_VALUE`]. Nothing written states its count
///   but t400's reading.
/// - Otherwise `None` (reading-free): a written F1 sentence states the count of a constructor
///   the test does not select, and t400 does not reach a symbol that is neither selected nor
///   a constructor (a function's `functional{}()` alone is asked elsewhere,
///   `term::SymbolAttributes::one_value_rests_on_functional_axiom`).
///
/// Known gap, ticket KK-KRUST-L3-SELECTED-WITHOUT-CONSTRUCTOR: a symbol the reader's test
/// selects that is not written `constructor{}()` is asked through this chooser by the rewrite
/// step's successor count only; the other sites (hooks, unification, matching, simplification)
/// do not ask it for such a symbol.
#[must_use]
pub(crate) fn value_count_reading(facts: WrittenCountFacts) -> Option<ValueCountReading> {
    let WrittenCountFacts {
        selected,
        constructor,
        one_value_written,
        functional_written,
    } = facts;
    // TODO(OVLREC-4924 c): KCore's ruling of 2026-12-04 on native control
    // c4924-ovlctrl-member-unwritten-cycle-conditioned reads a written one-value sentence as
    // stating the at most one value whatever kk:t400's reading (no reading narrows a written
    // sentence), so a selected symbol with one written would rest on no reading here; this branch
    // still asks `one-value` there, after kk:t400 [ruling.kore] (1), (4). Changing it moves every
    // kompiled text's record, so it waits for a8's word.
    if one_value_written {
        return selected.then_some(ValueCountReading::ConstructorOneValue);
    }
    if !(selected || constructor) {
        return None;
    }
    Some(if functional_written {
        ValueCountReading::FunctionalAxiom
    } else {
        // Neither written, the symbol selected or a declared constructor (an unselected
        // `constructor{}()` symbol included): kk:t396-ctor-attribute-alone (5) gives the lower
        // bound itself and sends the upper bound to t400's point by its own words, so the at
        // most one value is t400's one-value.
        ValueCountReading::ConstructorOneValue
    })
}

/// How a run answers `reading` where a decision uses an application's at most one value: a
/// run's scope answers as at any other point ([`answer`]), so default mode records the reading
/// on the path and strict mode stops at its point; work no run answers with (no scope, or a
/// withholding one) withholds. The reading is recorded where it is used, never at load. Not
/// through [`rests_on_functional_axiom`], whose dispatch serves the load's discharge of a
/// rule's definedness.
#[must_use]
pub(crate) fn value_count_answer(reading: ValueCountReading) -> Answer {
    answer(reading.point(), &[reading.reading()])
}

/// Whether a site whose weaker statement holds in every reading of the count takes `reading`
/// for its stronger one ([`decides_symbolically`]): where an application is read as at most one
/// element the site states the stronger fact (an equality `X = t`), and elsewhere the weaker
/// one, which holds whatever the count (a membership `X ∈ t`). A default-mode scope takes the
/// reading and records it; a strict scope, work no run answers with, and a scope whose named
/// readings name another reading of the parameter (`at-least-one`) take none and stop nowhere,
/// the site keeping the weaker statement.
#[must_use]
pub(crate) fn value_count_decides_symbolically(reading: ValueCountReading) -> bool {
    let point = reading.point();
    let reading = reading.reading().reading;
    match named_reading(point) {
        Some(named) if named != reading && named != REST => {
            holds_in_every_reading();
            false
        }
        _ => decides_symbolically(point, &[Some(reading)]),
    }
}

/// Whether the innermost scope's named readings name [`AT_LEAST_ONE`], asking and recording
/// nothing: there a constructor term's count is that reading's, and a query that names each
/// occurrence of such a term apart is the reading's own query (`smt::Occurrences::Fresh`).
/// Work no run answers with (a withholding scope, whose named readings are none) names none.
#[cfg(feature = "z3")]
#[must_use]
pub(crate) fn names_constructor_at_least_one() -> bool {
    named_reading(OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT) == Some(AT_LEAST_ONE.reading)
}

/// Whether work whose answer rests on [`AT_LEAST_ONE`] takes it: only where the innermost
/// scope's named readings name it ([`names_constructor_at_least_one`]), in either mode, and the
/// scope records it ([`answer`]). Elsewhere false, asking nothing: the registry's choice is
/// [`ONE_VALUE`], and a scope that does not name the reading neither takes it nor stops at it
/// here, the caller keeping an answer that holds in every reading.
#[cfg(feature = "z3")]
#[must_use]
pub(crate) fn reads_constructor_at_least_one() -> bool {
    names_constructor_at_least_one()
        && answer(OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT, &[AT_LEAST_ONE]) == Answer::Read
}

/// Whether work that uses the one way of a symbol whose one way rests on `injective{}()` alone
/// (`term::SymbolAttributes::one_way_rests_on_injective_attribute`: two applications at
/// arguments of which some pair is apart are apart, and `f(s̄) = f(t̄)` with one side defined is
/// `s̄ = t̄`) takes [`INJECTIVITY_UNLESS_EQUATED`], the default of
/// kk:t493-injective-attribute-alone, and so rests on it. The reading is recorded where it is
/// used, never at load, as [`rests_on_constructor_one_value`]'s is: a run's scope answers as at
/// any other point ([`answer`]), so default mode records it on the path and strict mode stops
/// there (the `open(injective-attribute-meaning)` halt); work no run answers with (no scope, or
/// a withholding one) withholds. Where the answer is no, the caller keeps the weaker statement,
/// which holds in every reading: the two applications may share an element.
pub(crate) fn rests_on_injectivity_unless_equated() -> bool {
    answer(
        OpenPoint::INJECTIVE_ATTRIBUTE_MEANING,
        &[INJECTIVITY_UNLESS_EQUATED],
    ) == Answer::Read
}

/// Whether work whose answer rests on the no confusion of free constructors (two elements of a
/// set literal apart by a constructor clash or decomposition, `deferred::literal_collection`)
/// takes [`CONSTRUCTORS_UNLESS_EQUATED`], the default of kk:t396-ctor-attribute-alone (ruling
/// a8). Answered as at any other point ([`answer`]): default mode records it on the path, strict
/// mode stops there (the `open(constructor-attribute-meaning)` halt), and work no run answers
/// with withholds. Where the answer is no, the caller leaves its decision open, which holds in
/// every reading.
pub(crate) fn rests_on_constructors_unless_equated() -> bool {
    let read = answer(
        OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING,
        &[CONSTRUCTORS_UNLESS_EQUATED],
    ) == Answer::Read;
    if !read {
        ATTRIBUTE_UNREAD.set(ATTRIBUTE_UNREAD.get().wrapping_add(1));
    }
    read
}

/// Whether work that would separate kk:t764-array-sort's pair, `arr(.List, 2, 0)` and
/// `arr(ListItem(0), 2, 0)`, by arr's no-confusion instance there takes a reading that separates
/// it. Under `representations` the instance holds and the two are apart; under `rest`, the
/// registry's decided default of array-value-identity, the instance is held out of the theory and
/// in each interpretation the two are one element or two (t764 [[reading]] rest, [ruling.kore]
/// (3)), so no answer may take them apart; `maps` leaves ARRAY's sentences no model
/// ([ruling.kore] (4)), which no site here computes, so it separates nothing either. The reading
/// is the row's choice ([`chosen_reading`]), asked as at any other point ([`answer_readings`]): a
/// default-mode run takes it and records it, a strict run stops there (the
/// `open(array-value-identity)` halt), work no run answers with withholds, and a run naming
/// another reading stops rather than compute by the choice. The pair is separated only where the
/// reading taken is `representations`, which the decided `rest` is not. Only the pair: the class
/// of arrays of one length, one default and one value at every index below it is not read
/// (k-rust-a8's ruling T764VAL, 2026-11-30).
pub(crate) fn separates_array_pair() -> bool {
    /// kk:t764-array-sort's reading `representations`: arr's no confusion holds at the pair.
    const REPRESENTATIONS: &str = "representations";
    let point = OpenPoint::ARRAY_VALUE_IDENTITY;
    let reading = chosen_reading(point, false);
    answer_readings(point, &[reading]) == Answer::Read && reading == Some(REPRESENTATIONS)
}

/// Work whose separation rests on a free constructor's no confusion that the default
/// `constructors-unless-equated` of kk:t396-ctor-attribute-alone does not state, while
/// `no-confusion` does (`term::head::ConstructorGround::DefaultStatesNothing`: a constructor that
/// carries `unit{}()` or heads an equation's left side, t396 (11), ruling a8 2026-12-01): the
/// separation is not made in any scope, but that answer rests on the reading, so the point is
/// asked as at any other ([`answer`]): default mode records it on the path, strict mode stops
/// there. Taken, the reading decides nothing here, so an unread answer is counted as
/// [`rests_on_constructors_unless_equated`]'s is, and a read one is counted apart
/// ([`default_silent_since`]): what the work left undecided there is open under the reading it
/// took, so a hook that reduced nothing for that cause left its value open, not uncomputed.
pub(crate) fn constructors_unless_equated_states_nothing() {
    let read = answer(
        OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING,
        &[CONSTRUCTORS_UNLESS_EQUATED],
    ) == Answer::Read;
    if read {
        DEFAULT_SILENT.set(DEFAULT_SILENT.get().wrapping_add(1));
    } else {
        ATTRIBUTE_UNREAD.set(ATTRIBUTE_UNREAD.get().wrapping_add(1));
    }
}

thread_local! {
    /// How many times work on this thread took no reading where it asked
    /// [`rests_on_constructors_unless_equated`]: it stopped there or withheld the decision.
    static ATTRIBUTE_UNREAD: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// How many times work on this thread took `constructors-unless-equated` where it states
    /// nothing of the separation asked ([`constructors_unless_equated_states_nothing`]).
    static DEFAULT_SILENT: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// A mark of the answers of [`constructors_unless_equated_states_nothing`] that took the
/// reading on this thread so far ([`default_silent_since`]).
pub(crate) fn default_silent_mark() -> u64 {
    DEFAULT_SILENT.get()
}

/// Whether work on this thread took `constructors-unless-equated` at a separation it states
/// nothing of since `mark` ([`default_silent_mark`]): what the work left undecided there is
/// open under that reading, where `no-confusion` would decide it.
pub(crate) fn default_silent_since(mark: u64) -> bool {
    DEFAULT_SILENT.get() != mark
}

/// Forgets the answers counted since `mark` ([`default_silent_mark`]): provisional work whose
/// asks were dropped unasked or asked again (`builtin::asked_once_settled`) took no reading
/// that stands.
pub(crate) fn forget_default_silent_since(mark: u64) {
    DEFAULT_SILENT.set(mark);
}

/// A mark of the unread answers of [`rests_on_constructors_unless_equated`] on this thread so
/// far ([`attribute_unread_since`]).
pub(crate) fn attribute_unread_mark() -> u64 {
    ATTRIBUTE_UNREAD.get()
}

/// Whether work on this thread took no reading of [`rests_on_constructors_unless_equated`]
/// since `mark` ([`attribute_unread_mark`]): what it left undecided may be decided by that
/// reading, so a hook that reduced nothing for that cause left its value open, not uncomputed.
pub(crate) fn attribute_unread_since(mark: u64) -> bool {
    ATTRIBUTE_UNREAD.get() != mark
}

/// kk:t818-kore-anywhere-apart's reading `congruence-apart`, the registry's decided default of
/// row `kore-anywhere-apart`.
pub(crate) const CONGRUENCE_APART: ParameterReading =
    ParameterReading::at(OpenPoint::KORE_ANYWHERE_APART, "congruence-apart");

/// Whether work whose answer rests on a free constructor's application being apart from the
/// normal form of a production kk:t818-kore-anywhere-apart speaks of
/// (`term::head::anywhere_production_clash`) takes [`CONGRUENCE_APART`]. Answered as at any
/// other point ([`answer`]): default mode records it on the path, strict mode stops there (the
/// `open(kore-anywhere-apart)` halt), and work no run answers with withholds. Where the answer
/// is no, the caller leaves its decision open: under `written-only` the pair may share an
/// element.
pub(crate) fn rests_on_congruence_apart() -> bool {
    answer(OpenPoint::KORE_ANYWHERE_APART, &[CONGRUENCE_APART]) == Answer::Read
}

/// The readings an anywhere apartness rests on: [`CONGRUENCE_APART`], and beside it the
/// readings `values` names: an injection apart from a bounded class of anywhere side roots by
/// kk:t401-inj-ctor-distinct's argument, which asks that each member's term have a value (its
/// reason (2)), where some member's value no written sentence states (`term::ClassApartness`):
/// kk:t491-anywhere-production-value's [`ANYWHERE_PRODUCTION_IS_VALUE`] for a `value-production`
/// head (k-rust-a8's ruling Q3 of 2026-12-03), and kk:t397-functional-attribute-alone's
/// [`FUNCTIONAL_AXIOM`] for a head whose one value rests on `functional{}()` alone (its ruling
/// Q2 of 2026-12-03).
pub(crate) fn anywhere_apart_readings(
    values: crate::term::ValueReadings,
) -> &'static [ParameterReading] {
    match (values.production_value, values.functional_axiom) {
        (false, false) => &[CONGRUENCE_APART],
        (true, false) => &[CONGRUENCE_APART, ANYWHERE_PRODUCTION_IS_VALUE],
        (false, true) => &[CONGRUENCE_APART, FUNCTIONAL_AXIOM],
        (true, true) => &[
            CONGRUENCE_APART,
            ANYWHERE_PRODUCTION_IS_VALUE,
            FUNCTIONAL_AXIOM,
        ],
    }
}

/// [`rests_on_congruence_apart`] where the apartness rests on [`anywhere_apart_readings`]: one
/// answer at the row's point for all of them. Default mode records each; a strict run takes
/// none and stops at `open(kore-anywhere-apart)`, or, granted `congruence-apart` by name, at the
/// point of the first other reading it is not granted (`open(anywhere-production-value)`,
/// `open(functional-attribute-meaning)`; [`halt_point`]); work no run answers with withholds.
///
/// The value readings are asked here and nowhere else for this decision, not through
/// [`rests_on_functional_axiom`]: that function answers by the reading at the load inside
/// [`marking_functional_axiom`], where `congruence-apart` withholds, and the decision needs
/// both. Through this one answer, work no run answers (the load) withholds the decision whole.
///
/// Where the apartness compared overloaded applications apart below the roots
/// (`ValueReadings::overload_equal`), it rests on kk:t407-overload-uncovered's `overload-equal`
/// too, under which the overload equations are bounded steps (k-rust-a8's ruling Q29 of
/// 2026-12-04): that row is asked first ([`separates_overload_family`], for the families closed
/// under meets that alone are compared so), so a strict run stops at it.
pub(crate) fn rests_on_anywhere_apart(values: crate::term::ValueReadings) -> bool {
    (!values.overload_equal || separates_overload_family(OverloadSteps::UNWRITTEN_MEET_CLOSED))
        && answer(
            OpenPoint::KORE_ANYWHERE_APART,
            anywhere_apart_readings(values),
        ) == Answer::Read
}

/// The point a stop at [`rests_on_anywhere_apart`] names in the innermost scope ([`halt_point`]):
/// overload-uncovered-arguments first where the apartness rests on `overload-equal`, as it is
/// asked first.
pub(crate) fn anywhere_apart_halt_point(values: crate::term::ValueReadings) -> OpenPoint {
    let overload = values.overload_equal.then_some((
        OpenPoint::OVERLOAD_UNCOVERED_ARGUMENTS,
        Some(OVERLOAD_EQUAL),
    ));
    let readings = overload
        .into_iter()
        .chain(
            anywhere_apart_readings(values)
                .iter()
                .map(|reading| (OpenPoint::listed(reading), Some(reading.reading))),
        )
        .collect::<Vec<_>>();
    let first = if values.overload_equal {
        OpenPoint::OVERLOAD_UNCOVERED_ARGUMENTS
    } else {
        OpenPoint::KORE_ANYWHERE_APART
    };
    halt_point_of(first, &readings)
}

/// [`value_count_answer`] where a decision outside a rewrite step's successor count asks it (a
/// collection hook, unification, matching, simplification), counting an answer that took no
/// reading with its point, which a hook's evaluation reads as a withheld decision of its own
/// ([`constructor_unread_since`]).
///
/// `pair` holds where the symbol rests on the pair ([`value_count_pair`]): the answer is then
/// [`either_count_answer`]'s, and the point counted is the one that answer stops at
/// ([`value_count_stop_point`]).
pub(crate) fn constructor_one_value_answer(reading: ValueCountReading, pair: bool) -> Answer {
    let read = value_count_answer_at(reading, pair);
    if read != Answer::Read {
        CONSTRUCTOR_UNREAD.set((
            CONSTRUCTOR_UNREAD.get().0.wrapping_add(1),
            Some(value_count_stop_point(reading, pair)),
        ));
    }
    read
}

/// Whether an application of a symbol with these written facts denotes at most one element by
/// either of two readings, t400's `one-value` and t397's `functional-axiom`: the symbol is in
/// t400's reach ([`value_count_reading`] chooses a reading) and written `functional{}()`. Under
/// t400's `at-least-one` an F1 sentence, if written, states its at-least part alone, and the
/// attribute, of which no sentence states anything more, is t397's, which under
/// `functional-axiom` reads it as `∀x̄ ∃y. f(x̄) = y`, exactly one value. So the application
/// denotes more than one element only where both readings fail, and a decision that uses its at
/// most one value rests on the pair, either sufficing (ruling a8, 2026-12-02: the pair comes from
/// the symbol, at every site that asks t400's at-most part). An unselected declared constructor
/// written `functional{}()` is in t400's reach through kk:t396-ctor-attribute-alone (5), so it
/// rests on the pair too.
#[must_use]
pub(crate) fn value_count_pair(facts: WrittenCountFacts) -> bool {
    facts.functional_written && value_count_reading(facts).is_some()
}

/// [`value_count_answer`] of `reading`, or, where the symbol rests on the pair (`pair`,
/// [`value_count_pair`]), [`either_count_answer`] with `reading` the point it names.
#[must_use]
pub(crate) fn value_count_answer_at(reading: ValueCountReading, pair: bool) -> Answer {
    if pair {
        either_count_answer()
    } else {
        value_count_answer(reading)
    }
}

/// The points a strict stop at [`value_count_answer_at`] names: `reading`'s alone, or, at a
/// pair, the set [`answer_either`] stops at over [`EITHER_COUNT`] ([`either_stop_points`]): both
/// points where the run names neither, the answer open at the two together; the one left where
/// the run's named readings contradict the other.
#[must_use]
pub(crate) fn value_count_stop_point(reading: ValueCountReading, pair: bool) -> OpenPoints {
    if pair {
        either_stop_points(&EITHER_COUNT)
    } else {
        reading.point().into()
    }
}

/// [`value_count_decides_symbolically`] of `reading`, or, where the symbol rests on the pair
/// (`pair`), its pair's: the one reading the run's named readings leave to decide it
/// ([`either_count_reading`]) decides as alone; elsewhere a default-mode scope takes and records
/// both, and anywhere else the answer is no without stopping, the site keeping its weaker
/// statement.
#[must_use]
pub(crate) fn value_count_decides_symbolically_at(reading: ValueCountReading, pair: bool) -> bool {
    if !pair {
        return value_count_decides_symbolically(reading);
    }
    if let Some(alone) = either_count_reading() {
        return value_count_decides_symbolically(alone);
    }
    if reads_in_default_mode() {
        answer(
            reading.point(),
            &[
                ValueCountReading::FunctionalAxiom.reading(),
                ValueCountReading::ConstructorOneValue.reading(),
            ],
        ) == Answer::Read
    } else {
        holds_in_every_reading();
        false
    }
}

/// How a run answers the count a rewrite step's successor owes, where the step's right side as
/// written applies symbols kk:t400-ctor-functional's reader's test selects, asked where a
/// decision rests on it: an end leaf that holds the applications, or the successor taken as its
/// state's one successor (`rewrite::execute`'s owed count, `rewrite::step::introduced_count`).
/// `None` where it takes the successor as built, the point it stops at where it does not. `count` holds the readings
/// [`value_count_reading`] chooses at those applications' symbols
/// (`term::WrittenSelectedCount`).
///
/// The successor built is the step's only where each application denotes exactly one element
/// (a8's parting test, TEST.md item 3(a)), which each application's chosen reading states: t400's
/// `one-value` of a selected symbol, or kk:t397's `functional-axiom` (the attribute read as the
/// sentence ∀x̄ ∃y. f(x̄) = y) of one written `functional{}()` of which no sentence speaks. At a
/// symbol declared with sort parameters this holds at each instance: under
/// kk:t454-sort-parametric-hook-signature's (1) a production declared with sort parameters is
/// one operation for each instance. Each chosen reading is asked, `functional-axiom` first, as
/// [`value_count_answer`] asks it at every other site: a strict run stops at the first it does
/// not name. Work no run answers with (no scope, or a withholding one) takes the step as built,
/// the weaker statement holding in every reading. `injective{}()` states no value count
/// (kk:t493's `injectivity-unless-equated`), so it fixes nothing here.
///
/// An application of a selected symbol written `functional{}()` denotes exactly one element
/// under t400's `one-value` or t397's `functional-axiom`, either sufficing
/// (`term::WrittenSelectedCount::either_at_functional_axiom`; ruling a8, 2026-12-02): its pair
/// is asked after the single readings, by [`either_count_answer`].
pub(crate) fn written_successor_count_stop(
    count: crate::term::WrittenSelectedCount,
) -> Option<OpenPoints> {
    count.asks().find_map(|(reading, pair)| {
        (value_count_answer_at(reading, pair) == Answer::Open)
            .then(|| value_count_stop_point(reading, pair))
    })
}

/// Whether work reads `count` where an answer of its own rests on it, each chosen reading asked
/// as [`written_successor_count_stop`] asks it: every one taken. Work that answers apart from a
/// run in its mode (a state match, [`read_apart`]) withholds where a run would stop, and its
/// answer is then left undecided, not taken as built: the claim it would make (a state counted
/// as one reached state) is the one that rests on the count.
pub(crate) fn written_successor_count_read(count: crate::term::WrittenSelectedCount) -> bool {
    count
        .asks()
        .all(|(reading, pair)| value_count_answer_at(reading, pair) == Answer::Read)
}

/// The two alternatives of an application's exactly one element where t400's `one-value` and
/// t397's `functional-axiom` each suffice (ruling a8, 2026-12-02), as [`answer_either`] takes
/// them: kk:t397's [`FUNCTIONAL_AXIOM`] first, then kk:t400's [`ONE_VALUE`], the order a
/// default-mode run records them in.
const EITHER_COUNT: [(OpenPoint, &[ParameterReading]); 2] = [
    (OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING, &[FUNCTIONAL_AXIOM]),
    (OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT, &[ONE_VALUE]),
];

/// How a run answers an application's exactly one element where t400's `one-value` and t397's
/// `functional-axiom` each suffice ([`written_successor_count_stop`]): [`answer_either`] over
/// [`EITHER_COUNT`]. The answer parts from the one the pair gives only where both points take
/// another reading, so it rests on their set: where the run names one of the two, that one is
/// taken, and the pair rests on it alone; where it names the other parameter at another reading
/// (t400's `at-least-one`), the remaining one is left, as at any site; elsewhere a default-mode
/// run records both, and a strict one stops at both points together (kk:t397 and kk:t400's
/// ends: open on both), not at one of them.
fn either_count_answer() -> Answer {
    answer_either(&EITHER_COUNT)
}

/// The one reading of the pair a run's named readings leave to decide it
/// ([`either_count_answer`]): a named one of the two (or `rest` at its point), else the
/// remaining one where the other parameter is named at another reading; `None` where neither is
/// named, both being asked together.
fn either_count_reading() -> Option<ValueCountReading> {
    use ValueCountReading::{ConstructorOneValue, FunctionalAxiom};
    let named = |reading: ValueCountReading| named_reading(reading.point());
    for reading in [ConstructorOneValue, FunctionalAxiom] {
        if named(reading).is_some_and(|named| named == reading.reading().reading || named == REST) {
            return Some(reading);
        }
    }
    [
        (ConstructorOneValue, FunctionalAxiom),
        (FunctionalAxiom, ConstructorOneValue),
    ]
    .into_iter()
    .find_map(|(reading, other)| named(reading).is_some().then_some(other))
}

thread_local! {
    /// How many times work on this thread took no reading where it asked
    /// [`constructor_one_value_answer`] (it stopped there or withheld the decision), and the
    /// points of the latest such answer.
    static CONSTRUCTOR_UNREAD: std::cell::Cell<(u64, Option<OpenPoints>)> =
        const { std::cell::Cell::new((0, None)) };
}

/// A mark of the unread answers of [`constructor_one_value_answer`] on this thread so far
/// ([`constructor_unread_since`]).
pub(crate) fn constructor_unread_mark() -> u64 {
    CONSTRUCTOR_UNREAD.get().0
}

/// The points of the latest answer of [`constructor_one_value_answer`] on this thread that took
/// no reading since `mark` ([`constructor_unread_mark`]), `None` where every one since took its
/// reading: what the work left undecided may be decided by a reading there (at a pair, by one
/// of the two).
pub(crate) fn constructor_unread_since(mark: u64) -> Option<OpenPoints> {
    let (count, point) = CONSTRUCTOR_UNREAD.get();
    if count == mark { None } else { point }
}

/// A mark of the answers on this thread so far, and of how many of them rested on a reading of
/// a definition's load ([`rested_mark`], [`rests_on_load_reading`]): the load's discharge of a
/// rule's definedness reads one around each rule.
pub(crate) struct RestedMark {
    rested: (u64, u64),
    answered: u64,
    functional: u64,
}

/// A mark of the answers on this thread so far ([`RestedMark`]).
pub(crate) fn rested_mark() -> RestedMark {
    RestedMark {
        rested: RESTED.get(),
        answered: ANSWERED.get(),
        functional: FUNCTIONAL_RESTED.get(),
    }
}

impl RestedMark {
    /// Whether work since the mark answered by a reading of a definition's load.
    pub(crate) fn rested(&self) -> bool {
        RESTED.get().0 != self.rested.0
    }

    /// Whether the load's work since the mark answered by [`FUNCTIONAL_AXIOM`]
    /// ([`rests_on_functional_axiom`]).
    pub(crate) fn rested_on_functional_axiom(&self) -> bool {
        FUNCTIONAL_RESTED.get() != self.functional
    }

    /// Whether work since the mark answered a point other than by resting on a reading of a
    /// definition's load ([`answered`]): the load withholds a rule's discharge during which
    /// one was, and not one that only rested on its own reading, which it marks instead.
    pub(crate) fn answered_otherwise(&self) -> bool {
        self.answered_otherwise_besides(0)
    }

    /// [`Self::answered_otherwise`], not counting `apart` answers since the mark: those of work
    /// done provisionally ([`provisionally`]) whose points the caller asks itself afterwards
    /// ([`PendingReads::record`]), so that they are answered in the caller's scope, not here.
    pub(crate) fn answered_otherwise_besides(&self, apart: u64) -> bool {
        let answered = ANSWERED
            .get()
            .wrapping_sub(self.answered)
            .wrapping_sub(apart);
        let rested = RESTED.get().1.wrapping_sub(self.rested.1);
        answered != rested
    }

    /// Move the mark past the answers `counts` counted ([`AnswerMark::counts`]), answers of work
    /// whose outcome the caller discarded: the methods above no longer see them. The thread's
    /// counters stay as they are, so a cache that compares them still keeps none of that work.
    pub(crate) fn pass_over(&mut self, counts: AnswerCounts) {
        self.answered = self.answered.wrapping_add(counts.answered);
        self.rested = (
            self.rested.0.wrapping_add(counts.rested.0),
            self.rested.1.wrapping_add(counts.rested.1),
        );
        self.functional = self.functional.wrapping_add(counts.functional);
    }
}

/// The mode of the innermost open [`ReadingScope`] on this thread, `None` when none is open.
///
/// Work done provisionally ([`provisionally`]) never reads it: its scope reads as a default-mode
/// one only so that the enclosing scope can answer what it asked afterwards, and a branch on the
/// mode there would answer for a scope that has not been asked. Such work asks the mode instead
/// ([`reads_in_default_mode`]).
pub fn current() -> Option<ReadingMode> {
    SCOPE.with_borrow(|scope| {
        debug_assert!(
            scope
                .as_ref()
                .is_none_or(|record| record.provisional.is_none()),
            "provisional work reads the mode only by asking it (`reads_in_default_mode`)"
        );
        scope.as_ref().map(|record| record.mode)
    })
}

/// Whether the innermost scope reads in default mode, asked by work that takes there what no
/// registry row reads, so that what it gives rests on the scope's mode itself: krust's own pick
/// under `rest` ([`chosen_or_picked`]), a symbolic decider's statement ([`decides_symbolically`]),
/// a hook's value of a class no row names (`builtin`'s chosen classes withheld in strict mode).
///
/// Outside provisional work it is [`current`] read as a test of default mode. Provisional work
/// ([`provisionally`]) reads as a default-mode scope does and gives `true`, noting the ask: the
/// enclosing scope answers it once the caller has its answer ([`PendingReads::record`]), taking
/// it only where it reads in default mode itself, and elsewhere the work runs again there, where
/// this answers as the scope does. The ask counts as an answered point ([`answered`]), so that
/// no cache keeps provisional work that rested on it and serves it to other provisional work,
/// which would then not ask it.
pub(crate) fn reads_in_default_mode() -> bool {
    let (default, provisional) = SCOPE.with_borrow_mut(|scope| match scope {
        Some(Record {
            provisional: Some(asks),
            ..
        }) => {
            if !asks.contains(&Ask::DefaultMode) {
                asks.push(Ask::DefaultMode);
            }
            (true, true)
        }
        Some(record) => (record.mode == ReadingMode::Default, false),
        None => (false, false),
    });
    if provisional {
        record_written();
        ANSWERED.set(ANSWERED.get().wrapping_add(1));
    }
    default
}

/// What a cache of evaluations keys on to serve an entry only to work that answers the
/// parameters alike: the innermost scope's mode and whether it stops at them (a run's) or
/// withholds, `None` with no scope open.
///
/// The third member is a fingerprint of the scope's named readings ([`NamedReadings`]), `0` for
/// none: an evaluation at a point they name reads their reading, not the registry's.
pub(crate) fn scope_key() -> Option<(ReadingMode, bool, u64)> {
    SCOPE.with_borrow(|scope| {
        scope
            .as_ref()
            .map(|record| (record.mode, record.answers_open, record.named.fingerprint()))
    })
}

/// Whether the innermost scope answers each point its work meets by a reading or a stop, and
/// withholds none ([`Answer::Withhold`]): a run's scope (`answers_open`), or provisional work
/// ([`provisionally`]), whose asks the enclosing run answers so or runs again where it does not.
/// An outcome at a point that such work kept, its application left unevaluated, is the answer
/// of the reading taken there, which the run records. `false` with no scope open, and in a
/// withholding scope ([`ReadingScope::withholding`]), where such an outcome is a point left
/// undecided.
pub(crate) fn answers_every_point() -> bool {
    SCOPE.with_borrow(|scope| {
        scope
            .as_ref()
            .is_some_and(|record| record.answers_open || record.provisional.is_some())
    })
}

/// Whether the named readings of the innermost run's scope take a reading of `reading`'s
/// parameter other than `reading`: work that would rest on `reading` there does not, and is
/// answered as at any point the run's named readings contradict ([`answer`]).
fn contradicted_by_run(reading: ParameterReading) -> bool {
    enclosing_run_named()
        .reading_of(reading.parameter)
        .is_some_and(|named| named != reading.reading)
}

impl NamedReadings {
    /// A fingerprint of the set for a cache's key ([`scope_key`]): `0` for the empty set, and
    /// a hash of its sorted readings otherwise.
    fn fingerprint(&self) -> u64 {
        use std::hash::{Hash as _, Hasher as _};
        if self.is_empty() {
            return 0;
        }
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        self.0.hash(&mut hasher);
        hasher.finish() | 1
    }
}

/// The registry this build mirrors, as one line per parameter (`name=default`,
/// `name=policy:pick,pick`, `name=undecided`): what a cache or digest of results that rest on
/// the parameters' choices keys on, beside the reading mode.
pub fn registry_text() -> String {
    PARAMETERS
        .iter()
        .map(|parameter| match &parameter.choice {
            Choice::Default(default) => format!("{}={default}\n", parameter.name),
            Choice::Policy { name, picks } => {
                format!("{}={name}:{}\n", parameter.name, picks.join(","))
            }
            Choice::Undecided => format!("{}=undecided\n", parameter.name),
        })
        .collect()
}

/// The SHA-256 of the registry this build mirrors, as 64 lowercase hexadecimal digits: an
/// identity of the parameters' choices a result's readings rest on, for keying stored results
/// beside the reading mode.
///
/// The bytes hashed are exactly the UTF-8 of [`registry_text`]: krust's canonical registry
/// text, compiled into the build from [`PARAMETERS`], one line per parameter in the registry's
/// order, each `name=<default>`, `name=<policy>:<pick>,<pick>...` or `name=undecided` followed
/// by a single `\n`, with no header and nothing after the last line. It is not the bytes of
/// KCore's `kcore/open-points.toml`: [`PARAMETERS`] is generated from that file at build time,
/// so two builds whose registries agree in names and choices give one digest whatever that
/// file's formatting or its other fields.
pub fn registry_sha256() -> String {
    use sha2::{Digest, Sha256};
    use std::fmt::Write as _;
    Sha256::digest(registry_text().as_bytes()).iter().fold(
        String::with_capacity(64),
        |mut hex, byte| {
            let _ = write!(hex, "{byte:02x}");
            hex
        },
    )
}

/// How a piece of work answers a point it meets ([`answer`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Answer {
    /// It takes the readings, which are recorded in the scope and as facts of the path.
    Read,
    /// It takes none and leaves the point undecided: work no run answers with (no scope, or a
    /// [`ReadingScope::withholding`] one).
    Withhold,
    /// It takes none and stops there (the `open(<parameter>)` halt): a strict run, or an undecided parameter
    /// met by a run.
    Open,
}

/// How work answers `point`, where what it decides depends on the parameter `point` names and on
/// the parameters of `readings`, what their choices give there ([`Answer`]). An undecided
/// parameter is never read. In default mode a reading is taken where its choice admits it or
/// it names krust's own pick at a row whose choice gives `rest` ([`Parameter::krust_pick`]).
///
/// Under named readings ([`NamedReadings`]) a reading of a parameter they name is taken exactly
/// where it is theirs (or, where theirs is `rest`, krust's own pick under it in default mode),
/// in either mode; a site that passes another reading of such a parameter computes by a reading
/// the run was not asked for, so the point is never read there: a run stops at it, and work that
/// takes no reading withholds ([`answer_in`]).
pub(crate) fn answer(point: OpenPoint, readings: &[ParameterReading]) -> Answer {
    let decided = decided_at(point, readings, |parameter| {
        SCOPE.with_borrow(|scope| {
            scope
                .as_ref()
                .and_then(|record| record.named.reading_of(parameter))
        })
    });
    answer_decided(point, decided, readings)
}

/// Whether `readings`, passed at `point`, are decided there ([`answer`]), where `named` gives a
/// parameter's named reading, if any: `point`'s parameter is decided or named, and each reading
/// is one its row's choice admits, krust's own pick, or the named one.
fn decided_at(
    point: OpenPoint,
    readings: &[ParameterReading],
    named: impl Fn(&str) -> Option<&'static str>,
) -> bool {
    (point.parameter().choice != Choice::Undecided || named(point.parameter).is_some())
        && readings.iter().all(|reading| {
            Parameter::listed(reading.parameter).is_some_and(|parameter| {
                parameter.choice.admits(reading.reading) || parameter.krust_pick(reading.reading)
            }) || named(reading.parameter) == Some(reading.reading)
        })
}

/// The point a stop at `point` names, where what `point` decides rests on `readings` and a
/// scope of `mode` answering by `named` takes them not all ([`answer_in`]): the point whose
/// reading the scope lacks. Where it takes `point`'s own reading, that is the first of
/// `readings`, in the order the site passes them, that it does not take alone: a strict run
/// granted kk:t145-float-arith-two-formats's `some-value` stops at `NaNf +Float 1.0` at
/// float-arith-nan-operand, the row it was not granted, and granting that row is what lets it
/// go on. Where it takes neither `point`'s own reading nor that of the row `point` is stated
/// under ([`OpenPoint::stated_under`]), passed beside it, it is that row: a strict run stops at
/// `Infinity %Float 3.0` at float-infinity-token-order. Elsewhere, and where it takes each
/// reading alone, it is `point`.
fn halt_point(
    mode: ReadingMode,
    point: OpenPoint,
    readings: &[ParameterReading],
    named: &NamedReadings,
) -> OpenPoint {
    let taken = |reading: &ParameterReading| {
        let alone = std::slice::from_ref(reading);
        let decided = decided_at(OpenPoint::listed(reading), alone, |parameter| {
            named.reading_of(parameter)
        });
        takes_in(mode, decided, alone, named)
    };
    let own_taken = readings
        .iter()
        .filter(|reading| reading.parameter == point.parameter)
        .all(&taken);
    if !own_taken {
        // A point stated only under another row's reading, passed beside it
        // ([`OpenPoint::stated_under`]): a scope that takes neither lacks that row first.
        return point
            .stated_under()
            .and_then(|(premise, _)| {
                readings
                    .iter()
                    .find(|reading| reading.parameter == premise.parameter && !taken(reading))
            })
            .map_or(point, OpenPoint::listed);
    }
    readings
        .iter()
        .find(|reading| !taken(reading))
        .map_or(point, OpenPoint::listed)
}

/// [`halt_point`] in the innermost scope, at `readings` as [`answer_readings_of`] takes them:
/// the point a stop there names. `point` outside a scope, and where a reading is `None` (the
/// point undecided, which no step reads).
pub(crate) fn halt_point_of(
    point: OpenPoint,
    readings: &[(OpenPoint, Option<&'static str>)],
) -> OpenPoint {
    let Some(readings) = readings
        .iter()
        .map(|(of, reading)| reading.map(|reading| ParameterReading::of(*of, reading)))
        .collect::<Option<Vec<_>>>()
    else {
        return point;
    };
    SCOPE.with_borrow(|scope| {
        scope.as_ref().map_or(point, |record| {
            halt_point(record.mode, point, &readings, &record.named)
        })
    })
}

/// One alternative of [`answer_either`], as it was put to the scope: its point, whether its
/// readings are decided there ([`decided_at`]), and the readings.
type Alternative = (OpenPoint, bool, Vec<ParameterReading>);

/// How work answers where what it decides holds under any one of several alternatives, each a
/// point with the readings `readings` passed there ([`answer`]'s), and parts from it only where
/// every point takes another reading than the alternative's: the answer rests on no one of the
/// points alone, but on their set. An end whose open set holds several points is such an
/// answer (an end's `open` list is a set).
///
/// - Under named readings that take an alternative's readings ([`NamedStand::Taken`], every
///   one named), in either mode, the point is read: those alternatives' readings are recorded,
///   and only they, since the answer rests on nothing else.
/// - An alternative whose readings the named readings contradict cannot restore the answer;
///   the others are the alternatives left. Where none is left, the work computed by readings the
///   run was not asked for at every point, and a run stops at the whole set, as [`answer`] does
///   at a contradicted point.
/// - Elsewhere a default-mode scope takes every alternative left whose readings are decided and
///   records them all, as it records every reading it takes.
/// - A strict run stops at the set of the points of the alternatives left, taking no reading of
///   any ([`OpenPoints`]): its answer is open at all of them together. Work that takes no
///   reading withholds.
///
/// `alternatives` is nonempty. The pair of t400's `one-value` and t397's `functional-axiom` at
/// a selected constructor written `functional{}()` asks it ([`either_count_answer`]); t145 with
/// t837 at a two-format NaN takes it up when it lands.
pub(crate) fn answer_either(alternatives: &[(OpenPoint, &[ParameterReading])]) -> Answer {
    answer_either_decided(&either_alternatives(alternatives))
}

/// `alternatives` as [`answer_either`] puts them to the innermost scope: each with whether its
/// readings are decided there ([`decided_at`]).
fn either_alternatives(alternatives: &[(OpenPoint, &[ParameterReading])]) -> Vec<Alternative> {
    alternatives
        .iter()
        .map(|(point, readings)| {
            let decided = decided_at(*point, readings, |parameter| {
                SCOPE.with_borrow(|scope| {
                    scope
                        .as_ref()
                        .and_then(|record| record.named.reading_of(parameter))
                })
            });
            (*point, decided, readings.to_vec())
        })
        .collect()
}

/// The points a stop at [`answer_either`] over `alternatives` names in the innermost scope,
/// asking and recording nothing: the set it is open at there. Where the scope takes an
/// alternative, and outside a scope, no stop is made there, and this is every alternative's
/// point, the set the answer rests on.
pub(crate) fn either_stop_points(alternatives: &[(OpenPoint, &[ParameterReading])]) -> OpenPoints {
    let alternatives = either_alternatives(alternatives);
    let open = SCOPE.with_borrow(|scope| {
        scope
            .as_ref()
            .map(|record| either_in(record.mode, &record.named, &alternatives))
    });
    match open {
        Some(EitherStand::Open(points)) => points,
        _ => OpenPoints::of(alternatives.iter().map(|(point, _, _)| *point))
            .expect("answer_either is given an alternative"),
    }
}

/// What a scope of `mode` answering by the named readings `named` does with the alternatives of
/// [`answer_either`], asking nothing.
#[derive(Clone, Debug, Eq, PartialEq)]
enum EitherStand {
    /// It takes the alternatives of these indices, recording their readings.
    Takes(Vec<usize>),
    /// It takes none: a run stops at these points, and other work withholds them.
    Open(OpenPoints),
}

fn either_in(
    mode: ReadingMode,
    named: &NamedReadings,
    alternatives: &[Alternative],
) -> EitherStand {
    let stands: Vec<NamedStand> = alternatives
        .iter()
        .map(|(_, _, readings)| named_stand(named, mode, readings))
        .collect();
    let by_name: Vec<usize> = (0..alternatives.len())
        .filter(|&index| alternatives[index].1 && stands[index] == NamedStand::Taken { all: true })
        .collect();
    if !by_name.is_empty() {
        return EitherStand::Takes(by_name);
    }
    let left: Vec<usize> = (0..alternatives.len())
        .filter(|&index| stands[index] != NamedStand::Contradicted)
        .collect();
    if mode == ReadingMode::Default {
        let taken: Vec<usize> = left
            .iter()
            .copied()
            .filter(|&index| alternatives[index].1)
            .collect();
        if !taken.is_empty() {
            return EitherStand::Takes(taken);
        }
    }
    let open = if left.is_empty() {
        (0..alternatives.len()).collect()
    } else {
        left
    };
    EitherStand::Open(
        OpenPoints::of(open.into_iter().map(|index| alternatives[index].0))
            .expect("answer_either is given an alternative"),
    )
}

fn answer_either_decided(alternatives: &[Alternative]) -> Answer {
    ANSWERED.set(ANSWERED.get().wrapping_add(1));
    let (answer, taken, provisional) = SCOPE.with_borrow_mut(|scope| match scope {
        Some(record) => {
            let named = record.named.clone();
            let (answer, taken) = match either_in(record.mode, &named, alternatives) {
                EitherStand::Takes(indices) => {
                    let taken: Vec<ParameterReading> = indices
                        .iter()
                        .flat_map(|&index| alternatives[index].2.iter().copied())
                        .collect();
                    record.used.extend(taken.iter().copied());
                    record_written();
                    (Answer::Read, taken)
                }
                EitherStand::Open(points) if record.answers_open => {
                    (stop(record, points), Vec::new())
                }
                EitherStand::Open(_) => (Answer::Withhold, Vec::new()),
            };
            // Provisional work notes the ask, taken or not (`PendingReads::record`).
            let provisional = record.provisional.as_mut().map(|asks| {
                record_written();
                let ask = Ask::Either(alternatives.to_vec());
                if !asks.contains(&ask) {
                    asks.push(ask);
                }
            });
            (answer, taken, provisional.is_some())
        }
        None => (Answer::Withhold, Vec::new(), false),
    });
    if answer == Answer::Read && !provisional {
        for reading in taken {
            crate::path_facts::note(crate::path_facts::PathFact::ParameterReading(reading));
        }
    }
    answer
}

/// How the named readings `named` stand to `readings`, the readings a site passes at a point in
/// a scope of `mode` ([`answer_in`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum NamedStand {
    /// They name none of the readings' parameters.
    Unnamed,
    /// They name some, and take each such reading as passed; `all` where they name every one.
    Taken { all: bool },
    /// They name a parameter whose passed reading is not theirs: the site would compute by a
    /// reading the run was not asked for.
    Contradicted,
}

fn named_stand(
    named: &NamedReadings,
    mode: ReadingMode,
    readings: &[ParameterReading],
) -> NamedStand {
    let mut some = false;
    let mut all = true;
    for reading in readings {
        match named.reading_of(reading.parameter) {
            None => all = false,
            Some(theirs) if theirs == reading.reading => some = true,
            // krust's own value under `rest`, the reading named: taken as a default-mode run
            // takes it under the registry's `rest` ([`chosen_or_picked`]).
            Some(REST)
                if mode == ReadingMode::Default
                    && Parameter::listed(reading.parameter)
                        .is_some_and(|parameter| parameter.krust_pick(reading.reading)) =>
            {
                some = true;
            }
            Some(_) => return NamedStand::Contradicted,
        }
    }
    if some {
        NamedStand::Taken { all }
    } else {
        NamedStand::Unnamed
    }
}

/// How work answers `point` where the choice of its parameter takes the readings `readings`
/// there, each a reading of `point`'s own parameter ([`chosen_reading`]); `None` among them, a
/// reading no choice gives, makes the point undecided there, so that no step reads it.
pub(crate) fn answer_readings(point: OpenPoint, readings: &[Option<&'static str>]) -> Answer {
    let readings: Vec<_> = readings.iter().map(|reading| (point, *reading)).collect();
    answer_readings_of(point, &readings)
}

/// [`answer_readings`] where the readings are of several parameters, each paired with its
/// parameter's point: what `point` decides rests on all of them, and a run records them all, or
/// stops at `point`. `None` among them, a reading no choice gives, makes the point undecided.
pub(crate) fn answer_readings_of(
    point: OpenPoint,
    readings: &[(OpenPoint, Option<&'static str>)],
) -> Answer {
    match readings
        .iter()
        .map(|(of, reading)| reading.map(|reading| ParameterReading::of(*of, reading)))
        .collect::<Option<Vec<_>>>()
    {
        Some(readings) => answer(point, &readings),
        None => answer_decided(point, false, &[]),
    }
}

thread_local! {
    /// How many points work on this thread answered ([`answer`]), in any scope or none.
    static ANSWERED: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

thread_local! {
    /// How many times a run's scope on this thread stopped ([`Answer::Open`]), and the points of
    /// the last stop.
    static STOPPED: std::cell::Cell<(u64, Option<OpenPoints>)> =
        const { std::cell::Cell::new((0, None)) };
}

/// A mark of the stops at open points on this thread so far, and of what the innermost scope
/// had recorded of the stops of its work ([`stops`]): the points of its first stop.
#[must_use = "a mark is read by `stopped_since` or given back by `withdraw_stops`"]
pub(crate) struct StopMark {
    stopped: (u64, Option<OpenPoints>),
    recorded: Option<Option<OpenPoints>>,
}

/// A mark of the stops at open points on this thread so far ([`stopped_since`],
/// [`withdraw_stops`]).
pub(crate) fn stops() -> StopMark {
    StopMark {
        stopped: STOPPED.get(),
        recorded: SCOPE.with_borrow(|scope| scope.as_ref().map(|record| record.opened)),
    }
}

/// The points of the last stop of a run's scope since `mark` ([`stops`]), `None` where it
/// stopped at none: a rewrite attempt whose work stopped at one stops there too, even where the route that
/// met it read the stop as an undecided outcome (a definedness fold, a solver's domain), since
/// what the attempt decided may differ between the parameter's readings, unless its outcome
/// holds in every reading (a refutation, [`withdraw_stops`]).
pub(crate) fn stopped_since(mark: &StopMark) -> Option<OpenPoints> {
    let (count, point) = STOPPED.get();
    (count != mark.stopped.0).then_some(point).flatten()
}

/// Withdraw the stops of the work done since `mark` ([`stops`]), work whose outcome holds in
/// every reading of the points it stopped at, so that the outcome depends on none of them: it
/// is no step at those points. What the innermost scope recorded since the mark is given back
/// (the point it first stopped at), and so is the count an enclosing attempt polls
/// ([`stopped_since`]); a stop before the mark stays. The innermost scope is the one the mark was taken in: scopes are dropped
/// innermost first, and one opened inside the work was dropped before, giving its record to it.
/// The count of answered points ([`answered`]) stays, so that no cache keeps the work's result.
pub(crate) fn withdraw_stops(mark: StopMark) {
    STOPPED.set(mark.stopped);
    if let Some(opened) = mark.recorded {
        SCOPE.with_borrow_mut(|scope| {
            if let Some(record) = scope {
                record.opened = opened;
            }
        });
    }
}

/// Run `work`, a phase of a run outside its rule attempts (the decision of its start's facts or
/// definedness), and poll the stops it recorded: its value, with the last point the run's scope
/// stopped at during it, which the caller raises at the phase as an `open(<parameter>)` halt,
/// so that no end is stated from work whose outcome may differ between the readings. A stop
/// is recorded where the work read it as an undecided outcome and raised nothing (a definedness
/// fold, a solver's domain, an apartness not taken), so the work went on; unpolled it is lost.
///
/// Where `refutes` says the value is a refutation, the stops are withdrawn and `None` is given:
/// each such route reads the stop as no information about the point, so a refutation reached
/// all the same rests on the rest of the work and holds in every reading, as a rule attempt's
/// does (`rewrite::apply::apply_rule_reporting`).
pub(crate) fn polled<T>(
    work: impl FnOnce() -> T,
    refutes: impl FnOnce(&T) -> bool,
) -> (T, Option<OpenPoints>) {
    let mark = stops();
    let value = work();
    if refutes(&value) {
        withdraw_stops(mark);
        return (value, None);
    }
    let point = stopped_since(&mark);
    (value, point)
}

/// Run `work`, which only describes a path other work has already refuted (the obligation a
/// `Trivial` leaf names, the conditions of its instances), and withdraw the stops it recorded.
///
/// The refutation was decided before `work` began, by a phase that polled its own stops (each
/// raised there, or withdrawn because the refutation holds in every reading), so it rests on
/// nothing `work` meets: only stops recorded since this mark are withdrawn, and one the deciding
/// phase left stands. Inside `work` a stop takes no reading and is read as no information about
/// the point (a fold left as written, a condition left undecided), so what it describes still
/// holds in every reading, only less precisely: no step and no end depends on the point there.
/// A caller must therefore run here only work whose value decides nothing the run goes on from
/// (a8's ruling of 2026-12-01: a stop met only while describing an obligation on a refuted path
/// is withdrawn, unless the refutation rests on the point).
pub(crate) fn describing<T>(work: impl FnOnce() -> T) -> T {
    let mark = stops();
    let value = work();
    withdraw_stops(mark);
    value
}

/// The number of points work on this thread answered so far: a cache of evaluations compares
/// it before and after a piece of work and keeps none whose work answered a point, since a
/// replay would neither take its readings in the serving scope nor stop where that scope stops
/// (`simplify`'s condition memo, its normal forms, `deferred`'s hook values).
pub(crate) fn answered() -> u64 {
    ANSWERED.get()
}

thread_local! {
    /// How many times work on this thread wrote what a scope records of its answers
    /// ([`AnswerMark`]): a reading taken into a scope's record, a stop recorded in it, an ask of
    /// provisional work noted in it, or an inner scope's readings and stops handed to it.
    static RECORD_WRITES: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// Note that work wrote what the innermost scope records of its answers ([`RECORD_WRITES`]).
fn record_written() {
    RECORD_WRITES.set(RECORD_WRITES.get().wrapping_add(1));
}

/// A mark of what answers on this thread have left so far ([`answer_mark`]), to tell whether the
/// answers of a piece of work after it changed nothing but counters ([`Self::counts_since`]).
///
/// An answer leaves two kinds of trace. One is what a scope records ([`Record`]): the readings
/// it took, the point it stopped at, the asks of provisional work; a caller reads those as the
/// readings and stops of its work. The other is counters of this thread, which no answer
/// reads: the count of answered points ([`answered`]), which a cache compares to keep no work
/// that answered one; the counts of answers resting on a reading of the load ([`RESTED`],
/// [`FUNCTIONAL_RESTED`]), which the load's discharge of a rule compares ([`RestedMark`]); and
/// the count and latest point of [`constructor_one_value_answer`]'s unread answers, which a
/// hook's evaluation compares ([`constructor_unread_since`]); and the counts of
/// [`constructors_unless_equated_states_nothing`]'s answers, read ([`default_silent_since`]) or
/// not ([`attribute_unread_since`]).
pub(crate) struct AnswerMark {
    answered: u64,
    rested: (u64, u64),
    functional: u64,
    constructor_unread: u64,
    attribute_unread: u64,
    default_silent: u64,
    writes: u64,
}

/// Every counter an answer on this thread moves, read at once: the answered points
/// ([`answered`]), the writes to a scope's record ([`RECORD_WRITES`]), the answers resting on a
/// reading of the load ([`RESTED`], [`FUNCTIONAL_RESTED`]), the unread and silent answers
/// ([`CONSTRUCTOR_UNREAD`], [`ATTRIBUTE_UNREAD`], [`DEFAULT_SILENT`]), and the stops of a run's
/// scope, noted and recorded ([`STOPPED`], [`STOPS_RECORDED`]). Work that left them all as they
/// were answered nothing; the definedness walk's cache of a collection's key pairs compares them
/// to tell that the asks it records are the only answers its work gave
/// (`definedness::pair_cache`).
pub(crate) fn answer_counters() -> [u64; 10] {
    let (rested, rested_answered) = RESTED.get();
    [
        ANSWERED.get(),
        RECORD_WRITES.get(),
        rested,
        rested_answered,
        FUNCTIONAL_RESTED.get(),
        CONSTRUCTOR_UNREAD.get().0,
        ATTRIBUTE_UNREAD.get(),
        DEFAULT_SILENT.get(),
        STOPPED.get().0,
        STOPS_RECORDED.get(),
    ]
}

/// A mark of what answers on this thread have left so far ([`AnswerMark`]).
pub(crate) fn answer_mark() -> AnswerMark {
    AnswerMark {
        answered: ANSWERED.get(),
        rested: RESTED.get(),
        functional: FUNCTIONAL_RESTED.get(),
        constructor_unread: CONSTRUCTOR_UNREAD.get().0,
        attribute_unread: ATTRIBUTE_UNREAD.get(),
        default_silent: DEFAULT_SILENT.get(),
        writes: RECORD_WRITES.get(),
    }
}

impl AnswerMark {
    /// What the answers since the mark added to the counters ([`AnswerMark`]), where none of
    /// them wrote a scope's record; `None` where one did.
    pub(crate) fn counts_since(&self) -> Option<AnswerCounts> {
        (RECORD_WRITES.get() == self.writes).then(|| self.counts())
    }

    /// What the answers since the mark added to the counters ([`AnswerMark`]), whatever else
    /// they wrote: the part of their trace a [`RecordCapture`] does not hold.
    pub(crate) fn counts(&self) -> AnswerCounts {
        let (rested, rested_answered) = RESTED.get();
        let (unread, unread_point) = CONSTRUCTOR_UNREAD.get();
        let unread = unread.wrapping_sub(self.constructor_unread);
        AnswerCounts {
            answered: ANSWERED.get().wrapping_sub(self.answered),
            rested: (
                rested.wrapping_sub(self.rested.0),
                rested_answered.wrapping_sub(self.rested.1),
            ),
            functional: FUNCTIONAL_RESTED.get().wrapping_sub(self.functional),
            constructor_unread: (unread != 0).then_some((unread, unread_point)),
            attribute_unread: ATTRIBUTE_UNREAD.get().wrapping_sub(self.attribute_unread),
            default_silent: DEFAULT_SILENT.get().wrapping_sub(self.default_silent),
        }
    }
}

thread_local! {
    /// How many times work on this thread recorded a stop in a scope's record ([`stop`], or an
    /// inner scope handing its stop to its parent). Unlike [`STOPPED`], a withdrawal
    /// ([`withdraw_stops`]) does not move it back ([`RecordCapture`]).
    static STOPS_RECORDED: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// Note that work recorded a stop in a scope's record ([`STOPS_RECORDED`]).
fn stop_recorded() {
    STOPS_RECORDED.set(STOPS_RECORDED.get().wrapping_add(1));
}

/// What a piece of work writes of its answers into the record of the scope it runs in, read by
/// setting aside what the record held ([`capture_record`]).
///
/// The work's writes into that record are of three kinds: a reading inserted into its readings
/// (`used`, a set), an ask pushed onto a provisional scope's asks where no equal ask is there,
/// and a stop (`opened`, kept where an earlier stop is there). While the work runs, the record's
/// readings and asks start empty, so that what is there when it ends is exactly what the work
/// inserted and pushed, each once in the order first met, however much of it the record already
/// held; then the record gets back what it held, with those added as the work added them (a set
/// union, and a push of each ask not already there, in order), which is the record the work
/// would have left had nothing been set aside. That is sound because no answer reads the
/// record's readings or asks beyond those two writes' own dedupe: `used` is read only by the
/// scope's owner ([`ReadingScope::readings`], and the scopes [`read_apart`] and
/// [`read_for_prelude`] open for themselves), and the asks only by [`provisionally`], of the
/// scope it opened. Stops are not set aside: a capture over work that recorded one, even one
/// withdrawn after, gives nothing.
#[must_use]
pub(crate) struct RecordCapture {
    /// What the innermost scope's record held, set aside: its readings and, in a provisional
    /// scope, its asks; `None` with no scope open.
    held: Option<(BTreeSet<ParameterReading>, Option<Vec<Ask>>)>,
    opened: Option<OpenPoints>,
    stops: u64,
}

/// Start capturing what work writes into the innermost scope's record ([`RecordCapture`]).
pub(crate) fn capture_record() -> RecordCapture {
    let (held, opened) = SCOPE.with_borrow_mut(|scope| match scope {
        Some(record) => (
            Some((
                std::mem::take(&mut record.used),
                record.provisional.as_mut().map(std::mem::take),
            )),
            record.opened,
        ),
        None => (None, None),
    });
    RecordCapture {
        held,
        opened,
        stops: STOPS_RECORDED.get(),
    }
}

impl RecordCapture {
    /// What the work since the capture wrote into the record, which gets back what it held with
    /// that added; `None` where the work recorded a stop, in any scope.
    pub(crate) fn finish(mut self) -> Option<RecordWrites> {
        let opened = SCOPE.with_borrow(|scope| scope.as_ref().and_then(|record| record.opened));
        let stopped = STOPS_RECORDED.get() != self.stops || opened != self.opened;
        let writes = self.restore();
        (!stopped).then_some(writes)
    }

    fn restore(&mut self) -> RecordWrites {
        let Some((used, asks)) = self.held.take() else {
            return RecordWrites::default();
        };
        SCOPE.with_borrow_mut(|scope| {
            let Some(record) = scope else {
                return RecordWrites::default();
            };
            let readings = std::mem::replace(&mut record.used, used);
            record.used.extend(readings.iter().copied());
            let asks = match (record.provisional.as_mut(), asks) {
                (Some(noted), Some(held)) => {
                    let asked = std::mem::replace(noted, held);
                    for ask in &asked {
                        if !noted.contains(ask) {
                            noted.push(ask.clone());
                        }
                    }
                    asked
                }
                _ => Vec::new(),
            };
            RecordWrites {
                readings: readings.into_iter().collect(),
                asks,
            }
        })
    }
}

impl Drop for RecordCapture {
    fn drop(&mut self) {
        self.restore();
    }
}

/// What work wrote into the record of the scope it ran in, stops aside ([`RecordCapture`]): the
/// readings it inserted, sorted, and the asks it pushed, in order, each once.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct RecordWrites {
    readings: Vec<ParameterReading>,
    asks: Vec<Ask>,
}

impl RecordWrites {
    /// Whether the work noted an ask of provisional work.
    pub(crate) fn asked(&self) -> bool {
        !self.asks.is_empty()
    }

    /// Whether the work took a reading into the record.
    pub(crate) fn read(&self) -> bool {
        !self.readings.is_empty()
    }

    /// Write them again into the innermost scope's record, as the work wrote them: each reading
    /// inserted, each ask pushed where no equal one is there.
    pub(crate) fn replay(&self) {
        if !self.read() && !self.asked() {
            return;
        }
        SCOPE.with_borrow_mut(|scope| {
            let Some(record) = scope else {
                return;
            };
            record.used.extend(self.readings.iter().copied());
            match record.provisional.as_mut() {
                Some(noted) => {
                    for ask in &self.asks {
                        if !noted.contains(ask) {
                            noted.push(ask.clone());
                        }
                    }
                }
                None => debug_assert!(
                    self.asks.is_empty(),
                    "asks replayed outside provisional work"
                ),
            }
        });
        record_written();
    }
}

/// What answers added to the counters of this thread, and nothing else ([`AnswerMark`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct AnswerCounts {
    answered: u64,
    rested: (u64, u64),
    functional: u64,
    /// How many unread answers of [`constructor_one_value_answer`], and the point of the latest.
    constructor_unread: Option<(u64, Option<OpenPoints>)>,
    attribute_unread: u64,
    default_silent: u64,
}

impl AnswerCounts {
    /// Add the counts again, as answers equal to the counted ones would: each counter moves by
    /// its count, and the latest unread point is the counted answers' latest where there was one.
    pub(crate) fn replay(self) {
        ANSWERED.set(ANSWERED.get().wrapping_add(self.answered));
        let (rested, answered) = RESTED.get();
        RESTED.set((
            rested.wrapping_add(self.rested.0),
            answered.wrapping_add(self.rested.1),
        ));
        FUNCTIONAL_RESTED.set(FUNCTIONAL_RESTED.get().wrapping_add(self.functional));
        if let Some((count, point)) = self.constructor_unread {
            CONSTRUCTOR_UNREAD.set((CONSTRUCTOR_UNREAD.get().0.wrapping_add(count), point));
        }
        ATTRIBUTE_UNREAD.set(ATTRIBUTE_UNREAD.get().wrapping_add(self.attribute_unread));
        DEFAULT_SILENT.set(DEFAULT_SILENT.get().wrapping_add(self.default_silent));
    }
}

/// Everything of this thread an answer reads besides its point and readings ([`answer`],
/// [`rests_on_load_reading`], [`rests_on_functional_axiom`], [`answers_by_load_reading_apart`],
/// [`reads_in_default_mode`]), and what an admission of a request's literals reads
/// ([`request_literals_read`]): two pieces of work at an equal answer scope that ask the same
/// points give the same answers, which change the same counters and write the same records.
/// A cache that serves work whose answers changed only counters ([`AnswerMark::counts_since`])
/// keys on it.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) struct AnswerScope {
    /// The innermost scope's, `None` with no scope open.
    scope: Option<ScopeAnswers>,
    /// Whether a [`marking_functional_axiom`] call encloses the work.
    marking_functional: bool,
}

/// What an answer reads of the innermost scope ([`AnswerScope`]).
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct ScopeAnswers {
    mode: ReadingMode,
    /// Whether it stops at a point (a run's own scope).
    answers_open: bool,
    /// The innermost run's mode.
    run: Option<ReadingMode>,
    /// The fingerprints of its own and its run's named readings ([`NamedReadings::fingerprint`]).
    named: u64,
    run_named: u64,
    provisional: bool,
    request_literals_read: bool,
}

/// The answer scope of work here now ([`AnswerScope`]).
pub(crate) fn answer_scope() -> AnswerScope {
    AnswerScope {
        scope: SCOPE.with_borrow(|scope| {
            scope.as_ref().map(|record| ScopeAnswers {
                mode: record.mode,
                answers_open: record.answers_open,
                run: record.run,
                named: record.named.fingerprint(),
                run_named: record.run_named.fingerprint(),
                provisional: record.provisional.is_some(),
                request_literals_read: record.request_literals_read,
            })
        }),
        marking_functional: MARKING_FUNCTIONAL.get() > 0,
    }
}

/// Whether a symbolic decider of `point` takes `readings` there ([`answer_readings`]): a
/// reading of the point stated as a condition or a value over terms that are not all values (a
/// domain of a partial application, an SMT translation of it). In a default-mode scope it does,
/// and the scope records them. Anywhere else it takes none and leaves the point undecided
/// without stopping: the decider's weaker statement, which does not decide the point, holds in
/// every reading, so no step depends on the parameter there. A decider whose statement is the
/// registry's choice itself (k-rust's own ceil equations of `^Int` and `^%Int`, `builtin::ceil_equation_may_state`), asks
/// here, as does one that computes its statement from [`chosen_reading`].
pub(crate) fn decides_symbolically(point: OpenPoint, readings: &[Option<&'static str>]) -> bool {
    let named = !readings.is_empty()
        && readings
            .iter()
            .all(|reading| reading.is_some() && named_reading(point) == *reading);
    if named || reads_in_default_mode() {
        answer_readings(point, readings) == Answer::Read
    } else {
        ANSWERED.set(ANSWERED.get().wrapping_add(1));
        false
    }
}

/// Note that work met a point whose answer there holds in every reading of its parameter, so it
/// neither takes a reading nor stops: an evaluation that reads only an application's
/// definedness where every reading the instance admits gives it a value
/// (`builtin`'s `definedness_holds_in_every_reading`: [`some_reading_gives_no_value`] is false,
/// or the symbol is declared `total`), or a symbolic decider's weaker statement that holds in
/// every reading (`definedness`'s `repeat_reading_stated` under `dedup`). It still
/// counts as an answered point ([`answered`]), so that no cache keeps the work's result and
/// serves it to work that reads the value, which must take a reading or stop there.
pub(crate) fn holds_in_every_reading() {
    ANSWERED.set(ANSWERED.get().wrapping_add(1));
}

/// The points of an application at which every reading of the parameter's entry gives the
/// application a value, as each reading's statement says ([`some_reading_gives_no_value`]).
/// Each entry cites the readings of its point in the catalogue
/// (`krs/semantics/kore/texts/<entry>/entry.toml`) and the sentence that makes each valued.
///
/// The list is kept by hand. Its replacement is the catalogue's closed `value` field on each
/// reading at a hook's point (node READVALUE), one of `some`, `none`, `some-or-none`,
/// `not-a-value` and `nomodel` (`krs/semantics/kore/SCHEMA.md`, section 2.4: under the reading
/// the text has no model), stating the reading's own claim (a written `total` is not folded in).
/// A mirror test will then check this list against that field for each krust [`OpenPoint`]: a
/// point belongs here exactly where none of its parameter's readings is `none`, `some-or-none`
/// or `nomodel`; a parameter whose readings are all `not-a-value` is outside the rule. A
/// `nomodel` reading does not count as valued (owner ruling, relayed by a8 2026-11-29): the list
/// exists so that where every reading agrees the application has a value, a run need record
/// nothing, and under a `nomodel` reading the end is `nomodel`, not a value, so the readings do
/// not agree on the end. Vacuous truth in an empty class of models does not make the reading
/// valued, since what the readings are compared by is the end. A point with a `nomodel` reading
/// is recorded like any point whose readings part.
const VALUED_IN_EVERY_READING: &[OpenPoint] = &[
    // t451-collection-member-order/entry.toml: `value-order` (:60-62) gives the least member
    // and the increasing listing; `least-first` and `greatest-first` (:66-68, :72-74) name a
    // member or an order and leave the rest "as rest leaves them" (`values-per-key` and
    // `values-once` are struck: domains.md fixes one entry per key in keys_list and values);
    // `rest`: "in each
    // interpretation choice of a collection with two or more members is one of its members,
    // the same at every occurrence; Set2List, keys_list and values list in an order the
    // interpretation gives". A collection of two or more items has a member and a listing in
    // every reading; they differ only in which.
    OpenPoint::COLLECTION_MEMBER_ORDER,
    // t143-float-special-operands/entry.toml, point abs-zero: `abs-positive-zero` (:121-124)
    // gives "the positive zero of the operand's format", `keeps-zero` (:128-131) "each zero
    // itself", and `rest` (:114-117, points abs-zero among them): "in each interpretation each
    // such point takes some value, or for /Float none" (no point of absFloat is /Float's).
    OpenPoint::FLOAT_ABS_ZERO,
    // t143-float-special-operands/entry.toml, point neg-zero: `neg-flip-zero` (:149-152) gives
    // "the zero of the other sign", `neg-keeps-zero` (:156-159) "the zero itself", and `rest`
    // (:114-117, points neg-zero among them): "in each interpretation each such point takes
    // some value, or for /Float none".
    OpenPoint::FLOAT_NEG_ZERO,
    // t290-float-literal-neg-zero/entry.toml: `written-sign` names the zero of the written sign,
    // and `rest` says each zero literal names "one of the two zeros of its format", a value
    // under every choice (both readings' `value` is `some`).
    OpenPoint::FLOAT_ZERO_LITERAL_SIGN,
    // t143-float-special-operands/entry.toml, points abs-infinity, abs-nan, neg-infinity,
    // neg-nan: `abs-infinity` (:141-147) "one value at each infinity", `abs-nan` (:149-155) "a NaN
    // of binary64 [or] binary32", `neg-infinity` (:173-179) "one value at each infinity",
    // `neg-nan` (:181-187) "a NaN of binary64 [or] binary32", each `value` "some", and `rest`
    // (:117-123), whose `value` is "some" at each of these points.
    OpenPoint::FLOAT_ABS_INFINITY,
    OpenPoint::FLOAT_ABS_NAN,
    OpenPoint::FLOAT_NEG_INFINITY,
    OpenPoint::FLOAT_NEG_NAN,
    // t143-float-special-operands/entry.toml, points floor-infinity and zero-result-sign:
    // `signed-limits` (:101-107) "one value, an infinity or a positive zero",
    // `nan-and-negative-zero` (:109-115) "one value, NaN or a negative zero", and `rest`
    // (:117-123), whose `value` is "some" at both points (at zero-divisor it is "some-or-none",
    // so that point is not here).
    OpenPoint::FLOAT_FLOOR_INFINITY,
    OpenPoint::FLOAT_ZERO_RESULT_SIGN,
    // t445-bytes2int-empty/entry.toml: `zero` (:69-71) "an array of no byte represents 0", and
    // `rest` (:75-77): "Bytes2Int is total, so in each interpretation Bytes2Int(.Bytes, E, S)
    // is some integer".
    OpenPoint::BYTES_TO_INT_EMPTY,
    // t466-string-int-conversions-off-syntax/entry.toml, point base2string-letter-case:
    // `lowercase` and `uppercase` each name the letters' case, and both readings' `value` is
    // `some`; the radix and the integer are in range at every instance.
    OpenPoint::BASE2STRING_LETTER_CASE,
    // t181-pad-at-least/entry.toml: `fewest` (:36-41) gives the padding of max(length, the
    // input's length) bytes, `at-least` (:43-48) "any padding that reaches at least the
    // length", and `rest` (:50-55) "some length of at least length"; each reading's `value` is
    // `some`. The point lies inside the stated domain (`0 <= LEN`, `0 <= VAL < 256`), where every
    // reading gives a padding.
    OpenPoint::BYTES_PAD_ADDED_LENGTH,
    // t809-float-rem-special-operands/entry.toml, point zero-result-sign: `positive-zero`
    // (:65-71) and `dividend-sign` (:73-79), the point's only readings, each name a zero, and
    // each one's `value` is `{ zero-result-sign = "some" }`.
    OpenPoint::FLOAT_REM_ZERO_RESULT_SIGN,
    // Not float-exp-sin-cos-atan-rounding: its `unnamed` takes its one value from a declaration
    // that is `total` (t725-float-exp-sin-cos-atan/entry.toml, (6)), so at a symbol declared a
    // function alone that reading names none; a `total` declaration is read where it is met
    // (`builtin::definedness_holds_in_every_reading`).
];

/// Whether some reading of `point`'s entry leaves the application at the point with no value:
/// a reading that states none (`no-value`, `letter` at kk:t448-replaceat-empty-off-range,
/// `empty-no-value`, `hook-carries`), or a `rest` under which an interpretation may give none
/// ("some value or none"). This decides whether work that reads only the application's
/// definedness (an operand a decided `#if` discards) depends on the parameter: application is
/// pointwise, so an argument that denotes nothing makes every strict application over it
/// denote nothing, and the result's definedness rests on whether the operand has a value at
/// all, which differs between the readings exactly where one of them gives none. True at every
/// point but those of [`VALUED_IN_EVERY_READING`], so that a point not examined is read as one
/// whose definedness the parameter decides: it records a reading (or stops) rather than
/// conclude silently.
pub(crate) fn some_reading_gives_no_value(point: OpenPoint) -> bool {
    !VALUED_IN_EVERY_READING.contains(&point)
}

fn answer_decided(point: OpenPoint, decided: bool, readings: &[ParameterReading]) -> Answer {
    ANSWERED.set(ANSWERED.get().wrapping_add(1));
    let (answer, provisional) = SCOPE.with_borrow_mut(|scope| match scope {
        Some(record) => {
            let (mode, answers_open) = (record.mode, record.answers_open);
            let named = record.named.clone();
            let answer = answer_in(record, mode, answers_open, point, decided, readings, &named);
            // Provisional work notes the ask, taken or not, for the enclosing scope to answer
            // once the caller has its answer (`PendingReads::record`).
            let provisional = record.provisional.as_mut().map(|asks| {
                record_written();
                let noted = asks.iter().any(|ask| {
                    matches!(ask, Ask::Point { point: noted, decided: was, readings: read }
                        if *noted == point && *was == decided && read.as_slice() == readings)
                });
                if !noted {
                    asks.push(Ask::Point {
                        point,
                        decided,
                        readings: readings.to_vec(),
                    });
                }
            });
            (answer, provisional.is_some())
        }
        None => (Answer::Withhold, false),
    });
    if answer == Answer::Read && !provisional {
        for reading in readings {
            crate::path_facts::note(crate::path_facts::PathFact::ParameterReading(*reading));
        }
    }
    answer
}

/// How work recorded in `record` answers `point` as a scope of `mode` that stops at a point
/// (`answers_open`) or withholds it would ([`answer_decided`]): `record`'s own mode, or, for a
/// withholding scope inside a run, the run's ([`rests_on_load_reading`]). It reads the point
/// where [`takes_in`] says so, recording the readings in `record`; elsewhere it stops there or
/// withholds it.
fn answer_in(
    record: &mut Record,
    mode: ReadingMode,
    answers_open: bool,
    point: OpenPoint,
    decided: bool,
    readings: &[ParameterReading],
    named: &NamedReadings,
) -> Answer {
    if takes_in(mode, decided, readings, named) {
        record.used.extend(readings.iter().copied());
        record_written();
        Answer::Read
    } else if answers_open {
        stop(record, halt_point(mode, point, readings, named).into())
    } else {
        Answer::Withhold
    }
}

/// Whether a scope of `mode` answering by the named readings `named` takes `readings`, passed
/// at a point where they are `decided` ([`answer`]), asking nothing.
///
/// `named` are the named readings the scope answers by (the scope's own, or the run's where it
/// answers as the run does): where they take every reading passed, the point is read in either
/// mode; where they contradict one ([`NamedStand::Contradicted`]), it is never read. Elsewhere a
/// default-mode scope takes decided readings, and a strict one none.
fn takes_in(
    mode: ReadingMode,
    decided: bool,
    readings: &[ParameterReading],
    named: &NamedReadings,
) -> bool {
    match named_stand(named, mode, readings) {
        NamedStand::Contradicted => false,
        NamedStand::Taken { all: true } if decided => true,
        NamedStand::Taken { .. } | NamedStand::Unnamed => mode == ReadingMode::Default && decided,
    }
}

/// A stop of the work in `record` at `points`, taking no reading of any ([`Answer::Open`]).
fn stop(record: &mut Record, points: OpenPoints) -> Answer {
    record_written();
    stop_recorded();
    record.opened = record.opened.or(Some(points));
    STOPPED.set((STOPPED.get().0.wrapping_add(1), Some(points)));
    Answer::Open
}

/// Whether work may separate an application of a production of an overload family of
/// constructor productions from a term of another root, where `meet_closed` says whether every
/// family the two roots belong to is closed under meets ([`OpenPoint::OVERLOAD_UNCOVERED_ARGUMENTS`]).
///
/// Every such separation is `overload-equal`'s distinctness at the arguments the term reduces to
/// through the overload equations, which no more specific production covers: the equations
/// themselves equate the productions at covered arguments in every reading, so a match they give
/// asks nothing here. Where the policy picks `overload-equal` (a meet-closed family) a
/// default-mode run separates the two and records the reading. Where it picks
/// `overload-equal-covered-only`, which states nothing of the terms there, nothing is
/// separated and the work names the point: a run stops there (`open(<parameter>)`), as a strict
/// run does under either pick, and work that takes no reading withholds.
///
/// Written overload steps never make a separation reading-free: a written overload sentence is
/// an equation, and equations state no apartness (a one-element model satisfies every equation
/// and separates nothing). They change only which terms are compared (a lift is an instance of
/// the sentence, k-rust-a8's ruling Q48 (b)); whether the compared terms are apart is still
/// `overload-equal`'s distinctness, asked here whatever the steps, unless a written sentence
/// states them apart, which work decides before it reaches this row (k-rust-a8's ruling Q57 of
/// 2026-12-04, amending Q48 (a)), or the lifts are applications of one production a written
/// sentence states one way at an argument pair that is apart, which the matcher also decides
/// before this row (`Matcher::written_lifts_apart`, k-rust-a8's rulings Q-O2 and Q-O3 of
/// 2026-12-04). The pair can be apart by a settled kk:t401-inj-ctor-distinct (1) or (2), by a
/// written no-confusion sentence, or by kk:t396 for two free constructors outside every family;
/// only that last case records t396's reading, and only where its readings part. Nor does kk:t396-ctor-attribute-alone separate them in every
/// reading: it is itself a reading, and it speaks of `constructor{}()` heads, not of a family's
/// non-constructor members. The one comparison that asks nothing is a decomposition of two
/// applications of one production a written sentence states one way (form F3,
/// [`OverloadSteps::written_decomposition`]): that sentence holds in every model, whatever else
/// the theory equates. Written overload steps alone never give it: an equation states no
/// injectivity, so a decomposition without the written sentence rests on `overload-equal`'s
/// injectivity at uncovered arguments and is asked here (k-rust-a8's ruling of 2026-12-04,
/// OVLCLEAN-3, replacing the half of Q48 (a) that let written steps decide).
///
/// Every reading presumes the family is clean ([`OverloadSteps::clean`]): that the overload
/// equations alone relate its terms. Where another sentence of the theory can equate a member's
/// term with another term (`p(Y) = g(inj(key()))`, `g(Y) = c()`), `overload-equal`'s
/// distinctness may contradict that sentence (the text then has no model under it, and a
/// separation would answer a value no model gives), and its injectivity too (`g(inj(key()))` is
/// `g(inj(one()))` through `p(one())`). So work through an unclean family separates and
/// decomposes nothing by the row, in either mode, under any reading, named or not: the point is
/// asked with no reading (k-rust-a8's criterion of 2026-12-04, OVLCLEAN).
pub(crate) fn separates_overload_family(steps: OverloadSteps) -> bool {
    let point = OpenPoint::OVERLOAD_UNCOVERED_ARGUMENTS;
    if steps.written_decomposition {
        return true;
    }
    if !steps.clean {
        let _ = answer_readings(point, &[None]);
        return false;
    }
    let reading = chosen_reading(point, steps.meet_closed);
    if reading == Some(OVERLOAD_EQUAL) {
        // The clean verdict is used here, and where it rests on readings of kk:t400 (a
        // premise exempt beside a right side whose one value is that reading's,
        // `SymbolAttributes::overload_family_clean_rests`), those are asked too, after the row:
        // a default-mode run records them, a strict one stops at their point (a8's ruling (ii)
        // of 2026-12-05, OVLTOP-4d).
        return answer_readings(point, &[reading]) == Answer::Read
            && written_successor_count_read(steps.clean_rests);
    }
    let _ = answer_readings(point, &[None]);
    false
}

/// Where some of `terms` is an application, directly or under one injection, of a production
/// of an overload family that kk:t407-overload-uncovered rules (constructor productions only,
/// [`crate::definition::FamilyClosure`], carried by the symbol as
/// `SymbolAttributes::overload_family`), whether every such family is closed under meets;
/// `None` where none is. Structural: it reads the two roots alone, so every site that separates
/// or decomposes two terms by their roots asks the one question.
///
/// With the closure, whether the work is a decomposition a written sentence decides
/// ([`OverloadSteps::written_decomposition`]). Where two or more ruled roots are all one
/// production, the work decomposes two of its applications, which rests on the production's
/// injectivity. A written sentence stating it one way (form F3,
/// [`crate::term::StatedSymbolFacts::one_way`]) gives that in every model, and the decomposition
/// asks nothing. Written overload steps do not: they are equations, and an equation states no
/// injectivity (a model sending every argument of the production to one element satisfies every
/// equation the family writes, where its other terms are that element too), so a decomposition
/// without the written sentence rests on kk:t407-overload-uncovered's injectivity at uncovered
/// arguments and asks the row (k-rust-a8's ruling of 2026-12-04, OVLCLEAN-3, replacing the half
/// of Q48 (a) that let written steps decide). Elsewhere (one term, or roots of different
/// productions) the work separates a production's terms from another root's, which is
/// apartness: no written step gives it, so it is never a written decomposition (k-rust-a8's
/// rulings Q48 (a), Q57 of 2026-12-04).
pub(crate) fn ruled_overload_family(terms: &[&crate::term::Term]) -> Option<OverloadSteps> {
    use crate::term::TermKind;
    let mut ruled: Option<(OverloadSteps, &crate::term::Symbol)> = None;
    let mut one_production = true;
    let mut stated_one_way = true;
    for term in terms {
        let application = match term.kind() {
            TermKind::Injection { term, .. } => term,
            _ => *term,
        };
        let TermKind::Application { symbol, .. } = application.kind() else {
            one_production = false;
            continue;
        };
        let Some(steps) = OverloadSteps::of_member(symbol) else {
            one_production = false;
            continue;
        };
        ruled = Some(match ruled {
            Some((earlier, first)) => {
                one_production &= first.name == symbol.name;
                (earlier & steps, first)
            }
            None => (steps, symbol),
        });
        stated_one_way &= symbol.attributes.stated_facts().one_way();
    }
    let (mut steps, _) = ruled?;
    steps.written_decomposition = one_production && terms.len() > 1 && stated_one_way;
    Some(steps)
}

/// What work through the productions of ruled overload families crosses
/// ([`ruled_overload_family`]), which [`separates_overload_family`] asks about.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct OverloadSteps {
    /// Whether every family crossed is closed under meets
    /// ([`crate::definition::FamilyClosure::MeetClosed`]).
    pub(crate) meet_closed: bool,
    /// Whether the work is a decomposition of applications of one production a written sentence
    /// states one way (form F3), or a comparison the written equations alone reduce to one that
    /// asked every reading it rests on, its decompositions' included: then it asks nothing of
    /// the row. Never for a separation (k-rust-a8's ruling Q57 of 2026-12-04).
    pub(crate) written_decomposition: bool,
    /// Whether every family crossed is clean (`SymbolAttributes::overload_family_clean`): the
    /// overload equations alone relate its terms. Where one is not, [`separates_overload_family`]
    /// separates and decomposes nothing, whatever the other fields say.
    pub(crate) clean: bool,
    /// The readings of kk:t400 the clean families' verdicts rest on
    /// (`SymbolAttributes::overload_family_clean_rests`), asked where the verdict is used.
    pub(crate) clean_rests: crate::term::WrittenSelectedCount,
}

impl OverloadSteps {
    /// A comparison through steps some of which only the attribute names, in a clean family
    /// closed under meets: what [`crate::term::ValueReadings::overload_equal`] marks, which
    /// only applications of clean families set (`term::head::ArgumentRoots::Overloaded`).
    pub(crate) const UNWRITTEN_MEET_CLOSED: Self = Self {
        meet_closed: true,
        written_decomposition: false,
        clean: true,
        clean_rests: crate::term::WrittenSelectedCount {
            functional_axiom: false,
            one_value: false,
            either_at_functional_axiom: false,
            either_at_one_value: false,
        },
    };

    /// The steps through the family of `symbol`, as a production of an overload family that
    /// kk:t407-overload-uncovered rules (constructor productions only,
    /// [`crate::definition::FamilyClosure`]); `None` where it is a production of no family, or
    /// of one the row does not rule. Not a written decomposition: [`ruled_overload_family`]
    /// decides that of the work as a whole. The one reading of a member's family that every
    /// separation or decomposition of its applications asks [`separates_overload_family`] with.
    pub(crate) fn of_member(symbol: &crate::term::Symbol) -> Option<Self> {
        use crate::definition::FamilyClosure;
        let meet_closed = match symbol.attributes.overload_family? {
            FamilyClosure::MeetClosed => true,
            FamilyClosure::NotMeetClosed => false,
            FamilyClosure::Unruled => return None,
        };
        Some(Self {
            meet_closed,
            written_decomposition: false,
            clean: symbol.attributes.overload_family_clean,
            clean_rests: symbol.attributes.overload_family_clean_rests,
        })
    }
}

impl std::ops::BitAnd for OverloadSteps {
    type Output = Self;

    /// Work that crosses the steps of both.
    fn bitand(self, other: Self) -> Self {
        Self {
            meet_closed: self.meet_closed && other.meet_closed,
            written_decomposition: self.written_decomposition && other.written_decomposition,
            clean: self.clean && other.clean,
            clean_rests: self.clean_rests.or(other.clean_rests),
        }
    }
}

impl std::ops::BitAndAssign for OverloadSteps {
    fn bitand_assign(&mut self, other: Self) {
        *self = *self & other;
    }
}

/// Whether work may take `left` and `right` apart by their roots, or decompose two applications
/// of one symbol into their arguments, as far as kk:t407-overload-uncovered goes: where either
/// is an application, directly or under one injection, of a production of a ruled overload
/// family, doing so is `overload-equal`'s distinctness (or injectivity, the same sentence's
/// "does not produce the same value at different arguments") at the arguments it reduces to,
/// made only where the family's reading separates them ([`separates_overload_family`], which
/// records the reading or names the point); elsewhere the row has no say and nothing is read.
pub(crate) fn separates_overloaded(left: &crate::term::Term, right: &crate::term::Term) -> bool {
    ruled_overload_family(&[left, right]).is_none_or(separates_overload_family)
}

/// Whether `symbol` is a production declared `function{}()`, which is no constructor
/// production of its overload family.
pub(crate) fn declared_function(symbol: &crate::term::Symbol) -> bool {
    matches!(
        symbol.attributes.head_role(),
        crate::term::HeadRole::Function { declared: true, .. }
    )
}

/// The row whose reading the overload equation of `greater` over `lesser` is, at the arguments
/// `lesser` covers: equating a constructor production's application with a lesser
/// constructor's is kk:t197-overload-ctor's `overload-equal`
/// ([`OpenPoint::OVERLOAD_COVERED_ARGUMENTS`]), with a lesser function's value
/// kk:t330-ovl-fun-ctor's ([`OpenPoint::CONSTRUCTOR_OVERLOADING_FUNCTION`]). A greater
/// production declared a function has the equation as one of its own equations, which no
/// constructor sentence opposes: `None`.
pub(crate) fn covered_overload_point(
    greater: &crate::term::Symbol,
    lesser: &crate::term::Symbol,
) -> Option<OpenPoint> {
    if declared_function(greater) {
        None
    } else if declared_function(lesser) {
        Some(OpenPoint::CONSTRUCTOR_OVERLOADING_FUNCTION)
    } else {
        Some(OpenPoint::OVERLOAD_COVERED_ARGUMENTS)
    }
}

/// Whether work may equate terms through overload equations whose rows are `points`
/// ([`covered_overload_point`]), over a definition whose load records `load_readings`: each
/// row's decided reading is `overload-equal`.
///
/// - A run's scope answers as at any other point ([`answer`]): default mode takes the reading
///   and records it, and a strict run stops at the first.
/// - Work no run's own scope holds (the load, a client's analysis such as
///   [`crate::definition::BackendDefinition::data_heads`], a withholding scope) answers by
///   [`OVERLOAD_COVERED_EQUAL`] where the definition's load records it
///   ([`answers_by_load_reading_apart`]): the load's verdicts are computed under it, every
///   default-mode run over the definition lists it, and a withholding scope inside a strict run
///   answers as that run does.
/// - Elsewhere such work withholds, leaving the terms neither equated nor apart.
pub(crate) fn takes_overload_equations(
    points: &[OpenPoint],
    load_readings: &[ParameterReading],
) -> bool {
    points.iter().all(|&point| {
        let reading = ParameterReading::of(point, OVERLOAD_EQUAL);
        if load_readings.contains(&reading)
            && let Some(answered) = answers_by_load_reading_apart(reading)
        {
            return answered;
        }
        answer(point, &[reading]) == Answer::Read
    })
}

/// How work outside a run's own scope answers a point that `reading`, a reading its
/// definition's load records, decides, for a reading that marks no rule
/// ([`OVERLOAD_COVERED_EQUAL`]; [`rests_on_load_reading`] is the one that marks): `None` inside a
/// run's own scope, which answers as at any other point ([`answer`]); otherwise as
/// [`rests_on_load_reading`] answers there. No scope, the load's, and a withholding scope no run
/// encloses or a default-mode run encloses answer by it; a withholding scope inside a strict run
/// answers as that run does, stopping where the run would.
///
/// Each answer counts as an answered point ([`answered`]) and not as resting
/// ([`RestedMark::rested`]): the load's discharge of a rule during which one was keeps the rule's
/// obligation ([`RestedMark::answered_otherwise`]), to be decided again in the run's own scope,
/// and no cache serves work done under the reading to a run that does not take it.
fn answers_by_load_reading_apart(reading: ParameterReading) -> Option<bool> {
    debug_assert!(
        !load_reading_withholds_only(reading),
        "{reading:?} withholds only: no work rests on it"
    );
    let point = OpenPoint::at(reading.parameter);
    if contradicted_by_run(reading) {
        return Some(answer(point, &[reading]) == Answer::Read);
    }
    match load_dispatch() {
        Some((true, _)) => None,
        Some((false, Some(run @ ReadingMode::Strict))) => {
            ANSWERED.set(ANSWERED.get().wrapping_add(1));
            let answer = SCOPE.with_borrow_mut(|scope| {
                let record = scope.as_mut().expect("the scope just read");
                let named = record.run_named.clone();
                answer_in(record, run, true, point, true, &[reading], &named)
            });
            Some(answer == Answer::Read)
        }
        Some((false, Some(ReadingMode::Default) | None)) | None => {
            ANSWERED.set(ANSWERED.get().wrapping_add(1));
            Some(true)
        }
    }
}

/// Whether a matcher may refute a left side's application of a constructor production that
/// overloads a function production against a term of another root
/// ([`OpenPoint::OVERLOADING_CONSTRUCTOR_IN_LEFT_SIDE`]): never. The row's default
/// `terms-only` refutes the pair exactly where the function takes no covered argument to the
/// subject, which krust does not compute, and matches it elsewhere; a root refutation would
/// refute both. So the pair is left undecided and the point named, with no reading taken: a
/// run stops there in every mode and work that takes no reading withholds.
pub(crate) fn separates_overloading_constructor_pattern() -> bool {
    let _ = answer_readings(OpenPoint::OVERLOADING_CONSTRUCTOR_IN_LEFT_SIDE, &[None]);
    false
}

/// Whether a step takes `readings` at `point` ([`answer`] is [`Answer::Read`]); a rewrite step
/// that does not stops there (the `open(<parameter>)` halt) whether its scope withholds or stops, since a
/// step has no undecided answer of its own.
pub(crate) fn takes_readings(point: OpenPoint, readings: &[ParameterReading]) -> bool {
    answer(point, readings) == Answer::Read
}

/// Whether work in reading mode `mode` that has no undecided answer of its own, and whose result
/// is what it should be only under the reading `reading` of `point`'s parameter, takes that
/// reading (`takes_readings`), asked in a scope of `mode` opened for it: a default-mode scope
/// takes it where the parameter's choice gives it, and records it; a strict scope stops there.
/// What that scope records reaches the scope it is opened in, as an inner scope's does. `false` where `reading` is no reading of the parameter's entry.
///
/// A kompiled start that is no constructor start asks it before a run begins: the application
/// of the top cell's initializer names the start only where the run reads the evaluation of its
/// configuration map's keys (k-rust's `KompiledStart::admit`).
pub fn takes_reading_in(mode: ReadingMode, point: OpenPoint, reading: &str) -> bool {
    let Some(&reading) = point
        .parameter()
        .readings
        .iter()
        .find(|known| **known == reading)
    else {
        return false;
    };
    let _scope = ReadingScope::enter(mode);
    takes_readings(
        point,
        &[ParameterReading {
            parameter: point.parameter,
            reading,
        }],
    )
}

/// Tests: a default-mode run for a test whose answers rest on the one value or the rigid normal
/// forms of a head whose one value rests on `functional{}()` alone. Outside every run those
/// answers withhold (they must hold in every reading, ticket `krust-load-claims-carry-readings`);
/// a default run takes kk:t397's `functional-axiom` and records it, which this asserts when the
/// test leaves it.
#[cfg(test)]
pub(crate) struct TakesFunctionalAxiom(ReadingScope);

#[cfg(test)]
impl Drop for TakesFunctionalAxiom {
    fn drop(&mut self) {
        if !std::thread::panicking() {
            assert!(
                self.0.readings().contains(&FUNCTIONAL_AXIOM),
                "{:?}",
                self.0.readings()
            );
        }
    }
}

/// See [`TakesFunctionalAxiom`].
#[cfg(test)]
pub(crate) fn default_run_taking_functional_axiom() -> TakesFunctionalAxiom {
    TakesFunctionalAxiom(ReadingScope::enter(ReadingMode::Default))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// [`value_count_reading`]'s cases (ruling a8, which entry governs): a selected symbol with
    /// F1 written is t400's whatever `functional{}()` says; `functional{}()` with no sentence is
    /// kk:t397's alone; neither written is t400's; F1 at an unselected constructor, and a symbol
    /// t400 does not reach, rest on no reading.
    #[test]
    fn the_count_reading_is_chosen_from_the_written_facts() {
        use ValueCountReading::{ConstructorOneValue, FunctionalAxiom};
        let facts = |selected, constructor, one_value_written, functional_written| {
            value_count_reading(WrittenCountFacts {
                selected,
                constructor,
                one_value_written,
                functional_written,
            })
        };
        for constructor in [true, false] {
            for functional in [true, false] {
                assert_eq!(
                    facts(true, constructor, true, functional),
                    Some(ConstructorOneValue)
                );
                assert_eq!(facts(false, true, true, functional), None);
            }
            assert_eq!(facts(true, constructor, false, true), Some(FunctionalAxiom));
            assert_eq!(
                facts(true, constructor, false, false),
                Some(ConstructorOneValue)
            );
        }
        assert_eq!(facts(false, true, false, true), Some(FunctionalAxiom));
        assert_eq!(facts(false, true, false, false), Some(ConstructorOneValue));
        assert_eq!(facts(false, false, false, true), None);
        assert_eq!(facts(false, false, true, false), None);
    }

    /// A parameter whose default `chosen` no reading names, of `kind`: the fixture of
    /// [`a_departure_records_rest_and_nothing_else_beyond_its_readings`].
    const fn alternative(kind: RowKind) -> Parameter {
        Parameter {
            name: "fixture-alternative",
            entry: "kk:t000-fixture",
            point: None,
            readings: &["down", "up"],
            kind,
            choice: Choice::Default("chosen"),
        }
    }

    /// `Parameter::named` finds, for every row's name and for names no row has, what a scan of
    /// [`PARAMETERS`] in row order finds.
    #[test]
    fn named_finds_the_row_a_scan_finds() {
        let scan = |name: &str| PARAMETERS.iter().find(|parameter| parameter.name == name);
        for parameter in PARAMETERS {
            let found = Parameter::named(parameter.name).expect("a row's name names a row");
            assert_eq!(Some(found), scan(parameter.name), "{}", parameter.name);
        }
        for absent in ["", "no-such-parameter", "hookless-token-literal-"] {
            assert!(Parameter::named(absent).is_none(), "{absent}");
            assert!(scan(absent).is_none(), "{absent}");
        }
    }

    /// The rows whose policy this build does not know ([`KNOWN_POLICIES`]): today none of them
    /// is a row an [`OpenPoint`] constant names, so no step reads them. A registry release that
    /// gives a row a policy krust has no rule for is reported here, and the list moves only by a
    /// deliberate edit. Moved: memset-empty-off-range left the list, its choice now the default
    /// `description` (cause: KCore's rel51; `memsetBytes` refuses off its stated values, so no
    /// site reads it);
    /// list-mint-variants-off-range left it too, this build knowing its policy
    /// `unsigned-index-else-none` (`builtin::list`'s `MInt` index variants).
    #[test]
    fn rows_with_a_policy_this_build_does_not_know_are_reported() {
        let unknown: Vec<(&str, &str)> = PARAMETERS
            .iter()
            .filter_map(|parameter| match &parameter.choice {
                Choice::Policy { name, .. } if !KNOWN_POLICIES.contains(name) => {
                    Some((parameter.name, *name))
                }
                _ => None,
            })
            .collect();
        assert_eq!(unknown, [("float-literal-forms", "either-form-value")]);
    }

    /// priority-not-a-numeral is decided by the policy `nonnegative-numeral-else-unstated`,
    /// picking `as-integer` and `unstated` (KCore's rel64), which this build knows
    /// ([`KNOWN_POLICIES`]), and the load's reading of a priority's string takes its picks
    /// ([`priority_numeral_digits`]): a sign and digits naming a non-negative integer state it
    /// (`"+5"` is 5, `"+05"` 5, `"+0"` and `"-0"` and `"-00"` 0), a numeral of digits only states
    /// itself, and every other text states nothing (`unstated`: `"-5"`, `"-05"`, a lone sign,
    /// `"+-5"`, `" 5"`, `"5.0"`, `"abc"`, `""`).
    #[test]
    fn priority_not_a_numeral_takes_as_integer_at_a_nonnegative_signed_numeral() {
        let row =
            Parameter::named(crate::registry_rows::PRIORITY_NOT_A_NUMERAL).expect("a registry row");
        let Choice::Policy { name, picks } = &row.choice else {
            panic!("{row:?}")
        };
        assert_eq!(*name, NONNEGATIVE_NUMERAL_ELSE_UNSTATED);
        assert!(KNOWN_POLICIES.contains(name));
        assert!(picks.contains(&AS_INTEGER), "{picks:?}");
        assert!(picks.contains(&"unstated"), "{picks:?}");
        for (text, digits) in [
            ("+5", "5"),
            ("+05", "05"),
            ("+0", "0"),
            ("-0", "0"),
            ("-00", "00"),
            ("7", "7"),
            ("060", "060"),
        ] {
            assert_eq!(priority_numeral_digits(text), Some(digits), "{text:?}");
        }
        for text in [
            "-5", "-05", "-1", "+", "-", "+-5", "-+5", "++5", " 5", "5.0", "abc", "x1", "",
        ] {
            assert_eq!(priority_numeral_digits(text), None, "{text:?}");
        }
    }

    /// Every reading name krust's code spells as a bare constant is one some registry row names
    /// (a reading of its entry, `rest` included, its default or a pick, a departure's mutant
    /// id), or
    /// krust's own pick at a row whose choice gives `rest` ([`Parameter::krust_pick`]).
    #[test]
    fn every_reading_constant_is_named_by_a_row_or_is_a_krust_pick() {
        let constants = [
            APPLIED_BLOCKS,
            HOOK_CARRIES,
            DEDUP,
            SMALLER_PRIORITY,
            PRIORITY_ATTRIBUTE,
            PRIORITY_OWISE,
            RESIDUE,
            DISTINCT_ELEMENTS,
            MODEL_CONDITION,
            CAN_EVALUATE_TO_TRUE,
            INTEGER_POWER,
            NO_VALUE,
            IN_ORDER,
            REST,
            UNSPECIFIED,
            ONE_POSITIVE_NAN,
            OVERFLOW_TO_INFINITY,
            NEAREST_FINITE,
            NEAREST_EVEN,
            POSITIVE_ZERO,
            DIVIDEND_SIGN,
            ZERO_DIVISOR_NO_VALUE,
            ZERO_DIVISOR_NAN,
            INFINITE_DIVIDEND_NO_VALUE,
            INFINITE_DIVIDEND_NAN,
            INFINITE_DIVISOR_NO_VALUE,
            INFINITE_DIVISOR_DIVIDEND,
            NAN_OPERAND_NO_VALUE,
            NAN_OPERAND_NAN,
            NAN_PROPAGATES,
            NAN_NO_VALUE,
            UNIT_POWER_ONE,
            INFINITY_LIMIT,
            ORDER_EXTENDS,
            INFINITY_KEPT,
            LIMIT_SIGNED_ZERO,
            INDETERMINATE_NAN,
            SOME_VALUE,
            ENDS,
            WRITTEN_SIGN,
            EMPTY_STRING,
            EMPTY_RANGE,
            UNNAMED_ELEMENT,
            CHARACTERS_IN_RANGE,
            AT_OR_BEFORE,
            FROM_BACK_UPDATE,
            EMPTY_NO_VALUE,
            ZERO,
            LOWERCASE,
            UPPERCASE,
            UNSIGNED,
            UNSIGNED_INDEX,
            SIGNED,
            DESCRIPTION,
            IS_VALUE,
            PRODUCTIONS,
            PROSE_FORM,
            ABS_POSITIVE_ZERO,
            KEEPS_ZERO,
            NEG_FLIP_ZERO,
            NEG_KEEPS_ZERO,
            ABS_INFINITY,
            ABS_NAN,
            NEG_INFINITY,
            NEG_NAN,
            SIGNED_LIMITS,
            NAN_AND_NEGATIVE_ZERO,
            OVERLOAD_EQUAL,
            OVERLOAD_EQUAL_COVERED_ONLY,
        ];
        let unnamed: Vec<&str> = constants
            .into_iter()
            .filter(|reading| {
                !PARAMETERS
                    .iter()
                    .any(|row| names_reading(row, reading) || row.krust_pick(reading))
            })
            .collect();
        assert_eq!(unnamed, Vec::<&str>::new());
    }

    /// A departure whose choice gives no `rest` records its entry's readings and nothing else:
    /// not `rest` where its entry has no such reading, nor its default or a policy's pick where
    /// no reading of its entry names it (a8, 2026-11-30: an implementation's alternative is no
    /// value a row may name, and `rest` is a row's only as its entry's reading). A row that is no
    /// departure records the same. (The build rejects a row whose choice names no reading; the
    /// fixture's stray `chosen` checks that `records` adds none of its own either.)
    ///
    /// Moved: `depart.records(REST)` held (cause: a8, 2026-11-30, withdrawing the departure's
    /// `rest` with no reading of 2026-11-28).
    #[test]
    fn a_departure_records_nothing_beyond_its_readings() {
        let depart = alternative(RowKind::Departure { mutants: &[] });
        assert!(!depart.records("chosen"));
        assert!(!depart.records(REST));
        assert!(depart.records("down"));
        assert!(!depart.records("other"));

        static PICKS: [&str; 2] = ["down", "chosen"];
        let pick = Parameter {
            choice: Choice::Policy {
                name: "fixture-policy",
                picks: &PICKS,
            },
            ..alternative(RowKind::Departure { mutants: &[] })
        };
        assert!(!pick.records("chosen"));
        assert!(pick.records("down"));
        assert!(!pick.records("other"));

        let plain = alternative(RowKind::Choice);
        assert!(!plain.records("chosen"));
        assert!(!plain.records(REST));
        assert!(plain.records("up"));
    }

    const READING: ParameterReading =
        ParameterReading::at(OpenPoint::RULE_WITH_TWO_PRIORITIES, SMALLER_PRIORITY);

    /// `Choice::admits`, over choices built here (no shipped row): a default admits its one
    /// reading and no other reading of the entry nor any non-reading; a policy admits exactly
    /// its picks, not an entry reading it does not pick; an undecided parameter admits none of
    /// its own readings and no other string.
    #[test]
    fn a_choice_admits_exactly_the_readings_it_chooses() {
        let default = Choice::Default("first");
        assert!(default.admits("first"));
        assert!(!default.admits("second"));
        assert!(!default.admits("no-such-reading"));
        assert!(!default.admits(""));

        let policy = Choice::Policy {
            name: "some-policy",
            picks: &["first", "second"],
        };
        assert!(policy.admits("first"));
        assert!(policy.admits("second"));
        assert!(!policy.admits("third"));
        assert!(!policy.admits("some-policy"));
        assert!(!policy.admits(""));

        let undecided = Parameter {
            name: "some-parameter",
            entry: "kk:some-entry",
            point: None,
            readings: &["first", "second", "third"],
            kind: RowKind::Choice,
            choice: Choice::Undecided,
        };
        for reading in undecided.readings {
            assert!(!undecided.choice.admits(reading), "{reading}");
        }
        for other in ["no-such-reading", "some-parameter", ""] {
            assert!(!undecided.choice.admits(other), "{other}");
        }
    }

    #[test]
    fn a_step_takes_a_reading_in_default_mode_only_and_the_scope_records_it() {
        assert!(!takes_readings(
            OpenPoint::RULE_WITH_TWO_PRIORITIES,
            &[READING]
        ));
        let outer = ReadingScope::enter(ReadingMode::Default);
        {
            let strict = ReadingScope::enter(ReadingMode::Strict);
            assert!(!takes_readings(
                OpenPoint::RULE_WITH_TWO_PRIORITIES,
                &[READING]
            ));
            assert_eq!(strict.readings(), []);
            let inner = ReadingScope::enter(ReadingMode::Default);
            assert!(takes_readings(
                OpenPoint::RULE_WITH_TWO_PRIORITIES,
                &[READING]
            ));
            assert_eq!(inner.readings(), [READING]);
        }
        assert_eq!(outer.readings(), [READING]);
        drop(outer);
        assert_eq!(current(), None);
    }

    /// Work read apart from a run returns its readings and leaves the run's scope as it was: no
    /// reading and no stop reaches it, and an enclosing attempt polls no stop.
    #[test]
    fn work_read_apart_returns_its_readings_and_leaves_the_run_s_scope_alone() {
        let run = ReadingScope::enter(ReadingMode::Default);
        let mark = stops();
        let (taken, readings) = read_apart(ReadingMode::Default, || {
            takes_readings(OpenPoint::RULE_WITH_TWO_PRIORITIES, &[READING])
        });
        assert!(taken);
        assert_eq!(readings, [READING]);
        // Strict withholds: no reading, no stop.
        let (taken, readings) = read_apart(ReadingMode::Strict, || {
            answer(OpenPoint::RULE_WITH_TWO_PRIORITIES, &[READING])
        });
        assert_eq!((taken, readings), (Answer::Withhold, Vec::new()));
        assert_eq!(current(), Some(ReadingMode::Default));
        assert_eq!(run.readings(), []);
        assert_eq!(run.opened(), None);
        assert_eq!(stopped_since(&mark), None);
        drop(run);
        assert_eq!(current(), None);
    }

    /// A point where the step names no reading (`None`, a reading no choice gives) is open in
    /// both modes and records nothing: the stop that strict mode and hypothesis runs rely on.
    /// The contrast is the parameter's default read as a reading, as `builtin::bytes` gives it at
    /// replaceat-empty-off-range, where a default-mode run records the default (moved:
    /// `builtin::bytes` gave `None` there, so a default-mode run stopped; then `rest` was
    /// recorded; since rel44a the default is `description`, which is recorded).
    #[test]
    fn a_point_read_by_no_reading_is_open_in_both_modes() {
        let point = OpenPoint::REPLACEAT_EMPTY_OFF_RANGE;
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let scope = ReadingScope::enter(mode);
            assert_eq!(answer_readings(point, &[None]), Answer::Open, "{mode:?}");
            assert_eq!(scope.readings(), [], "{mode:?}");
        }
        let scope = ReadingScope::enter(ReadingMode::Default);
        assert_eq!(answer_readings(point, &[Some(DESCRIPTION)]), Answer::Read);
        assert_eq!(scope.readings(), [ParameterReading::of(point, DESCRIPTION)]);
    }

    /// Withdrawn stops (work whose outcome holds in every reading) leave no trace: no stop for
    /// an enclosing poll, and no point stopped at in the scope. A stop before the mark stays, in
    /// the poll of an earlier mark and in the scope; the contrast is the same stop not
    /// withdrawn, which the poll and the scope keep.
    #[test]
    fn withdrawn_stops_leave_no_trace_but_an_earlier_stop_stays() {
        let strict = ReadingScope::enter(ReadingMode::Strict);
        let before = stops();
        let inner = stops();
        assert!(!takes_readings(
            OpenPoint::RULE_WITH_TWO_PRIORITIES,
            &[READING]
        ));
        withdraw_stops(inner);
        assert_eq!(stopped_since(&before), None);
        assert_eq!(strict.opened(), None);

        let earlier = stops();
        assert!(!takes_readings(
            OpenPoint::RULE_WITH_TWO_PRIORITIES,
            &[READING]
        ));
        let later = stops();
        assert_eq!(
            answer(OpenPoint::RULE_OWISE_BESIDE_PRIORITY, &[]),
            Answer::Open
        );
        withdraw_stops(later);
        assert_eq!(
            stopped_since(&earlier),
            Some(OpenPoint::RULE_WITH_TWO_PRIORITIES.into())
        );
        assert_eq!(
            strict.opened(),
            Some(OpenPoint::RULE_WITH_TWO_PRIORITIES.into())
        );
    }

    /// Work that only describes a refuted path withdraws the stops it met ([`describing`]):
    /// none is left for the poll of a mark taken before it, nor in the scope, and its value is
    /// given. A stop the deciding work met before it stays: the contrast is that stop, which the
    /// same poll and the scope keep beside the withdrawn one.
    #[test]
    fn a_stop_met_only_while_describing_is_withdrawn_but_the_deciding_works_stays() {
        let strict = ReadingScope::enter(ReadingMode::Strict);
        let before = stops();
        let described = describing(|| answer(OpenPoint::RULE_OWISE_BESIDE_PRIORITY, &[]));
        assert_eq!(described, Answer::Open);
        assert_eq!(stopped_since(&before), None);
        assert_eq!(strict.opened(), None);

        assert_eq!(
            answer(OpenPoint::RULE_WITH_TWO_PRIORITIES, &[]),
            Answer::Open
        );
        let _ = describing(|| answer(OpenPoint::RULE_OWISE_BESIDE_PRIORITY, &[]));
        assert_eq!(
            stopped_since(&before),
            Some(OpenPoint::RULE_WITH_TWO_PRIORITIES.into())
        );
        assert_eq!(
            strict.opened(),
            Some(OpenPoint::RULE_WITH_TWO_PRIORITIES.into())
        );
    }

    /// Work resting on a reading of a definition's load answers by it outside a run (the load),
    /// where it is marked apart from other answered points, and in a default run, which took it
    /// before its first step and records nothing more. A strict run stops there.
    #[test]
    fn work_resting_on_a_load_reading_answers_by_the_scope_it_runs_in() {
        let point = OpenPoint::ANYWHERE_PRODUCTION_VALUE;
        let reading = ANYWHERE_PRODUCTION_IS_VALUE;

        let mark = rested_mark();
        assert!(rests_on_load_reading(reading));
        assert!(mark.rested());
        assert!(
            !mark.answered_otherwise(),
            "the load's mark is no other point"
        );
        let other = rested_mark();
        let _ = answer(OpenPoint::INT_POW_NEGATIVE, &[]);
        assert!(!other.rested());
        assert!(
            other.answered_otherwise(),
            "another point withholds the discharge"
        );
        {
            let _withholding = ReadingScope::withholding();
            let mark = rested_mark();
            assert!(rests_on_load_reading(reading));
            assert!(mark.rested() && !mark.answered_otherwise());
        }

        {
            let scope = ReadingScope::enter(ReadingMode::Default);
            assert!(rests_on_load_reading(reading));
            assert_eq!((scope.opened(), scope.readings()), (None, vec![]));
        }
        {
            let scope = ReadingScope::enter(ReadingMode::Strict);
            let before = stops();
            assert!(!rests_on_load_reading(reading));
            assert_eq!(scope.opened(), Some(point.into()));
            assert_eq!(stopped_since(&before), Some(point.into()));
        }
    }

    /// The overload equations at covered arguments over a definition whose load records
    /// `overload-covered-arguments#overload-equal`: work outside a run's own scope (no scope, a
    /// withholding one outside runs or inside a default run) takes them, counting an answered
    /// point and marking nothing as rested, so the load's discharge of a rule during which it was
    /// met is withheld; a withholding scope inside a strict run stops as the run would. A run's
    /// own scope answers as at any other point: default records the reading, strict stops. Over a
    /// definition whose load records nothing, work outside a run withholds.
    #[test]
    fn overload_equations_answer_by_the_load_reading_outside_a_run() {
        let point = OpenPoint::OVERLOAD_COVERED_ARGUMENTS;
        let listed = [OVERLOAD_COVERED_EQUAL];
        let mark = rested_mark();
        assert!(takes_overload_equations(&[point], &listed));
        assert!(!mark.rested() && mark.answered_otherwise());
        assert!(!takes_overload_equations(&[point], &[]));
        {
            let _withholding = ReadingScope::withholding();
            assert!(takes_overload_equations(&[point], &listed));
            assert!(!takes_overload_equations(&[point], &[]));
        }
        {
            let scope = ReadingScope::enter(ReadingMode::Default);
            assert!(takes_overload_equations(&[point], &listed));
            assert_eq!(scope.readings(), [OVERLOAD_COVERED_EQUAL]);
            let _withholding = ReadingScope::withholding();
            assert!(takes_overload_equations(&[point], &listed));
        }
        {
            let scope = ReadingScope::enter(ReadingMode::Strict);
            assert!(!takes_overload_equations(&[point], &listed));
            assert_eq!(scope.opened(), Some(point.into()));
        }
        {
            let scope = ReadingScope::enter(ReadingMode::Strict);
            {
                let _withholding = ReadingScope::withholding();
                assert!(!takes_overload_equations(&[point], &listed));
            }
            assert_eq!(scope.opened(), Some(point.into()));
        }
    }

    /// A withholding scope answers as the run around it does: inside a strict run it does not
    /// rest on the reading and stops, naming the parameter on the run's record once dropped;
    /// inside a default run, nested
    /// twice, it rests on it and counts as the load's mark does, as it does with no run around
    /// it. Each answer counts as an answered point.
    #[test]
    fn a_withholding_scope_answers_a_load_reading_as_the_run_around_it() {
        let point = OpenPoint::ANYWHERE_PRODUCTION_VALUE;
        let reading = ANYWHERE_PRODUCTION_IS_VALUE;
        {
            let scope = ReadingScope::enter(ReadingMode::Strict);
            let before = stops();
            let answered_before = answered();
            {
                let _withholding = ReadingScope::withholding();
                let _inner = ReadingScope::withholding();
                assert!(!rests_on_load_reading(reading));
            }
            assert_ne!(answered(), answered_before);
            assert_eq!(stopped_since(&before), Some(point.into()));
            assert_eq!(
                (scope.opened(), scope.readings()),
                (Some(point.into()), vec![])
            );
        }
        {
            let scope = ReadingScope::enter(ReadingMode::Default);
            let before = stops();
            {
                let _withholding = ReadingScope::withholding();
                let _inner = ReadingScope::withholding();
                let mark = rested_mark();
                assert!(rests_on_load_reading(reading));
                assert!(mark.rested() && !mark.answered_otherwise());
            }
            assert_eq!(stopped_since(&before), None);
            assert_eq!(scope.opened(), None);
        }
    }

    /// What `compute` gives through `builtin::asked_once_settled`, as a hook that always answers,
    /// and how many times it was computed: once where the enclosing scope takes every ask of the
    /// provisional work, twice where the work runs again in the scope.
    fn settled<T>(mut compute: impl FnMut() -> T) -> (T, usize) {
        let mut runs = 0;
        let value = crate::builtin::asked_once_settled(
            |_| true,
            || {
                runs += 1;
                compute()
            },
        );
        (value, runs)
    }

    /// Work done provisionally that meets a reading of the definition's load answers by it, as
    /// a default run's work does, and stops nowhere and marks nothing as rested: met twice, it
    /// counts two answered points, each paired with an answer outside a run's scope, so the
    /// load's mark sees no other point. Recorded in a default run, the reading is answered once
    /// by the run, which marks it as rested; the run took it before its first step, so it lists
    /// nothing more and stops nowhere. A strict run takes no such ask: recording gives `false`
    /// and nothing stops, and a hook whose work met it is computed again in the strict scope,
    /// which stops at the reading's point; one that gives no answer is not, and stops nowhere.
    /// With no scope, and in a withholding scope inside a default run, the work is done once and
    /// the load's mark sees the reading rested and no other point; inside a strict run the
    /// withholding scope stops as the run would.
    #[test]
    fn a_load_reading_met_provisionally_is_answered_once_by_the_scope_that_takes_it() {
        let point = OpenPoint::ANYWHERE_PRODUCTION_VALUE;
        let reading = ANYWHERE_PRODUCTION_IS_VALUE;
        let rested_count = || RESTED.get().0;
        {
            let scope = ReadingScope::enter(ReadingMode::Default);
            let before = stops();
            let mark = rested_mark();
            let answered_before = answered();
            let (rests, pending) =
                provisionally(|| rests_on_load_reading(reading) && rests_on_load_reading(reading));
            assert!(rests);
            assert_ne!(answered(), answered_before, "no cache keeps the work");
            assert!(!mark.rested() && !mark.answered_otherwise());
            let rested_before = rested_count();
            assert!(pending.record());
            assert_eq!(
                rested_count() - rested_before,
                1,
                "answered once by the run"
            );
            assert!(mark.rested() && !mark.answered_otherwise());
            assert_eq!((scope.opened(), scope.readings()), (None, vec![]));
            assert_eq!(stopped_since(&before), None);
        }
        {
            let scope = ReadingScope::enter(ReadingMode::Strict);
            let before = stops();
            let (rests, pending) = provisionally(|| rests_on_load_reading(reading));
            assert!(rests, "provisional work reads as a default run's");
            assert!(!pending.record());
            assert_eq!((scope.opened(), stopped_since(&before)), (None, None));
            let mut runs = 0;
            let rests = crate::builtin::asked_once_settled(
                |_| false,
                || {
                    runs += 1;
                    rests_on_load_reading(reading)
                },
            );
            assert!(rests && runs == 1, "no answer: computed once, never asked");
            assert_eq!((scope.opened(), stopped_since(&before)), (None, None));
            assert_eq!(settled(|| rests_on_load_reading(reading)), (false, 2));
            assert_eq!(scope.opened(), Some(point.into()));
            assert_eq!(stopped_since(&before), Some(point.into()));
        }
        {
            let mark = rested_mark();
            assert_eq!(settled(|| rests_on_load_reading(reading)), (true, 1));
            assert!(mark.rested() && !mark.answered_otherwise(), "no scope");
        }
        {
            let scope = ReadingScope::enter(ReadingMode::Default);
            {
                let _withholding = ReadingScope::withholding();
                let mark = rested_mark();
                assert_eq!(settled(|| rests_on_load_reading(reading)), (true, 1));
                assert!(mark.rested() && !mark.answered_otherwise(), "withholding");
            }
            assert_eq!(scope.opened(), None);
        }
        {
            let scope = ReadingScope::enter(ReadingMode::Strict);
            {
                let _withholding = ReadingScope::withholding();
                assert_eq!(settled(|| rests_on_load_reading(reading)), (false, 2));
            }
            assert_eq!(
                (scope.opened(), scope.readings()),
                (Some(point.into()), vec![])
            );
        }
    }

    /// A point that work done provisionally takes, met twice, is recorded once by a default run
    /// that takes it, and only once recorded: the provisional work lists nothing in the run.
    /// `functional-axiom` is asked as at any point of the registry there, by a default run's
    /// rules, though its answer chooses its branch as a load reading's does.
    #[test]
    fn a_point_met_provisionally_is_recorded_once_by_a_default_run() {
        let scope = ReadingScope::enter(ReadingMode::Default);
        let (rests, pending) =
            provisionally(|| rests_on_functional_axiom() && rests_on_functional_axiom());
        assert!(rests);
        assert_eq!(scope.readings(), []);
        assert!(pending.record());
        assert_eq!(scope.readings(), [FUNCTIONAL_AXIOM]);
        assert_eq!(scope.opened(), None);
        drop(scope);
        let scope = ReadingScope::enter(ReadingMode::Strict);
        assert_eq!(settled(rests_on_functional_axiom), (false, 2));
        assert_eq!(
            scope.opened(),
            Some(OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING.into())
        );
    }

    /// Work that takes what no registry row reads asks whether the scope reads in default
    /// mode. Done provisionally it reads as default; the ask is taken only where the scope it is
    /// recorded in reads in default mode, so a hook whose work rests on it answers once in a
    /// default run and is computed again elsewhere, where it does not take it. Recorded inside
    /// provisional work, the ask reaches that work's own asks, which a strict run then refuses.
    #[test]
    fn work_resting_on_the_mode_is_taken_only_by_a_default_mode_scope() {
        {
            let _run = ReadingScope::enter(ReadingMode::Default);
            assert_eq!(settled(reads_in_default_mode), (true, 1));
        }
        {
            let _run = ReadingScope::enter(ReadingMode::Strict);
            assert_eq!(settled(reads_in_default_mode), (false, 2));
        }
        {
            let _run = ReadingScope::enter(ReadingMode::Default);
            let _withholding = ReadingScope::withholding();
            assert_eq!(settled(reads_in_default_mode), (false, 2));
        }
        assert_eq!(settled(reads_in_default_mode), (false, 2), "no scope");
        let run = ReadingScope::enter(ReadingMode::Strict);
        let (default, outer) = provisionally(|| {
            let (default, inner) = provisionally(reads_in_default_mode);
            assert!(inner.record());
            default
        });
        assert!(default);
        assert!(!outer.record());
        assert_eq!(run.opened(), None);
    }

    /// Provisional work never reads the mode without asking it: a branch on [`current`] there
    /// would answer for a scope that has not been asked.
    #[test]
    #[cfg(debug_assertions)]
    #[should_panic(expected = "provisional work reads the mode only by asking it")]
    fn provisional_work_does_not_read_the_mode_unasked() {
        let _run = ReadingScope::enter(ReadingMode::Strict);
        let _ = provisionally(current);
    }

    /// A reading of a parameter of an entry of one point is cited `kk:<dir>#<reading>`; one of
    /// a parameter with a point, `kk:<dir>/<point>#<reading>`. No registry row carries a point
    /// yet, so the pointed parameter is built here.
    #[test]
    fn a_reading_id_names_the_point_where_the_parameter_has_one() {
        let single = Parameter::named("cell-below-its-collection").expect("a registry parameter");
        assert_eq!(single.point, None);
        assert_eq!(
            single.reading_id("one-cell-collection"),
            "kk:t260-cell-collection-subsort#one-cell-collection"
        );
        let pointed = Parameter {
            name: "abs-at-special-operand",
            entry: "kk:t900-two-points",
            point: Some("abs-special"),
            readings: &["abs-keeps", "rest"],
            kind: RowKind::Choice,
            choice: Choice::Undecided,
        };
        assert_eq!(
            pointed.reading_id("abs-keeps"),
            "kk:t900-two-points/abs-special#abs-keeps"
        );
    }

    /// A departure row decided `rest`, its entry's reading, records `rest` as it records any
    /// reading, and, its choice giving `rest`, its own columns' mutant ids, the names of krust's
    /// picks there, and no other name outside its readings. Decided otherwise it records no
    /// mutant id; a row of the same shape without `kind` records `rest`, a reading of its entry,
    /// and no mutant id.
    ///
    /// Moved: `no-value`, the llvm column's mutant, was not recorded (cause: the owner's ruling,
    /// relayed by a8, 2026-11-28, that a row's own column mutant ids name krust's picks at a
    /// `rest` row). The fixture's entry gained its `rest` reading, and the row without `kind`
    /// records `rest` with it (cause: a8, 2026-11-30, withdrawing the departure's `rest` with no
    /// reading: a row decided `rest` has the entry's reading, so the departure is the same shape).
    #[test]
    fn a_departure_records_its_column_mutants_only_where_its_choice_gives_rest() {
        let departure = Parameter {
            name: "search-past-somewhere",
            entry: "kk:t900-one-point",
            point: None,
            readings: &["from-start", REST],
            kind: RowKind::Departure {
                mutants: &["no-value"],
            },
            choice: Choice::Default(REST),
        };
        assert!(departure.records(REST));
        assert!(departure.records("from-start"));
        assert!(departure.records("no-value"));
        assert!(departure.krust_pick("no-value"));
        assert!(!departure.krust_pick(REST));
        assert!(!departure.records("not-a-mutant"));
        let decided = Parameter {
            choice: Choice::Default("from-start"),
            ..departure
        };
        assert!(decided.records(REST));
        assert!(!decided.records("no-value"));
        let choice = Parameter {
            kind: RowKind::Choice,
            ..departure
        };
        assert!(choice.records(REST));
        assert!(choice.records("from-start"));
        assert!(!choice.records("no-value"));
    }

    /// A decided reading is one its row's choice takes: kk:t397's default `functional-axiom` is,
    /// krust's own pick at a `rest` row is not, and neither is a reading of a parameter the
    /// registry does not hold. A request's answer is decided only where every reading it took
    /// is, and an open answer never is.
    #[test]
    fn a_request_answer_is_decided_only_on_decided_readings() {
        let functional = FUNCTIONAL_AXIOM;
        // Moved: the pick here was string-count-overlapping-occurrences' `left-to-right`, now
        // that row's default (cause: KCore's rel64), then rangemap-choice-which-key's
        // `least-first`, no pick since a8's ruling of 2026-12-04 (an entry reading the `rest`
        // row does not admit, so undecided as well). krust's own `unspecified` at a `total`
        // symbol's `rest` row is one, a name of krust's own and so a literal.
        let pick = ParameterReading {
            parameter: "float-to-int-non-finite",
            reading: UNSPECIFIED,
        };
        let alternative = parameter_reading!(OpenPoint::RANGEMAP_CHOICE_WHICH_KEY, "least-first");
        assert!(!alternative.is_decided());
        // A literal on purpose: no registry row has this name.
        let unknown = ParameterReading {
            parameter: "no-such-parameter",
            reading: "some-reading",
        };
        assert!(functional.is_decided());
        assert!(!pick.is_decided());
        assert!(!unknown.is_decided());
        let answered = |readings: Vec<ParameterReading>| RequestAnswer::Answered {
            value: true,
            readings,
        };
        assert_eq!(answered(Vec::new()).decided(), Some((true, Vec::new())));
        assert_eq!(
            answered(vec![functional]).decided(),
            Some((true, vec![functional]))
        );
        assert_eq!(answered(vec![functional, pick]).decided(), None);
        // A load reading that only withholds decides nothing, so an answer under it is kept.
        assert!(!TOTAL_ALONE_STATES_NOTHING.is_decided());
        assert_eq!(
            answered(vec![TOTAL_ALONE_STATES_NOTHING]).decided(),
            Some((true, vec![TOTAL_ALONE_STATES_NOTHING]))
        );
        assert_eq!(
            RequestAnswer::<bool>::Open(OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING.into()).decided(),
            None
        );
    }

    /// krust's picks at the rows the owner ruled (a8, 2026-11-28): each is recorded, not
    /// admitted by the row's choice, and so taken in default mode as krust's own value, not the
    /// registry's; `rest` itself and a decided default are no pick.
    ///
    /// Moved: rfind-below-zero, search-at-length, count-empty-needle, kk:t712's former row,
    /// replace-empty-needle and float-literal-above-range were rows decided `rest` with krust's
    /// pick; each value krust computed there is now the row's default, admitted and no pick, and
    /// find-negative-index is no row (cause: KCore's rel51). Moved: kk:t712's row is gone, its
    /// readings t802's, so krust's no value at `chrChar` of a surrogate's number is
    /// string-surrogate-code-points' default `scalar-values-only`, admitted and no pick (cause:
    /// CHRROWS). Moved: replaceat-empty-off-range,
    /// decided `rest` with krust's picks `letter` and `unspecified`, is decided `description`
    /// and has no pick (cause: KCore's rel44a). Moved: string-count-overlapping-occurrences,
    /// decided `rest` with krust's pick `left-to-right`, is decided `left-to-right`, admitted
    /// and no pick (cause: KCore's rel64). Moved: rangemap-choice-which-key's `least-first`, the
    /// last recorded pick at a `rest` row, is an entry reading the row's `rest` does not admit,
    /// and a value it alone gives (the least key) is falsified by a model of `rest`: no pick, so
    /// a default-mode run takes `rest` there as any decided default (cause: a8's ruling,
    /// 2026-12-04, T716REST). No entry reading is krust's pick at any row: the rows decided
    /// `rest` with a recorded pick are none.
    #[test]
    fn no_entry_reading_is_krusts_pick_at_a_rest_row() {
        let row = Parameter::named("rangemap-choice-which-key").expect("a registry row");
        assert!(!row.krust_pick("least-first"));
        assert!(row.records("least-first"));
        assert!(!row.choice.admits("least-first"));
        assert!(!row.krust_pick(REST));
        for row in PARAMETERS {
            for reading in row.readings {
                assert!(
                    !row.krust_pick(reading) || row.column_mutant(reading),
                    "{} {reading}",
                    row.name
                );
            }
        }
        for (parameter, default) in [
            ("rfind-below-zero", "bound-at-or-before"),
            ("search-at-length", "occurs-at-length"),
            ("count-empty-needle", DESCRIPTION),
            ("string-surrogate-code-points", SCALAR_VALUES_ONLY),
            ("replace-empty-needle", DESCRIPTION),
            ("float-literal-above-range", OVERFLOW_TO_INFINITY),
            ("string-count-overlapping-occurrences", "left-to-right"),
        ] {
            let row = Parameter::named(parameter).expect("a registry row");
            assert!(row.choice.admits(default), "{parameter} {default}");
            assert!(!row.krust_pick(default), "{parameter} {default}");
            assert!(!row.krust_pick(UNSPECIFIED), "{parameter}");
        }
        // krust's value at a `total` symbol, recorded by name: a pick, but no reading of the
        // entry.
        let total = Parameter::named("float-to-int-non-finite").expect("a registry row");
        assert!(total.krust_pick(UNSPECIFIED));
        assert!(!total.records(UNSPECIFIED));
        // float-nan-sign-after-negation gives `rest`, so krust's pick at every such row is one
        // there; `sign-kept` is none (moved: it was krust's own pick there, KRUST_OWN_PICKS,
        // which nothing takes since a8's ruling of 2026-12-01), being neither on that list nor
        // a name the row records.
        let negation = Parameter::named("float-nan-sign-after-negation").expect("a registry row");
        assert!(negation.krust_pick(UNSPECIFIED));
        assert!(!negation.krust_pick("sign-kept"));
        assert!(!negation.records("sign-kept"));
        assert!(!negation.krust_pick(REST));
        assert!(!negation.krust_pick("sign-flips"));
        let decided = Parameter::named("rfind-direction").expect("a registry row");
        assert!(!decided.krust_pick(UNSPECIFIED));
        assert!(!decided.krust_pick(AT_OR_BEFORE));
        assert!(!decided.krust_pick("at-or-after"));
        // replaceat-empty-off-range, decided `description` (rel44a; it was `rest`, where krust
        // picked `letter`, and `unspecified` at a `total` symbol): no pick is left there.
        let replaced = Parameter::named("replaceat-empty-off-range").expect("a registry row");
        for reading in ["letter", UNSPECIFIED, DESCRIPTION, REST] {
            assert!(!replaced.krust_pick(reading), "{reading}");
        }
    }

    /// A readings report marks a recorded reading as a pick exactly where a default-mode scope
    /// took krust's own value: a pick's name at its row, never a decided reading of the same
    /// name at another row, `rest`, a load reading, or anything a strict scope recorded.
    #[test]
    fn a_recorded_reading_is_a_pick_only_where_a_default_scope_took_krusts_value() {
        let reading = |parameter, reading| ParameterReading { parameter, reading };
        let default = ReadingMode::Default;
        // Moved: rangemap-choice-which-key's `least-first` was a pick here, and is none since
        // a8's ruling of 2026-12-04 (T716REST); it is among the no-picks below.
        let (parameter, pick) = ("float-to-int-non-finite", UNSPECIFIED);
        assert!(is_recorded_krust_pick(default, parameter, pick));
        assert!(!is_recorded_krust_pick(
            ReadingMode::Strict,
            parameter,
            pick
        ));
        for decided in [
            reading("int-pow-negative", NO_VALUE),
            reading("replaceat-empty-off-range", DESCRIPTION),
            // krust's pick there while the row was decided `rest`, no pick since rel44a.
            reading("replaceat-empty-off-range", "letter"),
            reading("string-surrogate-code-points", REST),
            // Moved: krust's pick at kk:t712's former row before KCore's rel51 made it that
            // row's default, which is this row's default since CHRROWS.
            reading("string-surrogate-code-points", SCALAR_VALUES_ONLY),
            // Moved: krust's pick here before KCore's rel64 made it the row's default.
            reading("string-count-overlapping-occurrences", "left-to-right"),
            reading("mint-literal-out-of-range", "residue"),
            // An entry reading a `rest` row does not admit (T716REST).
            reading("rangemap-choice-which-key", "least-first"),
            TOTAL_ALONE_STATES_NOTHING,
            INJECTIVITY_UNLESS_EQUATED,
            reading(OpenPoint::ANYWHERE_PRODUCTION_VALUE.parameter, IS_VALUE),
            reading("no-such-row", NO_VALUE),
        ] {
            assert!(
                !is_recorded_krust_pick(default, decided.parameter, decided.reading),
                "{decided:?}"
            );
        }
    }

    /// Every reading of every parameter is named by the id [`Parameter::reading_id`] writes, and
    /// the id resolves to that parameter and reading: an entry and point pick one row.
    #[test]
    fn every_reading_id_resolves_to_its_parameter_and_reading() {
        let mut places = BTreeSet::new();
        for parameter in PARAMETERS {
            assert!(
                places.insert((parameter.entry, parameter.point)),
                "two rows at {} {:?}",
                parameter.entry,
                parameter.point
            );
            for reading in parameter.readings {
                let id = parameter.reading_id(reading);
                let (resolved, resolved_reading) = resolve_reading_id(&id).expect(&id);
                assert_eq!(
                    (resolved.name, resolved_reading),
                    (parameter.name, *reading),
                    "{id}"
                );
            }
        }
    }

    /// A list of ids that is no set of named readings krust can run under is refused, each
    /// class with its own error; the readings krust's code takes are accepted.
    #[test]
    fn named_readings_refuse_unknown_ambiguous_doubled_and_pathless_ids() {
        let refused = |ids: &[&str]| NamedReadings::from_ids(ids).unwrap_err();
        assert!(matches!(
            refused(&["t03#applied-blocks"]),
            NamedReadingError::Malformed { .. }
        ));
        assert!(matches!(
            refused(&["kk:t03-applied-rule-blocks"]),
            NamedReadingError::Malformed { .. }
        ));
        assert!(matches!(
            refused(&["kk:t0-no-such-entry#x"]),
            NamedReadingError::UnknownPoint { .. }
        ));
        assert!(matches!(
            refused(&["kk:t03-applied-rule-blocks/somewhere#applied-blocks"]),
            NamedReadingError::UnexpectedPoint { .. }
        ));
        assert!(matches!(
            refused(&["kk:t03-applied-rule-blocks#no-such-reading"]),
            NamedReadingError::UnknownReading { .. }
        ));
        assert!(matches!(
            refused(&[
                "kk:t538-bytes-mint-signedness#signed",
                "kk:t538-bytes-mint-signedness#unsigned",
            ]),
            NamedReadingError::TwoReadings { .. }
        ));
        // An entry of several points, named without one.
        let several = PARAMETERS
            .iter()
            .find(|parameter| {
                parameter.point.is_some()
                    && PARAMETERS
                        .iter()
                        .filter(|other| other.entry == parameter.entry)
                        .count()
                        > 1
            })
            .expect("an entry of several points");
        let bare = format!("{}#{}", several.entry, several.readings[0]);
        assert!(matches!(
            refused(&[bare.as_str()]),
            NamedReadingError::AmbiguousPoint { .. }
        ));
        let unknown_point = format!("{}/no-such-point#{}", several.entry, several.readings[0]);
        assert!(matches!(
            refused(&[unknown_point.as_str()]),
            NamedReadingError::UnknownPoint { .. }
        ));
        // A reading krust's code has no path for: t03's other reading (the step takes
        // `applied-blocks` only).
        let pathless = refused(&["kk:t03-applied-rule-blocks#undefined-rhs-does-not-block"]);
        assert_eq!(
            pathless,
            NamedReadingError::NoCodePath {
                id: "kk:t03-applied-rule-blocks#undefined-rhs-does-not-block".to_owned(),
                parameter: "rule-blocks-with-undefined-result",
            }
        );
        assert!(pathless.could_not_apply());
        // hook-constant-recognition's default `by-id` (rel51) is the reading `builtin::bytes`
        // computes by, recognising `BYTES`' constants by id (and recording it where a constant's
        // marks part): a run naming it is accepted.
        let by_id = Parameter::named(OpenPoint::HOOK_CONSTANT_RECOGNITION.parameter).unwrap();
        let Choice::Default(default) = by_id.choice else {
            panic!("hook-constant-recognition is decided by a default");
        };
        assert_eq!(default, "by-id");
        assert!(NamedReadings::from_ids(&[by_id.reading_id(default).as_str()]).is_ok());
        // priority-not-a-numeral's other pick, unstated, which krust does not compute.
        assert_eq!(
            refused(&["kk:t409-priority-not-numeral#unstated"]),
            NamedReadingError::NoCodePath {
                id: "kk:t409-priority-not-numeral#unstated".to_owned(),
                parameter: "priority-not-a-numeral",
            }
        );
        // Accepted: a default krust takes, both readings of an alternative parameter, a load's
        // withholding reading, and a policy pick every site takes (as-integer).
        let accepted = NamedReadings::from_ids(&[
            "kk:t538-bytes-mint-signedness#signed",
            "kk:t03-applied-rule-blocks#applied-blocks",
            "kk:t464-total-attribute-alone#states-nothing",
            "kk:t409-priority-not-numeral#as-integer",
        ])
        .unwrap();
        assert_eq!(
            accepted.readings(),
            {
                let mut expected = vec![
                    parameter_reading!(OpenPoint::BYTES_MINT_ARGUMENT_SIGNEDNESS, SIGNED),
                    parameter_reading!(
                        OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT,
                        APPLIED_BLOCKS
                    ),
                    TOTAL_ALONE_STATES_NOTHING,
                    PRIORITY_AS_INTEGER,
                ];
                expected.sort();
                expected
            }
            .as_slice()
        );
        assert!(NamedReadings::from_ids::<&str>(&[]).unwrap().is_empty());
    }

    /// A stop at a point whose answer rests on the readings of two rows names the row the run
    /// lacks ([`halt_point`]): a strict run granted float-arith-mixed-formats's `some-value`
    /// stops at float-arith-nan-operand, in its scope's record and in [`halt_point_of`], which
    /// the halt's error reads. Contrasts differing in the grant alone: granted nothing, or the
    /// second row alone, it stops at the first; granted both, it reads both and stops nowhere.
    #[test]
    fn a_stop_names_the_row_whose_reading_the_run_lacks() {
        let format_point = OpenPoint::FLOAT_ARITH_MIXED_FORMATS;
        let nan_point = OpenPoint::FLOAT_ARITH_NAN_OPERAND;
        let some_value = parameter_reading!(OpenPoint::FLOAT_ARITH_MIXED_FORMATS, SOME_VALUE);
        let propagates = parameter_reading!(OpenPoint::FLOAT_ARITH_NAN_OPERAND, NAN_PROPAGATES);
        let readings = [
            (format_point, Some(SOME_VALUE)),
            (nan_point, Some(NAN_PROPAGATES)),
        ];
        let format_id = format_point.parameter().reading_id(SOME_VALUE);
        let nan_id = nan_point.parameter().reading_id(NAN_PROPAGATES);
        for (granted, stop) in [
            (vec![], Some(format_point)),
            (vec![format_id.as_str()], Some(nan_point)),
            (vec![nan_id.as_str()], Some(format_point)),
            (vec![format_id.as_str(), nan_id.as_str()], None),
        ] {
            let named = NamedReadings::from_ids(granted.as_slice()).unwrap();
            let run = ReadingScope::enter_named(ReadingMode::Strict, named);
            let halt = halt_point_of(format_point, &readings);
            let answered = answer_readings_of(format_point, &readings);
            match stop {
                Some(stop) => {
                    assert_eq!(answered, Answer::Open, "{granted:?}");
                    assert_eq!(halt, stop, "{granted:?}");
                    assert_eq!(run.opened(), Some(stop.into()), "{granted:?}");
                }
                None => {
                    assert_eq!(answered, Answer::Read, "{granted:?}");
                    assert_eq!(run.opened(), None, "{granted:?}");
                    let mut read = run.readings();
                    read.sort();
                    let mut both = vec![some_value, propagates];
                    both.sort();
                    assert_eq!(read, both, "{granted:?}");
                }
            }
        }
    }

    /// A run under named readings takes their reading at a point they name in either mode, even
    /// where it is not the registry's default, and every path records them before its first
    /// step; a site that passes another reading of a named parameter is never read there.
    #[test]
    fn a_run_under_named_readings_takes_them_and_refuses_another_reading() {
        let point = OpenPoint::BYTES_MINT_ARGUMENT_SIGNEDNESS;
        let signed = parameter_reading!(OpenPoint::BYTES_MINT_ARGUMENT_SIGNEDNESS, SIGNED);
        let unsigned = parameter_reading!(OpenPoint::BYTES_MINT_ARGUMENT_SIGNEDNESS, UNSIGNED);
        let named = NamedReadings::from_ids(&["kk:t538-bytes-mint-signedness#signed"]).unwrap();
        {
            let _run = ReadingScope::enter(ReadingMode::Default);
            assert_eq!(chosen_reading(point, false), Some(UNSIGNED));
        }
        for mode in [ReadingMode::Strict, ReadingMode::Default] {
            let run = ReadingScope::enter_named(mode, named.clone());
            assert_eq!(take_load_readings(&[]), [signed], "{mode:?}");
            assert_eq!(chosen_reading(point, false), Some(SIGNED), "{mode:?}");
            assert_eq!(answer(point, &[signed]), Answer::Read, "{mode:?}");
            assert_eq!(run.opened(), None, "{mode:?}");
            assert_eq!(answer(point, &[unsigned]), Answer::Open, "{mode:?}");
            assert_eq!(run.opened(), Some(point.into()), "{mode:?}");
            assert_eq!(run.readings(), [signed], "{mode:?}");
            {
                // Work that must hold in every reading takes none, the named ones included.
                let _withholding = ReadingScope::withholding();
                assert_eq!(answer(point, &[signed]), Answer::Withhold, "{mode:?}");
            }
            {
                // A run's scope opened inside the run takes its named readings.
                let inner = ReadingScope::enter(mode);
                assert_eq!(answer(point, &[signed]), Answer::Read, "{mode:?}");
                assert_eq!(inner.readings(), [signed], "{mode:?}");
            }
            let (answered, readings) = read_apart(mode, || answer(point, &[signed]));
            assert_eq!(
                (answered, readings),
                (Answer::Read, vec![signed]),
                "{mode:?}"
            );
        }
        // A strict run under named readings stops at a point they do not name.
        let run = ReadingScope::enter_named(ReadingMode::Strict, named);
        let other = OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT;
        let applied =
            parameter_reading!(OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT, APPLIED_BLOCKS);
        assert_eq!(answer(other, &[applied]), Answer::Open);
        assert_eq!(run.readings(), Vec::new());
    }

    /// A load that read a parameter by another reading than the named one contradicts it: the
    /// named reading is refused at the run ([`NamedReadings::load_conflict`]), and a run that
    /// goes on regardless takes neither and stops at the point.
    #[test]
    fn a_load_reading_contradicts_another_named_reading_of_its_parameter() {
        let named =
            NamedReadings::from_ids(&["kk:t464-total-attribute-alone#at-least-one"]).unwrap();
        let at_least_one = named.readings()[0];
        assert_eq!(
            named.load_conflict(&[TOTAL_ALONE_STATES_NOTHING]),
            Some((at_least_one, TOTAL_ALONE_STATES_NOTHING))
        );
        assert_eq!(named.load_conflict(&[]), None);
        let run = ReadingScope::enter_named(ReadingMode::Default, named);
        assert_eq!(
            take_load_readings(&[TOTAL_ALONE_STATES_NOTHING]),
            [at_least_one]
        );
        assert_eq!(
            run.opened(),
            Some(OpenPoint::at(at_least_one.parameter).into())
        );
        let agreeing =
            NamedReadings::from_ids(&["kk:t464-total-attribute-alone#states-nothing"]).unwrap();
        assert_eq!(agreeing.load_conflict(&[TOTAL_ALONE_STATES_NOTHING]), None);
        let run = ReadingScope::enter_named(ReadingMode::Strict, agreeing);
        assert_eq!(
            take_load_readings(&[TOTAL_ALONE_STATES_NOTHING]),
            [TOTAL_ALONE_STATES_NOTHING]
        );
        assert_eq!(run.opened(), None);
    }

    /// A symbol in t400's reach written `functional{}()` has at most one value under t400's
    /// `one-value` or t397's `functional-axiom`, either sufficing, so every site asking t400's
    /// at-most part asks the pair (ruling a8, 2026-12-02): the collection hooks, unification and
    /// matching through [`constructor_one_value_answer`], the symbolic deciders through
    /// [`value_count_decides_symbolically_at`]. Default records both; strict stops at both points
    /// together ([`answer_either`]); a strict run naming either alone reads that one alone;
    /// a symbolic decider in strict mode answers no without stopping (t400's `at-least-one` has
    /// no code path, so no run names it and that case is not reached here). The contrast, a reading asked
    /// alone (no `functional{}()`), stays open where the other reading of the pair is named.
    #[test]
    fn a_functional_symbol_in_t400s_reach_rests_on_either_reading_of_the_pair() {
        use ValueCountReading::{ConstructorOneValue, FunctionalAxiom};
        let named = |id: &str| NamedReadings::from_ids(&[id]).unwrap();
        for stop in [FunctionalAxiom, ConstructorOneValue] {
            {
                let run = ReadingScope::enter(ReadingMode::Default);
                assert_eq!(constructor_one_value_answer(stop, true), Answer::Read);
                let readings = run.readings();
                assert!(
                    readings.contains(&FUNCTIONAL_AXIOM) && readings.contains(&ONE_VALUE),
                    "{stop:?}: {readings:?}"
                );
            }
            {
                // Open at both points together, whichever the symbol's chosen reading names.
                let both = OpenPoints::of([FunctionalAxiom.point(), ConstructorOneValue.point()]);
                let run = ReadingScope::enter(ReadingMode::Strict);
                assert_eq!(constructor_one_value_answer(stop, true), Answer::Open);
                assert_eq!(run.opened(), both, "{stop:?}");
                assert_eq!(Some(value_count_stop_point(stop, true)), both);
                // Asked alone (no `functional{}()`), the stop is at the reading's point only.
                assert_eq!(value_count_stop_point(stop, false), stop.point());
            }
            for (id, reading) in [
                ("kk:t400-ctor-functional#one-value", ONE_VALUE),
                (
                    "kk:t397-functional-attribute-alone#functional-axiom",
                    FUNCTIONAL_AXIOM,
                ),
            ] {
                let run = ReadingScope::enter_named(ReadingMode::Strict, named(id));
                assert_eq!(constructor_one_value_answer(stop, true), Answer::Read);
                assert!(value_count_decides_symbolically_at(stop, true));
                assert_eq!(run.readings(), [reading], "{stop:?} {id}");
                assert_eq!(run.opened(), None);
            }
            {
                let run = ReadingScope::enter(ReadingMode::Strict);
                assert!(!value_count_decides_symbolically_at(stop, true));
                assert_eq!(run.opened(), None);
            }
        }
        let run = ReadingScope::enter_named(
            ReadingMode::Strict,
            named("kk:t397-functional-attribute-alone#functional-axiom"),
        );
        assert_eq!(
            constructor_one_value_answer(ConstructorOneValue, false),
            Answer::Open
        );
        assert_eq!(
            run.opened(),
            Some(OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT.into())
        );
    }

    /// A set of open points holds each point once, whatever the order it was given in; a set
    /// of one is written as its point is, and equals that point alone.
    #[test]
    fn a_set_of_open_points_is_a_set() {
        let signedness = OpenPoint::BYTES_MINT_ARGUMENT_SIGNEDNESS;
        let blocks = OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT;
        let one = OpenPoints::from(signedness);
        assert_eq!(one.to_string(), signedness.to_string());
        assert_eq!(one.single(), Some(signedness));
        assert_eq!(one, signedness);
        assert!(one != blocks);
        let both = OpenPoints::of([blocks, signedness, blocks]).unwrap();
        assert_eq!(both, OpenPoints::of([signedness, blocks]).unwrap());
        assert_eq!(both.iter().count(), 2);
        assert!(both.contains(signedness) && both.contains(blocks));
        assert!(!one.contains(blocks));
        assert_eq!(both.single(), None);
        // A set of two is at neither point alone.
        assert!(both != signedness && both != blocks);
        let names: Vec<String> = both.iter().map(|point| point.to_string()).collect();
        assert_eq!(both.to_string(), names.join(", "));
        assert_eq!(OpenPoints::of([]), None);
        // The frontend rows are points of a set too (`OpenPoint::listed`).
        if let Some(frontend) = FRONTEND_PARAMETERS.first() {
            let point = OpenPoint::listed(&ParameterReading {
                parameter: frontend.name,
                reading: frontend.readings.first().copied().unwrap_or_default(),
            });
            let set = OpenPoints::of([point, signedness]).unwrap();
            assert!(set.contains(point) && set.contains(signedness));
            assert_eq!(OpenPoints::from(point), point);
        }
    }

    /// A joint stop and alternatives at the same points are different stops: the one needs a
    /// reading of each point, the other of any one. Both list the same points alike, whatever
    /// the order given; a joint stop of one point is the set of that point.
    #[test]
    fn a_joint_stop_is_not_a_stop_at_alternatives() {
        let alternatives = OpenPoints::of([
            OpenPoint::BYTES_MINT_ARGUMENT_SIGNEDNESS,
            OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT,
        ])
        .unwrap();
        let registry: Vec<OpenPoint> = alternatives.iter().collect();
        let joint = OpenPoints::joint(registry.iter().rev().copied()).unwrap();
        assert!(joint.is_joint() && !alternatives.is_joint());
        assert_ne!(joint, alternatives);
        assert_eq!(joint.iter().collect::<Vec<_>>(), registry);
        assert_eq!(joint.single(), None);
        assert_eq!(joint.to_string(), alternatives.to_string());
        let one = OpenPoints::joint([registry[0], registry[0]]).unwrap();
        assert!(!one.is_joint());
        assert_eq!(one, OpenPoints::from(registry[0]));
        assert_eq!(OpenPoints::joint([]), None);
    }

    /// [`OpenPoints::kind`]: a joint stop at a point and at one that bears under it
    /// ([`BEARS_UNDER`]) is conditional, needing the first outright and the second only where the
    /// first takes another reading than `hook-carries`; the same points as alternatives stay
    /// alternatives, with no condition. A joint stop at points neither bears under is joint
    /// (contrast), and a set of one has no kind.
    #[test]
    fn a_joint_stop_at_a_point_and_one_bearing_under_it_is_conditional() {
        let hook = OpenPoint::HOOK_AT_DECLARED_SORT;
        let blocks = OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT;
        let conditional = OpenPoints::joint([blocks, hook]).unwrap();
        assert_eq!(conditional.kind(), Some(OpenPointsKind::Conditional));
        assert_eq!(
            conditional.conditions().collect::<Vec<_>>(),
            [(blocks, hook, HOOK_CARRIES)]
        );
        assert_eq!(conditional.needed_outright().collect::<Vec<_>>(), [hook]);
        let alternatives = OpenPoints::of([blocks, hook]).unwrap();
        assert_eq!(alternatives.kind(), Some(OpenPointsKind::Alternatives));
        assert_eq!(alternatives.conditions().count(), 0);
        let signedness = OpenPoint::BYTES_MINT_ARGUMENT_SIGNEDNESS;
        let joint = OpenPoints::joint([signedness, blocks]).unwrap();
        assert_eq!(joint.kind(), Some(OpenPointsKind::Joint));
        assert_eq!(joint.needed_outright().count(), 2);
        assert_eq!(OpenPoints::from(hook).kind(), None);
    }

    /// [`PendingReads::stop_jointly`]: work done provisionally that asked two points stops a
    /// strict run once, at the joint set of both, recording nothing. A default run does not stop there and takes both by
    /// [`PendingReads::record`]; work that takes no reading neither stops nor records.
    #[test]
    fn a_step_asking_two_points_stops_a_strict_run_once_at_both_jointly() {
        let signedness = OpenPoint::BYTES_MINT_ARGUMENT_SIGNEDNESS;
        let blocks = OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT;
        let unsigned = parameter_reading!(OpenPoint::BYTES_MINT_ARGUMENT_SIGNEDNESS, UNSIGNED);
        let applied =
            parameter_reading!(OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT, APPLIED_BLOCKS);
        let registry: Vec<OpenPoint> = OpenPoints::of([signedness, blocks])
            .unwrap()
            .iter()
            .collect();
        let asked: Vec<(OpenPoint, ParameterReading)> = registry
            .iter()
            .rev()
            .map(|point| {
                (
                    *point,
                    if *point == signedness {
                        unsigned
                    } else {
                        applied
                    },
                )
            })
            .collect();
        let step = || {
            provisionally(|| {
                asked
                    .iter()
                    .all(|(point, reading)| answer(*point, &[*reading]) == Answer::Read)
            })
        };
        let joint = OpenPoints::joint(asked.iter().map(|(point, _)| *point)).unwrap();
        {
            let before = stops();
            let run = ReadingScope::enter(ReadingMode::Strict);
            let (taken, pending) = step();
            assert!(taken);
            assert!(pending.stop_jointly());
            assert_eq!(run.opened(), Some(joint));
            assert_eq!(stopped_since(&before), Some(joint));
            assert_eq!(run.readings(), Vec::new());
        }
        {
            let run = ReadingScope::enter(ReadingMode::Default);
            let (_, pending) = step();
            assert!(!pending.stop_jointly());
            assert!(pending.record());
            assert_eq!(run.opened(), None);
            let mut both = vec![unsigned, applied];
            both.sort();
            assert_eq!(run.readings(), both);
        }
        {
            let work = ReadingScope::withholding();
            let (_, pending) = step();
            assert!(!pending.stop_jointly());
            assert!(!pending.record());
            assert_eq!(work.opened(), None);
            assert_eq!(work.readings(), Vec::new());
        }
    }

    /// [`functional_axiom_would_stop`] says, asking nothing, where [`functional_axiom_answer`]
    /// stops: a strict run's own scope, unless its named readings take `functional-axiom`; and
    /// asks built by [`PendingReads::of_point`] stop such a run once, jointly, at t397's point and
    /// t03's (`rewrite::apply`'s `functional_axiom_joint_stop`), taking no reading.
    #[test]
    fn a_strict_run_that_would_stop_at_the_functional_axiom_stops_jointly_beside_it() {
        let meaning = OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING;
        let blocks = OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT;
        let applied =
            parameter_reading!(OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT, APPLIED_BLOCKS);
        let asks = || {
            let mut asks = PendingReads::of_point(meaning, &[FUNCTIONAL_AXIOM]);
            asks.absorb(PendingReads::of_point(blocks, &[applied]));
            asks
        };
        {
            let before = stops();
            let run = ReadingScope::enter(ReadingMode::Strict);
            assert!(functional_axiom_would_stop());
            assert_eq!(stopped_since(&before), None);
            assert_eq!(run.opened(), None);
            assert!(asks().stop_jointly());
            let joint = OpenPoints::joint([meaning, blocks]).unwrap();
            assert!(joint.is_joint());
            assert_eq!(run.opened(), Some(joint));
            assert_eq!(run.readings(), Vec::new());
        }
        {
            let run = ReadingScope::enter_named(
                ReadingMode::Strict,
                NamedReadings::from_ids(&["kk:t397-functional-attribute-alone#functional-axiom"])
                    .unwrap(),
            );
            assert!(!functional_axiom_would_stop());
            assert_eq!(run.opened(), None);
        }
        {
            let _run = ReadingScope::enter(ReadingMode::Default);
            assert!(!functional_axiom_would_stop());
            assert!(!asks().stop_jointly());
        }
        {
            let _work = ReadingScope::withholding();
            assert!(!functional_axiom_would_stop());
        }
        assert!(!functional_axiom_would_stop());
    }

    /// A stop open at a point and at one that bears only under a reading of it ([`BEARS_UNDER`])
    /// lists the first before the second, against the registry's row order
    /// (rule-blocks-with-undefined-result's row precedes hook-at-declared-sort's), and names it
    /// where one point is named ([`OpenPoints::first`]); the set is the same however it is
    /// built. Two points neither bears under keep the row order (contrast).
    #[test]
    fn a_stop_lists_the_point_another_bears_under_first() {
        let hook = OpenPoint::HOOK_AT_DECLARED_SORT;
        let blocks = OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT;
        assert!(OpenPoints::row(blocks) < OpenPoints::row(hook));
        let both = OpenPoints::of([blocks, hook]).unwrap();
        assert_eq!(both, OpenPoints::of([hook, blocks]).unwrap());
        assert_eq!(both.iter().collect::<Vec<_>>(), [hook, blocks]);
        assert_eq!(both.first(), hook);
        assert_eq!(both.to_string(), format!("{hook}, {blocks}"));
        let signedness = OpenPoint::BYTES_MINT_ARGUMENT_SIGNEDNESS;
        let independent = OpenPoints::of([signedness, blocks]).unwrap();
        let mut rows = [signedness, blocks];
        rows.sort_by_key(|point| OpenPoints::row(*point));
        assert_eq!(independent.iter().collect::<Vec<_>>(), rows);
    }

    /// [`BEARS_UNDER`] has no cycle, so [`OpenPoints::iter`] lists every set: the set of all its
    /// points is listed whole, each pair in its order.
    #[test]
    fn bears_under_has_no_cycle() {
        let all = OpenPoints::of(BEARS_UNDER.iter().flat_map(|&(a, b, _)| [a, b])).unwrap();
        let listed: Vec<OpenPoint> = all.iter().collect();
        assert_eq!(listed.len(), all.iter().count());
        for &(dependent, under, reading) in BEARS_UNDER {
            assert!(
                under.parameter().readings.contains(&reading),
                "{reading} is a reading of {under}"
            );
            let at = |point| listed.iter().position(|&p| p == point).unwrap();
            assert!(at(under) < at(dependent), "{under} before {dependent}");
        }
    }

    /// [`answer_either`]: an answer that holds under either of two alternatives (the registry's
    /// default of bytes-mint-signedness, `unsigned`, or that of rule-blocks-with-undefined-result,
    /// `applied-blocks`) is read in default mode with both recorded; a strict run stops at the
    /// set of both points. A run that names one alternative's reading passes in either mode and
    /// records that one alone; one that names the other reading of a point stops (strict) at the
    /// other point alone, or (default) records the other alternative alone. Work that takes no
    /// reading withholds.
    #[test]
    fn an_answer_open_at_a_set_stops_at_the_set_and_passes_on_either_reading() {
        let signedness = OpenPoint::BYTES_MINT_ARGUMENT_SIGNEDNESS;
        let blocks = OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT;
        let unsigned = parameter_reading!(OpenPoint::BYTES_MINT_ARGUMENT_SIGNEDNESS, UNSIGNED);
        let applied =
            parameter_reading!(OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT, APPLIED_BLOCKS);
        let either = || answer_either(&[(signedness, &[unsigned]), (blocks, &[applied])]);
        let both = OpenPoints::of([signedness, blocks]).unwrap();
        let named = |id: &str| NamedReadings::from_ids(&[id]).unwrap();
        let unsigned_named = named("kk:t538-bytes-mint-signedness#unsigned");
        let signed_named = named("kk:t538-bytes-mint-signedness#signed");

        // Unnamed: default reads both, strict stops at the set.
        {
            let run = ReadingScope::enter(ReadingMode::Default);
            assert_eq!(either(), Answer::Read);
            assert_eq!(run.readings(), [unsigned, applied]);
            assert_eq!(run.opened(), None);
        }
        {
            let before = stops();
            let run = ReadingScope::enter(ReadingMode::Strict);
            assert_eq!(either(), Answer::Open);
            assert_eq!(run.opened(), Some(both));
            assert_eq!(stopped_since(&before), Some(both));
            assert_eq!(run.readings(), Vec::new());
        }
        // Naming the reading that restores the answer at one point passes, recording only it.
        for mode in [ReadingMode::Strict, ReadingMode::Default] {
            let run = ReadingScope::enter_named(mode, unsigned_named.clone());
            assert_eq!(either(), Answer::Read, "{mode:?}");
            assert_eq!(run.readings(), [unsigned], "{mode:?}");
            assert_eq!(run.opened(), None, "{mode:?}");
        }
        // Naming the other reading of one point leaves the other point alone open.
        {
            let run = ReadingScope::enter_named(ReadingMode::Strict, signed_named.clone());
            assert_eq!(either(), Answer::Open);
            assert_eq!(run.opened(), Some(blocks.into()));
            assert_eq!(run.readings(), Vec::new());
        }
        {
            let run = ReadingScope::enter_named(ReadingMode::Default, signed_named.clone());
            assert_eq!(either(), Answer::Read);
            assert_eq!(run.readings(), [applied]);
        }
        // Where the run names another reading at every alternative's point, no alternative
        // restores the answer: the run stops, in either mode, at the whole set.
        {
            let run = ReadingScope::enter_named(ReadingMode::Default, signed_named);
            assert_eq!(answer_either(&[(signedness, &[unsigned])]), Answer::Open);
            assert_eq!(run.opened(), Some(signedness.into()));
            assert_eq!(run.readings(), Vec::new());
        }
        // Work that must hold in every reading takes none.
        {
            let _run = ReadingScope::enter(ReadingMode::Default);
            let withholding = ReadingScope::withholding();
            assert_eq!(either(), Answer::Withhold);
            assert_eq!(withholding.opened(), None);
        }
        // Provisional work notes the alternatives and its caller asks them where it answers:
        // a default run records both, a strict run asks nothing and recomputes.
        {
            let run = ReadingScope::enter(ReadingMode::Default);
            let (answered, pending) = provisionally(either);
            assert_eq!(answered, Answer::Read);
            assert_eq!(run.readings(), Vec::new());
            assert!(pending.record());
            assert_eq!(run.readings(), [unsigned, applied]);
        }
        {
            let run = ReadingScope::enter(ReadingMode::Strict);
            let (answered, pending) = provisionally(either);
            assert_eq!(answered, Answer::Read);
            assert!(!pending.record());
            assert_eq!((run.opened(), run.readings()), (None, Vec::new()));
        }
        {
            let run = ReadingScope::enter_named(ReadingMode::Strict, unsigned_named);
            let (_, pending) = provisionally(either);
            assert!(pending.record());
            assert_eq!(run.readings(), [unsigned]);
        }
    }
}
