//! Open points: the named parameters of KCore's registry (`kcore/open-points.toml`), each a
//! place where K's text admits several readings of a step, and how a run reads one.
//!
//! Each such place is a [`Parameter`]: a stable name, the catalogue entry that rules on it
//! (provenance only), and its [`Choice`]: a default reading, a policy
//! that picks one reading per instance, or undecided. The readings themselves are the entry's
//! `[[reading]]` tables (`krs/semantics/kore/texts/<dir>/entry.toml`); [`PARAMETERS`] mirrors
//! the registry and names none but those.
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
//! - [`ReadingMode::Explore`] runs under an [`Assignment`] of readings to parameters, the building
//!   block of a comparison of the readings' ends: a step at an assigned parameter takes its
//!   assigned reading, which may be any reading of the entry, decided or not; a step at an
//!   unassigned one stops as in strict mode and the scope records the point as needed
//!   ([`ReadingScope::needed`]). Where the step's code computes no answer under the assigned
//!   reading, the scope records a gap ([`ExploreGap`]) and the step goes on as work that must
//!   hold in every reading does, taking none. An assigned `rest` that a step answers by leaving
//!   the instance unevaluated or undecided (a hook's application, a set holding an element
//!   twice, a match against one, an open region's condition) is an answer, recorded as default
//!   mode records it, and no gap. Under the empty assignment a run stops exactly where a strict
//!   run does.
//!
//! A run stops so at an undecided parameter in strict and default mode. The mode is the innermost
//! open [`ReadingScope`] on the thread; with none open a step stops so too, so that no step runs
//! on a reading no one records.

use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet},
    marker::PhantomData,
};

/// A place where a step depends on one of KCore's named parameters ([`PARAMETERS`]).
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct OpenPoint {
    /// The parameter's registry name ([`Parameter::name`]).
    pub parameter: &'static str,
}

impl OpenPoint {
    /// kk:t03-applied-rule-blocks: whether a rule whose left side matches and whose `requires`
    /// holds, but whose right side (read without its `ensures`) has no value there, blocks the
    /// rules of a larger priority number. Where such an application is the only one its priority
    /// group has at some instances and a rule of a larger number could apply there, the
    /// instances have no successor under `applied-blocks` and that rule's under
    /// `undefined-rhs-does-not-block` (`rewrite::step`).
    pub const RULE_BLOCKS_WITH_UNDEFINED_RESULT: Self = Self {
        parameter: "rule-blocks-with-undefined-result",
    };

    /// kk:t207-hook-result-sort: what a collection hook gives at a sort other than its library
    /// sort. At a cell `Set` collection's sort ((5)) and at any other `SET.Set` sort that is not
    /// the library's ((7)), the concatenation of two sets with an element in common is no value
    /// under one reading and a value under another.
    pub const HOOK_AT_DECLARED_SORT: Self = Self {
        parameter: "hook-at-declared-sort",
    };

    /// kk:t410-two-priority-attributes: the number of a rewrite axiom whose priority attributes
    /// state two or more numbers, where the order of the rewrite axioms at the run's sort differs
    /// between them (`rule_order`).
    pub const RULE_WITH_TWO_PRIORITIES: Self = Self {
        parameter: "rule-with-two-priorities",
    };

    /// kk:t424-rewrite-owise-beside-another-priority: the number of a rewrite axiom marked
    /// `owise{}()` beside a priority of another number, where the order of the rewrite axioms at
    /// the run's sort differs between the two (`rule_order`).
    pub const RULE_OWISE_BESIDE_PRIORITY: Self = Self {
        parameter: "rule-owise-beside-priority",
    };

    /// kk:t125-req-or: whether a rewrite rule's `requires` that denotes two values, `true` and
    /// `false`, holds. Met where the condition slot's encoding `\equals{Bool, S}(P, true)` holds
    /// a connective `P` with a term in a predicate position that may denote several values
    /// (`\or(X >Int 0, X <Int -5)`), which krust reads as "`P` holds", `true` among its values
    /// (`rule::RequiresReads`, `rewrite::apply`).
    pub const REQUIRES_OF_SEVERAL_VALUES_OR: Self = Self {
        parameter: "requires-of-several-values-or",
    };

    /// kk:t307-req-predicate-at-bool: whether a rewrite rule's `requires` that is a predicate at
    /// Bool, denoting nothing or both Booleans, holds where it denotes both. Met where the
    /// condition slot's encoding `\equals{Bool, S}(P, true)` holds such a `P` (`#Ceil`, `#Top`,
    /// an equality), which krust reads as "`P` holds" (`rule::RequiresReads`, `rewrite::apply`).
    pub const REQUIRES_PREDICATE_AT_BOOL: Self = Self {
        parameter: "requires-predicate-at-bool",
    };

    /// kk:t425-eq-owise-beside-another-priority: the number of a function equation marked
    /// `owise{}()` beside a priority of another number N, where at an application it and an
    /// equation of its function whose number lies between N and 200 both may apply
    /// (`simplify::scan`). Its policy `least-candidate` gives it the less of the two.
    pub const EQUATION_OWISE_BESIDE_PRIORITY: Self = Self {
        parameter: "equation-owise-beside-priority",
    };

    /// kk:t427-mint-literal-width: the element of a machine-integer literal whose integer the
    /// width cannot hold, outside `[-2^(W-1), 2^W)` (`literal`, `term::mint_literal_open`).
    pub const MINT_LITERAL_OUT_OF_RANGE: Self = Self {
        parameter: "mint-literal-out-of-range",
    };

    /// kk:t214-eq-nonexec-owise: whether a non-executable function equation takes part in the
    /// order of its function's equations beside an `owise` one. Where an `owise` equation
    /// applies to an application that a non-executable sibling its premise does not exclude
    /// may match, whether the `owise` equation states its value there rests on this point: a
    /// default-mode run takes `in-order` and records it, so the `owise` equation states nothing
    /// there, and a strict run stops (`rule::NonexecutableSiblings`, `simplify::scan`).
    pub const EQUATION_NONEXECUTABLE_BESIDE_OWISE: Self = Self {
        parameter: "equation-nonexecutable-beside-owise",
    };

    /// kk:t202-int-pow-negative: `A ^Int B` at `B < 0`, for every base. The text states no value
    /// there and no absence of one; at `|A| = 1` it is read either way (`builtin::int_pow`, and
    /// the symbolic readers of the power's domain and value).
    pub const INT_POW_NEGATIVE: Self = Self {
        parameter: "int-pow-negative",
    };

    /// kk:t208-int-powmod-negative: `A ^%Int B C` at `B < 0` and `C` not 0, which is
    /// `(A ^Int B) %Int C` and so carries [`Self::INT_POW_NEGATIVE`]'s question; its policy picks
    /// as that parameter's does at the same `A` and `B` (`builtin::int_powmod`).
    pub const INT_POWMOD_NEGATIVE: Self = Self {
        parameter: "int-powmod-negative",
    };

    /// kk:t356-list-off-range: a `LIST` operation off the indices its prose describes:
    /// `range` past the list or at a negative count, `L[i]` off the list, `L[i <- v]` and
    /// `updateList` at an index off the list or at a negative one (counted from the end or
    /// not, (4)), `makeList` at a negative length (`builtin::list`, and the symbolic reader of
    /// `L[i]`'s domain).
    pub const LIST_OFF_RANGE: Self = Self {
        parameter: "list-off-range",
    };

    /// kk:t441-mint-division-by-zero: `/sMInt`, `%sMInt`, `/uMInt` and `%uMInt` at a zero
    /// divisor (`builtin::mint`).
    pub const MINT_DIVISION_BY_ZERO: Self = Self {
        parameter: "mint-division-by-zero",
    };

    /// kk:t174-chr-off-range: `chrChar` at a number that is no code point, and `ordChar` at a
    /// string that is not one code point (`builtin::string`).
    pub const CHR_ORD_OFF_RANGE: Self = Self {
        parameter: "chr-ord-off-range",
    };

    /// kk:t206-collection-order-choice (4): `choice` of an empty `Set` or `Map`
    /// (`builtin::set`, `builtin::map`).
    pub const COLLECTION_ORDER_AND_CHOICE: Self = Self {
        parameter: "collection-order-and-choice",
    };

    /// kk:t451-collection-member-order (kk:t206-collection-order-choice (3) and (5)): the member
    /// `choice` gives of a `Set` or a `Map` of two or more items, and the order (and, for
    /// `values`, the multiplicity) in which `Set2List`, `keys_list` and `values` list two or more
    /// items (`builtin`'s `member_order`).
    pub const COLLECTION_MEMBER_ORDER: Self = Self {
        parameter: "collection-member-order",
    };

    /// kk:t355-rangemap-off-domain: `M [ K ]` and `find_range(M, K)` at a key `M` does not
    /// bind, and the concatenation of two range maps whose ranges overlap (`builtin::rangemap`).
    pub const RANGEMAP_OFF_DOMAIN: Self = Self {
        parameter: "rangemap-off-domain",
    };

    /// kk:t469-rangemap-element-choice-writings (3): `R r|-> V` at a range that holds no key,
    /// empty or reversed (`builtin::rangemap`).
    pub const RANGEMAP_EMPTY_RANGE_ELEMENT: Self = Self {
        parameter: "rangemap-empty-range-element",
    };

    /// kk:t469-rangemap-element-choice-writings (4): whether `choice(M)` gives a key or a range
    /// (`builtin::rangemap`).
    pub const RANGEMAP_CHOICE_KEY_OR_RANGE: Self = Self {
        parameter: "rangemap-choice-key-or-range",
    };

    /// kk:t469-rangemap-element-choice-writings (4): `choice(.RangeMap)` (`builtin::rangemap`).
    pub const RANGEMAP_CHOICE_EMPTY: Self = Self {
        parameter: "rangemap-choice-empty",
    };

    /// kk:t716-rangemap-choice-which-key: which key `choice(M)` gives, under
    /// rangemap-choice-key-or-range's `choice-key`, at a map that binds two or more keys
    /// (`builtin::rangemap`), decided `rest`.
    pub const RANGEMAP_CHOICE_WHICH_KEY: Self = Self {
        parameter: "rangemap-choice-which-key",
    };

    /// kk:t733-string-count-overlap: `countAllOccurrences(S, N)` where the occurrences of `N` at
    /// every index of `S` outnumber those found left to right, each search resuming after the
    /// previous match (`builtin::string`), decided `rest`.
    pub const STRING_COUNT_OVERLAPPING_OCCURRENCES: Self = Self {
        parameter: "string-count-overlapping-occurrences",
    };

    /// kk:t785-replace-overlap: `replaceAll(S, N, R)` at a nonempty `N` two of whose occurrences
    /// in `S` share a code point, where taking the occurrences from the left without overlap and
    /// sizing the result from every occurrence give different Strings (`builtin::string`'s
    /// `replace_all`). A departure decided `rest`: a default-mode run takes krust's own value,
    /// the disjoint matches (the mutant `consume-disjoint-matches`), and records it; a strict run
    /// stops there, and work that must hold in every reading withholds.
    pub const STRING_REPLACE_OVERLAPPING_OCCURRENCES: Self = Self {
        parameter: "string-replace-overlapping-occurrences",
    };

    /// kk:t469-rangemap-element-choice-writings (5): whether contiguous ranges of one value,
    /// written apart, are one range, as `size` and `find_range` observe (`builtin::rangemap`).
    pub const RANGEMAP_CONTIGUOUS_SPLIT_WRITING: Self = Self {
        parameter: "rangemap-contiguous-split-writing",
    };

    /// kk:t442-float-nonpositive-format-field: `roundFloat`, `Int2Float`, `maxValueFloat` and
    /// `minValueFloat` at a precision or an exponent width that is not positive
    /// (`builtin::float`).
    pub const FLOAT_FORMAT_NONPOSITIVE_FIELD: Self = Self {
        parameter: "float-format-nonpositive-field",
    };

    /// kk:t525-float-bounds-no-positive-datum, point min-no-positive-datum: `minValueFloat(1, 1)`,
    /// the smallest positive finite value of `p1x1`, whose finite data are its two zeros
    /// (`builtin::float`).
    pub const FLOAT_MIN_VALUE_OFF_DOMAIN: Self = Self {
        parameter: "float-min-value-off-domain",
    };

    /// kk:t144-float-comparisons: `<Float`, `<=Float`, `>Float`, `>=Float` and `==Float` with an
    /// operand that is the token `Infinity` or `-Infinity` and no NaN operand, but `<Float` and
    /// `>Float` of a token with itself: which value the token names (`builtin::float`).
    /// `isInfinite`, which has no hook, reaches the point only through the comparisons of its
    /// equation (kk:t147-float-defined-ops, the row float-isinfinite-at-infinity-tokens, whose
    /// readings are this entry's).
    pub const FLOAT_INFINITY_TOKEN_ORDER: Self = Self {
        parameter: "float-infinity-token-order",
    };

    /// kk:t290-float-literal-neg-zero: which zero a Float token of value 0 names, where an answer
    /// rests on it: `signFloat` of a zero token, and a hook result whose datum differs between
    /// the two zeros an operand token may name (`builtin::float`, `at_zero_operand_signs`).
    /// Comparisons with `==Float` and the orders at a zero, and the value 0, are stated under
    /// every reading and read nothing.
    pub const FLOAT_ZERO_LITERAL_SIGN: Self = Self {
        parameter: "float-zero-literal-sign",
    };

    /// kk:t90-float-literal-forms, point `out-of-range-literal`: a Float literal above range
    /// (IEEE 754 overflows at its exact value) names no value the text states (`rest`), so an
    /// answer that computes with it, or compares, identifies or separates it with another value,
    /// rests on the row (`builtin::float`, `term::float_class`). A default-mode run takes
    /// krust's own pick there, [`OVERFLOW_TO_INFINITY`], at each such step and records it.
    pub const FLOAT_LITERAL_ABOVE_RANGE: Self = Self {
        parameter: "float-literal-above-range",
    };

    /// kk:t445-bytes2int-empty: `Bytes2Int` at `.Bytes` (`builtin::bytes`).
    pub const BYTES_TO_INT_EMPTY: Self = Self {
        parameter: "bytes-to-int-empty",
    };

    /// kk:t538-bytes-mint-signedness: which integer an `MInt` argument of `getMInt`,
    /// `updateMInt`, `substrMInt`, `replaceAtMInt`, `padLeftMInt` or `padRightMInt` stands for,
    /// at a machine integer whose top bit is 1, where its unsigned and signed values differ
    /// (`builtin::bytes`).
    pub const BYTES_MINT_ARGUMENT_SIGNEDNESS: Self = Self {
        parameter: "bytes-mint-argument-signedness",
    };

    /// kk:t178-replaceat-end-bound: `replaceAtBytes(DEST, INDEX, SRC)` at `0 <= INDEX` with
    /// `INDEX + N` the length of `DEST` (`N` that of `SRC`) (`builtin::bytes`).
    pub const REPLACEAT_END_BOUND: Self = Self {
        parameter: "replaceat-end-bound",
    };

    /// kk:t447-replaceat-memset-negative-start: `replaceAtBytes(DEST, INDEX, SRC)` at `N >= 1`
    /// with `INDEX < 0` and `0 <= INDEX + N < L` (`N` the length of `SRC`, `L` that of `DEST`)
    /// (`builtin::bytes`), where a default-mode run takes `no-value` and records it. The entry's
    /// `memsetBytes` half has no evaluator and meets no point.
    pub const BYTES_NEGATIVE_START: Self = Self {
        parameter: "bytes-negative-start",
    };

    /// kk:t448-replaceat-empty-off-range: `replaceAtBytes(DEST, INDEX, SRC)` at an empty `SRC`
    /// with `INDEX < 0` or `INDEX > L` (`L` the length of `DEST`) (`builtin::bytes`). Its default
    /// `rest` names no value, so no run computes one there: a default-mode run takes `rest`,
    /// records it, and leaves the application unevaluated, its definedness unknown, which holds
    /// under every interpretation; a strict run stops.
    pub const REPLACEAT_EMPTY_OFF_RANGE: Self = Self {
        parameter: "replaceat-empty-off-range",
    };

    /// kk:t440-hookless-token-dv: what a domain value of a sort declared with
    /// `hasDomainValues{}()`, no `hook{}()` and no sort parameter denotes: whether two of
    /// different texts are apart ((a)) and whether each is exactly one element ((b)). A step
    /// whose outcome rests on either reads it (`crate::hookless`).
    pub const HOOKLESS_TOKEN_LITERAL: Self = Self {
        parameter: "hookless-token-literal",
    };

    /// kk:t104-kseq-attributes: whether K's sequences are free, and in particular (c), whether
    /// every element of `SortK{}` is a finite sequence. The written KORE carries (b), kseq's
    /// injectivity and its distinctness from dotk, through `constructor{}()` under every reading
    /// of kk:t396-ctor-attribute-alone wherever no sentence equates their terms, and no attribute
    /// carries (c) ([ruling.kore]). A step that refutes `X = t` by a rigid cycle through a `kseq`
    /// application (`term::head::RigidCycle::through_k_sequence`) rests on (c), and reads it
    /// ([`K_SEQUENCE_FREE_SEQUENCES`]).
    pub const K_SEQUENCE_FREENESS: Self = Self {
        parameter: "k-sequence-freeness",
    };

    /// kk:t464-total-attribute-alone: what `total{}()` on a symbol without `function{}()`,
    /// `functional{}()` or `constructor{}()` states of its applications. krust takes the weakest
    /// reading, `states-nothing` (`definition::symbol_attributes`), which claims nothing the
    /// default `at-least-one` does not; a definition with such a symbol records it once, at load
    /// ([`crate::definition::BackendDefinition::load_readings`]). No step stops at it
    /// ([`load_reading_withholds_only`]).
    pub const TOTAL_ATTRIBUTE_MEANING: Self = Self {
        parameter: "total-attribute-meaning",
    };

    /// kk:t493-injective-attribute-alone: what `injective{}()` states of a symbol's applications
    /// at a symbol written without `function{}()` or with `anywhere{}()` (ruling a8,
    /// 2026-11-28; `term::SymbolAttributes::injective_in_attribute_row_scope`); at a
    /// `function{}()` without `anywhere{}()` the row does not reach the attribute. krust takes
    /// the weakest reading, `attribute-only` (`term::SymbolAttributes::head_role`: the attribute
    /// states nothing), which claims nothing the default `unique-output` does not; a definition
    /// with such a symbol and no one value known of it records it once, at load. No step stops
    /// at it ([`load_reading_withholds_only`]).
    pub const INJECTIVE_ATTRIBUTE_MEANING: Self = Self {
        parameter: "injective-attribute-meaning",
    };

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
    pub const FUNCTIONAL_ATTRIBUTE_MEANING: Self = Self {
        parameter: "functional-attribute-meaning",
    };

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
    pub const CONSTRUCTOR_TERM_VALUE_COUNT: Self = Self {
        parameter: "constructor-term-value-count",
    };

    /// kk:t491-anywhere-production-value: whether an application of a `value-production`
    /// symbol that no equation reduces denotes a value of its sort (`is-value`) or may denote
    /// nothing (`may-denote-nothing`). The definedness discharge of such an application at a
    /// head whose definedness no written sentence states reads `is-value`
    /// (`BackendDefinition::irreducible_application_is_defined`); a definition with such a head
    /// records the reading once, at load ([`crate::definition::BackendDefinition::load_readings`]),
    /// and every default-mode run over it carries it ([`take_load_readings`]). A strict run stops
    /// at it, and an Explore run that does not assign it needs it, where a step rests on it: a
    /// run-time use of the discharge, or a step by a rule whose definedness the load discharged
    /// through it ([`rests_on_load_reading`]). `is-value` is the registry's decided default.
    pub const ANYWHERE_PRODUCTION_VALUE: Self = Self {
        parameter: "anywhere-production-value",
    };

    /// kk:t143-float-special-operands, point abs-zero: `absFloat` of `0.0` or `-0.0`, of either
    /// format krust computes (`builtin::float`).
    pub const FLOAT_ABS_ZERO: Self = Self {
        parameter: "float-abs-zero",
    };

    /// kk:t143-float-special-operands, point neg-zero: `--Float` of a zero other than binary64's
    /// `0.0`, whose negation `domains.md`:1554 states (`builtin::float`).
    pub const FLOAT_NEG_ZERO: Self = Self {
        parameter: "float-neg-zero",
    };

    /// kk:t143-float-special-operands, point float2int-non-finite: `Float2Int` of a NaN or an
    /// infinity (`builtin::float`), decided `rest`. `FLOAT.float2int` is `total` (the row cites
    /// kk:t296, a total hooked symbol having exactly one value), so the application there is an
    /// integer the definition does not name, left unevaluated and named by this point: a
    /// default-mode run records it as krust's pick [`UNSPECIFIED`], and a strict run stops.
    pub const FLOAT_TO_INT_NON_FINITE: Self = Self {
        parameter: "float-to-int-non-finite",
    };

    /// kk:t143-float-special-operands, point abs-infinity: `absFloat` of `Infinity` or
    /// `-Infinity`, of either format krust computes (`builtin::float`).
    pub const FLOAT_ABS_INFINITY: Self = Self {
        parameter: "float-abs-infinity",
    };

    /// kk:t143-float-special-operands, point abs-nan: `absFloat` of a NaN, of either format krust
    /// computes (`builtin::float`).
    pub const FLOAT_ABS_NAN: Self = Self {
        parameter: "float-abs-nan",
    };

    /// kk:t143-float-special-operands, point neg-infinity: `--Float` of `Infinity` or
    /// `-Infinity`, of either format krust computes (`builtin::float`).
    pub const FLOAT_NEG_INFINITY: Self = Self {
        parameter: "float-neg-infinity",
    };

    /// kk:t143-float-special-operands, point neg-nan: `--Float` of a NaN, of either format krust
    /// computes (`builtin::float`).
    pub const FLOAT_NEG_NAN: Self = Self {
        parameter: "float-neg-nan",
    };

    /// kk:t143-float-special-operands, point nan-sign-after-negation: which NaN `--Float` of a
    /// NaN is, of either format krust computes (`builtin::float`), read with neg-nan, which
    /// decides only that it is a NaN of the operand's format. Its sign, and whether it is the
    /// element the format's NaN literal names (kk:t90-float-literal-forms, point
    /// nan-literal-identity), are the interpretation's (`rest`). krust's own value there is that
    /// element ([`SIGN_KEPT`], a krust pick): a default-mode run takes it and records it, a
    /// strict run stops, and work in no scope withholds.
    pub const FLOAT_NAN_SIGN_AFTER_NEGATION: Self = Self {
        parameter: "float-nan-sign-after-negation",
    };

    /// kk:t90-float-literal-forms, point nan-literal-identity: which element a NaN literal names,
    /// read at `signFloat` of a NaN of any format (`builtin::float`), the NaN `0.0 /Float 0.0`
    /// gives included. A format has one NaN, which every spelling of its NaN literal names; its
    /// sign bit is the point. The decided default `one-positive-nan` gives that NaN a positive
    /// sign, so `signFloat` of it is `false`: a default-mode run takes it and records it, a
    /// strict run stops, and work in no scope withholds.
    pub const FLOAT_NAN_LITERAL_IDENTITY: Self = Self {
        parameter: "float-nan-literal-identity",
    };

    /// kk:t143-float-special-operands, point zero-result-sign: the sign of a zero result of
    /// `+Float` or `-Float` over two finite operands of one format krust computes, but binary64's
    /// `0.0 -Float 0.0`, whose positive zero `domains.md`:1553 states (`builtin::float`).
    pub const FLOAT_ZERO_RESULT_SIGN: Self = Self {
        parameter: "float-zero-result-sign",
    };

    /// kk:t143-float-special-operands, point zero-divisor: `/Float` at `0.0` or `-0.0`, both
    /// operands of one format krust computes (`builtin::float`).
    pub const FLOAT_ZERO_DIVISOR: Self = Self {
        parameter: "float-zero-divisor",
    };

    /// kk:t143-float-special-operands, point floor-infinity: `floorFloat` of `Infinity` or
    /// `-Infinity`, of either format krust computes (`builtin::float`).
    pub const FLOAT_FLOOR_INFINITY: Self = Self {
        parameter: "float-floor-infinity",
    };

    /// kk:t411-rewrite-free-set-variable: a step through a rewrite axiom whose left side holds a
    /// set variable. Every model has the diagonal step, the set variable bound to the matched
    /// singleton; under `model-condition` a model may add cross edges, witnessed by a larger set,
    /// so the step's successor set is not complete (`rewrite::apply`, `rewrite::step`).
    pub const REWRITE_FREE_SET_VARIABLE: Self = Self {
        parameter: "rewrite-free-set-variable",
    };

    /// kk:t170-substr-invalid-indices: `substrString(S, START, END)` at `START > END`, every such
    /// pair, below 0 or past the length included (`builtin::string`).
    pub const SUBSTR_START_AFTER_END: Self = Self {
        parameter: "substr-start-after-end",
    };

    /// kk:t171-substr-empty-range: `substrString(S, I, I)` at every `I` but `0` and
    /// `lengthString(S)`: an empty range strictly inside the string, and one below 0 or past the
    /// length, which kk:t182-substr-past-length and kk:t183-substr-negative-start leave to this
    /// entry (both take `START < END`), its reading `empty-range` speaking of every empty range.
    /// At `0` and at the length the value is `""` in every reading (`builtin::string`).
    pub const SUBSTR_EMPTY_RANGE_INSIDE: Self = Self {
        parameter: "substr-empty-range-inside",
    };

    /// kk:t182-substr-past-length: `substrString(S, START, END)` at `0 <= START < END` with
    /// `END > lengthString(S)` (`builtin::string`).
    pub const SUBSTR_END_PAST_LENGTH: Self = Self {
        parameter: "substr-end-past-length",
    };

    /// kk:t713-string-code-point-above-255: a `STRING` hook whose answer at a String holding a
    /// code point above U+00FF differs between the code-point sense and the UTF-8-bytes sense
    /// (`builtin::string`'s `above_255`). Decided `rest`: a strict run stops there, and work that
    /// must hold in every reading withholds.
    pub const STRING_CODE_POINT_ABOVE_255: Self = Self {
        parameter: "string-code-point-above-255",
    };

    /// kk:t183-substr-negative-start: `substrString(S, START, END)` at `START < 0` and
    /// `START < END`, whatever `END` is (`builtin::string`). Its pairs and
    /// [`Self::SUBSTR_END_PAST_LENGTH`]'s are disjoint, so an instance meets one of the two.
    pub const SUBSTR_NEGATIVE_START: Self = Self {
        parameter: "substr-negative-start",
    };

    /// kk:t184-find-negative-index: `findString(S, N, I)` at `I < 0`; `findChar` reaches it
    /// through its equations (`builtin::string`).
    pub const FIND_NEGATIVE_INDEX: Self = Self {
        parameter: "find-negative-index",
    };

    /// kk:t176-count-empty-needle: `countAllOccurrences(S, "")`, every `S`. A departure decided
    /// `rest`, coupled to [`Self::SEARCH_AT_LENGTH`]: the text counts `n + 1` occurrences of
    /// `""`, LLVM `n` (`builtin::string`).
    pub const COUNT_EMPTY_NEEDLE: Self = Self {
        parameter: "count-empty-needle",
    };

    /// kk:t186-replace-empty-needle: `replace(S, "", R, K)` at `K >= 2`, the empty `S` included
    /// (the entry's (7)), and `replaceAll(S, "", R)`, which is `replace` at the count
    /// (`domains.md`:1917). A departure under the policy `description-within-length-else-rest`:
    /// `description` (`R` before each of the first `K` code points) at `K <= n`, `rest` past the
    /// length and at `replaceAll`, coupled to [`Self::SEARCH_AT_LENGTH`] (`builtin::string`).
    pub const REPLACE_EMPTY_NEEDLE: Self = Self {
        parameter: "replace-empty-needle",
    };

    /// kk:t245-rfind-direction, point `direction`: `rfindString(S, N, I)` where the last
    /// occurrence at or before `I` and the last at or after it differ (`builtin::string`).
    pub const RFIND_DIRECTION: Self = Self {
        parameter: "rfind-direction",
    };

    /// kk:t245-rfind-direction, point `length`: whether `""` occurs at index `lengthString(S)`,
    /// one shared choice: `findString(S, "", n)`, `rfindString(S, "", I)` at `I >= n`, and,
    /// through them, `countAllOccurrences`, `replaceAll`, `replace` past the length and
    /// `replaceFirst("", "", R)` at the empty needle (`builtin::string`).
    pub const SEARCH_AT_LENGTH: Self = Self {
        parameter: "search-at-length",
    };

    /// kk:t494-rfind-out-of-range, point `below-zero`: `rfindString(S, N, I)` at `I < 0`;
    /// `rfindChar` reaches it through its equations (`builtin::string`).
    pub const RFIND_BELOW_ZERO: Self = Self {
        parameter: "rfind-below-zero",
    };

    /// kk:t712-chrchar-surrogate: `chrChar(N)` at a surrogate's number, `0xD800 <= N <= 0xDFFF`
    /// (`builtin::string`). Decided `rest`; at a symbol not declared `total` (the library's
    /// `chrChar`) a default-mode run takes krust's pick `no-value` and records it.
    pub const CHRCHAR_SURROGATE_NUMBER: Self = Self {
        parameter: "chrchar-surrogate-number",
    };

    /// kk:t407-overload-uncovered: whether an application of a production of an overload family
    /// of constructor productions shares an element with a term of another root (another
    /// production of the family, a constructor outside it, an injection) at the arguments no more
    /// specific production covers. The overload equations equate the productions at covered
    /// arguments in every reading; separating them is `overload-equal`'s distinctness, which the
    /// policy `meet-closed-family` picks for a family closed under meets
    /// ([`crate::definition::OverloadGraph::family`]), and `overload-equal-covered-only`, which
    /// states nothing there, picks otherwise (`matching`, `unification`).
    pub const OVERLOAD_UNCOVERED_ARGUMENTS: Self = Self {
        parameter: "overload-uncovered-arguments",
    };

    /// kk:t197-overload-ctor: whether an application of a constructor production is the
    /// application of the constructor production it overloads at the arguments it covers, as the
    /// overload equation states (`overload-equal`), or another element (`distinct`). Work that
    /// lifts a term to a greater production of its family, or lowers one to a lesser
    /// constructor, through that equation takes `overload-equal` (`matching`'s overload
    /// resolution and lowering, [`covered_overload_point`]). A definition with a constructor
    /// production overloading a constructor production records the reading once, at load
    /// ([`OVERLOAD_COVERED_EQUAL`]), so that work outside a run's own scope lifts and lowers
    /// there too ([`takes_overload_equations`]).
    pub const OVERLOAD_COVERED_ARGUMENTS: Self = Self {
        parameter: "overload-covered-arguments",
    };

    /// kk:t330-ovl-fun-ctor: a constructor production overloading a function production: whether
    /// the constructor takes the function's value at the arguments the overload covers, its
    /// constructor sentences holding elsewhere (`overload-equal`), or builds terms of its own
    /// everywhere (`distinct`). Work that equates the two through the overload equation, or
    /// separates a subject's application of the constructor by its root, takes `overload-equal`
    /// ([`covered_overload_point`], `matching`).
    pub const CONSTRUCTOR_OVERLOADING_FUNCTION: Self = Self {
        parameter: "constructor-overloading-function",
    };

    /// kk:t332-ovl-fun-lhs-int, a departure whose default is `rest`: whether a left side's
    /// application of a constructor production that overloads a function production matches a
    /// term of another root, which turns on whether some element of an argument sort the text
    /// leaves unconfined is taken by the constructor to it. No reading gives krust a value
    /// there: the matcher neither refutes nor matches such a pair and names the point
    /// ([`separates_overloading_constructor_pattern`]).
    pub const OVERLOADING_CONSTRUCTOR_IN_LEFT_SIDE: Self = Self {
        parameter: "overloading-constructor-in-left-side",
    };

    /// The registry's parameter this point names.
    pub fn parameter(self) -> &'static Parameter {
        Parameter::named(self.parameter).expect("an open point names a registry parameter")
    }
}

impl std::fmt::Display for OpenPoint {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(self.parameter)
    }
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
    /// an entry of several points, of those whose `points` name [`Self::point`]. The readings
    /// an [`Assignment`] may give the parameter. They are a set; their order here means nothing.
    pub readings: &'static [&'static str],
    /// The registry's `kind` and `columns`: [`RowKind::Choice`] for a row with neither,
    /// [`RowKind::Departure`] for `kind = "depart"`.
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
    /// implementation, which `columns` report, one source each. Its default may be `rest`, the
    /// decision's reserved outcome, where the entry has no `[[reading]]` of that name: the text
    /// gives a value, and the decision is that each interpretation gives its own value or none.
    /// A strict run stops there, and a default-mode run records `rest` and computes no value,
    /// as at any default `rest`. Its default or a policy pick may also be a value no
    /// `[[reading]]` names that a measured implementation column shows and agrees with
    /// ([`Column::shows_and_agrees`]): the decision departs from the text to that
    /// implementation's value (kk:t142-float-inexact-rounding's `nearest-even`, the llvm
    /// column's).
    Departure { columns: &'static [Column] },
}

/// One source's report on a departure row ([`RowKind::Departure`]): a table of the registry's
/// `columns`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Column {
    /// `"text"`, `"kompile"`, `"haskell"`, `"llvm"` or `"krust"`.
    pub source: &'static str,
    /// What the source gives at the point; `"unmeasured"` where it has not been measured.
    pub outcome: &'static str,
    /// A measured column's relation to the decision: `"agrees"`, `"departs"` or `"unsettled"`.
    pub relation: Option<&'static str>,
    /// A measured column's evidence: a repository path, optionally followed by `:line`.
    pub evidence: Option<&'static str>,
    /// A departing column's mutant, an entry-local id.
    pub mutant: Option<&'static str>,
}

impl Column {
    /// A column whose source has not been measured at the point.
    pub const fn unmeasured(source: &'static str) -> Self {
        Self {
            source,
            outcome: "unmeasured",
            relation: None,
            evidence: None,
            mutant: None,
        }
    }

    /// Whether this column is a measured implementation that shows `outcome` and agrees with
    /// it: a `kompile`, `haskell` or `llvm` source, relation `agrees`, outcome `outcome` (not
    /// `unmeasured`), with evidence. Only such a column lets a departure decide an alternative
    /// no `[[reading]]` names (a8, 2026-11-28, kk:t142's `nearest-even`; the rule of
    /// `kcore/kcore-spec/test/kkids.py`'s `implementation_outcomes`). A krust column is no
    /// evidence where krust picks for itself, and a text, departing, unsettled or unmeasured
    /// column shows no agreeing value.
    pub fn shows_and_agrees(&self, outcome: &str) -> bool {
        matches!(self.source, "kompile" | "haskell" | "llvm")
            && self.relation == Some("agrees")
            && !outcome.is_empty()
            && outcome != "unmeasured"
            && self.outcome == outcome
            && self.evidence.is_some_and(|evidence| !evidence.is_empty())
    }
}

/// How a parameter's reading is chosen.
#[derive(Debug, Eq, PartialEq)]
pub enum Choice {
    /// One of the entry's readings, everywhere; on a departure row also `rest`, the decision's
    /// reserved outcome, which the entry need not name ([`RowKind::Departure`]).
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

impl Parameter {
    /// The parameter of the registry named `name`.
    pub fn named(name: &str) -> Option<&'static Self> {
        PARAMETERS.iter().find(|parameter| parameter.name == name)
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

    /// Whether a run may record `reading` of this parameter: one of its entry's readings, or,
    /// on a departure row, `rest`, the decision's reserved outcome, or a default or policy pick
    /// that a measured implementation column shows and agrees with ([`Column::shows_and_agrees`]),
    /// either of which the row may name with no `[[reading]]` of that name
    /// ([`RowKind::Departure`]).
    ///
    /// At a row whose choice gives `rest` ([`Self::gives_rest`]), a departure row's own column
    /// mutant ids are recordable too: they are the names of the values krust picks for itself
    /// there ([`Self::krust_pick`]), each naming an existing mutant and claiming no reading of the
    /// entry (find-negative-index's `from-start`, search-at-length's `occurs-at-length`).
    pub fn records(&self, reading: &str) -> bool {
        self.readings.contains(&reading)
            || self.departure_value(reading).is_some()
            || self.column_mutant(reading)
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
    /// `rest` (owner ruling, relayed by a8, 2026-11-28): a name the row records
    /// ([`Self::records`]) that its choice does not admit, or a name of krust's own at the row
    /// ([`KRUST_OWN_PICKS`]: [`UNSPECIFIED`] at every such row, [`SIGN_KEPT`] at
    /// float-nan-sign-after-negation), at a row whose choice gives `rest`. A default-mode run
    /// takes such a pick and records it ([`answer`]); being no registry decision, it is not
    /// decided (`k_rust::backend::proving::is_decided`). A strict run stops there, and work that
    /// must hold in every reading withholds, as at any `rest`.
    pub fn krust_pick(&self, reading: &str) -> bool {
        self.gives_rest()
            && !self.choice.admits(reading)
            && (self.records(reading) || self.own_pick(reading))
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
        let RowKind::Departure { columns } = self.kind else {
            return false;
        };
        self.gives_rest() && columns.iter().any(|column| column.mutant == Some(reading))
    }

    /// `reading` as a value of this departure row that is no reading of its entry: `rest`, or
    /// the row's default or a policy pick that a measured implementation column shows and
    /// agrees with ([`Column::shows_and_agrees`], [`RowKind::Departure`]).
    fn departure_value(&self, reading: &str) -> Option<&'static str> {
        let RowKind::Departure { columns } = self.kind else {
            return None;
        };
        if reading == REST {
            return Some(REST);
        }
        let named = match &self.choice {
            Choice::Default(default) => (*default == reading).then_some(*default),
            Choice::Policy { picks, .. } => picks.iter().copied().find(|pick| *pick == reading),
            Choice::Undecided => None,
        }?;
        columns
            .iter()
            .any(|column| column.shows_and_agrees(named))
            .then_some(named)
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
/// kk:t439-kompiled-start's reading `initializer-value`: the start's `<generatedCounter>` holds
/// what the equation of the counter cell's initializer states, reached through the equation of
/// the symbol `topCellInitializer` names. A start that writes that content itself (the
/// constructor start of a kompiled definition) has taken this reading there.
pub const START_COUNTER_INITIALIZER_VALUE: ParameterReading = ParameterReading {
    parameter: "start-counter",
    reading: "initializer-value",
};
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
/// kk:t356-list-off-range, kk:t441-mint-division-by-zero, kk:t174-chr-off-range,
/// kk:t442-float-nonpositive-format-field, kk:t447-replaceat-memset-negative-start and
/// kk:t525-float-bounds-no-positive-datum: the application has no value at the point.
pub(crate) const NO_VALUE: &str = "no-value";
/// kk:t214-eq-nonexec-owise's reading `in-order`: a non-executable equation counts among the
/// equations an `owise` one waits on, so where it may apply the `owise` equation states nothing.
pub(crate) const IN_ORDER: &str = "in-order";
/// The reading `rest` of an entry (kk:t13-fn-no-equation, kk:t448-replaceat-empty-off-range,
/// kk:t170-substr-invalid-indices, among others): the text does not choose, each interpretation
/// gives its own value or none, and only what holds under every choice is a consequence. It names
/// no value, so no step computes one from it; an application a hook's evaluator leaves
/// unevaluated under it, its definedness unknown, is its answer, in default mode and under an
/// Explore assignment alike (`UNNAMED_VALUE_READINGS`). On a departure row it is also the
/// decision's reserved outcome ([`RowKind::Departure`]).
pub(crate) const REST: &str = "rest";
/// krust's answer at a row whose choice gives `rest` where the symbol is declared `total` and
/// krust computes no value the declaration gives (owner ruling, relayed by a8, 2026-11-28): the
/// application left unevaluated, defined at defined arguments, a value no reading names. It is
/// no reading of the row's entry, so no Explore assignment takes it ([`Parameter::records`]),
/// and no registry choice admits it: a krust pick ([`Parameter::krust_pick`]), recorded by this
/// name so that an explanation names the row. replaceat-empty-off-range and
/// chrchar-surrogate-number at a `total` symbol (`builtin::at_open_points`), and
/// float-to-int-non-finite (`builtin::float`).
pub(crate) const UNSPECIFIED: &str = "unspecified";
/// krust's own pick at float-nan-sign-after-negation (kk:t143-float-special-operands, point
/// nan-sign-after-negation), whose choice is `rest`: krust computes one NaN per format, so
/// `--Float` of a NaN gives that format's one NaN, the element its NaN literal names, with that
/// element's sign. The name says what krust computes and is recorded so that an explanation
/// names the row; it claims no agreement with an alternative the catalogue or the registry
/// names, which only a measurement of krust's behaviour shows. No reading of the entry
/// ([`KRUST_OWN_PICKS`], [`Parameter::krust_pick`]).
pub(crate) const SIGN_KEPT: &str = "sign-kept";
/// kk:t90-float-literal-forms' reading `one-positive-nan` (point nan-literal-identity): every
/// NaN literal of a format, whatever its spelling, names that format's one NaN, whose sign is
/// positive.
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
    // `--Float` of a NaN, the format's one NaN.
    OwnPick {
        row: Some(OpenPoint::FLOAT_NAN_SIGN_AFTER_NEGATION.parameter),
        name: SIGN_KEPT,
    },
];
/// krust's pick at float-literal-above-range (kk:t90-float-literal-forms, `out-of-range-literal`,
/// decided `rest`; owner ruling relayed by a8, 2026-11-28), the mutant id of the row's krust
/// column: a Float literal above range is read as the infinity of its format and sign, IEEE 754's
/// overflow of a conversion under roundTiesToEven (`k_rust_domain::float::above_range_overflow_text`).
/// The literal stays its own term; a step that computes with it, or compares or matches it with
/// a value of another text, reads it so and records the pick. No reading of the entry, so no
/// registry choice admits it ([`Parameter::krust_pick`]).
pub(crate) const OVERFLOW_TO_INFINITY: &str = "overflow-to-infinity";
/// kk:t144-float-comparisons' reading `ends`: the token `Infinity` names the value above every
/// other Float value, of every format, and `-Infinity` the value below every other.
pub(crate) const ENDS: &str = "ends";
/// kk:t290-float-literal-neg-zero's reading `written-sign`: a Float token of value 0 names the
/// zero of its written sign, `-0.0` the negative zero and `0.0` the positive one.
pub(crate) const WRITTEN_SIGN: &str = "written-sign";
/// kk:t170-substr-invalid-indices' reading `empty-string`: `substrString(S, START, END)` at
/// `START > END` is `""`, the interval `[START..END)` holding no index.
pub(crate) const EMPTY_STRING: &str = "empty-string";
/// kk:t171-substr-empty-range's reading `empty-range`: every empty range is `""`, strictly
/// inside the string or off it.
pub(crate) const EMPTY_RANGE: &str = "empty-range";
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
/// kk:t441-mint-division-by-zero's reading `modulus-dividend`: `%sMInt` and `%uMInt` at a zero
/// divisor give the dividend, the one value congruent to it modulo 0; a quotient there is not
/// stated.
pub(crate) const MODULUS_DIVIDEND: &str = "modulus-dividend";
/// kk:t206-collection-order-choice's reading `empty-no-value`: `choice` of an empty collection
/// has no value; of the order and the member chosen at two or more it states nothing.
pub(crate) const EMPTY_NO_VALUE: &str = "empty-no-value";
/// kk:t451-collection-member-order's reading `value-order`: one total order on `KItem`, fixed by
/// the interpretation for every collection; `choice` of two or more items gives the least,
/// `Set2List` and `keys_list` list in increasing order, and `values` lists one value per key in
/// `keys_list`'s order.
pub(crate) const VALUE_ORDER: &str = "value-order";
/// kk:t445-bytes2int-empty's reading `zero`: `Bytes2Int(.Bytes, E, S)` is 0.
pub(crate) const ZERO: &str = "zero";
/// kk:t538-bytes-mint-signedness's reading `unsigned`: each `MInt` argument of the six `BYTES`
/// `MInt` variants stands for its unsigned value (`MInt2Unsigned`).
pub(crate) const UNSIGNED: &str = "unsigned";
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
pub(crate) const ANYWHERE_PRODUCTION_IS_VALUE: ParameterReading = ParameterReading {
    parameter: OpenPoint::ANYWHERE_PRODUCTION_VALUE.parameter,
    reading: IS_VALUE,
};
/// `overload-equal` of `overload-covered-arguments` (kk:t197-overload-ctor#overload-equal), the
/// registry's decided default: an application of a constructor production is the application
/// of the constructor production it overloads at the arguments it covers. A definition whose
/// signature has such an overload, of a constructor production by a constructor production,
/// records it at load (`definition::load_readings`), so that the load's verdicts and a client's
/// analyses outside a run (`BackendDefinition::data_heads`) may lift and lower through those
/// equations ([`takes_overload_equations`]); every default-mode run over it lists it. This is
/// interim: ticket krust-load-claims-carry-readings replaces it with readings carried by each
/// load claim and asked again in the run's scope.
pub(crate) const OVERLOAD_COVERED_EQUAL: ParameterReading = ParameterReading {
    parameter: OpenPoint::OVERLOAD_COVERED_ARGUMENTS.parameter,
    reading: OVERLOAD_EQUAL,
};
/// kk:t104-kseq-attributes's reading `free-sequences`, the registry's default of
/// `k-sequence-freeness`: the elements of `SortK{}` are the finite sequences of KItems, so no
/// sequence holds itself below a `kseq` (its sentence (c)).
pub(crate) const K_SEQUENCE_FREE_SEQUENCES: ParameterReading = ParameterReading {
    parameter: OpenPoint::K_SEQUENCE_FREENESS.parameter,
    reading: "free-sequences",
};
/// kk:t464-total-attribute-alone's reading `states-nothing`: `total{}()` without `function{}()`
/// states nothing of a symbol's applications. It is not the registry's default (`at-least-one`);
/// krust takes it because it is the weakest reading, common to every other.
pub(crate) const TOTAL_ALONE_STATES_NOTHING: ParameterReading = ParameterReading {
    parameter: OpenPoint::TOTAL_ATTRIBUTE_MEANING.parameter,
    reading: "states-nothing",
};
/// kk:t493-injective-attribute-alone's reading `attribute-only`: `injective{}()` states nothing
/// of a symbol's applications, in particular not the functional pattern ∃y. σ(x̄) = y (exactly
/// one value at every argument) that the registry's default `unique-output` states. krust takes
/// it because it is the weakest reading, common to every other, and the load records it for every
/// injective symbol in the row's scope (written without `function{}()` or with `anywhere{}()`,
/// ruling a8 2026-11-28) not otherwise known to have exactly one value
/// (`definition::load_readings`); a `function{}()` without `anywhere{}()`, which the row does
/// not reach, records nothing. krust reads `injective{}()` as injectivity nowhere
/// (`term::SymbolAttributes::head_role`): that is the alternative `injectivity-axiom`, so no
/// application of a declared function is decomposed or refuted by its arguments on the
/// attribute (orchestrator ruling 2026-11-27).
pub(crate) const INJECTIVE_ALONE_ATTRIBUTE_ONLY: ParameterReading = ParameterReading {
    parameter: OpenPoint::INJECTIVE_ATTRIBUTE_MEANING.parameter,
    reading: "attribute-only",
};
/// kk:t397-functional-attribute-alone's reading `functional-axiom`, the registry's decided
/// default: `functional{}()` states the pattern ∀x̄ ∃y. f(x̄) = y, exactly one value at every
/// argument, as though that sentence were written. Asked where a step uses the one value of a
/// symbol whose one value rests on the attribute alone ([`rests_on_functional_axiom`]).
pub(crate) const FUNCTIONAL_AXIOM: ParameterReading = ParameterReading {
    parameter: OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING.parameter,
    reading: "functional-axiom",
};
/// kk:t400-ctor-functional's reading `one-value`, the registry's decided default: a constructor
/// term denotes exactly one element. Asked where a step uses the at most one value of a
/// constructor no written sentence states one value of ([`rests_on_constructor_one_value`]).
pub(crate) const ONE_VALUE: ParameterReading = ParameterReading {
    parameter: OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT.parameter,
    reading: "one-value",
};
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
/// The policy `stated-value-else-none` (kk:t202-int-pow-negative, kk:t208-int-powmod-negative,
/// kk:t441-mint-division-by-zero):
/// the reading that states a value where one of its picks states one at the instance, and
/// `no-value` elsewhere.
const STATED_VALUE_ELSE_NONE: &str = "stated-value-else-none";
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
/// parameter's policy reads (read only by a policy that asks): for `stated-value-else-none` and
/// `description-within-length-else-rest`, whether a reading among its picks states a value at
/// the instance; for `meet-closed-family`, whether the instance's overload family is closed under
/// meets.
///
/// In an [`ReadingMode::Explore`] scope that assigns the parameter, its assigned reading,
/// whatever `stated` says: an entry's reading speaks of every instance alike. Elsewhere, an
/// unassigned parameter under Explore included, the reading the parameter's choice takes: its
/// default; `stated-value-else-none`'s pick (the pick other than `no-value` where `stated`,
/// `no-value` elsewhere); `description-within-length-else-rest`'s (`description` where
/// `stated`, `rest` elsewhere); `None` for an undecided parameter or a policy this build does not
/// know, which no step reads. Under Explore an unassigned parameter is never read, whatever this
/// gives ([`answer`]); it is given so that work that concludes without taking a reading (the
/// total guard, `builtin::at_open_point`) concludes as in strict mode.
pub(crate) fn chosen_reading(point: OpenPoint, stated: bool) -> Option<&'static str> {
    if let Some(reading) = assigned(point) {
        return Some(reading);
    }
    registry_reading(point, stated)
}

/// The reading a step at `point` passes to its open point where krust's own value there is the
/// one `pick` names ([`Parameter::krust_pick`]): `pick` where the choice gives `rest` at the
/// instance (`stated`, as at [`chosen_reading`]) and the innermost scope is a default-mode one,
/// which takes it and records it ([`answer`]); [`chosen_reading`] everywhere else, so that a
/// strict run stops there, an Explore run reads its assignment, and work that must hold in every
/// reading withholds, as at any `rest`.
pub(crate) fn chosen_or_picked(
    point: OpenPoint,
    stated: bool,
    pick: &'static str,
) -> Option<&'static str> {
    let chosen = chosen_reading(point, stated);
    if chosen == Some(REST) && current() == Some(ReadingMode::Default) {
        debug_assert!(point.parameter().krust_pick(pick), "{pick} is no pick of {point}");
        return Some(pick);
    }
    chosen
}

/// Whether `reading`, given at `point` by [`chosen_or_picked`], is krust's own pick there rather
/// than a reading the registry's choice or an Explore assignment gives.
pub(crate) fn is_krust_pick(point: OpenPoint, reading: Option<&'static str>) -> bool {
    reading.is_some_and(|reading| {
        assigned(point) != Some(reading) && point.parameter().krust_pick(reading)
    })
}

/// The reading a step at `point` reads where the instance's case names `pick` under a `per-case`
/// policy: in an [`ReadingMode::Explore`] scope that assigns the parameter, its assigned reading;
/// elsewhere `pick` where the parameter's choice is `per-case` with `pick` among its picks, and
/// otherwise what [`chosen_reading`] gives (a default, or `None`, which no step reads).
pub(crate) fn per_case_reading(point: OpenPoint, pick: &'static str) -> Option<&'static str> {
    if let Some(reading) = assigned(point) {
        return Some(reading);
    }
    match &point.parameter().choice {
        Choice::Policy { name, picks } if *name == PER_CASE => {
            picks.iter().copied().find(|candidate| *candidate == pick)
        }
        _ => registry_reading(point, false),
    }
}

/// The reading the choice of `point`'s parameter takes at an instance, in every mode
/// ([`chosen_reading`] outside an Explore scope that assigns it).
fn registry_reading(point: OpenPoint, stated: bool) -> Option<&'static str> {
    match &point.parameter().choice {
        Choice::Default(reading) => Some(reading),
        Choice::Policy { name, picks } if *name == STATED_VALUE_ELSE_NONE => picks
            .iter()
            .copied()
            .find(|pick| (*pick == NO_VALUE) != stated),
        Choice::Policy { name, picks } if *name == DESCRIPTION_WITHIN_LENGTH_ELSE_REST => picks
            .iter()
            .copied()
            .find(|pick| (*pick == REST) != stated),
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

/// Every parameter of KCore's registry, `kcore/open-points.toml`, in its order, among them
/// `total-attribute-meaning` (kk:t464-total-attribute-alone), `injective-attribute-meaning`
/// (kk:t493-injective-attribute-alone) and `anywhere-production-value`
/// (kk:t491-anywhere-production-value), all decided, and last the `STRING` rows.
pub const PARAMETERS: &[Parameter] = &[
    Parameter {
        name: "rule-blocks-with-undefined-result",
        entry: "kk:t03-applied-rule-blocks",
        point: None,
        readings: &["applied-blocks", "undefined-rhs-does-not-block"],
        kind: RowKind::Choice,
        choice: Choice::Default(APPLIED_BLOCKS),
    },
    Parameter {
        name: "hook-at-declared-sort",
        entry: "kk:t207-hook-result-sort",
        point: None,
        readings: &[HOOK_CARRIES, "dedup", "rest"],
        kind: RowKind::Choice,
        choice: Choice::Default(HOOK_CARRIES),
    },
    Parameter {
        name: "constructor-attribute-meaning",
        entry: "kk:t396-ctor-attribute-alone",
        point: None,
        readings: &["stated-laws-only", "no-confusion", "constructors-for-sort"],
        kind: RowKind::Choice,
        choice: Choice::Default("constructors-for-sort"),
    },
    Parameter {
        name: "functional-attribute-meaning",
        entry: "kk:t397-functional-attribute-alone",
        point: None,
        readings: &["stated-laws-only", "functional-axiom"],
        kind: RowKind::Choice,
        choice: Choice::Default("functional-axiom"),
    },
    Parameter {
        name: "constructor-term-value-count",
        entry: "kk:t400-ctor-functional",
        point: None,
        readings: &["one-value", "at-least-one"],
        kind: RowKind::Choice,
        choice: Choice::Default("one-value"),
    },
    Parameter {
        name: "rule-with-two-priorities",
        entry: "kk:t410-two-priority-attributes",
        point: None,
        readings: &["priority-smaller", "priority-larger"],
        kind: RowKind::Choice,
        choice: Choice::Default(SMALLER_PRIORITY),
    },
    Parameter {
        name: "rule-owise-beside-priority",
        entry: "kk:t424-rewrite-owise-beside-another-priority",
        point: None,
        readings: &["priority-attribute", "priority-owise"],
        kind: RowKind::Choice,
        choice: Choice::Policy {
            name: "least-candidate",
            picks: &[PRIORITY_ATTRIBUTE, PRIORITY_OWISE],
        },
    },
    Parameter {
        name: "equation-owise-beside-priority",
        entry: "kk:t425-eq-owise-beside-another-priority",
        point: None,
        readings: &["priority-attribute", "priority-owise"],
        kind: RowKind::Choice,
        choice: Choice::Policy {
            name: "least-candidate",
            picks: &[PRIORITY_ATTRIBUTE, PRIORITY_OWISE],
        },
    },
    Parameter {
        name: "mint-literal-out-of-range",
        entry: "kk:t427-mint-literal-width",
        point: None,
        readings: &["residue", "no-value", "rest"],
        kind: RowKind::Choice,
        choice: Choice::Default(RESIDUE),
    },
    Parameter {
        name: "overload-uncovered-arguments",
        entry: "kk:t407-overload-uncovered",
        point: None,
        readings: &[
            "overload-equal",
            "overload-equal-covered-only",
            "distinct",
            "as-written",
        ],
        kind: RowKind::Choice,
        choice: Choice::Policy {
            name: "meet-closed-family",
            picks: &["overload-equal", "overload-equal-covered-only"],
        },
    },
    Parameter {
        name: "priority-not-a-numeral",
        entry: "kk:t409-priority-not-numeral",
        point: None,
        readings: &["unread-is-50", "unstated", "as-integer"],
        kind: RowKind::Choice,
        choice: Choice::Default("unstated"),
    },
    Parameter {
        name: "rewrite-free-set-variable",
        entry: "kk:t411-rewrite-free-set-variable",
        point: None,
        readings: &["model-condition", "outside-step"],
        kind: RowKind::Choice,
        choice: Choice::Default(MODEL_CONDITION),
    },
    Parameter {
        name: "cell-below-its-collection",
        entry: "kk:t260-cell-collection-subsort",
        point: None,
        readings: &["apart", "one-cell-collection"],
        kind: RowKind::Choice,
        choice: Choice::Default("one-cell-collection"),
    },
    Parameter {
        name: "equation-nonexecutable-beside-owise",
        entry: "kk:t214-eq-nonexec-owise",
        point: None,
        readings: &[IN_ORDER, "outside-order"],
        kind: RowKind::Departure {
            columns: &[
                Column {
                    source: "text",
                    outcome: "unsettled",
                    relation: Some("unsettled"),
                    evidence: Some("krs/semantics/kore/texts/t214-eq-nonexec-owise/entry.toml:14"),
                    mutant: None,
                },
                Column {
                    source: "kompile",
                    outcome: "outside-order",
                    relation: Some("departs"),
                    evidence: Some("krs/semantics/kore/texts/t214-eq-nonexec-owise/entry.toml:40"),
                    mutant: Some("outside-order"),
                },
                Column::unmeasured("haskell"),
                Column::unmeasured("llvm"),
                Column::unmeasured("krust"),
            ],
        },
        choice: Choice::Default(IN_ORDER),
    },
    Parameter {
        name: "function-application-without-equation",
        entry: "kk:t13-fn-no-equation",
        point: None,
        readings: &["closure-none", "any-member", REST],
        kind: RowKind::Departure {
            columns: &[
                Column {
                    source: "text",
                    outcome: "unsettled",
                    relation: Some("unsettled"),
                    evidence: Some("krs/semantics/kore/texts/t13-fn-no-equation/entry.toml:13"),
                    mutant: None,
                },
                Column {
                    source: "kompile",
                    outcome: "the emitted equations leave the uncovered application's value open",
                    relation: Some("agrees"),
                    evidence: Some("krs/semantics/kore/texts/t13-fn-no-equation/entry.toml:105"),
                    mutant: None,
                },
                Column {
                    source: "haskell",
                    outcome: "on c11, b(half(3)) if half(3) is defined",
                    relation: Some("agrees"),
                    evidence: Some("krs/semantics/kore/cases/c11-fn-no-equation/entry.toml:107"),
                    mutant: None,
                },
                Column {
                    source: "llvm",
                    outcome: "abort-on-uncovered",
                    relation: Some("departs"),
                    evidence: Some("krs/semantics/kore/cases/c11-fn-no-equation/entry.toml:112"),
                    mutant: Some("abort-on-uncovered"),
                },
                Column::unmeasured("krust"),
            ],
        },
        choice: Choice::Default(REST),
    },
    Parameter {
        name: "start-counter",
        entry: "kk:t439-kompiled-start",
        point: None,
        readings: &["initializer-value", "counter-unstated"],
        kind: RowKind::Choice,
        choice: Choice::Default("initializer-value"),
    },
    Parameter {
        name: "int-pow-negative",
        entry: "kk:t202-int-pow-negative",
        point: None,
        readings: &["rest", "integer-power", "no-value"],
        kind: RowKind::Choice,
        choice: Choice::Policy {
            name: "stated-value-else-none",
            picks: &["integer-power", "no-value"],
        },
    },
    Parameter {
        name: "int-powmod-negative",
        entry: "kk:t208-int-powmod-negative",
        point: None,
        readings: &["rest", "integer-power", "no-value"],
        kind: RowKind::Choice,
        choice: Choice::Policy {
            name: "stated-value-else-none",
            picks: &["integer-power", "no-value"],
        },
    },
    Parameter {
        name: "replace-negative-count",
        entry: "kk:t175-replace-negative-count",
        point: None,
        readings: &["no-value", "some-value", "rest"],
        kind: RowKind::Choice,
        choice: Choice::Default("no-value"),
    },
    Parameter {
        name: "memset-bounds",
        entry: "kk:t179-memset-bounds",
        point: None,
        readings: &["no-value", "rest"],
        kind: RowKind::Choice,
        choice: Choice::Default("no-value"),
    },
    Parameter {
        name: "memset-value-range",
        entry: "kk:t450-memset-value-range",
        point: None,
        readings: &["letter", "description", "rest"],
        kind: RowKind::Choice,
        choice: Choice::Default("letter"),
    },
    Parameter {
        name: "bytes-negative-start",
        entry: "kk:t447-replaceat-memset-negative-start",
        point: None,
        readings: &[NO_VALUE, REST],
        kind: RowKind::Choice,
        choice: Choice::Default(NO_VALUE),
    },
    Parameter {
        name: "replaceat-empty-off-range",
        entry: "kk:t448-replaceat-empty-off-range",
        point: None,
        readings: &["letter", "description", REST],
        kind: RowKind::Choice,
        choice: Choice::Default(REST),
    },
    Parameter {
        name: "rangemap-off-domain",
        entry: "kk:t355-rangemap-off-domain",
        point: None,
        readings: &["no-value", "rest"],
        kind: RowKind::Choice,
        choice: Choice::Default("no-value"),
    },
    Parameter {
        name: "list-off-range",
        entry: "kk:t356-list-off-range",
        point: None,
        readings: &["no-value", "from-back-update", "rest"],
        kind: RowKind::Choice,
        choice: Choice::Default("no-value"),
    },
    Parameter {
        name: "chr-ord-off-range",
        entry: "kk:t174-chr-off-range",
        point: None,
        readings: &["no-value", "some-value", "rest"],
        kind: RowKind::Choice,
        choice: Choice::Default("no-value"),
    },
    Parameter {
        name: "base2string-letter-case",
        entry: "kk:t466-string-int-conversions-off-syntax",
        point: Some("base2string-letter-case"),
        readings: &["lowercase", "uppercase"],
        kind: RowKind::Choice,
        choice: Choice::Default("lowercase"),
    },
    Parameter {
        name: "collection-order-and-choice",
        entry: "kk:t206-collection-order-choice",
        point: None,
        readings: &["empty-no-value", "empty-some-value", "rest"],
        kind: RowKind::Choice,
        choice: Choice::Default("empty-no-value"),
    },
    Parameter {
        name: "collection-member-order",
        entry: "kk:t451-collection-member-order",
        point: None,
        readings: &[
            "value-order",
            "least-first",
            "greatest-first",
            "rest",
        ],
        kind: RowKind::Choice,
        choice: Choice::Default("value-order"),
    },
    Parameter {
        name: "mint-division-by-zero",
        entry: "kk:t441-mint-division-by-zero",
        point: None,
        readings: &["no-value", "modulus-dividend", "some-value", "rest"],
        kind: RowKind::Choice,
        choice: Choice::Policy {
            name: "stated-value-else-none",
            picks: &["modulus-dividend", "no-value"],
        },
    },
    Parameter {
        name: "float-format-nonpositive-field",
        entry: "kk:t442-float-nonpositive-format-field",
        point: None,
        readings: &[
            "productions",
            "prose-form",
            "no-value",
            "some-value",
            "rest",
        ],
        kind: RowKind::Choice,
        choice: Choice::Default("no-value"),
    },
    Parameter {
        name: "int-to-bytes-unsigned-negative",
        entry: "kk:t444-int2bytes-nolen-unsigned-negative",
        point: None,
        readings: &["length-bound", "rest"],
        kind: RowKind::Choice,
        choice: Choice::Default("length-bound"),
    },
    Parameter {
        name: "bytes-to-int-empty",
        entry: "kk:t445-bytes2int-empty",
        point: None,
        readings: &["zero", "rest"],
        kind: RowKind::Choice,
        choice: Choice::Default("zero"),
    },
    Parameter {
        name: "hookless-token-literal",
        entry: "kk:t440-hookless-token-dv",
        point: None,
        readings: &[
            "unconstrained",
            "distinct-texts",
            "every-string-one-element",
            "distinct-elements",
        ],
        kind: RowKind::Choice,
        choice: Choice::Default("distinct-elements"),
    },
    Parameter {
        name: "replaceat-end-bound",
        entry: "kk:t178-replaceat-end-bound",
        point: None,
        readings: &["letter", "description", "rest"],
        kind: RowKind::Choice,
        choice: Choice::Default("description"),
    },
    Parameter {
        name: "total-attribute-meaning",
        entry: "kk:t464-total-attribute-alone",
        point: None,
        readings: &["at-least-one", TOTAL_ALONE_STATES_NOTHING.reading],
        kind: RowKind::Choice,
        choice: Choice::Default("at-least-one"),
    },
    Parameter {
        name: "injective-attribute-meaning",
        entry: "kk:t493-injective-attribute-alone",
        point: None,
        readings: &[
            INJECTIVE_ALONE_ATTRIBUTE_ONLY.reading,
            "injectivity-axiom",
            "unique-output",
        ],
        kind: RowKind::Choice,
        choice: Choice::Default("unique-output"),
    },
    Parameter {
        name: "anywhere-production-value",
        entry: "kk:t491-anywhere-production-value",
        point: None,
        readings: &[IS_VALUE, "may-denote-nothing"],
        kind: RowKind::Choice,
        choice: Choice::Default(IS_VALUE),
    },
    Parameter {
        name: "float-abs-zero",
        entry: "kk:t143-float-special-operands",
        point: Some("abs-zero"),
        readings: &["rest", "abs-positive-zero", "keeps-zero"],
        kind: RowKind::Choice,
        choice: Choice::Default("abs-positive-zero"),
    },
    Parameter {
        name: "float-abs-infinity",
        entry: "kk:t143-float-special-operands",
        point: Some("abs-infinity"),
        readings: &["rest", "abs-infinity"],
        kind: RowKind::Choice,
        choice: Choice::Default("abs-infinity"),
    },
    Parameter {
        name: "float-abs-nan",
        entry: "kk:t143-float-special-operands",
        point: Some("abs-nan"),
        readings: &["rest", "abs-nan"],
        kind: RowKind::Choice,
        choice: Choice::Default("abs-nan"),
    },
    Parameter {
        name: "float-neg-zero",
        entry: "kk:t143-float-special-operands",
        point: Some("neg-zero"),
        readings: &["rest", "neg-flip-zero", "neg-keeps-zero"],
        kind: RowKind::Choice,
        choice: Choice::Default("neg-flip-zero"),
    },
    Parameter {
        name: "float-neg-infinity",
        entry: "kk:t143-float-special-operands",
        point: Some("neg-infinity"),
        readings: &["rest", "neg-infinity"],
        kind: RowKind::Choice,
        choice: Choice::Default("neg-infinity"),
    },
    Parameter {
        name: "float-neg-nan",
        entry: "kk:t143-float-special-operands",
        point: Some("neg-nan"),
        readings: &["rest", "neg-nan"],
        kind: RowKind::Choice,
        choice: Choice::Default("neg-nan"),
    },
    Parameter {
        name: "float-zero-result-sign",
        entry: "kk:t143-float-special-operands",
        point: Some("zero-result-sign"),
        readings: &["rest", "signed-limits", "nan-and-negative-zero"],
        kind: RowKind::Choice,
        choice: Choice::Policy {
            name: "per-case",
            picks: &["signed-limits", "nan-and-negative-zero"],
        },
    },
    Parameter {
        name: "float-zero-divisor",
        entry: "kk:t143-float-special-operands",
        point: Some("zero-divisor"),
        readings: &["rest", "signed-limits", "nan-and-negative-zero"],
        kind: RowKind::Choice,
        choice: Choice::Policy {
            name: "per-case",
            picks: &["signed-limits", "nan-and-negative-zero"],
        },
    },
    Parameter {
        name: "float-floor-infinity",
        entry: "kk:t143-float-special-operands",
        point: Some("floor-infinity"),
        readings: &["rest", "signed-limits", "nan-and-negative-zero"],
        kind: RowKind::Choice,
        choice: Choice::Default("signed-limits"),
    },
    Parameter {
        name: "substr-start-after-end",
        entry: "kk:t170-substr-invalid-indices",
        point: None,
        readings: &[EMPTY_STRING, REST],
        kind: RowKind::Choice,
        choice: Choice::Default(EMPTY_STRING),
    },
    Parameter {
        name: "substr-empty-range-inside",
        entry: "kk:t171-substr-empty-range",
        point: None,
        readings: &[EMPTY_RANGE, "prose-holds", REST],
        kind: RowKind::Choice,
        choice: Choice::Default(EMPTY_RANGE),
    },
    Parameter {
        name: "substr-end-past-length",
        entry: "kk:t182-substr-past-length",
        point: None,
        readings: &[CHARACTERS_IN_RANGE, REST],
        kind: RowKind::Choice,
        choice: Choice::Default(CHARACTERS_IN_RANGE),
    },
    Parameter {
        name: "substr-negative-start",
        entry: "kk:t183-substr-negative-start",
        point: None,
        readings: &[CHARACTERS_IN_RANGE, REST],
        kind: RowKind::Choice,
        choice: Choice::Default(CHARACTERS_IN_RANGE),
    },
    Parameter {
        name: "find-negative-index",
        entry: "kk:t184-find-negative-index",
        point: None,
        readings: &[],
        kind: RowKind::Departure {
            columns: &[
                Column {
                    source: "text",
                    outcome: "from-start: the first occurrence from 0",
                    relation: Some("departs"),
                    evidence: Some("krs/semantics/kore/texts/t184-find-negative-index/entry.toml"),
                    mutant: Some("from-start"),
                },
                Column {
                    source: "llvm",
                    outcome: "throws: no value",
                    relation: Some("departs"),
                    evidence: Some(
                        "crates/k-rust/tests/fixtures/reference/hooks/evidence-exceptions.llvm.err",
                    ),
                    mutant: Some("no-value"),
                },
                Column {
                    source: "haskell",
                    outcome: "from-start: findString(\"abc\", \"c\", -1) = 2",
                    relation: Some("departs"),
                    evidence: Some(
                        "crates/k-rust/tests/fixtures/reference/hooks/evidence-probes.haskell.out",
                    ),
                    mutant: Some("from-start"),
                },
                Column::unmeasured("kompile"),
                Column::unmeasured("krust"),
            ],
        },
        choice: Choice::Default(REST),
    },
    Parameter {
        name: "count-empty-needle",
        entry: "kk:t176-count-empty-needle",
        point: None,
        readings: &[DESCRIPTION, "1898-holds", REST],
        kind: RowKind::Departure {
            columns: &[
                Column {
                    source: "text",
                    outcome: "two sentences: description gives n + 1, 1898-holds gives no value",
                    relation: Some("departs"),
                    evidence: Some("krs/semantics/kore/texts/t176-count-empty-needle/entry.toml"),
                    mutant: Some("description"),
                },
                Column {
                    source: "llvm",
                    outcome: "n at a string of length n",
                    relation: Some("departs"),
                    evidence: Some(
                        "crates/k-rust/tests/fixtures/reference/hooks/evidence-empty-needle.llvm.out:2",
                    ),
                    mutant: Some("below-length"),
                },
                Column {
                    source: "haskell",
                    outcome: "no value: the equations loop",
                    relation: Some("departs"),
                    evidence: Some(
                        "crates/k-rust/tests/fixtures/reference/hooks/evidence-empty-needle.haskell.err",
                    ),
                    mutant: Some("1898-holds"),
                },
                Column::unmeasured("kompile"),
                Column::unmeasured("krust"),
            ],
        },
        choice: Choice::Default(REST),
    },
    Parameter {
        name: "replace-empty-needle",
        entry: "kk:t186-replace-empty-needle",
        point: None,
        readings: &[DESCRIPTION, "equation"],
        kind: RowKind::Departure {
            columns: &[
                Column {
                    source: "text",
                    outcome: "two sentences: description gives R after the last character at k > n, equation gives R k times before S",
                    relation: Some("departs"),
                    evidence: Some("krs/semantics/kore/texts/t186-replace-empty-needle/entry.toml"),
                    mutant: Some("description-past-length"),
                },
                Column {
                    source: "llvm",
                    outcome: "R before each index below min(k, n); none after the last character",
                    relation: Some("departs"),
                    evidence: Some(
                        "crates/k-rust/tests/fixtures/reference/hooks/evidence-empty-needle.llvm.out:5",
                    ),
                    mutant: Some("not-past-length"),
                },
                Column {
                    source: "haskell",
                    outcome: "R repeated k times, then S",
                    relation: Some("departs"),
                    evidence: Some(
                        "crates/k-rust/tests/fixtures/reference/hooks/evidence-empty-needle.haskell.out:2",
                    ),
                    mutant: Some("equation"),
                },
                Column::unmeasured("kompile"),
                Column::unmeasured("krust"),
            ],
        },
        choice: Choice::Policy {
            name: DESCRIPTION_WITHIN_LENGTH_ELSE_REST,
            picks: &[DESCRIPTION, REST],
        },
    },
    Parameter {
        name: "rfind-direction",
        entry: "kk:t245-rfind-direction",
        point: Some("direction"),
        readings: &[AT_OR_BEFORE, "at-or-after"],
        kind: RowKind::Choice,
        choice: Choice::Default(AT_OR_BEFORE),
    },
    Parameter {
        name: "search-at-length",
        entry: "kk:t245-rfind-direction",
        point: Some("length"),
        readings: &[],
        kind: RowKind::Departure {
            columns: &[
                Column {
                    source: "text",
                    outcome: "findString(S, \"\", n) = n and findString(\"\", \"\", 0) = 0",
                    relation: Some("departs"),
                    evidence: Some("krs/semantics/kore/texts/t245-rfind-direction/entry.toml"),
                    mutant: Some("occurs-at-length"),
                },
                Column {
                    source: "llvm",
                    outcome: "findString(S, \"\", n) = -1, the empty haystack included",
                    relation: Some("departs"),
                    evidence: Some(
                        "crates/k-rust/tests/fixtures/reference/hooks/evidence-probes.llvm.out",
                    ),
                    mutant: Some("not-at-length"),
                },
                Column {
                    source: "haskell",
                    outcome: "0 at both: the text's value at (\"\", \"\", 0), the un-rebased offset at n > 0",
                    relation: Some("departs"),
                    evidence: Some(
                        "crates/k-rust/tests/fixtures/reference/hooks/evidence-probes.haskell.out",
                    ),
                    mutant: Some("un-rebased-offset"),
                },
                Column::unmeasured("kompile"),
                Column::unmeasured("krust"),
            ],
        },
        choice: Choice::Default(REST),
    },
    Parameter {
        name: "rfind-below-zero",
        entry: "kk:t494-rfind-out-of-range",
        point: Some("below-zero"),
        readings: &["bound-at-or-before", "bound-at-or-after"],
        kind: RowKind::Departure {
            columns: &[
                Column {
                    source: "text",
                    outcome: "-1 under at-or-before",
                    relation: Some("departs"),
                    evidence: Some("krs/semantics/kore/texts/t494-rfind-out-of-range/entry.toml"),
                    mutant: Some("below-zero-not-found"),
                },
                Column {
                    source: "llvm",
                    outcome: "throws: no value",
                    relation: Some("departs"),
                    evidence: Some(
                        "crates/k-rust/tests/fixtures/reference/hooks/evidence-exceptions.llvm.err",
                    ),
                    mutant: Some("below-zero-no-value"),
                },
                Column::unmeasured("haskell"),
                Column::unmeasured("kompile"),
                Column::unmeasured("krust"),
            ],
        },
        choice: Choice::Default(REST),
    },
    Parameter {
        name: "float-infinity-token-order",
        entry: "kk:t144-float-comparisons",
        point: None,
        readings: &["ends", "rest"],
        kind: RowKind::Choice,
        choice: Choice::Default("ends"),
    },
    Parameter {
        name: "float-arith-mixed-formats",
        entry: "kk:t145-float-arith-two-formats",
        point: None,
        readings: &["some-value", "no-value", "rest"],
        kind: RowKind::Choice,
        choice: Choice::Default("some-value"),
    },
    Parameter {
        name: "float-rem-quotient-tie",
        entry: "kk:t146-float-rem-tie",
        point: None,
        readings: &["quotient-2", "quotient-3", "rest"],
        kind: RowKind::Choice,
        choice: Choice::Default("quotient-2"),
    },
    Parameter {
        name: "float-isinfinite-at-infinity-tokens",
        entry: "kk:t147-float-defined-ops",
        point: None,
        readings: &["ends", "rest"],
        kind: RowKind::Choice,
        choice: Choice::Default("ends"),
    },
    Parameter {
        name: "float-zero-literal-sign",
        entry: "kk:t290-float-literal-neg-zero",
        point: None,
        readings: &["written-sign", "rest"],
        kind: RowKind::Choice,
        choice: Choice::Default("written-sign"),
    },
    Parameter {
        name: "list-mint-variants-off-range",
        entry: "kk:t456-list-mint-variants-off-range",
        point: None,
        readings: &["no-value", "unsigned-index", "rest"],
        kind: RowKind::Choice,
        choice: Choice::Policy {
            name: "unsigned-index-else-none",
            picks: &["unsigned-index", "no-value"],
        },
    },
    Parameter {
        name: "memset-empty-off-range",
        entry: "kk:t459-memset-empty-off-range",
        point: None,
        readings: &["description", "no-value", "rest"],
        kind: RowKind::Choice,
        choice: Choice::Policy {
            name: "valid-end-else-none",
            picks: &["description", "no-value"],
        },
    },
    Parameter {
        name: "memset-negative-count",
        entry: "kk:t460-memset-negative-count",
        point: None,
        readings: &["no-value", "rest"],
        kind: RowKind::Choice,
        choice: Choice::Default("no-value"),
    },
    Parameter {
        name: "bytes-string-char-map",
        entry: "kk:t461-bytes-string-char-map",
        point: None,
        readings: &["latin1", "rest"],
        kind: RowKind::Choice,
        choice: Choice::Default("latin1"),
    },
    Parameter {
        name: "memset-empty-value-range",
        entry: "kk:t478-memset-empty-in-range",
        point: None,
        readings: &["letter", "description", "rest"],
        kind: RowKind::Choice,
        choice: Choice::Default("letter"),
    },
    Parameter {
        name: "string2float-off-syntax",
        entry: "kk:t470-string2float-off-syntax",
        point: None,
        readings: &[],
        kind: RowKind::Departure {
            columns: &[
                Column {
                    source: "text",
                    outcome: "no-value: the strings converted are those of Float's syntax (domains.md:1799-1801)",
                    relation: Some("departs"),
                    evidence: Some(
                        "krs/semantics/kore/texts/t470-string2float-off-syntax/entry.toml:15",
                    ),
                    mutant: Some("no-value"),
                },
                Column {
                    source: "llvm",
                    outcome: "a Float at \"1.0p24\", \"1.0\"+NUL+\"abc\", \" 1.0\", \"+NaN\" and \"nan\"; aborts at \"abc\", \"\", \"1,5\" and \"inf\"",
                    relation: Some("departs"),
                    evidence: Some(
                        "crates/k-rust/tests/fixtures/reference/hooks/evidence-kkreg-batch.llvm.out:57",
                    ),
                    mutant: Some("mpfr-read"),
                },
                Column::unmeasured("haskell"),
                Column::unmeasured("kompile"),
                Column::unmeasured("krust"),
            ],
        },
        choice: Choice::Default("rest"),
    },
    Parameter {
        name: "k-sequence-freeness",
        entry: "kk:t104-kseq-attributes",
        point: None,
        readings: &["free-sequences", "stated-laws-only"],
        kind: RowKind::Choice,
        choice: Choice::Default("free-sequences"),
    },
    Parameter {
        name: "hookless-token-beyond-regex",
        entry: "kk:t443-hookless-token-beyond-regex",
        point: None,
        readings: &["element", "no-value", "rest"],
        kind: RowKind::Choice,
        choice: Choice::Default("element"),
    },
    Parameter {
        name: "overload-covered-arguments",
        entry: "kk:t197-overload-ctor",
        point: None,
        readings: &["overload-equal", "distinct", "as-written"],
        kind: RowKind::Choice,
        choice: Choice::Default("overload-equal"),
    },
    Parameter {
        name: "constructor-overloading-function",
        entry: "kk:t330-ovl-fun-ctor",
        point: None,
        readings: &["overload-equal", "distinct"],
        kind: RowKind::Choice,
        choice: Choice::Default("overload-equal"),
    },
    Parameter {
        name: "overloading-constructor-in-left-side",
        entry: "kk:t332-ovl-fun-lhs-int",
        point: None,
        readings: &["terms-only", "rest"],
        kind: RowKind::Departure {
            columns: &[
                Column {
                    source: "text",
                    outcome: "done(0) at every even n; at an odd n unsettled",
                    relation: Some("unsettled"),
                    evidence: Some("krs/semantics/kore/texts/t332-ovl-fun-lhs-int/entry.toml:18"),
                    mutant: None,
                },
                Column {
                    source: "kompile",
                    outcome: "writes the overload axiom and Exp's no-junk axiom: done(0) at an even n, an odd n left open",
                    relation: Some("unsettled"),
                    evidence: Some("krs/semantics/kore/texts/t332-ovl-fun-lhs-int/kore.txt:112"),
                    mutant: None,
                },
                Column {
                    source: "llvm",
                    outcome: "run(3) and run(4) both step to done(1)",
                    relation: Some("departs"),
                    evidence: Some(
                        "crates/k-rust/tests/fixtures/reference/hooks/evidence-kkreg-batch.llvm.out:10",
                    ),
                    mutant: Some("owise-at-every-integer"),
                },
                Column {
                    source: "haskell",
                    outcome: "run(3) and run(4) both step to done(1)",
                    relation: Some("departs"),
                    evidence: Some(
                        "crates/k-rust/tests/fixtures/reference/hooks/evidence-kkreg-batch.haskell.out:74",
                    ),
                    mutant: Some("owise-at-every-integer"),
                },
                Column::unmeasured("krust"),
            ],
        },
        choice: Choice::Default("rest"),
    },
    Parameter {
        name: "bytes-pad-added-length",
        entry: "kk:t181-pad-at-least",
        point: None,
        readings: &["fewest", "at-least", "rest"],
        kind: RowKind::Choice,
        choice: Choice::Default("fewest"),
    },
    Parameter {
        name: "bytes-conversion-added-enum-constructor",
        entry: "kk:t495-bytes-foreign-enum-value",
        point: None,
        readings: &["rest", "closed-sort", "described"],
        kind: RowKind::Choice,
        choice: Choice::Default("described"),
    },
    Parameter {
        name: "floatformat-input-precision",
        entry: "kk:t472-floatformat-mpfr-precision",
        point: Some("input-precision"),
        readings: &["own-precision", "rest"],
        kind: RowKind::Choice,
        choice: Choice::Default("own-precision"),
    },
    Parameter {
        name: "floatformat-exponent-digits",
        entry: "kk:t472-floatformat-mpfr-precision",
        point: Some("exponent-digits"),
        readings: &["two-digit", "minimal"],
        kind: RowKind::Departure {
            columns: &[
                Column {
                    source: "text",
                    outcome: "two readings that share no value: two-digit writes Float2String(85.0, \"%.0RNe\") as 8e+01, minimal as 8e+1; both are mutants",
                    relation: Some("departs"),
                    evidence: Some(
                        "krs/semantics/kore/texts/t472-floatformat-mpfr-precision/entry.toml:285",
                    ),
                    mutant: Some("two-digit"),
                },
                Column::unmeasured("haskell"),
                Column::unmeasured("llvm"),
                Column::unmeasured("krust"),
            ],
        },
        choice: Choice::Default("rest"),
    },
    Parameter {
        name: "floatformat-negative-zero-sign",
        entry: "kk:t472-floatformat-mpfr-precision",
        point: Some("zero-sign"),
        readings: &["negative-sign", "negative-value"],
        kind: RowKind::Departure {
            columns: &[
                Column {
                    source: "text",
                    outcome: "two readings that share no value: negative-sign writes Float2String(--Float 0.0, \"%.1Rf\") as -0.0, negative-value as 0.0; both are mutants",
                    relation: Some("departs"),
                    evidence: Some(
                        "krs/semantics/kore/texts/t472-floatformat-mpfr-precision/entry.toml:301",
                    ),
                    mutant: Some("negative-sign"),
                },
                Column::unmeasured("haskell"),
                Column::unmeasured("llvm"),
                Column::unmeasured("krust"),
            ],
        },
        choice: Choice::Default("rest"),
    },
    Parameter {
        name: "substitution-variable-position",
        entry: "kk:t476-substitution-capture-aware",
        point: Some("kvar-position"),
        readings: &["variable-last", "variable-first", "position-rest"],
        kind: RowKind::Choice,
        choice: Choice::Default("variable-last"),
    },
    Parameter {
        name: "substitution-uncovered-argument",
        entry: "kk:t476-substitution-capture-aware",
        point: Some("uncovered-argument"),
        readings: &["uncovered-no-value", "uncovered-rest"],
        kind: RowKind::Choice,
        choice: Choice::Default("uncovered-rest"),
    },
    Parameter {
        name: "recursive-alias-application",
        entry: "kk:t481-recursive-alias",
        point: None,
        readings: &["undefined", "least-fixpoint"],
        kind: RowKind::Choice,
        choice: Choice::Default("undefined"),
    },
    Parameter {
        name: "requires-of-several-values-or",
        entry: "kk:t125-req-or",
        point: None,
        readings: &["evaluates-to-true", "can-evaluate-to-true"],
        kind: RowKind::Departure {
            columns: &[
                Column {
                    source: "text",
                    outcome: "unsettled",
                    relation: Some("unsettled"),
                    evidence: Some("krs/semantics/kore/texts/t125-req-or/entry.toml:17"),
                    mutant: None,
                },
                Column {
                    source: "kompile",
                    outcome: "writes the requires conjoined with a free Bool variable, which states can-evaluate-to-true",
                    relation: Some("agrees"),
                    evidence: Some("krs/semantics/kore/texts/t125-req-or/kore.txt:98"),
                    mutant: None,
                },
                Column {
                    source: "haskell",
                    outcome: "go(1) and go(-10) step to done; go(0) is unchanged",
                    relation: Some("agrees"),
                    evidence: Some(
                        "crates/k-rust/tests/fixtures/reference/hooks/evidence-kkreg-batch.haskell.out:4",
                    ),
                    mutant: None,
                },
                Column {
                    source: "llvm",
                    outcome: "kompile refuses the text, NoSuchElementException: key not found: Var'Unds'Gen0; no interpreter",
                    relation: Some("departs"),
                    evidence: Some(
                        "crates/k-rust/tests/fixtures/reference/hooks/evidence-kkreg-batch.llvm.err:5",
                    ),
                    mutant: Some("llvm-kompile-refusal"),
                },
                Column::unmeasured("krust"),
            ],
        },
        choice: Choice::Default("can-evaluate-to-true"),
    },
    Parameter {
        name: "float-inexact-conversion",
        entry: "kk:t142-float-inexact-rounding",
        point: None,
        // nearest-even, the default, is no [[reading]] of the entry: it is the departure's value,
        // the llvm column's outcome ([`RowKind::Departure`]).
        readings: &["down", "up", "rest"],
        kind: RowKind::Departure {
            columns: &[
                Column {
                    source: "text",
                    outcome: "rest: no direction and no value at an inexact point",
                    relation: Some("departs"),
                    evidence: Some(
                        "krs/semantics/kore/texts/t142-float-inexact-rounding/entry.toml:17",
                    ),
                    mutant: Some("rest"),
                },
                Column {
                    source: "llvm",
                    outcome: "nearest-even",
                    relation: Some("agrees"),
                    evidence: Some(
                        "crates/k-rust/tests/fixtures/reference/hooks/evidence-kkreg-batch.llvm.out:41",
                    ),
                    mutant: None,
                },
                Column::unmeasured("haskell"),
                Column::unmeasured("kompile"),
                Column::unmeasured("krust"),
            ],
        },
        choice: Choice::Default("nearest-even"),
    },
    Parameter {
        name: "requires-predicate-at-bool",
        entry: "kk:t307-req-predicate-at-bool",
        point: None,
        readings: &["evaluates-to-true", "can-evaluate-to-true"],
        kind: RowKind::Departure {
            columns: &[
                Column {
                    source: "text",
                    outcome: "unsettled",
                    relation: Some("unsettled"),
                    evidence: Some(
                        "krs/semantics/kore/texts/t307-req-predicate-at-bool/entry.toml:21",
                    ),
                    mutant: None,
                },
                Column {
                    source: "kompile",
                    outcome: "writes the requires as an equality with true and no free Bool variable, which states evaluates-to-true",
                    relation: Some("departs"),
                    evidence: Some(
                        "krs/semantics/kore/texts/t307-req-predicate-at-bool/kore.txt:200",
                    ),
                    mutant: Some("evaluates-to-true"),
                },
                Column {
                    source: "haskell",
                    outcome: "gc(0) steps to other; gt(0) and gc(1) reach done, not other, under the undischarged residual condition {true #Equals #Top}",
                    relation: Some("unsettled"),
                    evidence: Some(
                        "crates/k-rust/tests/fixtures/reference/hooks/evidence-kkreg-batch.haskell.out:16",
                    ),
                    mutant: None,
                },
                Column {
                    source: "llvm",
                    outcome: "kompile refuses the text, NoSuchElementException: key not found: VarY; no interpreter",
                    relation: Some("departs"),
                    evidence: Some(
                        "crates/k-rust/tests/fixtures/reference/hooks/evidence-kkreg-batch.llvm.err:10",
                    ),
                    mutant: Some("llvm-kompile-refusal"),
                },
                Column::unmeasured("krust"),
            ],
        },
        choice: Choice::Default("can-evaluate-to-true"),
    },
    Parameter {
        name: "random-and-uuid-results",
        entry: "kk:t468-rand-uuid-results",
        point: None,
        readings: &["closure-none", "any-member", "rest"],
        kind: RowKind::Departure {
            columns: &[
                Column {
                    source: "text",
                    outcome: "no value named; randInt(5) ==Int randInt(5) is true or has no value, never false",
                    relation: Some("unsettled"),
                    evidence: Some("krs/semantics/kore/texts/t468-rand-uuid-results/entry.toml:15"),
                    mutant: None,
                },
                Column {
                    source: "llvm",
                    outcome: "srandInt(1) is .K; randInt(5) ==Int randInt(5) is false in the measured run; newUUID is a stub that aborts",
                    relation: Some("departs"),
                    evidence: Some(
                        "crates/k-rust/tests/fixtures/reference/hooks/evidence-kkreg-batch.llvm.out:106",
                    ),
                    mutant: Some("draw-per-occurrence"),
                },
                Column::unmeasured("haskell"),
                Column::unmeasured("kompile"),
                Column::unmeasured("krust"),
            ],
        },
        choice: Choice::Default("rest"),
    },
    Parameter {
        name: "rangemap-empty-range-element",
        entry: "kk:t469-rangemap-element-choice-writings",
        point: Some("empty-range-element"),
        readings: &["empty-range-unit", "empty-range-no-value", "rest"],
        kind: RowKind::Choice,
        choice: Choice::Default("empty-range-no-value"),
    },
    Parameter {
        name: "rangemap-element-injective",
        entry: "kk:t469-rangemap-element-choice-writings",
        point: Some("injective-attribute"),
        readings: &["injective-word", "injective-gloss", "rest"],
        kind: RowKind::Choice,
        choice: Choice::Default("injective-word"),
    },
    Parameter {
        name: "rangemap-choice-key-or-range",
        entry: "kk:t469-rangemap-element-choice-writings",
        point: Some("choice-key-or-range"),
        readings: &["choice-range", "choice-key", "rest"],
        kind: RowKind::Choice,
        choice: Choice::Default("choice-key"),
    },
    Parameter {
        name: "rangemap-choice-empty",
        entry: "kk:t469-rangemap-element-choice-writings",
        point: Some("choice-empty"),
        readings: &["empty-no-value", "empty-some-value", "rest"],
        kind: RowKind::Choice,
        choice: Choice::Default("empty-no-value"),
    },
    Parameter {
        name: "rangemap-contiguous-split-writing",
        entry: "kk:t469-rangemap-element-choice-writings",
        point: Some("contiguous-split-writing"),
        readings: &["merged", "as-written", "rest"],
        kind: RowKind::Choice,
        choice: Choice::Default("merged"),
    },
    Parameter {
        name: "string2json-invalid-json",
        entry: "kk:t475-json-string-conversions",
        point: None,
        readings: &[],
        kind: RowKind::Departure {
            columns: &[
                Column {
                    source: "text",
                    outcome: "no-value: String2JSON converts strings written in valid JSON (json.md:34-35)",
                    relation: Some("departs"),
                    evidence: Some(
                        "krs/semantics/kore/texts/t475-json-string-conversions/entry.toml:15",
                    ),
                    mutant: Some("no-value"),
                },
                Column {
                    source: "llvm",
                    outcome: "null at \"null\"+NUL+\"x\"; aborts at \"\" and \"NaN\"",
                    relation: Some("departs"),
                    evidence: Some(
                        "crates/k-rust/tests/fixtures/reference/hooks/evidence-kkreg-batch.llvm.out:81",
                    ),
                    mutant: Some("nul-terminated-parse"),
                },
                Column::unmeasured("haskell"),
                Column::unmeasured("kompile"),
                Column::unmeasured("krust"),
            ],
        },
        choice: Choice::Default("rest"),
    },
    Parameter {
        name: "float-literal-forms",
        entry: "kk:t90-float-literal-forms",
        point: Some("literal-forms"),
        readings: &["productions", "prose-form"],
        kind: RowKind::Departure {
            columns: &[
                Column {
                    source: "text",
                    outcome: "unsettled",
                    relation: Some("unsettled"),
                    evidence: Some("krs/semantics/kore/texts/t90-float-literal-forms/entry.toml:19"),
                    mutant: None,
                },
                Column {
                    source: "kompile",
                    outcome: "refuses +.5 and -.5 in a K text (Scanner error at '+'), the productions' sense",
                    relation: Some("departs"),
                    evidence: Some(
                        "krs/semantics/kore/texts/t90-float-literal-forms/kompile.txt:18",
                    ),
                    mutant: Some("productions"),
                },
                Column {
                    source: "llvm",
                    outcome: "\"+.5\" 0.5, \"-.5\" -0.5 and \"1e3\" 1000; \"1.0p0x0\" aborts; the same as String2Float and as a \\dv",
                    relation: Some("agrees"),
                    evidence: Some(
                        "crates/k-rust/tests/fixtures/reference/hooks/evidence-kkreg-batch.llvm.out:28",
                    ),
                    mutant: None,
                },
                Column::unmeasured("haskell"),
                Column::unmeasured("krust"),
            ],
        },
        choice: Choice::Policy {
            name: "either-form-value",
            picks: &["productions", "prose-form"],
        },
    },
    Parameter {
        name: "float-literal-above-range",
        entry: "kk:t90-float-literal-forms",
        point: Some("out-of-range-literal"),
        readings: &["rest"],
        kind: RowKind::Departure {
            columns: &[
                Column {
                    source: "text",
                    outcome: "no rounding stated where IEEE 754 overflows",
                    relation: Some("unsettled"),
                    evidence: Some("krs/semantics/kore/texts/t90-float-literal-forms/entry.toml"),
                    mutant: None,
                },
                Column {
                    source: "llvm",
                    outcome: "a finite value outside the format",
                    relation: Some("departs"),
                    evidence: Some("crates/k-rust/tests/fixtures/reference/hooks/README.md:92"),
                    mutant: Some("finite-outside-format"),
                },
                Column {
                    source: "krust",
                    outcome: "+Infinity",
                    relation: Some("departs"),
                    evidence: Some("crates/k-rust/tests/fixtures/reference/hooks/README.md:92"),
                    mutant: Some("overflow-to-infinity"),
                },
                Column::unmeasured("haskell"),
                Column::unmeasured("kompile"),
            ],
        },
        choice: Choice::Default("rest"),
    },
    Parameter {
        name: "float-inexact-arithmetic-rounding",
        entry: "kk:t140-float-ieee-references",
        point: None,
        // As at float-inexact-conversion: nearest-even, the default, is no reading of the
        // entry but the departure's value, the llvm and krust columns' outcome.
        readings: &[],
        kind: RowKind::Departure {
            columns: &[
                Column {
                    source: "text",
                    outcome: "rest: no stated value at an inexact result",
                    relation: Some("departs"),
                    evidence: Some(
                        "krs/semantics/kore/texts/t140-float-ieee-references/entry.toml:15",
                    ),
                    mutant: Some("rest"),
                },
                Column {
                    source: "llvm",
                    outcome: "nearest-even",
                    relation: Some("agrees"),
                    evidence: Some("crates/k-rust/tests/fixtures/reference/hooks/README.md:74"),
                    mutant: None,
                },
                Column {
                    source: "krust",
                    outcome: "nearest-even",
                    relation: Some("agrees"),
                    evidence: Some("crates/k-rust/tests/fixtures/reference/hooks/README.md:76"),
                    mutant: None,
                },
                Column::unmeasured("haskell"),
                Column::unmeasured("kompile"),
            ],
        },
        choice: Choice::Default("nearest-even"),
    },
    Parameter {
        name: "float-to-int-non-finite",
        entry: "kk:t143-float-special-operands",
        point: Some("float2int-non-finite"),
        readings: &["rest"],
        kind: RowKind::Departure {
            columns: &[
                Column {
                    source: "text",
                    outcome: "rest: an integer, none named",
                    relation: Some("agrees"),
                    evidence: Some(
                        "krs/semantics/kore/texts/t143-float-special-operands/entry.toml",
                    ),
                    mutant: None,
                },
                Column {
                    source: "llvm",
                    outcome: "no-value: the interpreter aborts",
                    relation: Some("departs"),
                    evidence: Some("crates/k-rust/tests/fixtures/reference/hooks/README.md:89"),
                    mutant: Some("no-value"),
                },
                Column::unmeasured("krust"),
                Column::unmeasured("haskell"),
                Column::unmeasured("kompile"),
            ],
        },
        choice: Choice::Default("rest"),
    },
    Parameter {
        name: "float-min-value-off-domain",
        entry: "kk:t525-float-bounds-no-positive-datum",
        point: Some("min-no-positive-datum"),
        readings: &["no-value", "some-value", "rest"],
        kind: RowKind::Choice,
        choice: Choice::Default("no-value"),
    },
    Parameter {
        name: "atan2-argument-order",
        entry: "kk:t532-float-atan2",
        point: None,
        readings: &["ordinate-first", "abscissa-first"],
        kind: RowKind::Choice,
        choice: Choice::Default("ordinate-first"),
    },
    Parameter {
        name: "constructor-terms-finite",
        entry: "kk:t710-ctor-terms-finite",
        point: None,
        readings: &["one-step", "generated"],
        kind: RowKind::Choice,
        choice: Choice::Default("generated"),
    },
    Parameter {
        name: "bytes-mint-argument-signedness",
        entry: "kk:t538-bytes-mint-signedness",
        point: None,
        readings: &["unsigned", "signed"],
        kind: RowKind::Choice,
        choice: Choice::Default("unsigned"),
    },
    Parameter {
        name: "decodebytes-ill-formed-input",
        entry: "kk:t541-decodebytes-ill-formed",
        point: None,
        readings: &["no-value", "maximal-subparts", "rest"],
        kind: RowKind::Choice,
        choice: Choice::Default("no-value"),
    },
    Parameter {
        name: "decodebytes-partial-code-unit",
        entry: "kk:t542-decodebytes-partial-code-unit",
        point: None,
        readings: &["no-value", "rest"],
        kind: RowKind::Departure {
            columns: &[
                Column {
                    source: "text",
                    outcome: "rest: no stated value at a trailing partial code unit",
                    relation: Some("departs"),
                    evidence: Some(
                        "krs/semantics/kore/texts/t542-decodebytes-partial-code-unit/entry.toml:21",
                    ),
                    mutant: Some("rest"),
                },
                Column {
                    source: "haskell",
                    outcome: "no-value",
                    relation: Some("agrees"),
                    evidence: Some("crates/k-rust/tests/fixtures/reference/hooks/README.md:577"),
                    mutant: None,
                },
                Column {
                    source: "krust",
                    outcome: "no-value",
                    relation: Some("agrees"),
                    evidence: Some("crates/k-rust/tests/fixtures/reference/hooks/README.md:579"),
                    mutant: None,
                },
                Column::unmeasured("llvm"),
                Column::unmeasured("kompile"),
            ],
        },
        choice: Choice::Default("no-value"),
    },
    Parameter {
        name: "encodebytes-surrogate",
        entry: "kk:t543-encodebytes-surrogate",
        point: None,
        readings: &["no-value", "rest"],
        kind: RowKind::Choice,
        choice: Choice::Default("rest"),
    },
    Parameter {
        name: "string-surrogate-code-points",
        entry: "kk:t405-hook-attribute",
        point: Some("string-surrogate-code-points"),
        // The entry is settled and has no reading at this point: scalar-values-only, the
        // default, is the departure's value, the haskell and llvm columns' outcome.
        readings: &[],
        kind: RowKind::Departure {
            columns: &[
                Column {
                    source: "text",
                    outcome: "surrogates-are-characters: the escapes reach every code point to 0x10ffff (domains.md:1700-1703); the other sense, scalar-values-only, rests on kore-syntax.md:33",
                    relation: Some("departs"),
                    evidence: Some("krs/semantics/kore/texts/t405-hook-attribute/entry.toml:63"),
                    mutant: Some("surrogates-are-characters"),
                },
                Column {
                    source: "haskell",
                    outcome: "scalar-values-only",
                    relation: Some("agrees"),
                    evidence: Some(
                        "crates/k-rust/tests/fixtures/reference/hooks/evidence-bytes10-cases.haskell.out:122",
                    ),
                    mutant: None,
                },
                Column {
                    source: "llvm",
                    outcome: "scalar-values-only",
                    relation: Some("agrees"),
                    evidence: Some(
                        "crates/k-rust/tests/fixtures/reference/hooks/evidence-bytes10-cases.llvm.err:103",
                    ),
                    mutant: None,
                },
                Column {
                    source: "krust",
                    outcome: "scalar-values-only, its own pick (rejects the literal; chrChar at a surrogate left unevaluated)",
                    relation: Some("agrees"),
                    evidence: Some(
                        "crates/k-rust/tests/fixtures/reference/hooks/evidence-bytes10-cases.krust.err:253",
                    ),
                    mutant: None,
                },
                Column::unmeasured("kompile"),
            ],
        },
        choice: Choice::Default("scalar-values-only"),
    },
    Parameter {
        name: "chrchar-surrogate-number",
        entry: "kk:t712-chrchar-surrogate",
        point: None,
        readings: &["surrogate-string", "no-value", "rest"],
        kind: RowKind::Choice,
        choice: Choice::Default("rest"),
    },
    Parameter {
        name: "constructor-cycle-through-injection",
        entry: "kk:t711-ctor-cycle-through-inj",
        point: None,
        readings: &["injection-leaf", "injection-inclusion"],
        kind: RowKind::Choice,
        choice: Choice::Default("injection-inclusion"),
    },
    Parameter {
        name: "float-nan-literal-identity",
        entry: "kk:t90-float-literal-forms",
        point: Some("nan-literal-identity"),
        readings: &["one-positive-nan"],
        kind: RowKind::Choice,
        choice: Choice::Default("one-positive-nan"),
    },
    Parameter {
        name: "float-nan-sign-after-negation",
        entry: "kk:t143-float-special-operands",
        point: Some("nan-sign-after-negation"),
        readings: &["rest"],
        kind: RowKind::Choice,
        choice: Choice::Default("rest"),
    },
    Parameter {
        name: "string-code-point-above-255",
        entry: "kk:t713-string-code-point-above-255",
        point: None,
        // The entry is settled and has no reading: the row departs from its code-point
        // answers to `rest`, the decision's reserved outcome.
        readings: &[],
        kind: RowKind::Departure {
            columns: &[
                Column {
                    source: "text",
                    outcome: "code points: lengthString(\"Ā\") = 1, ordChar(\"Ā\") = 256, chrChar(256) = \"Ā\"",
                    relation: Some("departs"),
                    evidence: Some(
                        "krs/semantics/kore/texts/t713-string-code-point-above-255/entry.toml",
                    ),
                    mutant: Some("code-points"),
                },
                Column {
                    source: "llvm",
                    outcome: "UTF-8 bytes at the KORE level: lengthString(\\dv \"Ā\") = 2; chrChar above 255 aborts",
                    relation: Some("departs"),
                    evidence: Some(
                        "crates/k-rust/tests/fixtures/reference/hooks/evidence-str13-cases.llvm.out",
                    ),
                    mutant: Some("utf8-bytes"),
                },
                Column {
                    source: "haskell",
                    outcome: "code points at the KORE level: lengthString(\\dv \"Ā\") = 1",
                    relation: Some("departs"),
                    evidence: Some(
                        "crates/k-rust/tests/fixtures/reference/hooks/evidence-str13-cases.haskell.out",
                    ),
                    mutant: Some("code-points"),
                },
                Column {
                    source: "krust",
                    outcome: "code points (its own pick)",
                    relation: Some("departs"),
                    evidence: Some(
                        "crates/k-rust/tests/fixtures/reference/hooks/evidence-str13-cases.krust.out",
                    ),
                    mutant: Some("code-points"),
                },
                Column {
                    source: "kompile",
                    outcome: "writes \"Ā\" as \\dv{SortString{}}(\"\\u0100\"), one code point",
                    relation: Some("departs"),
                    evidence: Some(
                        "crates/k-rust/tests/fixtures/reference/hooks/evidence-str13-cases.binding.out",
                    ),
                    mutant: Some("code-points"),
                },
            ],
        },
        choice: Choice::Default("rest"),
    },
    Parameter {
        name: "rangemap-choice-which-key",
        entry: "kk:t716-rangemap-choice-which-key",
        point: None,
        readings: &["value-order", "least-first", "rest"],
        kind: RowKind::Departure {
            columns: &[
                Column {
                    source: "text",
                    outcome: "one bound key fixed across all writings of a map, with no specified ordering",
                    relation: Some("agrees"),
                    evidence: Some(
                        "krs/semantics/kore/texts/t716-rangemap-choice-which-key/entry.toml:19",
                    ),
                    mutant: None,
                },
                Column {
                    source: "llvm",
                    outcome: "0 and 10 at two writings of one map (recorded defect)",
                    relation: Some("departs"),
                    evidence: Some(
                        "krs/semantics/kore/texts/t716-rangemap-choice-which-key/entry.toml:77",
                    ),
                    mutant: Some("writing-dependent-key"),
                },
                Column::unmeasured("haskell"),
                Column::unmeasured("kompile"),
                Column::unmeasured("krust"),
            ],
        },
        choice: Choice::Default("rest"),
    },
    Parameter {
        name: "rangemap-update-improper-range",
        entry: "kk:t717-rangemap-update-improper-range",
        point: Some("update-improper-range"),
        readings: &["update-unchanged", "update-no-value", "rest"],
        kind: RowKind::Choice,
        choice: Choice::Default("update-no-value"),
    },
    Parameter {
        name: "rangemap-remove-improper-range",
        entry: "kk:t717-rangemap-update-improper-range",
        point: Some("remove-improper-range"),
        // The two departing columns' outcomes; the row departs from both to `rest`, the
        // decision's reserved outcome.
        readings: &["remove-unchanged", "remove-no-value"],
        kind: RowKind::Departure {
            columns: &[
                Column {
                    source: "text",
                    outcome: "M at both removals",
                    relation: Some("departs"),
                    evidence: Some(
                        "krs/semantics/kore/texts/t717-rangemap-update-improper-range/entry.toml:18",
                    ),
                    mutant: Some("remove-unchanged"),
                },
                Column {
                    source: "llvm",
                    outcome: "no value at both removals (delete abort)",
                    relation: Some("departs"),
                    evidence: Some(
                        "krs/semantics/kore/texts/t717-rangemap-update-improper-range/entry.toml:112",
                    ),
                    mutant: Some("remove-no-value"),
                },
                Column::unmeasured("haskell"),
                Column::unmeasured("kompile"),
                Column::unmeasured("krust"),
            ],
        },
        choice: Choice::Default("rest"),
    },
    Parameter {
        name: "float-exponent-value",
        entry: "kk:t728-float-exponent",
        point: None,
        readings: &["field", "exponent"],
        kind: RowKind::Choice,
        choice: Choice::Default("exponent"),
    },
    Parameter {
        name: "string-count-overlapping-occurrences",
        entry: "kk:t733-string-count-overlap",
        point: None,
        readings: &["every-index", "left-to-right"],
        kind: RowKind::Departure {
            columns: &[
                Column {
                    source: "text",
                    outcome: "prose with occurrence at each index gives 2, equations give 1",
                    relation: Some("departs"),
                    evidence: Some(
                        "krs/semantics/kore/texts/t733-string-count-overlap/entry.toml:16",
                    ),
                    mutant: Some("every-index"),
                },
                Column {
                    source: "llvm",
                    outcome: "2, 3, 2",
                    relation: Some("departs"),
                    evidence: Some(
                        "crates/k-rust/tests/fixtures/reference/hooks/evidence-probe16-cases.llvm.out:1",
                    ),
                    mutant: Some("every-index"),
                },
                Column {
                    source: "haskell",
                    outcome: "1, 2, 2",
                    relation: Some("departs"),
                    evidence: Some(
                        "crates/k-rust/tests/fixtures/reference/hooks/evidence-probe16-cases.haskell.out:1",
                    ),
                    mutant: Some("left-to-right"),
                },
                Column::unmeasured("kompile"),
                Column {
                    source: "krust",
                    outcome: "1, 2, 2 (observation only)",
                    relation: Some("departs"),
                    evidence: Some(
                        "crates/k-rust/tests/fixtures/reference/hooks/evidence-probe16-cases.krust.out:1",
                    ),
                    mutant: Some("left-to-right"),
                },
            ],
        },
        choice: Choice::Default("rest"),
    },
    Parameter {
        name: "rangemap-adjacent-keys-and-size",
        entry: "kk:t736-rangemap-keys-size",
        point: None,
        readings: &["merged", "as-written", "rest"],
        kind: RowKind::Choice,
        choice: Choice::Default("merged"),
    },
    Parameter {
        name: "array-value-identity",
        entry: "kk:t764-array-sort",
        point: None,
        readings: &["maps", "representations"],
        kind: RowKind::Departure {
            columns: &[
                Column {
                    source: "text",
                    outcome: "map identity gives true, constructor injectivity gives false",
                    relation: Some("departs"),
                    evidence: Some("krs/semantics/kore/texts/t764-array-sort/entry.toml:16"),
                    mutant: Some("maps"),
                },
                Column {
                    source: "llvm",
                    outcome: "false at the no-op write, true at identical updates",
                    relation: Some("departs"),
                    evidence: Some(
                        "crates/k-rust/tests/fixtures/reference/hooks/evidence-probe16-cases.llvm.out:10",
                    ),
                    mutant: Some("representations"),
                },
                Column {
                    source: "haskell",
                    outcome: "false at the no-op write, true at identical updates",
                    relation: Some("departs"),
                    evidence: Some(
                        "crates/k-rust/tests/fixtures/reference/hooks/evidence-probe16-cases.haskell.out:4",
                    ),
                    mutant: Some("representations"),
                },
                Column::unmeasured("kompile"),
                Column {
                    source: "krust",
                    outcome: "false at the no-op write, true at identical updates (observation only)",
                    relation: Some("departs"),
                    evidence: Some(
                        "crates/k-rust/tests/fixtures/reference/hooks/evidence-probe16-cases.krust.out:22",
                    ),
                    mutant: Some("representations"),
                },
            ],
        },
        choice: Choice::Default("rest"),
    },
    Parameter {
        name: "string-replace-large-count",
        entry: "kk:t534-replace-ordinary",
        point: None,
        // The entry is settled and has no reading: the row departs from its answer to `rest`,
        // the decision's reserved outcome.
        readings: &[],
        kind: RowKind::Departure {
            columns: &[
                Column {
                    source: "text",
                    outcome: "\"b\" at replace(\"a\",\"a\",\"b\",2^64)",
                    relation: Some("departs"),
                    evidence: Some("krs/semantics/kore/texts/t534-replace-ordinary/entry.toml:15"),
                    mutant: Some("replace-through-last-match"),
                },
                Column {
                    source: "llvm",
                    outcome: "no value at count 2^64, error in gs [measured]",
                    relation: Some("departs"),
                    evidence: Some(
                        "crates/k-rust/tests/fixtures/reference/hooks/evidence-probe17-cases.llvm.err:5",
                    ),
                    mutant: Some("reject-large-count"),
                },
                Column {
                    source: "haskell",
                    outcome: "\"b\" at count 2^64 [measured]",
                    relation: Some("departs"),
                    evidence: Some(
                        "crates/k-rust/tests/fixtures/reference/hooks/evidence-probe17-cases.haskell.out:8",
                    ),
                    mutant: Some("replace-through-last-match"),
                },
                Column::unmeasured("kompile"),
                Column::unmeasured("krust"),
            ],
        },
        choice: Choice::Default("rest"),
    },
    Parameter {
        name: "hookless-token-sort-inhabitants",
        entry: "kk:t766-token-sort-only-tokens",
        point: None,
        readings: &["inhabited-includes-dvs", "only-dvs"],
        kind: RowKind::Choice,
        choice: Choice::Default("inhabited-includes-dvs"),
    },
    Parameter {
        name: "io-result-sort-membership",
        entry: "kk:t770-io-result-error-sorts",
        point: None,
        readings: &["inclusive", "exhaustive"],
        kind: RowKind::Choice,
        choice: Choice::Default("inclusive"),
    },
    Parameter {
        name: "string-replace-overlapping-occurrences",
        entry: "kk:t785-replace-overlap",
        point: None,
        // The entry is settled and has no reading: the row departs from its answer to `rest`,
        // the decision's reserved outcome.
        readings: &[],
        kind: RowKind::Departure {
            columns: &[
                Column {
                    source: "text",
                    outcome: "\"ba\" at replaceAll(\"aaa\",\"aa\",\"b\") and replace(\"aaa\",\"aa\",\"b\",2)",
                    relation: Some("departs"),
                    evidence: Some("krs/semantics/kore/texts/t785-replace-overlap/entry.toml:15"),
                    mutant: Some("consume-disjoint-matches"),
                },
                Column {
                    source: "llvm",
                    outcome: "\"b\" at both calls [measured]",
                    relation: Some("departs"),
                    evidence: Some(
                        "crates/k-rust/tests/fixtures/reference/hooks/evidence-probe17-cases.llvm.out:5",
                    ),
                    mutant: Some("size-from-overlapping-matches"),
                },
                Column {
                    source: "haskell",
                    outcome: "\"ba\" at both calls [measured]",
                    relation: Some("departs"),
                    evidence: Some(
                        "crates/k-rust/tests/fixtures/reference/hooks/evidence-probe17-cases.haskell.out:5",
                    ),
                    mutant: Some("consume-disjoint-matches"),
                },
                Column::unmeasured("kompile"),
                Column::unmeasured("krust"),
            ],
        },
        choice: Choice::Default("rest"),
    },
];

/// How a run reads the parameters it meets (module documentation).
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub enum ReadingMode {
    /// Take a decided parameter's default, or its policy's pick, and record it on the leaves.
    #[default]
    Default,
    /// Take no reading: stop at a step depending on a parameter (the `open(<parameter>)` halt).
    Strict,
    /// Take the assignment's reading of an assigned parameter, and stop at a step depending on
    /// an unassigned one, as [`Self::Strict`] does, recording it as needed.
    Explore(&'static Assignment),
}

impl ReadingMode {
    /// The Explore mode of `assignment` ([`Assignment::interned`]).
    pub fn explore(assignment: Assignment) -> Self {
        Self::Explore(assignment.interned())
    }
}

/// Readings of some of the registry's parameters, one per parameter, each one of the readings of
/// the parameter's catalogue entry: a reading speaks of every instance of its entry alike, so
/// one reading holds at every instance a run meets.
#[derive(Clone, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Assignment(BTreeMap<&'static str, &'static str>);

impl Assignment {
    /// The empty assignment: a run under it stops where a strict run does.
    pub fn empty() -> Self {
        Self::default()
    }

    /// This assignment with `parameter` read as `reading`. `None` where `parameter` names no
    /// parameter of the registry, `reading` is nothing a run may record of it
    /// ([`Parameter::records`]: a reading of its entry, or `rest` on a departure row, the
    /// decision's reserved outcome), or the assignment already reads `parameter`.
    pub fn with(&self, parameter: &str, reading: &str) -> Option<Self> {
        let parameter = Parameter::named(parameter)?;
        if !parameter.records(reading) {
            return None;
        }
        let reading = match parameter.readings.iter().find(|known| **known == reading) {
            Some(known) => *known,
            None => parameter.departure_value(reading)?,
        };
        if self.0.contains_key(parameter.name) {
            return None;
        }
        let mut readings = self.0.clone();
        readings.insert(parameter.name, reading);
        Some(Self(readings))
    }

    /// The reading assigned to the parameter `parameter`, if any.
    pub fn reading(&self, parameter: &str) -> Option<&'static str> {
        self.0.get(parameter).copied()
    }

    /// The one copy of this assignment the process keeps, which an Explore mode names: equal
    /// assignments give the same copy. A reading mode is a small value every run's options
    /// carry and copy (`search::SearchOptions`, `proof::ProofOptions`, the evaluation caches'
    /// keys), so it names its assignment rather than owning it. The copies are kept for the
    /// life of the process: one per distinct assignment, each a reading of a few of the
    /// registry's parameters, of which there are finitely many.
    pub fn interned(self) -> &'static Self {
        let mut interned = Self::interned_copies();
        if let Some(&known) = interned.get(&self) {
            return known;
        }
        let known: &'static Self = Box::leak(Box::new(self));
        interned.insert(known);
        known
    }

    /// How many distinct assignments the process keeps ([`Assignment::interned`]): one per
    /// distinct assignment ever interned, never fewer later. A long-lived host that explores
    /// many assignments reads it to see what the copies cost.
    pub fn interned_count() -> usize {
        Self::interned_copies().len()
    }

    /// The process's interned copies, locked.
    fn interned_copies() -> std::sync::MutexGuard<'static, BTreeSet<&'static Assignment>> {
        static INTERNED: std::sync::Mutex<BTreeSet<&'static Assignment>> =
            std::sync::Mutex::new(BTreeSet::new());
        INTERNED
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
    }

    /// The assigned readings, by parameter name.
    pub fn readings(&self) -> impl Iterator<Item = ParameterReading> + '_ {
        self.0
            .iter()
            .map(|(parameter, reading)| ParameterReading { parameter, reading })
    }
}

/// A reading a step of a run took for a parameter: `reading` is one of the readings of the
/// parameter's catalogue entry, the one its default or policy gave there, or, in an Explore
/// scope, the one its assignment gives.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ParameterReading {
    /// The parameter's registry name ([`Parameter::name`]).
    pub parameter: &'static str,
    pub reading: &'static str,
}

impl ParameterReading {
    /// `reading` of the parameter `point` names.
    pub(crate) fn of(point: OpenPoint, reading: &'static str) -> Self {
        debug_assert!(
            point.parameter().choice.admits(reading)
                || point.parameter().krust_pick(reading)
                || assigned(point) == Some(reading),
            "{reading} is no reading {point}'s choice takes, krust picks or the scope assigns"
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
        Parameter::named(self.parameter)
            .is_some_and(|parameter| parameter.choice.admits(self.reading))
    }
}

/// Where an [`ReadingMode::Explore`] scope assigns a point's parameter a reading under which the
/// step's code gives no answer of its own, so that the run's ends are not those of the
/// assignment: the step went on taking no reading, as work that must hold in every reading does.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ExploreGap {
    pub point: OpenPoint,
    /// The assigned reading.
    pub reading: &'static str,
    pub cause: GapCause,
}

/// Why an assigned reading gives a step no answer ([`ExploreGap`]).
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum GapCause {
    /// The reading states a value at the instance but names none (`some-value`,
    /// `empty-some-value`): a run cannot go on with one unnamed value as if it were the answer.
    /// A symbolic evaluator over every value the entry admits there would answer it; krust has
    /// none yet. `rest` states nothing at its instances beyond what holds under every
    /// interpretation, so work that leaves the instance unevaluated or undecided (a hook's
    /// application left unevaluated, a set left with its `\ceil` opaque, a match left
    /// undecided, an open region's condition left opaque) answers it and notes no gap; a
    /// reading that states no value (`no-value`) is computed, `\bottom`, and is no gap either.
    NamesNoValue,
    /// The step's code computes another reading of the parameter, or none, at this instance.
    NotComputed,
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
    /// The first point at which the work inside stopped, taking no reading ([`Answer::Open`]).
    opened: Option<OpenPoint>,
    /// The first point at which the work inside stopped because the Explore assignment does not
    /// assign it.
    needed: Option<OpenPoint>,
    /// The points the Explore assignment assigns where the work inside has no answer under the
    /// assigned reading.
    gaps: BTreeSet<ExploreGap>,
    /// Whether the scope is a request's ([`read_request`]) whose own out-of-range literals it
    /// has read (default mode): its admissions take them as written.
    request_literals_read: bool,
}

thread_local! {
    static SCOPE: RefCell<Option<Record>> = const { RefCell::new(None) };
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
    pub fn enter(mode: ReadingMode) -> Self {
        Self::open(Record {
            mode,
            answers_open: true,
            run: Some(mode),
            used: BTreeSet::new(),
            opened: None,
            needed: None,
            gaps: BTreeSet::new(),
            request_literals_read: false,
        })
    }

    /// The scope of work that must hold in every reading and is no run's answer (the load, a
    /// judgement in `Proof` evaluation mode inside a run, a probe's, an observer's, a chain
    /// match's, or a strict run's state match): it takes no reading, and a point it meets is
    /// withheld undecided ([`Answer::Withhold`]), as outside every scope. A default or Explore
    /// run's state match reads in the run's mode apart from the run ([`read_apart`]).
    pub fn withholding() -> Self {
        let run = SCOPE.with_borrow(|scope| scope.as_ref().and_then(|record| record.run));
        Self::open(Record {
            mode: ReadingMode::Strict,
            answers_open: false,
            run,
            used: BTreeSet::new(),
            opened: None,
            needed: None,
            gaps: BTreeSet::new(),
            request_literals_read: false,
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

    /// The first point at which the work inside this scope stopped, taking no reading, so far;
    /// `None` when it stopped at
    /// none.
    pub fn opened(&self) -> Option<OpenPoint> {
        SCOPE.with_borrow(|scope| scope.as_ref().and_then(|record| record.opened))
    }

    /// The first point at which the work inside this scope stopped because its Explore
    /// assignment does not assign the point's parameter, so far; `None` when it stopped at none,
    /// and outside Explore.
    pub fn needed(&self) -> Option<OpenPoint> {
        SCOPE.with_borrow(|scope| scope.as_ref().and_then(|record| record.needed))
    }

    /// The points its Explore assignment assigns where the work inside this scope had no answer
    /// under the assigned reading, so far, sorted, each once ([`ExploreGap`]).
    pub fn gaps(&self) -> Vec<ExploreGap> {
        SCOPE.with_borrow(|scope| {
            scope
                .as_ref()
                .map(|record| record.gaps.iter().copied().collect())
                .unwrap_or_default()
        })
    }
}

impl Drop for ReadingScope {
    fn drop(&mut self) {
        SCOPE.with_borrow_mut(|scope| {
            let inner = std::mem::replace(scope, self.previous.take());
            if let (Some(inner), Some(outer)) = (inner, scope.as_mut()) {
                outer.used.extend(inner.used);
                outer.opened = outer.opened.or(inner.opened);
                outer.needed = outer.needed.or(inner.needed);
                outer.gaps.extend(inner.gaps);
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
    /// The work met `point` and takes no reading of it (strict mode, or an undecided
    /// parameter): the request's answer is `open(<parameter>)`, whatever the work produced.
    Open(OpenPoint),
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
                if readings
                    .iter()
                    .all(|reading| reading.is_decided() || load_reading_withholds_only(*reading)) =>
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
/// are the request's too ([`take_load_readings`]).
pub fn read_request<T>(
    mode: ReadingMode,
    definition: &crate::definition::BackendDefinition,
    request_literals: &[std::sync::Arc<str>],
    action: impl FnOnce() -> T,
) -> RequestAnswer<T> {
    let scope = ReadingScope::enter(mode);
    take_load_readings(definition.load_readings());
    if !crate::literal::note_request_literals(request_literals) {
        return RequestAnswer::Open(OpenPoint::MINT_LITERAL_OUT_OF_RANGE);
    }
    SCOPE.with_borrow_mut(|scope| {
        if let Some(record) = scope {
            record.request_literals_read = true;
        }
    });
    let value = action();
    match scope.opened() {
        Some(point) => RequestAnswer::Open(point),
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

/// Run `action`, work that answers in a run's reading mode `mode` but is no step of the run (a
/// state match, `rewrite::state_match`), in a scope apart, and return the readings it took,
/// sorted, each once. In default mode it takes a decided parameter's default or its policy's
/// pick, in Explore mode its assignment's reading, and in strict mode none. A point it takes no
/// reading of leaves its work undecided: the scope withholds where a run's scope would stop, and
/// where an Explore assignment does not assign the point's parameter the work's stop is given
/// back. Nothing reaches the enclosing scope: its readings, the points it stopped at or needed,
/// its gaps, and the stops an enclosing attempt polls ([`stopped_since`]) are as they were
/// before. The readings are the caller's to report with the work's answer; the path facts the
/// work notes are the caller's to isolate (`coverage::isolated_on_the_clock`).
pub(crate) fn read_apart<T>(
    mode: ReadingMode,
    action: impl FnOnce() -> T,
) -> (T, Vec<ParameterReading>) {
    /// Restores the enclosing scope and the stop count, even when `action` unwinds.
    struct Apart {
        previous: Option<Option<Record>>,
        stopped: (u64, Option<OpenPoint>),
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
                mode,
                answers_open: false,
                // The work answers in the run's mode, inside the run: a point a reading of the
                // definition's load decides is answered as a withholding scope inside the run
                // answers it (`rests_on_load_reading`), and the run, which took that reading
                // before its first step, lists it, not the work.
                run: Some(mode),
                used: BTreeSet::new(),
                opened: None,
                needed: None,
                gaps: BTreeSet::new(),
                request_literals_read: false,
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

/// Take, in the innermost scope, the readings `readings` that a definition's load rests on
/// ([`crate::definition::BackendDefinition::load_readings`]), and give back those taken: every
/// answer over the definition may rest on what its load decided under them, so a run takes them
/// before its first step, on every path, as it takes its request's own out-of-range literals.
/// It is coarse: a run that never meets an application the reading decides still records it.
///
/// - Default mode takes each and records it in the scope: the registry's default, or a reading
///   weaker than the default that only withholds ([`load_reading_withholds_only`]).
/// - An Explore scope that assigns the reading takes it as default mode does; one that assigns
///   the parameter another reading records a gap ([`GapCause::NotComputed`]): the load computed
///   its verdicts under the default only, so the run's ends are not the assignment's.
/// - Strict mode, an Explore scope that does not assign the parameter, a withholding scope and
///   no scope take none and stop nowhere here. A strict or Explore run stops instead, or needs
///   the parameter, at each step that rests on the reading ([`rests_on_load_reading`]): a
///   run-time use of the discharge the reading decides, or a step by a rule whose definedness
///   the load discharged through it. A run that meets neither is not affected by the reading.
///
/// Neither a stop nor an answered point is counted here ([`answered`]): the readings are taken
/// before any work of the run, so no cache of its work compares across them.
pub(crate) fn take_load_readings(readings: &[ParameterReading]) -> Vec<ParameterReading> {
    if readings.is_empty() {
        return Vec::new();
    }
    SCOPE.with_borrow_mut(|scope| {
        let Some(record) = scope else {
            return Vec::new();
        };
        let mut taken = Vec::new();
        for reading in readings {
            let point = OpenPoint {
                parameter: reading.parameter,
            };
            let takes = match record.mode {
                ReadingMode::Default => {
                    record.answers_open
                        && (point.parameter().choice.admits(reading.reading)
                            || load_reading_withholds_only(*reading))
                }
                ReadingMode::Explore(assignment) => match assignment.reading(reading.parameter) {
                    Some(assigned) if assigned == reading.reading => true,
                    Some(assigned) => {
                        record.gaps.insert(ExploreGap {
                            point,
                            reading: assigned,
                            cause: GapCause::NotComputed,
                        });
                        false
                    }
                    None => false,
                },
                ReadingMode::Strict => false,
            };
            if takes {
                record.used.insert(*reading);
                taken.push(*reading);
            }
        }
        taken
    })
}

/// Whether `reading`, a reading a definition's load records, only withholds: the weakest reading
/// of its entry, common ground of every other, so no verdict of the load or step of a run is
/// decided by it. These are `kk:t464-total-attribute-alone#states-nothing`
/// ([`TOTAL_ALONE_STATES_NOTHING`]) and `kk:t493-injective-attribute-alone#attribute-only`
/// ([`INJECTIVE_ALONE_ATTRIBUTE_ONLY`]), each weaker than its row's default.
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
/// - An Explore run that assigns it takes it; one that assigns another reading of the row
///   records a gap; one that does not assign the row needs nothing, as in strict mode.
///
/// A stronger reading krust may take later (ticket krust-total-alone-at-least-one, which would
/// read `total{}()` alone as `at-least-one`) discharges definedness by it, and so must bring its
/// halts at the sites that use it, through [`rests_on_load_reading`], and leave this list.
pub(crate) fn load_reading_withholds_only(reading: ParameterReading) -> bool {
    reading == TOTAL_ALONE_STATES_NOTHING || reading == INJECTIVE_ALONE_ATTRIBUTE_ONLY
}

/// [`take_load_readings`], noting each reading taken as a fact of the paths
/// ([`crate::path_facts::PathFact::ParameterReading`]): called inside the collection of a run's
/// initial state, whose diagnostics every leaf of the state's paths inherits.
pub(crate) fn note_load_readings(readings: &[ParameterReading]) {
    for reading in take_load_readings(readings) {
        crate::path_facts::note(crate::path_facts::PathFact::ParameterReading(reading));
    }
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
/// - A strict or Explore run's scope answers as at any other point of the registry ([`answer`]):
///   strict mode stops there, taking no reading (the `open(<parameter>)` halt, which a rule
///   attempt reports as its own, `rewrite::apply`); an Explore scope that does not assign the
///   parameter stops and records it as needed, one that assigns the reading takes it, and one
///   that assigns another reading records a gap and does not answer by it.
/// - A withholding scope inside a strict or Explore run answers as that run's scope does (the
///   scope carries the run's mode, `Record::run`): inside a strict run the work does not rest
///   on the reading, so what it concludes holds in every reading, and it stops there, naming
///   the parameter, as the run would; inside an Explore run that does not assign the parameter
///   it stops and records it as needed, one that assigns the reading answers by it, and one
///   that assigns another records a gap. Each counts as an answered point ([`answered`]), so
///   that no cache serves work done inside one run's mode to another's.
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
    let point = OpenPoint {
        parameter: reading.parameter,
    };
    let scope = SCOPE.with_borrow(|scope| {
        scope
            .as_ref()
            .map(|record| (record.answers_open, record.run))
    });
    let rests = match scope {
        Some((true, Some(ReadingMode::Default))) => true,
        Some((true, _)) => answer(point, &[reading]) == Answer::Read,
        // A withholding scope inside a strict or Explore run answers as the run does: what it
        // concludes holds in every reading only if it does not rest on this one.
        Some((false, Some(run @ (ReadingMode::Strict | ReadingMode::Explore(_))))) => {
            ANSWERED.set(ANSWERED.get().wrapping_add(1));
            let answer = SCOPE.with_borrow_mut(|scope| {
                let record = scope.as_mut().expect("the scope just read");
                answer_in(record, run, true, point, true, &[reading])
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
///   `open(functional-attribute-meaning)` halt), Explore mode as its assignment says. A scope
///   apart in a run's mode ([`read_apart`]) answers in that mode and gives its readings back.
/// - A withholding scope inside a strict or Explore run answers as that run does, as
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
    let point = OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING;
    let reading = FUNCTIONAL_AXIOM;
    let scope = SCOPE.with_borrow(|scope| {
        scope
            .as_ref()
            .map(|record| (record.answers_open, record.run))
    });
    match scope {
        Some((false, Some(run @ (ReadingMode::Strict | ReadingMode::Explore(_))))) => {
            ANSWERED.set(ANSWERED.get().wrapping_add(1));
            let answer = SCOPE.with_borrow_mut(|scope| {
                let record = scope.as_mut().expect("the scope just read");
                answer_in(record, run, true, point, true, &[reading])
            });
            answer == Answer::Read
        }
        Some((false, None)) | None if MARKING_FUNCTIONAL.get() == 0 => {
            ANSWERED.set(ANSWERED.get().wrapping_add(1));
            false
        }
        Some((false, None)) | None => {
            ANSWERED.set(ANSWERED.get().wrapping_add(1));
            let (rested, answered) = RESTED.get();
            RESTED.set((rested, answered.wrapping_add(1)));
            FUNCTIONAL_RESTED.set(FUNCTIONAL_RESTED.get().wrapping_add(1));
            true
        }
        Some((true, _) | (false, Some(ReadingMode::Default))) => {
            answer(point, &[reading]) == Answer::Read
        }
    }
}

/// Whether work that uses the at most one value of a constructor no written sentence states
/// one value of (`term::SymbolAttributes::one_value_rests_on_constructor_reading`) takes
/// [`ONE_VALUE`], the default of kk:t400-ctor-functional, and so rests on it; at a constructor
/// also declared `functional{}()` (`functional`) the use rests on [`FUNCTIONAL_AXIOM`] beside
/// it, and both are recorded (ruling a8). The reading is recorded where it is used, never at
/// load: a run's scope answers as at any other point ([`answer`]), so default mode records it
/// on the path, strict mode stops there (the `open(constructor-term-value-count)` halt), and
/// Explore mode as its assignment says; work no run answers with (no scope, or a withholding
/// one) withholds. Where the answer is no, the caller keeps the weaker statement, which holds
/// in every reading: the term may denote several elements.
pub(crate) fn rests_on_constructor_one_value(functional: bool) -> bool {
    constructor_one_value_answer(functional) == Answer::Read
}

/// [`rests_on_constructor_one_value`]'s answer itself, for a caller that reports a stop
/// ([`Answer::Open`]) apart from a withheld decision ([`Answer::Withhold`]).
pub(crate) fn constructor_one_value_answer(functional: bool) -> Answer {
    let readings: &[ParameterReading] = if functional {
        &[ONE_VALUE, FUNCTIONAL_AXIOM]
    } else {
        &[ONE_VALUE]
    };
    let read = answer(OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT, readings);
    if read != Answer::Read {
        CONSTRUCTOR_UNREAD.set(CONSTRUCTOR_UNREAD.get().wrapping_add(1));
    }
    read
}

thread_local! {
    /// How many times work on this thread took no reading where it asked
    /// [`rests_on_constructor_one_value`]: it stopped there or withheld the decision.
    static CONSTRUCTOR_UNREAD: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// A mark of the unread answers of [`rests_on_constructor_one_value`] on this thread so far
/// ([`constructor_unread_since`]).
pub(crate) fn constructor_unread_mark() -> u64 {
    CONSTRUCTOR_UNREAD.get()
}

/// Whether work on this thread took no reading of [`rests_on_constructor_one_value`] since
/// `mark` ([`constructor_unread_mark`]): what it left undecided may be decided by that reading.
pub(crate) fn constructor_unread_since(mark: u64) -> bool {
    CONSTRUCTOR_UNREAD.get() != mark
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
        let answered = ANSWERED.get().wrapping_sub(self.answered);
        let rested = RESTED.get().1.wrapping_sub(self.rested.1);
        answered != rested
    }
}

/// The mode of the innermost open [`ReadingScope`] on this thread, `None` when none is open.
pub fn current() -> Option<ReadingMode> {
    SCOPE.with_borrow(|scope| scope.as_ref().map(|record| record.mode))
}

/// The reading the innermost scope's Explore assignment gives `point`'s parameter; `None` where
/// it assigns none, and outside an Explore scope.
pub(crate) fn assigned(point: OpenPoint) -> Option<&'static str> {
    SCOPE.with_borrow(|scope| match scope {
        Some(Record {
            mode: ReadingMode::Explore(assignment),
            ..
        }) => assignment.reading(point.parameter),
        _ => None,
    })
}

/// Note that work at `point` has no answer of its own under the reading the innermost scope's
/// Explore assignment gives it, for `cause`; nothing where the scope assigns `point` no reading
/// (outside Explore included). The work goes on taking no reading, as work that must hold in
/// every reading does.
pub(crate) fn note_gap(point: OpenPoint, cause: GapCause) {
    SCOPE.with_borrow_mut(|scope| {
        if let Some(Record {
            mode: ReadingMode::Explore(assignment),
            gaps,
            ..
        }) = scope
            && let Some(reading) = assignment.reading(point.parameter)
        {
            gaps.insert(ExploreGap {
                point,
                reading,
                cause,
            });
        }
    });
}

/// The readings of the registry's entries whose statement names no value where they speak, but
/// each interpretation's own one: work cannot go on with one unnamed value as if it were the
/// answer ([`GapCause::NamesNoValue`]). Work that takes `rest` and leaves the instance
/// unevaluated or undecided notes no gap, and calls nothing here: that residual is `rest`'s
/// answer (`builtin`'s `answered_at_open_point`, `definedness`'s `repeat_reading_stated`,
/// `matching`'s `elements_read_distinct`, `simplify`'s repeated set and open region). `rest`
/// stays listed for work that meets it and cannot leave it so. `some-value` and
/// `empty-some-value` state a value, which such a residual, of unknown definedness, does not.
const UNNAMED_VALUE_READINGS: &[&str] = &[REST, "some-value", "empty-some-value"];

/// Note that work at `point` that takes the reading the innermost scope's Explore assignment
/// gives it computes no answer there ([`note_gap`]): [`GapCause::NamesNoValue`] where that
/// reading names no value ([`UNNAMED_VALUE_READINGS`]), [`GapCause::NotComputed`] otherwise,
/// a reading that names a value or its absence at the instance, which krust does not compute
/// there, or one that leaves the instance as `rest` does.
pub(crate) fn note_unanswered(point: OpenPoint) {
    if let Some(reading) = assigned(point) {
        let cause = if UNNAMED_VALUE_READINGS.contains(&reading) {
            GapCause::NamesNoValue
        } else {
            GapCause::NotComputed
        };
        note_gap(point, cause);
    }
}

/// What a cache of evaluations keys on to serve an entry only to work that answers the
/// parameters alike: the innermost scope's mode and whether it stops at them (a run's) or
/// withholds, `None` with no scope open.
pub(crate) fn scope_key() -> Option<(ReadingMode, bool)> {
    SCOPE.with_borrow(|scope| {
        scope
            .as_ref()
            .map(|record| (record.mode, record.answers_open))
    })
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
/// text, compiled into the build from the [`PARAMETERS`] mirror, one line per parameter in the
/// mirror's order, each `name=<default>`, `name=<policy>:<pick>,<pick>...` or `name=undecided`
/// followed by a single `\n`, with no header and nothing after the last line. It is not the
/// bytes of KCore's `kcore/open-points.toml`; the registry's equality test
/// (`the_parameters_mirror_kcores_registry` in `tests/backend/open_points.rs`, live once that
/// file is on the branch) keeps the mirror equal in content to that file, so two builds whose
/// mirrors agree give one digest whatever that file's formatting.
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
pub(crate) fn answer(point: OpenPoint, readings: &[ParameterReading]) -> Answer {
    let decided = point.parameter().choice != Choice::Undecided
        && readings.iter().all(|reading| {
            Parameter::named(reading.parameter).is_some_and(|parameter| {
                parameter.choice.admits(reading.reading) || parameter.krust_pick(reading.reading)
            })
        });
    answer_decided(point, decided, readings)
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
    /// How many points a run's scope on this thread stopped at ([`Answer::Open`]), and the last.
    static STOPPED: std::cell::Cell<(u64, Option<OpenPoint>)> =
        const { std::cell::Cell::new((0, None)) };
}

/// A mark of the stops at open points on this thread so far, and of what the innermost scope
/// had recorded of the stops of its work ([`stops`]): the point it first stopped at, the point
/// it first needed, and its gaps.
#[must_use = "a mark is read by `stopped_since` or given back by `withdraw_stops`"]
pub(crate) struct StopMark {
    stopped: (u64, Option<OpenPoint>),
    recorded: Option<(Option<OpenPoint>, Option<OpenPoint>, BTreeSet<ExploreGap>)>,
}

/// A mark of the stops at open points on this thread so far ([`stopped_since`],
/// [`withdraw_stops`]).
pub(crate) fn stops() -> StopMark {
    StopMark {
        stopped: STOPPED.get(),
        recorded: SCOPE.with_borrow(|scope| {
            scope
                .as_ref()
                .map(|record| (record.opened, record.needed, record.gaps.clone()))
        }),
    }
}

/// The last point a run's scope stopped at since `mark` ([`stops`]), `None` where it stopped at
/// none: a rewrite attempt whose work stopped at one stops there too, even where the route that
/// met it read the stop as an undecided outcome (a definedness fold, a solver's domain), since
/// what the attempt decided may differ between the parameter's readings, unless its outcome
/// holds in every reading (a refutation, [`withdraw_stops`]).
pub(crate) fn stopped_since(mark: &StopMark) -> Option<OpenPoint> {
    let (count, point) = STOPPED.get();
    (count != mark.stopped.0).then_some(point).flatten()
}

/// Withdraw the stops of the work done since `mark` ([`stops`]), work whose outcome holds in
/// every reading of the points it stopped at, so that the outcome depends on none of them: it
/// is no step at those points. What the innermost scope recorded since the mark is given back
/// (the point it first stopped at, the point it first needed, an Explore scope's, and its
/// gaps), and so is the count an enclosing attempt polls ([`stopped_since`]); a stop before the
/// mark stays. The innermost scope is the one the mark was taken in: scopes are dropped
/// innermost first, and one opened inside the work was dropped before, giving its record to it.
/// The count of answered points ([`answered`]) stays, so that no cache keeps the work's result.
pub(crate) fn withdraw_stops(mark: StopMark) {
    STOPPED.set(mark.stopped);
    if let Some((opened, needed, gaps)) = mark.recorded {
        SCOPE.with_borrow_mut(|scope| {
            if let Some(record) = scope {
                record.opened = opened;
                record.needed = needed;
                record.gaps = gaps;
            }
        });
    }
}

/// The number of points work on this thread answered so far: a cache of evaluations compares
/// it before and after a piece of work and keeps none whose work answered a point, since a
/// replay would neither take its readings in the serving scope nor stop where that scope stops
/// (`simplify`'s condition memo, its normal forms, `deferred`'s hook values).
pub(crate) fn answered() -> u64 {
    ANSWERED.get()
}

/// Whether a symbolic decider of `point` takes `readings` there ([`answer_readings`]): a
/// reading of the point stated as a condition or a value over terms that are not all values (a
/// domain of a partial application, an SMT translation of it). In a default-mode scope it does,
/// and the scope records them. Anywhere else, an Explore scope included, it takes none and
/// leaves the point undecided without stopping: the decider's weaker statement, which does not
/// decide the point, holds in every reading, so no step depends on the parameter there. A
/// decider whose statement is the registry's choice itself, fixed whatever reading is assigned
/// (k-rust's own ceil equations of `^Int` and `^%Int`, `builtin::ceil_equation_may_state`), asks
/// here; one that computes its statement from [`chosen_reading`] asks [`decides_by_reading`].
pub(crate) fn decides_symbolically(point: OpenPoint, readings: &[Option<&'static str>]) -> bool {
    if current() == Some(ReadingMode::Default) {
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
/// reading at a hook's point (node READVALUE), one of `some`, `none`, `some-or-none` and
/// `not-a-value`, stating the reading's own claim (a written `total` is not folded in). A mirror
/// test will then check this list against that field for each krust [`OpenPoint`]: a point
/// belongs here exactly where none of its parameter's readings is `none` or `some-or-none`; a
/// parameter whose readings are all `not-a-value` is outside the rule.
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
    let answer = SCOPE.with_borrow_mut(|scope| match scope {
        Some(record) => {
            let (mode, answers_open) = (record.mode, record.answers_open);
            answer_in(record, mode, answers_open, point, decided, readings)
        }
        None => Answer::Withhold,
    });
    if answer == Answer::Read {
        for reading in readings {
            crate::path_facts::note(crate::path_facts::PathFact::ParameterReading(*reading));
        }
    }
    answer
}

/// How work recorded in `record` answers `point` as a scope of `mode` that stops at a point
/// (`answers_open`) or withholds it would ([`answer_decided`]): `record`'s own mode, or, for a
/// withholding scope inside a run, the run's ([`rests_on_load_reading`]).
fn answer_in(
    record: &mut Record,
    mode: ReadingMode,
    answers_open: bool,
    point: OpenPoint,
    decided: bool,
    readings: &[ParameterReading],
) -> Answer {
    match mode {
        ReadingMode::Explore(assignment) => explore_answer(record, assignment, point, readings),
        ReadingMode::Default if decided => {
            record.used.extend(readings.iter().copied());
            Answer::Read
        }
        ReadingMode::Default | ReadingMode::Strict if answers_open => stop(record, point),
        ReadingMode::Default | ReadingMode::Strict => Answer::Withhold,
    }
}

/// A stop of the work in `record` at `point`, taking no reading ([`Answer::Open`]).
fn stop(record: &mut Record, point: OpenPoint) -> Answer {
    record.opened = record.opened.or(Some(point));
    STOPPED.set((STOPPED.get().0.wrapping_add(1), Some(point)));
    Answer::Open
}

/// How work recorded in `record`, read under the Explore assignment `assignment` (`record`'s
/// own, or its enclosing run's), answers `point`, where it would take `readings`: the
/// parameters it depends on are `point`'s and those of `readings`.
///
/// - One of them unassigned: the work stops there as in strict mode, and the first such is
///   recorded as needed.
/// - Every one assigned, and `readings` holds, for each, exactly its assigned reading: the work
///   takes them, as default mode takes a choice's, and the scope records them.
/// - Every one assigned, but for one of them `readings` holds another reading or none (the
///   work's code computes another reading there, or none): a gap, and the work takes none and
///   leaves the point undecided ([`Answer::Withhold`]), as work that must hold in every reading
///   does.
fn explore_answer(
    record: &mut Record,
    assignment: &Assignment,
    point: OpenPoint,
    readings: &[ParameterReading],
) -> Answer {
    let parameters = std::iter::once(point.parameter)
        .chain(readings.iter().map(|reading| reading.parameter))
        .collect::<Vec<_>>();
    if let Some(&parameter) = parameters
        .iter()
        .find(|parameter| assignment.reading(parameter).is_none())
    {
        record.needed = record.needed.or(Some(OpenPoint { parameter }));
        return stop(record, point);
    }
    let not_computed = parameters.iter().find_map(|&parameter| {
        let assigned = assignment.reading(parameter)?;
        let mut taken = readings
            .iter()
            .filter(|reading| reading.parameter == parameter)
            .peekable();
        let computed = taken.peek().is_some() && taken.all(|reading| reading.reading == assigned);
        (!computed).then_some(ExploreGap {
            point: OpenPoint { parameter },
            reading: assigned,
            cause: GapCause::NotComputed,
        })
    });
    if let Some(gap) = not_computed {
        record.gaps.insert(gap);
        return Answer::Withhold;
    }
    record.used.extend(readings.iter().copied());
    Answer::Read
}

/// Whether a symbolic decider of `point` whose statement is computed from the readings
/// `readings` takes them there ([`answer_readings`]), each given by [`chosen_reading`]: in a
/// default-mode scope, as [`decides_symbolically`] says; in an Explore scope that assigns the
/// parameter, where they are its assigned reading, which the scope records. Anywhere else it
/// takes none and leaves the point undecided without stopping, an Explore scope that does not
/// assign the parameter included: the decider's weaker statement holds in every reading, so no
/// step depends on the parameter there, as in strict mode.
pub(crate) fn decides_by_reading(point: OpenPoint, readings: &[Option<&'static str>]) -> bool {
    if assigned(point).is_some() {
        answer_readings(point, readings) == Answer::Read
    } else {
        decides_symbolically(point, readings)
    }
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
/// run does under either pick, and work that takes no reading withholds. An Explore scope
/// separates under an assigned `overload-equal`, records an assigned `overload-equal-covered-only`
/// and separates nothing, and records a gap for another reading, whose answer is not computed.
pub(crate) fn separates_overload_family(meet_closed: bool) -> bool {
    let point = OpenPoint::OVERLOAD_UNCOVERED_ARGUMENTS;
    let reading = chosen_reading(point, meet_closed);
    if reading == Some(OVERLOAD_EQUAL) {
        return answer_readings(point, &[reading]) == Answer::Read;
    }
    if reading == Some(OVERLOAD_EQUAL_COVERED_ONLY) && assigned(point) == reading {
        let _ = answer_readings(point, &[reading]);
    } else {
        let _ = answer_readings(point, &[None]);
    }
    false
}

/// Where some of `terms` is an application, directly or under one injection, of a production
/// of an overload family that kk:t407-overload-uncovered rules (constructor productions only,
/// [`crate::definition::FamilyClosure`], carried by the symbol as
/// `SymbolAttributes::overload_family`), whether every such family is closed under meets;
/// `None` where none is. Structural: it reads the two roots alone, so every site that separates
/// or decomposes two terms by their roots asks the one question.
pub(crate) fn ruled_overload_family(terms: &[&crate::term::Term]) -> Option<bool> {
    use crate::definition::FamilyClosure;
    use crate::term::TermKind;
    let mut ruled = None;
    for term in terms {
        let application = match term.kind() {
            TermKind::Injection { term, .. } => term,
            _ => *term,
        };
        let TermKind::Application { symbol, .. } = application.kind() else {
            continue;
        };
        match symbol.attributes.overload_family {
            Some(FamilyClosure::MeetClosed) => ruled = Some(ruled.unwrap_or(true)),
            Some(FamilyClosure::NotMeetClosed) => ruled = Some(false),
            Some(FamilyClosure::Unruled) | None => {}
        }
    }
    ruled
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
///   and records it, a strict run stops at the first, and an Explore scope answers by its
///   assignment.
/// - Work no run's own scope holds (the load, a client's analysis such as
///   [`crate::definition::BackendDefinition::data_heads`], a withholding scope) answers by
///   [`OVERLOAD_COVERED_EQUAL`] where the definition's load records it
///   ([`answers_by_load_reading_apart`]): the load's verdicts are computed under it, every
///   default-mode run over the definition lists it, and a withholding scope inside a strict or
///   Explore run answers as that run does.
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
/// encloses or a default-mode run encloses answer by it; a withholding scope inside a strict or
/// Explore run answers as that run does, stopping where the run would.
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
    let point = OpenPoint {
        parameter: reading.parameter,
    };
    let scope = SCOPE.with_borrow(|scope| {
        scope
            .as_ref()
            .map(|record| (record.answers_open, record.run))
    });
    match scope {
        Some((true, _)) => None,
        Some((false, Some(run @ (ReadingMode::Strict | ReadingMode::Explore(_))))) => {
            ANSWERED.set(ANSWERED.get().wrapping_add(1));
            let answer = SCOPE.with_borrow_mut(|scope| {
                let record = scope.as_mut().expect("the scope just read");
                answer_in(record, run, true, point, true, &[reading])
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
/// ([`OpenPoint::OVERLOADING_CONSTRUCTOR_IN_LEFT_SIDE`]): never. The row's default is `rest`,
/// no value, so the pair is left undecided and the point named: a run stops there in every mode
/// and work that takes no reading withholds; an Explore scope that assigns the parameter notes
/// a gap, krust computing no reading's answer there.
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
/// takes it where the parameter's choice gives it, and records it; a strict scope stops there; an
/// Explore scope takes it where its assignment gives the parameter `reading`, notes a gap
/// ([`GapCause::NotComputed`]) where it assigns another, and records the point as needed where it
/// assigns none (`explore_answer`). What that scope records reaches the scope it is opened in,
/// as an inner scope's does. `false` where `reading` is no reading of the parameter's entry.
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

    /// A parameter whose default `chosen` no reading names, of `kind`: the fixture of
    /// [`a_departure_records_an_alternative_only_a_measured_implementation_agrees_with`].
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

    /// A measured column of `source` and `relation` showing `outcome`, with evidence.
    const fn measured(source: &'static str, relation: &'static str, outcome: &'static str) -> Column {
        Column {
            source,
            outcome,
            relation: Some(relation),
            evidence: Some("crates/k-rust/tests/fixtures/reference/hooks/README.md:74"),
            mutant: None,
        }
    }

    /// kkids.py's `implementation_outcomes` rule, at the mirror (kk-ids-depart.sh's cases): a
    /// departure may record a default no reading names where a measured kompile, haskell or
    /// llvm column shows it and agrees (impl-depart, and a policy pick, impl-pick), and not
    /// where the only such column is krust's (impl-krust), departs (impl-departs) or is
    /// unmeasured (impl-unmeasured), nor on a row that is no departure (impl-plain). `rest`
    /// stays a departure's reserved outcome either way.
    #[test]
    fn a_departure_records_an_alternative_only_a_measured_implementation_agrees_with() {
        static AGREES: [Column; 2] = [
            measured("text", "departs", "rest"),
            measured("llvm", "agrees", "chosen"),
        ];
        let depart = alternative(RowKind::Departure { columns: &AGREES });
        assert!(depart.records("chosen"));
        assert!(depart.records(REST));
        assert!(!depart.records("other"));

        static PICKS: [&str; 2] = ["down", "chosen"];
        let pick = Parameter {
            choice: Choice::Policy {
                name: "fixture-policy",
                picks: &PICKS,
            },
            ..alternative(RowKind::Departure { columns: &AGREES })
        };
        assert!(pick.records("chosen"));

        static KRUST: [Column; 1] = [measured("krust", "agrees", "chosen")];
        static DEPARTS: [Column; 1] = [measured("llvm", "departs", "chosen")];
        static UNSETTLED: [Column; 1] = [measured("haskell", "unsettled", "chosen")];
        static TEXT: [Column; 1] = [measured("text", "agrees", "chosen")];
        static UNMEASURED: [Column; 1] = [Column::unmeasured("llvm")];
        static NO_EVIDENCE: [Column; 1] = [Column {
            evidence: None,
            ..measured("kompile", "agrees", "chosen")
        }];
        for columns in [
            &KRUST[..],
            &DEPARTS[..],
            &UNSETTLED[..],
            &TEXT[..],
            &UNMEASURED[..],
            &NO_EVIDENCE[..],
        ] {
            let parameter = alternative(RowKind::Departure { columns });
            assert!(!parameter.records("chosen"), "{columns:?}");
            assert!(parameter.records(REST), "{columns:?}");
        }
        let plain = alternative(RowKind::Choice);
        assert!(!plain.records("chosen"));
        assert!(!plain.records(REST));
    }

    const READING: ParameterReading = ParameterReading {
        parameter: "rule-with-two-priorities",
        reading: SMALLER_PRIORITY,
    };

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
    /// reading, no stop, no needed point reaches it, and an enclosing attempt polls no stop.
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
        // An Explore assignment that does not assign the point stops the work, which is given
        // back.
        let (taken, readings) = read_apart(explore(&[]), || {
            answer(OpenPoint::RULE_WITH_TWO_PRIORITIES, &[READING])
        });
        assert_eq!((taken, readings), (Answer::Open, Vec::new()));
        assert_eq!(current(), Some(ReadingMode::Default));
        assert_eq!(run.readings(), []);
        assert_eq!(
            (run.opened(), run.needed(), run.gaps()),
            (None, None, Vec::new())
        );
        assert_eq!(stopped_since(&mark), None);
        drop(run);
        assert_eq!(current(), None);
    }

    /// A point where the step names no reading (`None`, a reading no choice gives) is open in
    /// both modes and records nothing: the stop that strict mode and hypothesis runs rely on.
    /// The contrast is the parameter's default read as a reading, as `builtin::bytes` gives it at
    /// replaceat-empty-off-range, where a default-mode run records `rest` (moved: `builtin::bytes`
    /// gave `None` there, so a default-mode run stopped; rest: recorded).
    #[test]
    fn a_point_read_by_no_reading_is_open_in_both_modes() {
        let point = OpenPoint::REPLACEAT_EMPTY_OFF_RANGE;
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let scope = ReadingScope::enter(mode);
            assert_eq!(answer_readings(point, &[None]), Answer::Open, "{mode:?}");
            assert_eq!(scope.readings(), [], "{mode:?}");
        }
        let scope = ReadingScope::enter(ReadingMode::Default);
        assert_eq!(answer_readings(point, &[Some(REST)]), Answer::Read);
        assert_eq!(scope.readings(), [ParameterReading::of(point, REST)]);
    }

    fn explore(assignment: &[(&str, &str)]) -> ReadingMode {
        ReadingMode::explore(assignment.iter().fold(
            Assignment::empty(),
            |assignment, (parameter, reading)| {
                assignment
                    .with(parameter, reading)
                    .expect("a reading of the parameter's entry")
            },
        ))
    }

    /// An assignment reads only registry parameters, each at one of its entry's readings, once;
    /// equal assignments name one copy.
    #[test]
    fn an_assignment_reads_an_entrys_readings_once() {
        let empty = Assignment::empty();
        assert!(
            empty
                .with("rule-with-two-priorities", "priority-larger")
                .is_some()
        );
        // Not a parameter; not a reading of its entry; already assigned.
        assert_eq!(empty.with("priority-larger", "priority-larger"), None);
        assert_eq!(empty.with("rule-with-two-priorities", "no-value"), None);
        let once = empty
            .with("rule-with-two-priorities", "priority-larger")
            .unwrap();
        assert_eq!(
            once.with("rule-with-two-priorities", "priority-smaller"),
            None
        );
        assert_eq!(
            explore(&[("rule-with-two-priorities", "priority-larger")]),
            ReadingMode::Explore(once.interned())
        );
    }

    /// Equal assignments are interned as one copy, so interning one again keeps no further copy:
    /// a thousand repeats return the first copy and leave the count below a thousand more, while
    /// the tests running beside this one intern only a handful of distinct assignments. The
    /// contrast is the first interning of an assignment, after which the count holds it.
    #[test]
    fn an_assignment_interned_again_is_the_same_copy_and_keeps_no_other() {
        let assignment = Assignment::empty()
            .with("rule-with-two-priorities", "priority-smaller")
            .unwrap();
        let first = assignment.clone().interned();
        let after_first = Assignment::interned_count();
        assert!(after_first >= 1);
        for _ in 0..1000 {
            assert!(std::ptr::eq(assignment.clone().interned(), first));
        }
        assert!(Assignment::interned_count() < after_first + 1000);
    }

    /// Under the empty assignment a step at a decided parameter stops as in strict mode and the
    /// scope records the point as needed; with the parameter assigned the reading the step
    /// computes, it takes it and records it, as default mode does, and nothing is needed.
    #[test]
    fn an_explore_scope_stops_at_an_unassigned_point_and_reads_an_assigned_one() {
        let strict = ReadingScope::enter(ReadingMode::Strict);
        assert!(!takes_readings(
            OpenPoint::RULE_WITH_TWO_PRIORITIES,
            &[READING]
        ));
        assert_eq!(strict.needed(), None, "strict mode records no need");
        drop(strict);

        let empty = ReadingScope::enter(explore(&[]));
        let before = stops();
        assert!(!takes_readings(
            OpenPoint::RULE_WITH_TWO_PRIORITIES,
            &[READING]
        ));
        assert_eq!(
            stopped_since(&before),
            Some(OpenPoint::RULE_WITH_TWO_PRIORITIES)
        );
        assert_eq!(empty.needed(), Some(OpenPoint::RULE_WITH_TWO_PRIORITIES));
        assert_eq!(empty.opened(), Some(OpenPoint::RULE_WITH_TWO_PRIORITIES));
        assert_eq!((empty.readings(), empty.gaps()), (vec![], vec![]));
        drop(empty);

        let assigned =
            ReadingScope::enter(explore(&[("rule-with-two-priorities", SMALLER_PRIORITY)]));
        assert_eq!(
            chosen_reading(OpenPoint::RULE_WITH_TWO_PRIORITIES, false),
            Some(SMALLER_PRIORITY)
        );
        assert!(takes_readings(
            OpenPoint::RULE_WITH_TWO_PRIORITIES,
            &[READING]
        ));
        assert_eq!(assigned.readings(), [READING]);
        assert_eq!((assigned.needed(), assigned.gaps()), (None, vec![]));
    }

    /// Withdrawn stops (work whose outcome holds in every reading) leave no trace: no stop for
    /// an enclosing poll, and neither the point stopped at nor the point needed in the scope. A
    /// stop before the mark stays, in the poll of an earlier mark and in the scope; the contrast
    /// is the same stop not withdrawn, which the poll and the scope keep (above).
    #[test]
    fn withdrawn_stops_leave_no_trace_but_an_earlier_stop_stays() {
        let empty = ReadingScope::enter(explore(&[]));
        let before = stops();
        let inner = stops();
        assert!(!takes_readings(
            OpenPoint::RULE_WITH_TWO_PRIORITIES,
            &[READING]
        ));
        withdraw_stops(inner);
        assert_eq!(stopped_since(&before), None);
        assert_eq!((empty.opened(), empty.needed()), (None, None));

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
            Some(OpenPoint::RULE_WITH_TWO_PRIORITIES)
        );
        assert_eq!(empty.opened(), Some(OpenPoint::RULE_WITH_TWO_PRIORITIES));
        assert_eq!(empty.needed(), Some(OpenPoint::RULE_WITH_TWO_PRIORITIES));
    }

    /// A step whose code computes another reading than the assigned one takes none: a gap,
    /// recorded with the assigned reading, and the step neither reads nor stops. The contrast is
    /// the same step with the reading it computes assigned (above).
    #[test]
    fn an_assigned_reading_the_step_does_not_compute_is_a_gap() {
        let scope =
            ReadingScope::enter(explore(&[("rule-with-two-priorities", "priority-larger")]));
        let before = stops();
        assert_eq!(
            answer(OpenPoint::RULE_WITH_TWO_PRIORITIES, &[READING]),
            Answer::Withhold
        );
        assert_eq!(stopped_since(&before), None);
        assert_eq!(
            scope.gaps(),
            [ExploreGap {
                point: OpenPoint::RULE_WITH_TWO_PRIORITIES,
                reading: "priority-larger",
                cause: GapCause::NotComputed,
            }]
        );
        assert_eq!((scope.needed(), scope.readings()), (None, vec![]));
    }

    /// A parameter is read under an assignment where the step computes its reading, and a step
    /// that computes none (no readings) is a gap there; unassigned, it is needed, whatever its
    /// registry choice gives.
    #[test]
    fn a_parameter_is_read_or_a_gap_under_an_assignment() {
        let point = OpenPoint::BYTES_NEGATIVE_START;
        let empty = ReadingScope::enter(explore(&[]));
        assert_eq!(chosen_reading(point, false), Some(NO_VALUE));
        assert_eq!(answer_readings(point, &[Some(NO_VALUE)]), Answer::Open);
        assert_eq!(empty.needed(), Some(point));
        drop(empty);
        let scope = ReadingScope::enter(explore(&[("bytes-negative-start", NO_VALUE)]));
        assert_eq!(chosen_reading(point, false), Some(NO_VALUE));
        assert_eq!(answer_readings(point, &[Some(NO_VALUE)]), Answer::Read);
        assert_eq!(scope.readings(), [ParameterReading::of(point, NO_VALUE)]);
        assert_eq!(answer(point, &[]), Answer::Withhold);
        assert_eq!(scope.gaps().len(), 1);
    }

    /// Work that must hold in every reading, inside an Explore run, takes no reading of the
    /// assignment and records nothing; what an inner run scope records reaches the outer one
    /// when it is dropped.
    #[test]
    fn a_withholding_scope_inside_explore_ignores_the_assignment_and_inner_records_merge() {
        let outer = ReadingScope::enter(explore(&[("rule-with-two-priorities", SMALLER_PRIORITY)]));
        {
            let _withholding = ReadingScope::withholding();
            assert_eq!(assigned(OpenPoint::RULE_WITH_TWO_PRIORITIES), None);
            assert_eq!(
                answer(OpenPoint::RULE_WITH_TWO_PRIORITIES, &[READING]),
                Answer::Withhold
            );
        }
        assert_eq!((outer.readings(), outer.gaps()), (vec![], vec![]));
        {
            let _inner =
                ReadingScope::enter(explore(&[("rule-with-two-priorities", SMALLER_PRIORITY)]));
            assert_eq!(answer(OpenPoint::INT_POW_NEGATIVE, &[]), Answer::Open);
            note_unanswered(OpenPoint::RULE_WITH_TWO_PRIORITIES);
        }
        assert_eq!(outer.needed(), Some(OpenPoint::INT_POW_NEGATIVE));
        assert_eq!(
            outer.gaps(),
            [ExploreGap {
                point: OpenPoint::RULE_WITH_TWO_PRIORITIES,
                reading: SMALLER_PRIORITY,
                cause: GapCause::NotComputed,
            }]
        );
    }

    /// A reading that names no value is told from one krust does not compute.
    #[test]
    fn an_unanswered_reading_is_told_by_whether_it_names_a_value() {
        let scope = ReadingScope::enter(explore(&[
            ("int-pow-negative", "rest"),
            ("list-off-range", FROM_BACK_UPDATE),
        ]));
        note_unanswered(OpenPoint::INT_POW_NEGATIVE);
        note_unanswered(OpenPoint::LIST_OFF_RANGE);
        note_unanswered(OpenPoint::CHR_ORD_OFF_RANGE);
        assert_eq!(
            scope
                .gaps()
                .iter()
                .map(|gap| (gap.point, gap.cause))
                .collect::<Vec<_>>(),
            [
                (OpenPoint::INT_POW_NEGATIVE, GapCause::NamesNoValue),
                (OpenPoint::LIST_OFF_RANGE, GapCause::NotComputed),
            ]
        );
    }

    /// Work resting on a reading of a definition's load answers by it outside a run (the load),
    /// where it is marked apart from other answered points, and in a default run, which took it
    /// before its first step and records nothing more. A strict run stops there; an Explore run
    /// needs it unassigned, takes it assigned, and records a gap under the mutant.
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
            assert_eq!(scope.opened(), Some(point));
            assert_eq!(stopped_since(&before), Some(point));
        }
        {
            let scope = ReadingScope::enter(explore(&[]));
            assert!(!rests_on_load_reading(reading));
            assert_eq!((scope.opened(), scope.needed()), (Some(point), Some(point)));
        }
        {
            let scope = ReadingScope::enter(explore(&[(point.parameter, IS_VALUE)]));
            assert!(rests_on_load_reading(reading));
            assert_eq!((scope.needed(), scope.readings()), (None, vec![reading]));
        }
        {
            let scope = ReadingScope::enter(explore(&[(point.parameter, "may-denote-nothing")]));
            assert!(!rests_on_load_reading(reading));
            assert_eq!(
                (scope.opened(), scope.needed(), scope.readings()),
                (None, None, vec![])
            );
            assert_eq!(
                scope.gaps(),
                [ExploreGap {
                    point,
                    reading: "may-denote-nothing",
                    cause: GapCause::NotComputed,
                }]
            );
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
            assert_eq!(scope.opened(), Some(point));
        }
        {
            let scope = ReadingScope::enter(ReadingMode::Strict);
            {
                let _withholding = ReadingScope::withholding();
                assert!(!takes_overload_equations(&[point], &listed));
            }
            assert_eq!(scope.opened(), Some(point));
        }
    }

    /// A withholding scope answers as the run around it does: inside a strict run it does not
    /// rest on the reading and stops, naming the parameter on the run's record once dropped;
    /// inside an Explore run without the parameter it needs it; inside a default run, nested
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
            assert_eq!(stopped_since(&before), Some(point));
            assert_eq!((scope.opened(), scope.readings()), (Some(point), vec![]));
        }
        {
            let scope = ReadingScope::enter(explore(&[]));
            {
                let _withholding = ReadingScope::withholding();
                assert!(!rests_on_load_reading(reading));
            }
            assert_eq!(scope.needed(), Some(point));
        }
        {
            let scope = ReadingScope::enter(explore(&[(point.parameter, IS_VALUE)]));
            {
                let _withholding = ReadingScope::withholding();
                assert!(rests_on_load_reading(reading));
            }
            assert_eq!((scope.opened(), scope.needed()), (None, None));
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

    /// A departure row whose entry has no `rest` reading records `rest`, its reserved outcome,
    /// and, its default being `rest`, its own columns' mutant ids, the names of krust's picks
    /// there, and no other name outside its readings; a row of the same shape without `kind`
    /// records no `rest` and no mutant id, which are then no readings of its entry.
    ///
    /// Moved: `no-value`, the llvm column's mutant, was not recorded (cause: the owner's ruling,
    /// relayed by a8, 2026-11-28, that a row's own column mutant ids name krust's picks at a
    /// `rest` row).
    #[test]
    fn only_a_departure_records_rest_beyond_its_readings() {
        const COLUMNS: &[Column] = &[Column {
            source: "llvm",
            outcome: "throws: no value",
            relation: Some("departs"),
            evidence: Some("crates/k-rust/tests/fixtures/reference/hooks/evidence.llvm.err"),
            mutant: Some("no-value"),
        }];
        let departure = Parameter {
            name: "search-past-somewhere",
            entry: "kk:t900-one-point",
            point: None,
            readings: &["from-start"],
            kind: RowKind::Departure { columns: COLUMNS },
            choice: Choice::Default(REST),
        };
        assert!(departure.records(REST));
        assert!(departure.records("from-start"));
        assert!(departure.records("no-value"));
        assert!(!departure.records("not-a-mutant"));
        let decided = Parameter {
            choice: Choice::Default("from-start"),
            ..departure
        };
        assert!(!decided.records("no-value"));
        let choice = Parameter {
            kind: RowKind::Choice,
            ..departure
        };
        assert!(!choice.records(REST));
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
        let pick = ParameterReading {
            parameter: "find-negative-index",
            reading: "from-start",
        };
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
            RequestAnswer::<bool>::Open(OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING).decided(),
            None
        );
    }

    /// krust's picks at the rows the owner ruled (a8, 2026-11-28): each is recorded, not
    /// admitted by the row's choice, and so taken in default mode as krust's own value, not the
    /// registry's; `rest` itself and a decided default are no pick.
    #[test]
    fn krust_picks_at_rest_rows_are_recorded_and_not_admitted() {
        for (parameter, pick) in [
            ("find-negative-index", "from-start"),
            ("rfind-below-zero", "bound-at-or-before"),
            ("search-at-length", "occurs-at-length"),
            ("count-empty-needle", DESCRIPTION),
            ("replaceat-empty-off-range", "letter"),
            ("chrchar-surrogate-number", NO_VALUE),
            ("replace-empty-needle", "description-past-length"),
            // The mutant id of the row's krust column, recordable at a row decided `rest`.
            ("float-literal-above-range", OVERFLOW_TO_INFINITY),
        ] {
            let row = Parameter::named(parameter).expect("a registry row");
            assert!(row.krust_pick(pick), "{parameter} {pick}");
            assert!(row.records(pick), "{parameter} {pick}");
            assert!(!row.choice.admits(pick), "{parameter} {pick}");
            assert!(!row.krust_pick(REST), "{parameter}");
        }
        // krust's value at a `total` symbol, recorded by name: a pick, but no reading of the
        // entry, so no Explore assignment takes it.
        for parameter in [
            "replaceat-empty-off-range",
            "chrchar-surrogate-number",
            "float-to-int-non-finite",
        ] {
            let row = Parameter::named(parameter).expect("a registry row");
            assert!(row.krust_pick(UNSPECIFIED), "{parameter}");
            assert!(!row.records(UNSPECIFIED), "{parameter}");
            assert!(
                Assignment::empty().with(parameter, UNSPECIFIED).is_none(),
                "{parameter}"
            );
        }
        // krust's own pick at float-nan-sign-after-negation, sign-kept (KRUST_OWN_PICKS): a
        // pick, but no reading of the entry, so no Explore assignment takes it; and no pick of
        // another row.
        let negation = Parameter::named("float-nan-sign-after-negation").expect("a registry row");
        assert!(negation.krust_pick(SIGN_KEPT));
        assert!(!negation.records(SIGN_KEPT));
        assert!(!negation.krust_pick(REST));
        assert!(!negation.krust_pick("sign-flips"));
        assert!(
            Assignment::empty()
                .with("float-nan-sign-after-negation", SIGN_KEPT)
                .is_none()
        );
        assert!(
            !Parameter::named("float-neg-nan")
                .expect("a registry row")
                .krust_pick(SIGN_KEPT)
        );
        let decided = Parameter::named("rfind-direction").expect("a registry row");
        assert!(!decided.krust_pick(UNSPECIFIED));
        assert!(!decided.krust_pick(AT_OR_BEFORE));
        assert!(!decided.krust_pick("at-or-after"));
        let policy = Parameter::named("replace-empty-needle").expect("a registry row");
        assert!(!policy.krust_pick(DESCRIPTION));
    }
}
