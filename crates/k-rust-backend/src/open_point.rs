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
//! A run stops so at an undecided parameter in both modes. The mode is the innermost open
//! [`ReadingScope`] on the thread; with none open a step stops so too, so that no step runs on a
//! reading no one records.

use std::{cell::RefCell, collections::BTreeSet, marker::PhantomData};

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

    /// kk:t427-mint-literal-width: the element of a machine-integer literal whose integer the
    /// width cannot hold, outside `[-2^(W-1), 2^W)` (`literal`, `term::mint_literal_open`).
    pub const MINT_LITERAL_OUT_OF_RANGE: Self = Self {
        parameter: "mint-literal-out-of-range",
    };

    /// kk:t214-eq-nonexec-owise: whether a non-executable function equation takes part in the
    /// order of its function's equations beside an `owise` one. Where an `owise` equation
    /// applies to an application that a non-executable sibling its premise does not exclude
    /// may match, whether the `owise` equation states its value there rests on this point, and
    /// the evaluation stops there, taking no reading of it (`rule::NonexecutableSiblings`,
    /// `simplify::scan`).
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

    /// kk:t442-float-nonpositive-format-field: `roundFloat`, `Int2Float` and `maxValueFloat` at
    /// a precision or an exponent width that is not positive (`builtin::float`).
    pub const FLOAT_FORMAT_NONPOSITIVE_FIELD: Self = Self {
        parameter: "float-format-nonpositive-field",
    };

    /// kk:t445-bytes2int-empty: `Bytes2Int` at `.Bytes` (`builtin::bytes`).
    pub const BYTES_TO_INT_EMPTY: Self = Self {
        parameter: "bytes-to-int-empty",
    };

    /// kk:t178-replaceat-end-bound: `replaceAtBytes(DEST, INDEX, SRC)` at `0 <= INDEX` with
    /// `INDEX + N` the length of `DEST` (`N` that of `SRC`) (`builtin::bytes`).
    pub const REPLACEAT_END_BOUND: Self = Self {
        parameter: "replaceat-end-bound",
    };

    /// kk:t447-replaceat-memset-negative-start: `replaceAtBytes(DEST, INDEX, SRC)` at `N >= 1`
    /// with `INDEX < 0` and `0 <= INDEX + N < L` (`N` the length of `SRC`, `L` that of `DEST`)
    /// (`builtin::bytes`). The entry's `memsetBytes` half has no evaluator and meets no point.
    pub const BYTES_NEGATIVE_START: Self = Self {
        parameter: "bytes-negative-start",
    };

    /// kk:t448-replaceat-empty-off-range: `replaceAtBytes(DEST, INDEX, SRC)` at an empty `SRC`
    /// with `INDEX < 0` or `INDEX > L` (`L` the length of `DEST`) (`builtin::bytes`).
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
    /// The catalogue entry that rules on the point, `kk:<dir>`. Provenance for readers only:
    /// nothing a run answers or records names it.
    pub entry: &'static str,
    /// The registry's `default`, or its `policy` and `picks`; [`Choice::Undecided`] exactly when
    /// its `status` is `undecided`.
    pub choice: Choice,
}

/// How a parameter's reading is chosen.
#[derive(Debug, Eq, PartialEq)]
pub enum Choice {
    /// One of the entry's readings, everywhere.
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
}

/// kk:t03-applied-rule-blocks' reading `applied-blocks`: whether a rule applies is decided by
/// its left side and its `requires`, so an application whose result has no value still blocks
/// the rules of a larger priority number.
pub(crate) const APPLIED_BLOCKS: &str = "applied-blocks";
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
pub(crate) const DISTINCT_ELEMENTS: &str = "distinct-elements";
/// kk:t439-kompiled-start's reading `initializer-value`: the start's `<generatedCounter>` holds
/// what the equation of the counter cell's initializer states, reached through the equation of
/// the symbol `topCellInitializer` names. A start that writes that content itself (the
/// constructor start of a kompiled definition) has taken this reading there.
pub const START_COUNTER_INITIALIZER_VALUE: ParameterReading = ParameterReading {
    parameter: "start-counter",
    reading: "initializer-value",
};
/// kk:t202-int-pow-negative's and kk:t208-int-powmod-negative's reading `integer-power`: at
/// `B < 0` the power is stated where it is an integer, at `|A| = 1`.
pub(crate) const INTEGER_POWER: &str = "integer-power";
/// The reading `no-value` of kk:t202-int-pow-negative, kk:t208-int-powmod-negative,
/// kk:t356-list-off-range, kk:t441-mint-division-by-zero, kk:t174-chr-off-range and
/// kk:t442-float-nonpositive-format-field: the application has no value at the point.
pub(crate) const NO_VALUE: &str = "no-value";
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
/// kk:t178-replaceat-end-bound's reading `description`: the description holds where each
/// replaced position is a valid index, so a replacement that ends at the length of `DEST` is
/// `DEST` with its last `N` bytes replaced.
pub(crate) const DESCRIPTION: &str = "description";
/// The policy `stated-value-else-none` (kk:t202-int-pow-negative, kk:t208-int-powmod-negative,
/// kk:t441-mint-division-by-zero):
/// the reading that states a value where one of its picks states one at the instance, and
/// `no-value` elsewhere.
const STATED_VALUE_ELSE_NONE: &str = "stated-value-else-none";

/// The reading the choice of `point`'s parameter takes at an instance, where `stated` says
/// whether a reading among its picks states a value there (read only by a policy that asks):
/// its default; `stated-value-else-none`'s pick (the pick other than `no-value` where `stated`,
/// `no-value` elsewhere); `None` for an undecided parameter or a policy this build does not
/// know, which no step reads.
pub(crate) fn chosen_reading(point: OpenPoint, stated: bool) -> Option<&'static str> {
    match &point.parameter().choice {
        Choice::Default(reading) => Some(reading),
        Choice::Policy { name, picks } if *name == STATED_VALUE_ELSE_NONE => picks
            .iter()
            .copied()
            .find(|pick| (*pick == NO_VALUE) != stated),
        Choice::Policy { .. } | Choice::Undecided => None,
    }
}

/// Every parameter of KCore's registry, `kcore/open-points.toml`, in its order (as of KCore's
/// `q-reg-open` at c4159639b).
pub const PARAMETERS: &[Parameter] = &[
    Parameter {
        name: "rule-blocks-with-undefined-result",
        entry: "kk:t03-applied-rule-blocks",
        choice: Choice::Default(APPLIED_BLOCKS),
    },
    Parameter {
        name: "hook-at-declared-sort",
        entry: "kk:t207-hook-result-sort",
        choice: Choice::Default("hook-carries"),
    },
    Parameter {
        name: "constructor-attribute-meaning",
        entry: "kk:t396-ctor-attribute-alone",
        choice: Choice::Default("constructors-for-sort"),
    },
    Parameter {
        name: "functional-attribute-meaning",
        entry: "kk:t397-functional-attribute-alone",
        choice: Choice::Default("functional-axiom"),
    },
    Parameter {
        name: "constructor-term-value-count",
        entry: "kk:t400-ctor-functional",
        choice: Choice::Default("one-value"),
    },
    Parameter {
        name: "rule-with-two-priorities",
        entry: "kk:t410-two-priority-attributes",
        choice: Choice::Default(SMALLER_PRIORITY),
    },
    Parameter {
        name: "rule-owise-beside-priority",
        entry: "kk:t424-rewrite-owise-beside-another-priority",
        choice: Choice::Policy {
            name: "least-candidate",
            picks: &[PRIORITY_ATTRIBUTE, PRIORITY_OWISE],
        },
    },
    Parameter {
        name: "equation-owise-beside-priority",
        entry: "kk:t425-eq-owise-beside-another-priority",
        choice: Choice::Policy {
            name: "least-candidate",
            picks: &[PRIORITY_ATTRIBUTE, PRIORITY_OWISE],
        },
    },
    Parameter {
        name: "mint-literal-out-of-range",
        entry: "kk:t427-mint-literal-width",
        choice: Choice::Default(RESIDUE),
    },
    Parameter {
        name: "overload-uncovered-arguments",
        entry: "kk:t407-overload-uncovered",
        choice: Choice::Undecided,
    },
    Parameter {
        name: "priority-not-a-numeral",
        entry: "kk:t409-priority-not-numeral",
        choice: Choice::Undecided,
    },
    Parameter {
        name: "rewrite-free-set-variable",
        entry: "kk:t411-rewrite-free-set-variable",
        choice: Choice::Undecided,
    },
    Parameter {
        name: "cell-below-its-collection",
        entry: "kk:t260-cell-collection-subsort",
        choice: Choice::Default("one-cell-collection"),
    },
    Parameter {
        name: "equation-nonexecutable-beside-owise",
        entry: "kk:t214-eq-nonexec-owise",
        choice: Choice::Undecided,
    },
    Parameter {
        name: "function-application-without-equation",
        entry: "kk:t13-fn-no-equation",
        choice: Choice::Undecided,
    },
    Parameter {
        name: "start-counter",
        entry: "kk:t439-kompiled-start",
        choice: Choice::Default("initializer-value"),
    },
    Parameter {
        name: "int-pow-negative",
        entry: "kk:t202-int-pow-negative",
        choice: Choice::Policy {
            name: "stated-value-else-none",
            picks: &["integer-power", "no-value"],
        },
    },
    Parameter {
        name: "int-powmod-negative",
        entry: "kk:t208-int-powmod-negative",
        choice: Choice::Policy {
            name: "stated-value-else-none",
            picks: &["integer-power", "no-value"],
        },
    },
    Parameter {
        name: "replace-negative-count",
        entry: "kk:t175-replace-negative-count",
        choice: Choice::Default("no-value"),
    },
    Parameter {
        name: "memset-bounds",
        entry: "kk:t179-memset-bounds",
        choice: Choice::Default("no-value"),
    },
    Parameter {
        name: "memset-value-range",
        entry: "kk:t450-memset-value-range",
        choice: Choice::Default("letter"),
    },
    Parameter {
        name: "bytes-negative-start",
        entry: "kk:t447-replaceat-memset-negative-start",
        choice: Choice::Undecided,
    },
    Parameter {
        name: "replaceat-empty-off-range",
        entry: "kk:t448-replaceat-empty-off-range",
        choice: Choice::Undecided,
    },
    Parameter {
        name: "rangemap-off-domain",
        entry: "kk:t355-rangemap-off-domain",
        choice: Choice::Default("no-value"),
    },
    Parameter {
        name: "list-off-range",
        entry: "kk:t356-list-off-range",
        choice: Choice::Default("no-value"),
    },
    Parameter {
        name: "chr-ord-off-range",
        entry: "kk:t174-chr-off-range",
        choice: Choice::Default("no-value"),
    },
    Parameter {
        name: "collection-order-and-choice",
        entry: "kk:t206-collection-order-choice",
        choice: Choice::Default("empty-no-value"),
    },
    Parameter {
        name: "collection-member-order",
        entry: "kk:t451-collection-member-order",
        choice: Choice::Default("value-order"),
    },
    Parameter {
        name: "mint-division-by-zero",
        entry: "kk:t441-mint-division-by-zero",
        choice: Choice::Policy {
            name: "stated-value-else-none",
            picks: &["modulus-dividend", "no-value"],
        },
    },
    Parameter {
        name: "float-format-nonpositive-field",
        entry: "kk:t442-float-nonpositive-format-field",
        choice: Choice::Default("no-value"),
    },
    Parameter {
        name: "int-to-bytes-unsigned-negative",
        entry: "kk:t444-int2bytes-nolen-unsigned-negative",
        choice: Choice::Default("length-bound"),
    },
    Parameter {
        name: "bytes-to-int-empty",
        entry: "kk:t445-bytes2int-empty",
        choice: Choice::Default("zero"),
    },
    Parameter {
        name: "hookless-token-literal",
        entry: "kk:t440-hookless-token-dv",
        choice: Choice::Default("distinct-elements"),
    },
    Parameter {
        name: "replaceat-end-bound",
        entry: "kk:t178-replaceat-end-bound",
        choice: Choice::Default("description"),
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
}

/// A reading a step of a run took for a parameter: `reading` is one of the readings of the
/// parameter's catalogue entry, the one its default or policy gave there.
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
            point.parameter().choice.admits(reading),
            "{reading} is no reading {point}'s choice takes"
        );
        Self {
            parameter: point.parameter,
            reading,
        }
    }
}

/// The readings of the innermost open [`ReadingScope`]: its mode, whether a step depending on a
/// parameter it takes no reading of stops the work there (a run's scope) or is withheld undecided (work that must hold in every
/// reading, inside or outside a run), and what its steps took.
struct Record {
    mode: ReadingMode,
    answers_open: bool,
    used: BTreeSet<ParameterReading>,
    /// The first point at which the work inside stopped, taking no reading ([`Answer::Open`]).
    opened: Option<OpenPoint>,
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
            used: BTreeSet::new(),
            opened: None,
            request_literals_read: false,
        })
    }

    /// The scope of work that must hold in every reading and is no run's answer (the load, a
    /// judgement in `Proof` evaluation mode inside a run, a probe's, an observer's or a state
    /// match's work): it takes no reading, and a point it meets is withheld undecided
    /// ([`Answer::Withhold`]), as outside every scope.
    pub fn withholding() -> Self {
        Self::open(Record {
            mode: ReadingMode::Strict,
            answers_open: false,
            used: BTreeSet::new(),
            opened: None,
            request_literals_read: false,
        })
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
}

impl Drop for ReadingScope {
    fn drop(&mut self) {
        SCOPE.with_borrow_mut(|scope| {
            let inner = std::mem::replace(scope, self.previous.take());
            if let (Some(inner), Some(outer)) = (inner, scope.as_mut()) {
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
    /// The work met `point` and takes no reading of it (strict mode, or an undecided
    /// parameter): the request's answer is `open(<parameter>)`, whatever the work produced.
    Open(OpenPoint),
}

/// Run `action`, the work of a request that is no run (a simplification, an implication), in
/// reading mode `mode`, as a run is: `request_literals` are the out-of-range machine-integer
/// literals the request holds as written (`definition::RequestLiterals`, collected by
/// admitting its patterns `for_execution`). In default mode the request reads them as their
/// residue, records the reading, and its admissions inside `action` take them; equations
/// holding such literals are taken with the residue too. In strict mode a request holding one
/// stops without running `action`, taking no reading of its literals, and so does one whose
/// work stopped at a step depending on a parameter.
pub fn read_request<T>(
    mode: ReadingMode,
    request_literals: &[std::sync::Arc<str>],
    action: impl FnOnce() -> T,
) -> RequestAnswer<T> {
    let scope = ReadingScope::enter(mode);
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

/// The mode of the innermost open [`ReadingScope`] on this thread, `None` when none is open.
pub fn current() -> Option<ReadingMode> {
    SCOPE.with_borrow(|scope| scope.as_ref().map(|record| record.mode))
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
/// parameter is never read.
pub(crate) fn answer(point: OpenPoint, readings: &[ParameterReading]) -> Answer {
    let decided = point.parameter().choice != Choice::Undecided
        && readings.iter().all(|reading| {
            Parameter::named(reading.parameter)
                .is_some_and(|parameter| parameter.choice.admits(reading.reading))
        });
    answer_decided(point, decided, readings)
}

/// How work answers `point` where the choice of its parameter takes the readings `readings`
/// there, each a reading of `point`'s own parameter ([`chosen_reading`]); `None` among them, a
/// reading no choice gives, makes the point undecided there, so that no step reads it.
pub(crate) fn answer_readings(point: OpenPoint, readings: &[Option<&'static str>]) -> Answer {
    match readings.iter().copied().collect::<Option<Vec<_>>>() {
        Some(readings) => answer(
            point,
            &readings
                .into_iter()
                .map(|reading| ParameterReading::of(point, reading))
                .collect::<Vec<_>>(),
        ),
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

/// A mark of the stops at open points on this thread so far ([`stopped_since`]).
pub(crate) fn stops() -> u64 {
    STOPPED.get().0
}

/// The last point a run's scope stopped at since `mark` ([`stops`]), `None` where it stopped at
/// none: a rewrite attempt whose work stopped at one stops there too, even where the route that
/// met it read the stop as an undecided outcome (a definedness fold, a solver's domain), since
/// what the attempt decided may differ between the parameter's readings.
pub(crate) fn stopped_since(mark: u64) -> Option<OpenPoint> {
    let (count, point) = STOPPED.get();
    (count != mark).then_some(point).flatten()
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
/// and the scope records them. Anywhere else it takes none and leaves the point undecided
/// without stopping: the decider's weaker statement, which does not decide the point, holds in
/// every reading, so no step depends on the parameter there.
pub(crate) fn decides_symbolically(point: OpenPoint, readings: &[Option<&'static str>]) -> bool {
    if current() == Some(ReadingMode::Default) {
        answer_readings(point, readings) == Answer::Read
    } else {
        ANSWERED.set(ANSWERED.get().wrapping_add(1));
        false
    }
}

/// Note that work met a point whose answer there holds in every reading of its parameter, so it
/// neither takes a reading nor stops (an evaluation that reads only an application's
/// definedness, where every reading gives it a value: `builtin`'s `member_order`). It still
/// counts as an answered point ([`answered`]), so that no cache keeps the work's result and
/// serves it to work that reads the value, which must take a reading or stop there.
pub(crate) fn holds_in_every_reading() {
    ANSWERED.set(ANSWERED.get().wrapping_add(1));
}

fn answer_decided(point: OpenPoint, decided: bool, readings: &[ParameterReading]) -> Answer {
    ANSWERED.set(ANSWERED.get().wrapping_add(1));
    let answer = SCOPE.with_borrow_mut(|scope| match scope {
        Some(record) if decided && record.mode == ReadingMode::Default => {
            record.used.extend(readings.iter().copied());
            Answer::Read
        }
        Some(record) if record.answers_open => {
            record.opened = record.opened.or(Some(point));
            STOPPED.set((STOPPED.get().0.wrapping_add(1), Some(point)));
            Answer::Open
        }
        _ => Answer::Withhold,
    });
    if answer == Answer::Read {
        for reading in readings {
            crate::path_facts::note(crate::path_facts::PathFact::ParameterReading(*reading));
        }
    }
    answer
}

/// Whether a step takes `readings` at `point` ([`answer`] is [`Answer::Read`]); a rewrite step
/// that does not stops there (the `open(<parameter>)` halt) whether its scope withholds or stops, since a
/// step has no undecided answer of its own.
pub(crate) fn takes_readings(point: OpenPoint, readings: &[ParameterReading]) -> bool {
    answer(point, readings) == Answer::Read
}

#[cfg(test)]
mod tests {
    use super::*;

    const READING: ParameterReading = ParameterReading {
        parameter: "rule-with-two-priorities",
        reading: SMALLER_PRIORITY,
    };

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

    #[test]
    fn an_undecided_parameter_is_open_in_both_modes() {
        let _scope = ReadingScope::enter(ReadingMode::Default);
        let point = OpenPoint {
            parameter: "priority-not-a-numeral",
        };
        assert!(!takes_readings(point, &[]));
    }
}
