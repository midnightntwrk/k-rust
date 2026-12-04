//! In-process evaluation of the backend hooks: dispatch by `HookName` to the
//! per-namespace modules, each hook a bounded computation on evaluated arguments; counted by the
//! caller as `Counter::SimplifyBuiltinEvaluations`; a responsibility, not an algorithm; no
//! worklist.

use std::{cmp::Ordering, fmt, sync::Arc};

use num_bigint::{BigInt, Sign};
use num_traits::{One, Signed, ToPrimitive, Zero};

mod bytes;
mod collection_item;
mod declaration_facts;
mod evaluated;
mod float;
#[cfg(test)]
mod hook_models;
mod hook_signature;
mod json;
mod krypto;
mod list;
mod map;
mod mint;
mod rangemap;
pub(crate) use rangemap::{
    MapComparison, compare_range_maps, ground_range_map, range_map_writing, same_range_map,
    split_writings_are_one,
};
mod result_collection;
mod set;
mod string;
mod substitution;
mod symbolic;

pub use evaluated::dispatches_by_default;
#[cfg(test)]
pub(crate) use evaluated::evaluates;
pub(crate) use symbolic::reduce as reduce_symbolic;

pub use crate::collection_role::{
    CollectionKind, CollectionRole, RoleDeclaration, misfit as collection_role_misfit,
};
pub(crate) use bytes::constant_marks_part;
pub(crate) use collection_item::{Operand as CollectionOperand, read as read_collection_item};
pub use declaration_facts::DeclarationFacts;
pub(crate) use string::stated_no_value_entry;

pub use float::MIXED_FORMAT_HOOKS;
pub(crate) use float::{evident_format, evident_mixed_formats};
pub use hook_signature::{CollectionShape, SortFacts, misfit as collection_hook_misfit};
pub(crate) use hook_signature::{LoadedSorts, render as render_sort};
pub(crate) use result_collection::{ResultCollection, stored_at};
pub(crate) use substitution::KVarSorts;

use k_rust_kore::names::{BuiltinSort, WellKnownSymbol};

use crate::{
    allowance::Allowance,
    choice_sampling,
    definition::BackendDefinition,
    evaluation::EvaluationMode,
    matching::{InjectionEquality, SortGraph, match_injection_equality},
    stop::{Layered, Stoppable, Unwind},
    term::{
        DomainKind, Items, Sort, Term, TermKind, Variable,
        domain::BuiltDomainValues,
        head::{
            ConstructorGround, Fixed, FixedRoot, Head, NoEvidence, ReadingPair, ReadingPairs,
            RootComparison, classify_value, compare_roots,
        },
        names::{HookName, HookNamespace},
    },
    transition::ExecutionEvaluationContext,
};

/// The result of a hook inside this module: `?` propagates a stop and a failure alike, and the
/// public entry points separate them with [`Layered::layered`].
pub(crate) type HookResult<T> = Result<T, Unwind<BuiltinError>>;

/// A failure of a hook's evaluation, separate from a stop of it: one determined by the hook's
/// arguments (an arity or a sort the hook's declaration does not admit, a malformed token), or a
/// hook provider's failure ([`HookFailed`](Self::HookFailed)). Neither is a claim about the
/// application's value: every route reports it as the failure it is.
///
/// An interruption cannot be constructed as a builtin failure:
///
/// ```compile_fail,E0599
/// use k_rust_backend::builtin::BuiltinError;
/// let _ = BuiltinError::Interrupted;
/// ```
///
/// An argument failure can be constructed:
///
/// ```
/// use k_rust_backend::builtin::BuiltinError;
/// let _ = BuiltinError::WrongArity { hook: "INT.add".into(), expected: 2, actual: 1 };
/// ```
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum BuiltinError {
    WrongArity {
        hook: String,
        expected: usize,
        actual: usize,
    },
    UnexpectedSort {
        hook: String,
        expected: Sort,
        actual: Sort,
    },
    AlternativeSortsDiffer {
        then_sort: Sort,
        else_sort: Sort,
    },
    IncompatibleMapSorts {
        left: Sort,
        right: Sort,
    },
    InvalidFloatToken {
        hook: String,
        token: String,
    },
    /// The provider of the definition's hook table that serves `hook` (named `provider` by its
    /// manifest) failed to evaluate an application of it, for `message`: it reported a failure,
    /// panicked, returned a stop that no poll raised, or gave an outcome its entry does not admit
    /// (a class the entry does not declare or this backend does not know, a value not of the
    /// entry's result kind, a constructed value of a requirement the definition identifies no
    /// constructor of, a List value, an alternative naming no argument), or a mismatching
    /// argument met an entry that declares no mismatch outcome (`hook_table`). It is no claim
    /// about the hook's meaning (never `\bottom`) and no fault of the arguments (never an
    /// unsupported hook): the application has no result, by a defect of the provider.
    HookFailed {
        hook: String,
        provider: String,
        message: String,
    },
    /// The application stopped at a step depending on a parameter of KCore's registry, taking
    /// no reading of it (`crate::open_point`): a `SET` hook given or giving `term`, a set of a
    /// sort at which the concatenation of sets with an element in common depends on
    /// hook-at-declared-sort, holding an element twice, in a strict run (or another point the
    /// evaluator answers so, `at_open_point`). It is no claim about the hook's
    /// meaning: the evaluation stops there, naming the point, as the simplifier does for such a
    /// set wherever it is built (`SimplificationError::OpenPoint`, which this becomes).
    OpenPoint {
        points: crate::open_point::OpenPoints,
        term: Term,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum BuiltinResult {
    NotApplicable,
    Value(Term),
    /// The evaluator's `\bottom`, with what makes it one ([`Undefinedness`]).
    Bottom(Undefinedness),
    Effect(BuiltinEffect),
    /// The application is defined and is itself the normal form that denotes its value: the
    /// value has no other term in this backend, and the application, left as written, is it.
    /// A range map is the one such value (`rangemap`): `.RangeMap`, `R r|-> V` at a proper Int
    /// range and the concatenation of two ground range maps whose ranges do not overlap are the
    /// writings of the map they denote, as a map's `K |-> V` entries are of a map. An application
    /// of a function symbol denotes the value of the function at its arguments' values, so it
    /// denotes something wherever its arguments do and its description gives a value there.
    /// The simplifier keeps it, scanning the symbol's equations as for any application, and
    /// neither warns nor refuses a run for holding it; its `\ceil` holds. It is never
    /// constructor-like: two different writings may denote one map (the concatenation is
    /// associative and commutative, and contiguous ranges of one value are one range).
    Stands,
    Unsupported(UnsupportedHookReason),
}

/// Why an evaluator answers `\bottom` for an application.
///
/// A partial hook's description fixes its value on the arguments it describes. Where the text
/// states the undefinedness (`#False`, `#Bottom`, "not total" with the inputs named), or where
/// the description characterises the value on every argument of its sorts and no element
/// satisfies it there (a key of the empty map), every model that gave a value would contradict
/// the text, so `\bottom` is the application's value in every model ([`Stated`](Self::Stated)).
/// A reading of an open point that states no value there (`no-value`, `at_open_point`) is also
/// `Stated`: the application has no value in every model of that reading, which the run
/// records it took (`crate::open_point`). Where a sentence states a domain of a function that is
/// not total and the arguments fall outside it, the function is "not defined" there
/// (`domains.md`:14-15), so that is `Stated` too (`String2Int` off INT's syntax, the radix
/// conversions off their radix or digits: kk:t466-string-int-conversions-off-syntax,
/// kk:t173-string2base-sign). Where the description covers only some arguments and no sentence
/// places the others inside or outside its domain, it says nothing of them, so `\bottom` and every
/// value of the result sort are models, and the evaluator's `\bottom` is one model's choice
/// ([`Undescribed`](Self::Undescribed)), class `outside-domain` ([`chosen_value`]): an execution
/// takes it and marks it, every other evaluation leaves the application unevaluated with its
/// definedness unknown, and at a `total` symbol, where `\bottom` is no model, it is left
/// unevaluated as a defined value on every route. Each evaluator site that answers
/// `Undescribed` states why its description is scoped.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Undefinedness {
    /// `\bottom` in every model of the definition.
    Stated,
    /// `\bottom` is one of the models; every value of the result sort is another.
    Undescribed,
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum UnsupportedHookReason {
    /// The hook has no evaluator in this backend and the symbol no equation that applies, so the
    /// application is a term whose value the backend does not compute, nor, at a partial symbol,
    /// its definedness. Term simplification leaves an application of a pure hook (not declared
    /// `impure`, not an `IO` operation) unevaluated on constructor-like arguments, without an
    /// unsupported-hook error, whether or not the symbol is `total`: leaving it unevaluated picks
    /// nothing, so a proof, a load, a probe, or a subterm whose value is never used fails
    /// nothing. Its `\ceil` is taken to hold only at a `total` symbol; at a partial one it is
    /// unknown, and a discarded operand leaves it as an obligation. A run never decides a
    /// condition over one (its value, or the `\ceil` of a partial one), never ends stuck or final
    /// on one, and never takes a partial one's `\ceil` as held: the step or search match that
    /// would is this unsupported-hook error, naming the hook
    /// (`simplify::refuse_uncomputed_applications`). An effect's application is the error at once.
    NotImplemented,
    /// An argument the hook reads as a builtin value is of a sort that carries no hook giving it
    /// the builtin's kind, though the sort's name is the builtin's (an unhooked `SortInt`,
    /// `SortString`, `SortBytes`, ...; `misread_by_name`). A hook's description states its value
    /// only at arguments of the sorts its hook names (kk:t405-hook-attribute [ruling.kore] (2)),
    /// so at this argument the value is not of the hook's domain, and the description states
    /// nothing: neither a value nor the application's definedness. It is deferred as
    /// [`NotImplemented`](Self::NotImplemented) is: term simplification leaves an application of
    /// a pure hook unevaluated, its `\ceil` taken to hold only at a `total` symbol, and the
    /// symbol's equations still give it the value they state; a run refuses a step whose outcome
    /// depends on it; an effect's application is the error at once. `sort` is the argument's sort,
    /// as KORE text.
    ArgumentSortUnhooked {
        sort: String,
    },
    ArgumentOutOfRange {
        detail: String,
    },
    /// The application has a value, larger than a result size bound (such as
    /// [`MAX_INT_RESULT_BITS`]), that the backend does not compute. Term simplification leaves
    /// it unevaluated, a term that denotes that value, without an unsupported-hook error on
    /// constructor-like arguments, so that a subterm whose value is never used fails nothing. A
    /// run never decides a condition over one and never ends stuck or final on one: the step or
    /// search match that would is the unsupported-hook error
    /// (`simplify::refuse_uncomputed_applications`).
    ///
    /// An evaluator reports it only where the hook is defined (after its undefinedness checks),
    /// so the simplifier takes the application's `\ceil` to hold, unlike a partial
    /// [`NotImplemented`](Self::NotImplemented) application's.
    ResultTooLarge {
        detail: String,
    },
    /// The application has a value, which a decided row's reading the run took states, and this
    /// backend has no evaluator that computes it (its ticket): `expFloat(1.0)` under
    /// float-exp-sin-cos-atan-rounding's `nearest-even`, the datum of binary64 nearest e. The
    /// reading is recorded where it is taken (`at_open_point`), and that reading, not an
    /// assumption, gives the application its value, so an evaluator reports this only where the
    /// reading does, and the simplifier takes the application's `\ceil` to hold, as at
    /// [`ResultTooLarge`](Self::ResultTooLarge), unlike a partial
    /// [`NotImplemented`](Self::NotImplemented) application's. Otherwise it is deferred as
    /// `NotImplemented` is: term simplification leaves the application unevaluated, the symbol's
    /// equations still give it the value they state, and a run that uses its value is the
    /// unsupported-hook error naming the hook (`simplify::refuse_uncomputed_applications`). It is
    /// no resource bound ([`Self::is_resource_bound`]).
    ValueUncomputed {
        detail: String,
    },
    /// The definition does not determine the application's value: the hook is `total` and its
    /// documentation gives no value on these arguments, or the definition's documents disagree
    /// on whether a value exists. The application denotes whatever value the definition admits.
    /// It is left unevaluated, and it is not an unsupported-hook error on constructor-like
    /// arguments, since there is no value for an implementation to compute. The verdict reads
    /// the hook's documentation only: the symbol's function equations, axioms of the definition
    /// being run, still give the application the value they state. An equation whose evaluation
    /// still needs the value of the same application, or of one whose evaluation encloses it,
    /// gives none and is undone, and the application stays unevaluated only if none of its
    /// equations gives one (`simplify::UnspecifiedFrame`).
    ///
    /// Outside an execution it is also the outcome of a hook whose value on these arguments is
    /// one of several the definition admits, such as `keys_list` of a map of two or more keys,
    /// whose order domains.md does not fix, or a Float operation over a binary32 and a binary64
    /// operand, whose result format it does not name: an execution takes k-rust's documented
    /// value, and every other evaluation leaves the application unevaluated, with `defined` set
    /// where the application has a value in every model (`ChosenValue::defined`;
    /// `crate::evaluation`). In an execution `keys_list`, `values`, `Set2List` and `choice` of
    /// two or more items are the open point collection-member-order
    /// (kk:t451-collection-member-order): this is also their outcome there, in every mode, the
    /// application itself being their value in every model, `defined` set where the collection
    /// is defined (`member_order`).
    Unspecified {
        detail: String,
        /// The application is defined, so its `\ceil` holds although its value is not computed.
        /// One of two facts entails that. The hook's description gives the application a value
        /// and leaves open which one (a listing of a collection, an item of it, the format of
        /// a Float result): this holds whatever the symbol's declaration
        /// says. Or the description gives it no value and the applied symbol is declared
        /// `total`, which states that it has one in every model (`String2Token` of a text that
        /// names no element at its open point string-to-token-no-element). Either fact gives
        /// a value at arguments that have values: application is pointwise, so an application
        /// left unevaluated is `defined` only where every argument is defined too, by its own
        /// construction (`arguments_defined`), at every site that sets it (`at_open_point`,
        /// `member_order`, the withheld `ChosenValue`, an undescribed `\bottom` at a `total`
        /// symbol, `Int2MInt`, `roundMInt` and `bitwidthMInt` declared `total` at a sort that
        /// names no width, kk:t823-mint-no-width). Declared otherwise there, they claim neither
        /// fact, at kk:t468-rand-uuid-results' `rest` (`mint::undescribed_rest`) or withheld
        /// (`mint::no_width`).
        ///
        /// `false` asserts nothing: neither fact is shown. The definition leaves open whether
        /// a value exists, or the description gives none and the outcome does not read the
        /// declaration. At a `total` symbol the declaration alone gives the `\ceil`
        /// (`definedness::ceil_term`), so the field is read only for an application of a
        /// partial symbol, and `true` there without one of the two facts would assume a
        /// definedness the definition does not entail.
        defined: bool,
        /// Whether one of the two facts above holds, whatever the arguments: the application is
        /// defined wherever every argument is. `defined` is this and the arguments'
        /// definedness (`arguments_defined`) at the sites that read the arguments, and this
        /// alone elsewhere, so `defined` implies it; over a residual argument `defined` is
        /// `false` and this still says what the outcome is. The simplifier reads it to tell an
        /// outcome left open by design, a value only an execution chooses or one at an open
        /// point that is defined at defined arguments, from one whose definedness is unknown
        /// even there (`simplify::root_unrewritten`, whose warning is kept for the latter only).
        defined_at_defined_arguments: bool,
        /// The parameter of KCore's registry the application is at, where the outcome is that
        /// of work taking no reading of it (`at_open_point`, `member_order`): a withholding
        /// scope, a reading that states nothing there, or a value no registered reading gives.
        /// `None` for every other outcome. The value is left open by the definition at a named
        /// parameter, and krust lacks no evaluator there, so the application is no unsupported
        /// hook: the run record lists none for it (`path_facts::note_unevaluated_hook`), and a
        /// run that depends on the point records it as the point, its stop or its reading
        /// (`crate::open_point`). Leaving the application unevaluated picks no reading, so the
        /// work that does so depends on none.
        point: Option<crate::open_point::OpenPoint>,
        /// Whether the outcome is a silence of the text that no entry gives a reading at and no
        /// registry row names (`point` `None`): which fact the hook would read is unstated, with
        /// no reading (kk:t841-several-sort-injections [ruling.kore] (2), its (4) over the
        /// injection a hook reads an Int through). The application held as written denotes, in
        /// each model, what the application denotes there, its value or nothing, so it claims
        /// no value and no definedness, and no evaluator is missing: there is nothing for one to
        /// compute. So it is no unsupported hook whatever its definedness, and leaving it
        /// unevaluated reads and records nothing (`simplify::root_unrewritten`,
        /// `path_facts::note_unevaluated_hook`). `false` for every other outcome, among them a
        /// value or definedness no entry answers yet (`mint::no_width`, which names its ticket),
        /// an unsupported hook while definedness is unknown at defined arguments.
        at_a_silence: bool,
    },
}

impl UnsupportedHookReason {
    /// Whether the application has a value the backend declines to build only because a
    /// resource bound of the build is below it ([`Self::ResultTooLarge`]): the value exists, so
    /// a run that meets it was stopped by a resource limit, not by a lack of meaning (ruling a8).
    pub fn is_resource_bound(&self) -> bool {
        matches!(self, Self::ResultTooLarge { .. })
    }
}

impl fmt::Display for UnsupportedHookReason {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotImplemented => formatter.write_str(
                "no evaluator in this backend, and no equation of the definition applies",
            ),
            Self::ArgumentSortUnhooked { sort } => write!(
                formatter,
                "an argument is of the sort {sort}, which carries no hook the hook reads it by, so \
                 the argument is not of the hook's domain and its description states no value \
                 there"
            ),
            Self::ArgumentOutOfRange { detail } | Self::ResultTooLarge { detail } => {
                formatter.write_str(detail)
            }
            Self::ValueUncomputed { detail } => write!(
                formatter,
                "no evaluator in this backend for the value the reading taken states: {detail}"
            ),
            Self::Unspecified { detail, .. } => {
                write!(
                    formatter,
                    "the definition does not determine its value: {detail}"
                )
            }
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum BuiltinEffect {
    UserLog(String),
}

impl BuiltinEffect {
    pub(crate) const fn hook(&self) -> &'static str {
        match self {
            Self::UserLog(_) => "IO.logString",
        }
    }
}

impl From<Option<Term>> for BuiltinResult {
    fn from(value: Option<Term>) -> Self {
        value.map_or(Self::NotApplicable, Self::Value)
    }
}

/// Evaluate a hooked application, returning `None` when its arguments are not determined enough.
///
/// A fallback on a builtin failure must first propagate the stop layer:
///
/// ```compile_fail,E0308
/// use k_rust_backend::{builtin::{evaluate, BuiltinResult}, stop::Stoppable, term::Term};
/// fn f(term: &Term) -> BuiltinResult {
///     evaluate(term).unwrap_or(BuiltinResult::NotApplicable)
/// }
/// ```
///
/// ```
/// use k_rust_backend::{builtin::{evaluate, BuiltinResult}, stop::Stoppable, term::Term};
/// fn f(term: &Term) -> Stoppable<BuiltinResult> {
///     Ok(evaluate(term)?.unwrap_or(BuiltinResult::NotApplicable))
/// }
/// ```
pub fn evaluate(term: &Term) -> Stoppable<Result<BuiltinResult, BuiltinError>> {
    evaluate_with_context(term, None, None, None, None, &mut None).layered()
}

/// Evaluate a hooked application of `definition` in the evaluation mode of the thread
/// (`crate::evaluation::current`), as term simplification does.
pub(crate) fn evaluate_in_definition(
    term: &Term,
    definition: &BackendDefinition,
) -> Stoppable<Result<BuiltinResult, BuiltinError>> {
    evaluate_with_context(
        term,
        Some(definition.sort_graph()),
        Some(definition),
        None,
        Some(crate::evaluation::current()),
        &mut None,
    )
    .layered()
}

/// Evaluate an application of `hook` to `arguments`, declared at `result_sort` (`total` when its
/// symbol is declared `total`), in a definition whose declarations are `facts`, in the
/// evaluation mode `mode`: the composition the evaluation entry applies to every hooked
/// application of a loaded definition, over facts that need no loaded definition.
///
/// It is the entry's composition, not a second one: the entry calls the same function, with the
/// loaded definition as its facts. In order, it
/// - refuses an application of a hook to an argument it reads as a builtin value
///   (`builtin_value_operands`) whose sort's name makes the readers take it for a builtin's
///   value while the facts give the sort another kind (`misread_by_name`): an unhooked
///   `SortInt`, `SortBool`, `SortString`, `SortFloat` or `SortMInt{Sort8{}}` is a sort with no
///   hook whose texts are its own values, which no reader takes for the builtin's; the outcome is
///   [`UnsupportedHookReason::ArgumentSortUnhooked`], naming the sort;
/// - runs the hook's evaluator with the declared result sort and the facts;
/// - keeps a value only if every domain value the hook built has the kind the facts give its
///   sort (a builtin hook declared at a sort whose hook gives its values another kind gives no
///   value of the application's sort), and gives it at the declared sort: itself when it is of
///   exactly that sort, its injection when its sort is a strict subsort of it, and no value
///   otherwise;
/// - in [`EvaluationMode::Proof`], leaves unevaluated a value of a class withheld in proofs
///   ([`ChosenValue::withheld_in_proof`]), which only an execution computes. A caller that writes
///   the value into a definition, such as the frontend's constant fold, also checks
///   [`chosen_value`], which names every class the definition leaves open, withheld or not.
///
/// So a caller that computes an application here, such as the frontend's constant fold, gets
/// the outcome an evaluation of the same application in the loaded definition gets. That holds
/// for the hooks whose evaluators read no more of a definition than these facts: the `BOOL`,
/// `INT`, `STRING`, `FLOAT`, `BYTES` and `MINT` hooks. The others read a loaded definition
/// (`KEQUAL` and the collection hooks its sort graph and collection metadata, `SUBSTITUTION` its
/// symbols, a hook its table serves that table and the constructors its entry requires, `IO` an
/// execution's console), so here their applications are not evaluated (`NotApplicable`).
///
/// `result_bound`, when given, is a bound in bits on the results the caller uses (an `Int`'s bit
/// length, eight times a `String`'s or `Bytes`' length): a hook whose result can outgrow its
/// arguments (`^Int`, `<<Int`, `bitRangeInt`, `replaceAll`, the `Bytes` padding and `Int2Bytes`,
/// the `MINT` results) refuses a larger result before computing it, as too large, and `^%Int`
/// does not evaluate an application whose exponent's bit length times the square of its
/// modulus' exceeds a sixteenth of the bound squared, which bounds its loop's products and
/// reductions. The evaluation
/// entry has no such bound beyond its own, so this only lets a caller that discards large results
/// anyway, such as the frontend's constant fold, not pay for them.
pub fn evaluate_declared(
    hook: &str,
    arguments: &[Term],
    result_sort: &Sort,
    total: impl Into<Totality>,
    facts: &dyn DeclarationFacts<Sort = Sort>,
    mode: EvaluationMode,
    result_bound: Option<u64>,
) -> Stoppable<Result<BuiltinResult, BuiltinError>> {
    let total = total.into();
    if !matches!(
        HookName::parse(hook).map(HookName::kind),
        Some(
            HookNamespace::Bool
                | HookNamespace::Int
                | HookNamespace::String
                | HookNamespace::Float
                | HookNamespace::Bytes
                | HookNamespace::MInt
        )
    ) {
        return Ok(Ok(BuiltinResult::NotApplicable));
    }
    let _bound = ResultBoundScope::enter(result_bound);
    evaluate_composed(
        hook,
        arguments,
        result_sort,
        total,
        Some(facts),
        Loaded::default(),
        Some(mode),
        &mut None,
    )
    .layered()
}

thread_local! {
    /// The `result_bound` of the innermost [`evaluate_declared`] running on this thread.
    static RESULT_BOUND: std::cell::Cell<Option<u64>> = const { std::cell::Cell::new(None) };
}

/// The `result_bound` of an [`evaluate_declared`] call while it runs; the previous one (none,
/// outside such a call) is restored when it ends, also by unwinding.
struct ResultBoundScope {
    previous: Option<u64>,
}

impl ResultBoundScope {
    fn enter(bound: Option<u64>) -> Self {
        Self {
            previous: RESULT_BOUND.with(|current| current.replace(bound)),
        }
    }
}

impl Drop for ResultBoundScope {
    fn drop(&mut self) {
        RESULT_BOUND.with(|current| current.set(self.previous));
    }
}

/// The bound in bits the caller of [`evaluate_declared`] puts on the results it uses, if any
/// (none in the evaluation entry).
pub(crate) fn result_bound() -> Option<u64> {
    RESULT_BOUND.with(std::cell::Cell::get)
}

/// `floor`, the floor of a hook's own result size bound (`result_size_limit`), lowered to the
/// caller's [`result_bound`] when that is smaller.
pub(crate) fn bounded_floor(floor: u64) -> u64 {
    result_bound().map_or(floor, |bound| bound.min(floor))
}

/// A class of hook values the definition leaves open: the hook's written contract, or the
/// `smt-hook` that constrains its value where it is defined, admits two models that give one
/// application two values (`docs/compatibility.md`, "Implementation-chosen hook values").
///
/// A value is open whenever the declaring text, by its words or its `smt-hook`, does not fix it,
/// whether the text says that the backend decides or says nothing; k-rust states no reading of
/// an under-specified contract. Not open, because a text fixes them: the one NaN of each format
/// (`Float2String` round-trips every `Float` through a syntax with one `NaN` lexeme per format),
/// the one-format arithmetic hooks at an exact result, a datum of the format (an inexact one is
/// the open point float-inexact-arithmetic-rounding, `float::inexact_arithmetic`), `minFloat`
/// and `maxFloat` of two values that differ (the operand selected, kk:t523-float-max-min; with
/// a NaN operand they take the declaration reading, `declaration_reading`), the raw digests and
/// the digest bytes (named standard hash functions), the hex digests in lowercase (AM-2 of
/// `docs/amendments.md`), `ECDSARecover` and `ECDSAPubKey` on their documented inputs (a key's
/// hex in lowercase, AM-2), the BN128 hooks on points (alt_bn128, AM-3), `encodeBytes` and
/// `decodeBytes` (they name their encoding), `replaceAtBytes` short of the end of its `Bytes` (at
/// the end it is the open point replaceat-end-bound, kk:t178-replaceat-end-bound), and
/// `IO.getc`, `IO.read`, `IO.putc` and `IO.write` (a function of the request's console, the
/// count a read returns included), and `Bytes2String` and `String2Bytes` at code points at most
/// 255 (the settled kk:t461-bytes-string-char-map states latin1). A hook without an evaluator
/// leaves its application unevaluated and so chooses no value. The undefinedness of a partial
/// hook where its description excludes every value is determined; where its description only
/// does not cover the arguments, the evaluator's `\bottom` is not classified here yet.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, PartialOrd, Ord)]
#[non_exhaustive]
pub enum ChosenClass {
    /// The order in which `keys_list`, `values` and `Set2List` list two or more items: the open
    /// point collection-member-order (kk:t451-collection-member-order), where an execution
    /// leaves the application unevaluated without a mark (`member_order`); the class says why an
    /// evaluation outside an execution leaves it unevaluated.
    Order,
    /// The item `choice` gives of a map or set of two or more items: as for [`Self::Order`]. Also
    /// the key `choice` gives of a range map that binds two or more keys, the open point
    /// rangemap-choice-which-key, which an execution answers at the evaluator
    /// (`rangemap::chosen_key`).
    Item,
    /// The names of the binders `substOne` traverses, which `substitution.md` does not fix.
    FreshName,
    /// Whether a decided `andBool`, `orBool`, `impliesBool` or `#if` performs the effects of the
    /// operand it makes irrelevant. Not a value, so [`chosen_value`] never returns it.
    EffectOrder,
    /// Which of a rewrite rule's two or more `!` names gets which offset from the
    /// `<generatedCounter>` cell (`docs/compatibility.md`, "Compiler-resolved fresh constants").
    /// A choice of the compiler, not a hook value: [`chosen_value`] never returns it, and the
    /// mark's `hook` is the rule's `UNIQUE_ID`. An execution notes it where a step builds a
    /// candidate of an association-open rule
    /// (`crate::rule::ComputedRuleAttributes::association_open`): every rule with two or more
    /// names, whatever spelling compilation gives its counter advance, and, failing closed, any
    /// rule whose compiled counter the load cannot read as an advance by 0 or 1.
    FreshAssociation,
    /// The value of `Float2Int` at a tie: "rounds to the nearest integer" names two there and no
    /// tie rule. The other Float conversions and the roots round as IEEE 754's roundTiesToEven
    /// (`docs/amendments.md`, AM-4 and AM-5), which determines them.
    FloatRounding,
    /// An outcome of a hook where its description gives none and does not exclude every value
    /// (`\bottom` and every value are models): the values of `ecdsaRecover` and `ecdsaPubKey`
    /// outside their documented inputs and of `rootFloat` in a degree of 0 or below, or in an
    /// even degree of a negative value or `-0.0` (`docs/amendments.md`, AM-11); and the
    /// evaluators' `\bottom` at their scoped sites
    /// ([`Undefinedness::Undescribed`]).
    OutsideDomain,
    /// The order in which `RANGEMAP.keys_list` and `RANGEMAP.values` list the two or more
    /// range/value pairs of a range map: K's text states none
    /// (kk:t566-rangemap-keys-list-values (3)), and t566 rules that the value is one of the
    /// orders, no point open and no registry row ([`Self::ruling`]). krust lists them by ascending
    /// lower bound; a default-mode execution takes that order and marks it, and every other
    /// evaluation, a strict execution's included, leaves the application unevaluated, defined.
    RangeMapOrder,
    /// The string `Float2String(F)` is (`STRING.float2string`): exactly one string of Float's
    /// syntax that `String2Float` reads back as `F`, and which one K's text does not name, no
    /// candidate given and no registry row reading it (kk:t471-float2string-spelling,
    /// [`Self::ruling`]). krust's is the canonical text the literal reader writes; a default-mode
    /// execution takes it and marks it, and every other evaluation, a strict execution's
    /// included, leaves the application unevaluated, defined.
    FloatSpelling,
    /// The term `String2JSON` gives at a string written in valid JSON: one term of the JSON sort
    /// no sentence names (kk:t475-json-string-conversions (4)), no point open and no registry
    /// row ([`Self::ruling`]). krust's term is `json::parse`'s: an integer literal with no
    /// fraction and no exponent is an `Int`, every other number the nearest binary64 `Float`,
    /// a string its decoded code points, members and elements in their written order. A
    /// default-mode execution takes it and marks it; every other evaluation, a strict
    /// execution's included, leaves the application unevaluated, defined.
    JsonTerm,
    /// The term `String2JSON` gives at a string written in valid JSON at one of its edges
    /// (kk:t805-json-valid-text-edges): an object holding a name twice, a string escape of a lone
    /// surrogate, a number whose nearest binary64 is infinite. One term no sentence names, no
    /// registry row ([`Self::ruling`]); krust's is `json::parse`'s, which keeps every member in
    /// written order, writes a lone surrogate as U+FFFD and reads such a number as an infinity.
    /// The value being unnamed, every string is a candidate under every reading of
    /// kk:t802's surrogate point, so the U+FFFD pick rests on no reading of it.
    /// Taken and withheld as [`Self::JsonTerm`] is.
    JsonEdgeTerm,
    /// The string `JSON2String` gives at a term of the JSON sort: one string no sentence names
    /// (kk:t475-json-string-conversions (3), and kk:t795-json2string-non-json-term's decided
    /// reading `converted` at a term JSON's syntax has no string for), no registry row reading
    /// it ([`Self::ruling`]). krust's string is `json::write`'s: no whitespace, members and
    /// elements in the term's order, a string escaping only `"`, `\` and the control
    /// characters, a binary64 `Float` in its shortest round-trip decimal with a `.` or an
    /// exponent. Taken and withheld as [`Self::JsonTerm`] is.
    JsonText,
}

impl ChosenClass {
    /// The class's name in `docs/compatibility.md`.
    pub fn name(self) -> &'static str {
        match self {
            Self::Order => "order",
            Self::Item => "item",
            Self::FreshName => "fresh-name",
            Self::EffectOrder => "effect-order",
            Self::FreshAssociation => "fresh-association",
            Self::FloatRounding => "float-rounding",
            Self::OutsideDomain => "outside-domain",
            Self::RangeMapOrder => "rangemap-order",
            Self::FloatSpelling => "float-spelling",
            Self::JsonTerm => "json-term",
            Self::JsonEdgeTerm => "json-edge-term",
            Self::JsonText => "json-text",
        }
    }

    /// The ruling that leaves a class's value open where no registry row names it
    /// (`registry_rows::chosen_row` gives none): kk:t566-rangemap-keys-list-values for
    /// [`Self::RangeMapOrder`], kk:t471-float2string-spelling for [`Self::FloatSpelling`],
    /// kk:t475-json-string-conversions for [`Self::JsonTerm`] and [`Self::JsonText`],
    /// kk:t805-json-valid-text-edges for [`Self::JsonEdgeTerm`]. `None` for every other class.
    pub fn ruling(self) -> Option<&'static str> {
        match self {
            Self::RangeMapOrder => Some("kk:t566-rangemap-keys-list-values"),
            Self::FloatSpelling => Some("kk:t471-float2string-spelling"),
            Self::JsonTerm | Self::JsonText => Some("kk:t475-json-string-conversions"),
            Self::JsonEdgeTerm => Some("kk:t805-json-valid-text-edges"),
            _ => None,
        }
    }

    /// Whether only a default-mode execution takes k-rust's value of this class, a strict one
    /// leaving the application unevaluated as work outside an execution does: a value the text
    /// names none of and that no registry row reads ([`Self::ruling`]), which a strict run, taking
    /// no value krust picks, does not take.
    pub(crate) fn withheld_in_strict(self) -> bool {
        self.ruling().is_some()
    }

    /// Whether the hook's description may leave an application of this class without a value,
    /// so that its definedness is open too unless the symbol is declared `total`:
    /// `outside-domain` (the description gives no value there, so `\bottom` is a model). Every
    /// other class is a choice among values the description gives. (A machine-integer literal
    /// its width cannot hold is no class: it is the parameter mint-literal-out-of-range,
    /// `crate::literal`.)
    pub fn may_be_undefined(self) -> bool {
        matches!(self, Self::OutsideDomain)
    }

    /// Whether an application whose value is of this class is defined in every model at
    /// arguments that have values, its symbol declared `total` exactly when `total` holds
    /// ([`ChosenValue::defined`]). Application is pointwise: at an argument that denotes nothing
    /// the application denotes nothing too, whatever the class and the declaration, so this
    /// decides the application's definedness only where every argument is defined.
    /// The declaration is read only where the class may give no value ([`Totality::read`]).
    pub(crate) fn defined_at_defined_arguments(self, total: impl Into<Totality>) -> bool {
        !self.may_be_undefined() || total.into().read()
    }
}

/// An evaluated hook application whose value is one of several the definition admits.
///
/// A mark is its hook and its class, which the diagnostic it becomes states: two values that
/// differ only in [`defined`](Self::defined) are one mark.
#[derive(Clone, Debug)]
#[non_exhaustive]
pub struct ChosenValue {
    /// The hook applied.
    pub hook: Arc<str>,
    /// What the definition leaves open.
    pub class: ChosenClass,
    /// Whether an evaluation outside an execution leaves the application unevaluated, as the
    /// defined value it is, rather than take k-rust's value.
    pub withheld_in_proof: bool,
    /// Whether the application is defined in every model at arguments that have values: the
    /// description gives it a value there, whichever it is, or its symbol is declared `total`.
    /// `false` for `outside-domain` at a partial symbol, where `\bottom` is a model too, so that
    /// even an evaluation that reads only the application's definedness depends on the pick
    /// (`crate::path_facts`). It is a fact of the class and the declaration, not of the
    /// arguments: the `Unspecified` outcome outside an execution is `defined` only where this
    /// holds and every argument is defined too (`arguments_defined`), since application is
    /// pointwise; `hook_definedness` reads it as the application's `\ceil` on defined
    /// arguments, which is what it states.
    pub defined: bool,
}

impl ChosenValue {
    /// The value of class `class` of an application of `hook`, of a symbol not known to be
    /// declared `total`: defined exactly when the class gives a value in every model.
    pub(crate) fn new(hook: Arc<str>, class: ChosenClass) -> Self {
        Self::of_application(hook, class, false)
    }

    /// The value of class `class` of an application of `hook`, whose symbol is declared `total`
    /// exactly when `total` holds.
    pub(crate) fn of_application(
        hook: Arc<str>,
        class: ChosenClass,
        total: impl Into<Totality>,
    ) -> Self {
        Self {
            hook,
            class,
            // Every class that is a value. `FreshAssociation` is fixed when the definition is
            // compiled, so no evaluation can leave it open.
            withheld_in_proof: class != ChosenClass::FreshAssociation,
            defined: class.defined_at_defined_arguments(total),
        }
    }

    fn identity(&self) -> (&str, ChosenClass, bool) {
        (&self.hook, self.class, self.withheld_in_proof)
    }
}

impl PartialEq for ChosenValue {
    fn eq(&self, other: &Self) -> bool {
        self.identity() == other.identity()
    }
}

impl Eq for ChosenValue {}

impl std::hash::Hash for ChosenValue {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.identity().hash(state);
    }
}

impl PartialOrd for ChosenValue {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for ChosenValue {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.identity().cmp(&other.identity())
    }
}

/// What a hook's evaluator gave an application, as [`chosen_value`] reads it.
#[derive(Clone, Copy, Debug)]
#[non_exhaustive]
pub enum HookOutcome<'a> {
    /// Not known: the classification reads the arguments only, and a class that needs the
    /// outcome does not fire.
    Unknown,
    /// The evaluator's value.
    Value(&'a Term),
    /// The evaluator's `\bottom`, with what makes it one.
    Bottom(Undefinedness),
    /// The value or `\bottom` of a hook a definition's hook table serves (`crate::hook_table`),
    /// by the class its provider's outcome carries ([`k_rust_hooks::Outcome::chosen_class`], one
    /// the hook's entry declares among its `chosen_classes`): `None` where the outcome is
    /// determined.
    Served(Option<ChosenClass>),
}

/// Whether the application of `hook` to `arguments`, whose evaluator gave `outcome` (when it is
/// known), may have one of several values the definition admits, and of which class: `Some`
/// when it may (an over-approximation for `values(M)` of bindings with equal values, whose
/// listing is the same in every order), `None` when every model gives it the same value. `total`
/// says whether the applied symbol is declared `total`, which gives [`ChosenValue::defined`]. The
/// fold and the evaluation entry read it; a class that needs the value (`rootFloat`'s) does not
/// fire without it. Of a `\bottom` outcome only an
/// [`Undescribed`](Undefinedness::Undescribed) one of the scoped sites (`OutsideDomain`) is
/// classified.
///
/// A hook a definition's hook table serves (`crate::hook_table`: by default the `KRYPTO`, `HASH`
/// and `SECP256K1` hooks of `k_rust_hooks_krypto`) is classified by its outcome, never by its name:
/// a [`Served`](HookOutcome::Served) outcome's class is the one its provider states, which the
/// hook's entry declares. No arm below names a served hook, so its value or `\bottom` read without
/// its outcome is no class. The default table's entries declare `outside-domain` for exactly the
/// ECDSA hooks (`ecdsaRecover`, its alias `SECP256K1.ecdsaRecover`, and `ecdsaPubKey`), whose
/// outcome is a chosen value exactly outside the documented inputs (their failure value), and the
/// BN128 sum, product and pairing, whose outcome is an undescribed `\bottom` exactly on an
/// argument that is no point and on pairing lists of different lengths (AM-3 fixes the curve, not
/// these outcomes; `docs/compatibility.md`, "Cryptographic hooks").
///
/// - `Order`: `keys_list(M)` and `values(M)` of a closed map with two or more bindings whose
///   keys are all constructor-like, and `Set2List(S)` of a closed set of two or more
///   constructor-like elements, are some listing of the items: no order is fixed, so every order
///   of the items is a value some model gives. With zero or one item every listing is the same.
///   The condition is the one under which the evaluators list the items
///   (`map::ordered_entries`, `set::concrete_set`), read on the argument.
/// - `Item`: `choice(M)` and `choice(S)` of the same collections are some key (element) of them,
///   which the contract does not name: every item is the value some model gives, and k-rust's is
///   the item its listing puts first. It is read on the argument: a `choice` value is one item and
///   carries no count. `choice(M)` of a ground range map that binds two or more keys is likewise
///   some key `M` binds, which the text does not select (rangemap-choice-which-key, decided
///   `rest`), and k-rust's is the least (`rangemap::chooses_among_several_keys`); an execution
///   takes the row's `rest` at the evaluator, leaving the application unevaluated and defined,
///   and notes no mark.
///
///   Both are the open point collection-member-order (kk:t451-collection-member-order,
///   kk:t206-collection-order-choice (3) and (5)): an execution leaves them unevaluated before
///   this classification ([`evaluate_composed`], `member_order`) and notes no mark for them;
///   outside an execution the class leaves the application unevaluated as defined. `values` of
///   a map whose values are all one term is no class: every order lists that term once per
///   binding (`map::values_are_one_term`).
/// - `FreshName`: `substOne` whenever the term it substitutes into holds an application of a
///   `binder` production, renamed or not: KORE terms are not quotiented by renaming and the
///   contract fixes no names (`substitution::substitutes_under_a_binder`).
/// - `OutsideDomain`: `rootFloat` of `-0.0` in an even degree (`float::root_outside_domain`;
///   a negative value in an even degree and a degree of 0 or below are given no value,
///   kk:t819-float-root-off-domain, so they reach no class); and the evaluator's `\bottom` at a site where the description covers only some
///   arguments ([`Undefinedness::Undescribed`]): `decodeBytes` of a sequence the encoding does
///   not decode (`String2Int` and `String2Base` of a text off the radix's syntax, and
///   `String2Base` and `Base2String` in a radix outside `2..36`, are no class: their sentences
///   state the domains, and off them there is no value in every model,
///   kk:t466-string-int-conversions-off-syntax and kk:t173-string2base-sign; the `LIST`
///   operations off their range are no class: they are the parameter list-off-range,
///   `list::off_range`; `ordChar` of a string that is not one code point and `chrChar` of a
///   number that is no code point are no class either: their `\bottom` is stated,
///   kk:t174-chr-off-range settled, `string::off_the_characters`; `String2Token` of a text that
///   names no
///   element of its sort, partial or `total`, is no class: it is the parameter
///   string-to-token-no-element, `string::names_no_element`; `substrString` off the valid
///   indices, `findString` and
///   `rfindString` from a negative start or at the empty needle at the length, and `rfindString`
///   where its two directions differ, are no class either: they are the parameters
///   substr-start-after-end, substr-empty-range-inside, substr-negative-start,
///   substr-end-past-length, find-negative-index, rfind-below-zero, search-at-length and
///   rfind-direction). (`absFloat`, `--Float` and `floorFloat` of an infinity and `/Float` at a
///   zero divisor are no class: they are points of kk:t143-float-special-operands, registry
///   readings.)
/// - `FloatRounding`: `Float2Int` at a tie (`float::float2int_tie`). `Int2Float`, `roundFloat`,
///   `floorFloat`, `ceilFloat` and `truncFloat` are determined (`docs/amendments.md`, AM-4 to
///   AM-6), but `floorFloat` of an infinity, the point floor-infinity of
///   kk:t143-float-special-operands; an inexact root is the point float-root-inexact-rounding
///   (kk:t843-float-root-inexact), a registry reading.
/// - `RangeMapOrder`: `keys_list(M)` and `values(M)` of a ground range map whose listing holds two
///   or more entries that are not all one term (`rangemap::lists_in_an_unstated_order`, read on
///   the listing where the outcome gives it, and on `M`'s written pieces otherwise): K's text
///   states no order (kk:t566-rangemap-keys-list-values (3)), no registry row reads it, and only
///   a default-mode execution takes krust's ascending order ([`ChosenClass::withheld_in_strict`]).
/// - `FloatSpelling`: `Float2String(F)` wherever the evaluator writes a string for `F`
///   (`float::spells_a_float`): it is one string of Float's syntax that reads back as `F`, which
///   K's text does not name (kk:t471-float2string-spelling), no registry row reads it, and only a
///   default-mode execution takes krust's canonical text ([`ChosenClass::withheld_in_strict`]).
///
/// The application is defined in every class but `OutsideDomain` whatever its symbol's
/// declaration says: a defined collection has a listing and, when non-empty, an item; a Float
/// operation has a result in some format; the conversions have a value on these arguments; a substitution the
/// evaluator computes has a result under some naming of the binders. An `OutsideDomain`
/// application is defined in every model only at a `total` symbol. `withheld_in_proof` is set
/// for every class: an evaluation outside an execution leaves those applications unevaluated.
pub fn chosen_value(
    hook: &str,
    arguments: &[Term],
    outcome: HookOutcome<'_>,
    total: impl Into<Totality>,
) -> Option<ChosenValue> {
    let total = total.into();
    if let HookOutcome::Served(class) = outcome {
        return class.map(|class| ChosenValue::of_application(hook.into(), class, total));
    }
    let fires = |class: ChosenClass, fires: bool| fires.then_some(class);
    let class = match hook {
        // The scoped site, argued at its evaluator: the description covers only some arguments,
        // so `\bottom` is one model's answer outside them. (`STRING.string2token` gives no
        // undescribed `\bottom`: a text naming no element of its sort is the open point
        // string-to-token-no-element, `string::names_no_element`. `String2Int`, `String2Base` and
        // `Base2String` give none either: off the domains their sentences state they have no
        // value in every model, kk:t466-string-int-conversions-off-syntax and
        // kk:t173-string2base-sign, settled.)
        "BYTES.decodeBytes"
            if matches!(outcome, HookOutcome::Bottom(Undefinedness::Undescribed)) =>
        {
            Some(ChosenClass::OutsideDomain)
        }
        // Every other `\bottom` is the application's value in every model.
        _ if matches!(outcome, HookOutcome::Bottom(_)) => None,
        "MAP.keys_list" => fires(ChosenClass::Order, map::lists_several_items(arguments)),
        "MAP.values" => fires(
            ChosenClass::Order,
            map::lists_several_items(arguments) && !map::values_are_one_term(arguments),
        ),
        "SET.set2list" => fires(ChosenClass::Order, set::lists_several_items(arguments)),
        "MAP.choice" => fires(ChosenClass::Item, map::lists_several_items(arguments)),
        "SET.choice" => fires(ChosenClass::Item, set::lists_several_items(arguments)),
        "RANGEMAP.choice" => fires(
            ChosenClass::Item,
            rangemap::chooses_among_several_keys(arguments),
        ),
        "RANGEMAP.keys_list" | "RANGEMAP.values" => fires(
            ChosenClass::RangeMapOrder,
            rangemap::lists_in_an_unstated_order(
                hook,
                arguments,
                match outcome {
                    HookOutcome::Value(listed) => Some(listed),
                    _ => None,
                },
            ),
        ),
        "SUBSTITUTION.substOne" => fires(
            ChosenClass::FreshName,
            substitution::substitutes_under_a_binder(arguments),
        ),
        "STRING.float2string" => {
            fires(ChosenClass::FloatSpelling, float::spells_a_float(arguments))
        }
        "FLOAT.float2int" => fires(ChosenClass::FloatRounding, float::float2int_tie(arguments)),
        // Every value either gives is one no sentence names (kk:t475-json-string-conversions),
        // so the class fires at each value the evaluator gives; read from the arguments alone,
        // only where `String2JSON`'s string is written in valid JSON, which has a term. A
        // refusal, an invalid text and a symbolic argument are no class. A text at an edge of
        // valid JSON is kk:t805-json-valid-text-edges's.
        "JSON.string2json" => {
            let class = if json::at_an_edge(arguments) {
                ChosenClass::JsonEdgeTerm
            } else {
                ChosenClass::JsonTerm
            };
            match outcome {
                HookOutcome::Value(_) => Some(class),
                HookOutcome::Unknown => fires(class, json::has_a_term(arguments)),
                _ => None,
            }
        }
        "JSON.json2string" => fires(
            ChosenClass::JsonText,
            matches!(outcome, HookOutcome::Value(_)),
        ),
        "FLOAT.root" => fires(
            ChosenClass::OutsideDomain,
            float::root_outside_domain(arguments),
        ),
        // `minFloat` and `maxFloat` of a format's two zeros are no class: a zero whose sign the
        // text does not state, one datum of the two (kk:t814-float-max-min-zero (4)), which the
        // evaluator leaves unevaluated, defined, in every mode (`float::min_max_one_format`); a
        // zero result of `+Float` or `-Float` is the point zero-result-sign of
        // kk:t143-float-special-operands, a registry reading.
        _ => None,
    }?;
    Some(ChosenValue::of_application(hook.into(), class, total))
}

/// The detail of the `Unspecified` outcome of an application whose value the evaluation does not
/// take, of class `chosen`.
fn chosen_detail(chosen: &ChosenValue) -> String {
    let hook = &*chosen.hook;
    let several = |what: &str| {
        format!(
            "{hook} of two or more items {what} domains.md does not fix (the open point \
             collection-member-order), so the application itself is its value in every model"
        )
    };
    match chosen.class {
        ChosenClass::Item if hook == "RANGEMAP.choice" => format!(
            "{hook} of a range map binding two or more keys gives one of them, which domains.md \
             does not select (the open point rangemap-choice-which-key), which only an execution \
             reads"
        ),
        ChosenClass::RangeMapOrder => format!(
            "{hook} of a range map of two or more range/value pairs lists them in an order K's \
             text does not state ({}, no registry row), which only a default-mode execution \
             reads",
            ChosenClass::RangeMapOrder.ruling().unwrap_or_default()
        ),
        ChosenClass::FloatSpelling => format!(
            "{hook} of a Float is one string of the Float sort's syntax that reads back as it, \
             which K's text does not name ({}, no registry row), which only a default-mode \
             execution reads",
            ChosenClass::FloatSpelling.ruling().unwrap_or_default()
        ),
        ChosenClass::JsonTerm | ChosenClass::JsonEdgeTerm | ChosenClass::JsonText => format!(
            "{hook} has one {} here that K's text does not name ({}, no registry row), which \
             only a default-mode execution reads",
            if chosen.class == ChosenClass::JsonText {
                "string"
            } else {
                "term of the JSON sort"
            },
            chosen.class.ruling().unwrap_or_default()
        ),
        ChosenClass::Order => several("lists them in an order"),
        ChosenClass::Item => several("gives one of them, which"),
        // Only a class whose outcome may be `\bottom` gives `defined: false`, and only at a
        // partial symbol: there a model may leave the application undefined.
        class if !chosen.defined => format!(
            "{hook} has an outcome on these arguments the definition leaves open ({}), a value \
             or none, which only an execution chooses",
            class.name()
        ),
        class => format!(
            "{hook} has a value the definition leaves open ({}), which only an execution \
             chooses",
            class.name()
        ),
    }
}

/// [`chosen_value`] of `term`, a hooked application whose evaluator computes a value, read on
/// its arguments alone, when an evaluation outside an execution withholds it
/// (`withheld_in_proof`); `None` otherwise. The value says whether the application is defined in
/// every model ([`ChosenValue::defined`]): in every class but `outside-domain` the
/// value exists by the hook's own description, read on the arguments, whether or not its symbol
/// is declared `total`. An application to which the description gives no value is defined only
/// where its symbol is declared `total`, which its evaluator reads (`mint::no_width`, and
/// `STRING.string2token` at its open point, `string::names_no_element`).
pub(crate) fn implementation_chosen(term: &Term) -> Option<ChosenValue> {
    let TermKind::Application {
        symbol,
        sort_arguments,
        arguments,
    } = term.kind()
    else {
        return None;
    };
    let hook = symbol.attributes.hook.as_deref()?;
    chosen_value(
        hook,
        arguments,
        HookOutcome::Unknown,
        Totality::of(&symbol.attributes, sort_arguments),
    )
    .filter(|chosen| chosen.withheld_in_proof)
}

/// The [`ChosenValue`] of `term`, an application in `definition`, exactly when an evaluation in
/// [`EvaluationMode::Proof`] leaves it unevaluated as a value only an execution chooses
/// (`evaluate_composed`); `None` for every other term, an application whose evaluator gives no
/// outcome on symbolic arguments included.
///
/// It runs the composition without a mode, which computes the evaluator's own outcome and
/// neither withholds nor notes it, and classifies that outcome as the composition does in
/// `Proof`: by [`chosen_value`] on the arguments, the outcome and the symbol's `total`
/// declaration, kept when [`ChosenValue::withheld_in_proof`]; a hook a hook table serves by the
/// class its provider's outcome carries ([`HookOutcome::Served`], [`composed_outcome`]). The
/// `\bottom` outside the arguments a description covers at a `total` symbol has no class in
/// either. Unlike [`implementation_chosen`], it reads the outcome, so the classes that need one
/// (the ECDSA failure value, the scoped sites' and the BN128 hooks' `\bottom`)
/// are found too. The two routes differ only under a `choice_sampling` seed, which may replace
/// that `\bottom` by a value where no mode is given.
pub fn withheld_in_proof(
    term: &Term,
    definition: &BackendDefinition,
) -> Stoppable<Option<ChosenValue>> {
    let TermKind::Application {
        symbol,
        sort_arguments,
        arguments,
    } = term.kind()
    else {
        return Ok(None);
    };
    let Some(hook) = symbol.attributes.hook.as_deref() else {
        return Ok(None);
    };
    let mut provided = None;
    let result = evaluate_with_context(
        term,
        Some(definition.sort_graph()),
        Some(definition),
        None,
        None,
        &mut provided,
    )
    .layered()?;
    let Some(outcome) = result
        .as_ref()
        .ok()
        .and_then(|result| composed_outcome(result, provided.as_ref()))
    else {
        return Ok(None);
    };
    Ok(chosen_value(
        hook,
        arguments,
        outcome,
        Totality::of(&symbol.attributes, sort_arguments),
    )
    .filter(|chosen| chosen.withheld_in_proof))
}

/// An application an evaluation outside an execution withholds ([`withheld_in_proof`]), as a
/// pattern holds it ([`open_applications`]).
#[derive(Clone, Debug)]
#[non_exhaustive]
pub struct OpenApplication {
    /// Its hook and class, as an execution's mark of the same value names them.
    pub chosen: ChosenValue,
    /// One application of that hook and class in the pattern.
    pub occurrence: Term,
}

/// The applications of `pattern` that an evaluation outside an execution withholds
/// ([`withheld_in_proof`]), one for each hook and class: the first met, reading the term before
/// the constraints, each constraint's terms in their order, each term in preorder. A
/// constructor-like subterm applies no function symbol, so it holds none and is not entered; a
/// subterm met twice is read once.
///
/// It is a report about `pattern`, which is the same with or without it: a stop of one of its
/// evaluations ends it with the applications found before, and is forgone
/// ([`crate::stop::Stop::forgo_refinement`]).
pub fn open_applications(
    definition: &BackendDefinition,
    pattern: &crate::rewrite::Pattern,
) -> Vec<OpenApplication> {
    let mut roots = vec![pattern.term.clone()];
    for constraint in &pattern.constraints {
        constraint.visit_terms(&mut |term| roots.push(term.clone()));
    }
    let mut pending = roots;
    pending.reverse();
    let mut seen = std::collections::HashSet::new();
    let mut found: Vec<OpenApplication> = Vec::new();
    while let Some(term) = pending.pop() {
        if term.attributes().constructor_like || !seen.insert(term.clone()) {
            continue;
        }
        match withheld_in_proof(&term, definition) {
            Ok(Some(chosen)) => {
                if !found.iter().any(|open| open.chosen == chosen) {
                    found.push(OpenApplication {
                        chosen,
                        occurrence: term.clone(),
                    });
                }
            }
            Ok(None) => {}
            Err(stop) => {
                stop.forgo_refinement();
                break;
            }
        }
        let children =
            crate::term::children_lacking(term.kind(), crate::term::Flag::ConstructorLike);
        pending.extend(children.into_iter().rev().cloned());
    }
    found
}

/// Whether `term`, an application, has a value on every argument of its declared sorts, so that
/// it is defined wherever its arguments are although its symbol is not declared `total` (a
/// `total` declaration states as much by itself), and whatever the arguments are, symbolic ones
/// included.
///
/// A hook the definition's table serves ([`BackendDefinition::hook_table`]) is read from its
/// entry alone: the entry declares [`Definedness::OnEveryArgument`](k_rust_hooks::Definedness),
/// and the symbol is declared at the entry's signature ([`declared_at_entry_signature`]). That
/// declaration is an obligation on the provider, which the table cannot check, beside what the
/// definition's text states of the symbol: it is not an evaluation, and a proof that reads it
/// holds only for evaluators that meet it. It is
/// read only where the provider is the evaluator, as `hook_table::evaluate` consults the table:
/// never at a name of one of the backend's own namespaces, and not at a name no table serves,
/// which has no definedness by signature, its namespace served or not.
///
/// The backend's own hooks are read from their rows of [`HOST_HOOK_DOMAINS`] of
/// [`HookDomain::Every`], at the sorts their entries name ([`host_hook_row`]): the Float
/// comparisons, `==Int` and `=/=Int`, `findString` and `Bytes2String`. A row of a conditional domain is not read here:
/// its condition is stated where the application's `\ceil` is
/// (`definedness::apply_ceil_equation`). `Bytes2String` gives a string
/// for every byte sequence: one `Bytes` argument, a `String` result. `domains.md` declares the
/// hook `total`, and the settled kk:t461-bytes-string-char-map states which string that is at
/// every `Bytes` (each byte the code point of its value, latin1); this states that definedness
/// at a symbol that is not declared `total`. `String2Bytes` is not
/// listed: it is declared `total` too, but the text says code points beyond the first 256 are
/// not fully supported, and no reading names a value of a string holding one (its value there
/// is one `Bytes` no sentence names, kk:t461-bytes-string-char-map (3)), so at a partial symbol
/// its definedness on a symbolic string is unknown.
///
/// The simplifier reads this where an application's `\ceil` is left opaque by its ceil theory,
/// and where a parent's expansion would state that `\ceil` beside the parent's again
/// (`simplify`'s `defined_where_its_arguments_are`, through [`hook_definedness`]), as it reads
/// [`ChosenValue::defined`]. Before GAP ticket K9 the digests and `Bytes2String` were not
/// listed: the second reading was missing, and KEVM's hex parse of a symbolic argument
/// (`\ceil(findString(Keccak256(B), "0x", 0))`)
/// recurred without end (`kore_simplify_of_a_hex_parse_of_an_unread_digest_ends_with_bounded_work`
/// and `kore_simplify_of_a_hex_parse_of_a_partial_bytes_to_string_ends_with_bounded_work` in
/// k-rust's `cli.rs`).
pub(crate) fn defined_on_every_argument(definition: &BackendDefinition, term: &Term) -> bool {
    use k_rust_hooks::Definedness;
    let TermKind::Application { symbol, .. } = term.kind() else {
        return false;
    };
    let Some(hook) = symbol.attributes.hook.as_deref() else {
        return false;
    };
    let host = HookName::parse(hook)
        .is_some_and(|name| !matches!(name.kind(), HookNamespace::Plugin | HookNamespace::Other));
    if host {
        return host_hook_row(definition, symbol)
            .is_some_and(|row| matches!(row.domain, HookDomain::Every));
    }
    definition.hook_table().lookup(hook).is_some_and(|served| {
        let entry = served.entry();
        entry.definedness == Definedness::OnEveryArgument
            && declared_at_entry_signature(definition, symbol, &entry.parameters, &entry.result)
    })
}

/// Whether `symbol` is declared at the signature of an entry with `parameters` and `result`, as
/// [`Definedness::OnEveryArgument`](k_rust_hooks::Definedness) states its claim: one argument
/// sort per parameter; at a `Sort` parameter, and at the result, a declared sort of that builtin
/// sort's domain kind in `definition`. A `Constructor` parameter is not checked: every term there
/// is the constructor's application or not, and the entry gives both a value (the mismatch
/// outcome registration requires). A `List` parameter or a result that is not a `Sort` is not
/// read as agreeing with any declaration: the claim is then not read (losing it only leaves the
/// application's definedness open). No entry of the default table declares definedness on every
/// argument at either.
fn declared_at_entry_signature(
    definition: &BackendDefinition,
    symbol: &crate::term::Symbol,
    parameters: &[k_rust_hooks::Kind],
    result: &k_rust_hooks::Kind,
) -> bool {
    use k_rust_hooks::Kind;
    let Kind::Sort(result) = result else {
        return false;
    };
    symbol.argument_sorts.len() == parameters.len()
        && symbol
            .argument_sorts
            .iter()
            .zip(parameters)
            .all(|(sort, parameter)| match parameter {
                Kind::Sort(builtin) => HostSort::of_builtin(*builtin).declares(definition, sort),
                Kind::Constructor(_) => true,
                Kind::List(_) => false,
            })
        && HostSort::of_builtin(*result).declares(definition, &symbol.result_sort)
}

/// A builtin domain sort of a signature the hook-domain tables read: the four of
/// [`k_rust_hooks::BuiltinSort`], and `Float` and the machine integers, which only the
/// backend's own hooks take ([`HOST_HOOK_DOMAINS`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HostSort {
    /// A sort of the integers (`INT.Int`).
    Int,
    /// A sort of the Booleans (`BOOL.Bool`).
    Bool,
    /// A sort of the byte sequences (`BYTES.Bytes`).
    Bytes,
    /// A sort of the strings (`STRING.String`).
    String,
    /// A sort of the floating-point numbers of every format (`FLOAT.Float`).
    Float,
    /// A sort of the machine integers of one width (`MINT.MInt`); every `MInt` operand and result
    /// of one signature is the same sort.
    MInt,
    /// A Set sort at which K's text states the SET hooks, as the symbol's collection names it:
    /// the library's (kk:t405-hook-attribute [ruling.kore] (2),
    /// [`crate::term::SetSortKind::Library`]) and a Set cell collection's
    /// ([`crate::term::SetSortKind::CellCollection`]), where t405 [ruling] A and [ruling.kore]
    /// (5) state the concatenation of two collections with no instance in common, the
    /// collection of the instances of both. A shared instance there is not stated
    /// (kk:t207-hook-result-sort (5)), so a row of this sort states only what its evaluator
    /// shows at both kinds ([`DomainEvaluator::DisjointSetOperands`]). A sort of sets has no
    /// domain values, so it is read from the symbol, not from [`BackendDefinition::domain_kind`].
    /// Not read at another Set sort (t207 (7)).
    Set,
    /// A Map sort at which K's text states the MAP hooks, as the symbol's collection names it:
    /// the library's (kk:t405-hook-attribute [ruling.kore] (2): hooked `MAP.Map`, its element
    /// declared at `KItem, KItem`), the sort kk:t36-map-concat speaks of
    /// ([`crate::term::CollectionSortKind::Library`]), and a Map cell collection's
    /// ([`crate::term::CollectionSortKind::CellCollection`]), where t405 [ruling] A and
    /// [ruling.kore] (5) state t36's sentences with the key cell's and the instance's sorts in
    /// place of `KItem`: the concatenation of two collections with no key in common is the
    /// collection of both, and at a key in common there is none. A row of this sort is not read
    /// at another Map sort, whose element takes other sorts and at which K's text does not
    /// state the MAP hooks (kk:t207-hook-result-sort (7)).
    Map,
}

impl HostSort {
    fn of_builtin(builtin: k_rust_hooks::BuiltinSort) -> Self {
        use k_rust_hooks::BuiltinSort as Builtin;
        match builtin {
            Builtin::Int => Self::Int,
            Builtin::Bool => Self::Bool,
            Builtin::Bytes => Self::Bytes,
            Builtin::String => Self::String,
        }
    }

    /// Whether `sort` is a declared sort of this builtin sort's domain kind in `definition`.
    pub(crate) fn declares(self, definition: &BackendDefinition, sort: &Sort) -> bool {
        matches!(
            (self, definition.domain_kind(sort)),
            (Self::Int, Some(DomainKind::Int))
                | (Self::Bool, Some(DomainKind::Bool))
                | (Self::Bytes, Some(DomainKind::Bytes))
                | (Self::String, Some(DomainKind::String))
                | (Self::Float, Some(DomainKind::Float))
                | (Self::MInt, Some(DomainKind::MInt(_)))
        )
    }

    /// Whether `sort`, a sort of `symbol`'s signature, is of this builtin sort: [`Self::Set`]
    /// ([`Self::Map`]) where `symbol` is of the library's or a cell collection's Set (Map)
    /// collection and `sort` is that collection's sort; every other one as [`Self::declares`]
    /// reads it.
    fn declared_at(
        self,
        definition: &BackendDefinition,
        symbol: &crate::term::Symbol,
        sort: &Sort,
    ) -> bool {
        match self {
            Self::Set => matches!(
                &symbol.attributes.collection,
                Some(crate::term::CollectionMetadata::Set(set))
                    if matches!(
                        set.set_kind,
                        crate::term::SetSortKind::Library | crate::term::SetSortKind::CellCollection
                    ) && matches!(sort.node(), crate::term::SortNode::Application { name, .. } if *name == set.list_sort)
            ),
            Self::Map => matches!(
                &symbol.attributes.collection,
                Some(crate::term::CollectionMetadata::Map(map))
                    if matches!(
                        map.map_kind,
                        crate::term::CollectionSortKind::Library
                            | crate::term::CollectionSortKind::CellCollection
                    ) && matches!(sort.node(), crate::term::SortNode::Application { name, arguments } if *name == map.map_sort && arguments.is_empty())
            ),
            _ => self.declares(definition, sort),
        }
    }
}

/// One atom of a hook's domain condition, over the application's arguments by position.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DomainAtom {
    /// The argument, an integer or a machine integer, is not zero.
    NonZero(usize),
    /// The argument, an integer, is at least the integer given.
    AtLeast(usize, i64),
    /// The argument, an integer, is less than the integer given.
    Below(usize, i64),
    /// One integer stands in the comparison given to another: `left <= right` or `left < right`,
    /// each an argument, the length of one, or an integer ([`DomainOperand`]).
    Compare(DomainOperand, DomainComparison, DomainOperand),
    /// The argument, an integer, lies outside `[low, high)`, a span where the application's
    /// definedness is the open point `point`'s, whose reading `absent` gives no value there: a
    /// row holding it states its domain in every reading only outside the span. A literal
    /// argument outside the span adds no predicate, and one inside it leaves the domain not given
    /// ([`host_hook_domain`] gives `None`; the hook's evaluator answers the point there). At a
    /// symbolic argument it is the condition `\not(low <= x < high)` or the deferred definedness
    /// `Predicate::Defined` of the application, which the predicate simplifier decides with the
    /// path condition ([`open_span_region`], `simplify::defined_arm`): where the solver excludes
    /// the span, by the condition alone, with no reading taken; elsewhere a default-mode run takes
    /// the parameter's choice where it is `absent` and records it, and no other work decides it.
    /// The point is never asked where the row is read: a decision outside the span rests on no
    /// reading.
    OutsideOpenSpan {
        /// The argument's position.
        position: usize,
        /// The least integer of the span.
        low: i64,
        /// The least integer above the span.
        high: i64,
        /// The point the definedness in the span is.
        point: crate::open_point::OpenPoint,
        /// The reading of `point` under which the application has no value in the span.
        absent: &'static str,
    },
    /// A condition no integer comparison states, decided of the whole application by its named
    /// evaluator: where the evaluator shows it, it adds no predicate; elsewhere the condition is
    /// not stated, and the application's definedness stays open ([`host_hook_domain`] gives
    /// `None`), never false.
    Evaluated(DomainEvaluator),
}

/// An integer a [`DomainAtom::Compare`] speaks of, over the application's arguments by position.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DomainOperand {
    /// The argument, an integer.
    Arg(usize),
    /// The length of the argument, a string or a byte array: the application of the
    /// definition's total `STRING.length` or `BYTES.length` over the argument's sort, picked by
    /// the sort's host kind ([`length_of`]). A string's length is the number of its code points
    /// (kk:t713-string-code-point-above-255), a byte array's the number of its bytes.
    LengthOf(usize),
    /// The integer given.
    Int(i64),
}

/// The comparison of a [`DomainAtom::Compare`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DomainComparison {
    /// The left integer is at most the right one.
    Le,
    /// The left integer is less than the right one.
    Lt,
}

/// A named evaluator of a [`DomainAtom::Evaluated`] condition.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DomainEvaluator {
    /// The two operands of a concatenation of sets share no item, shown at the library's Set
    /// where one is a difference whose subtrahend is the other
    /// (`definedness::disjoint_set_concatenation`: `Y -Set X` shares no item with `X`,
    /// kk:t503-set-difference-intersection), and at the library's Set and a Set cell
    /// collection's sort where both operands list their items and every item of one is apart
    /// from every item of the other (`definedness::keys_disjoint`; kk:t405-hook-attribute
    /// [ruling] A at the cell collection).
    DisjointSetOperands,
    /// The two operands of a concatenation of maps have no key in common, at the library's Map
    /// (kk:t36-map-concat) or a Map cell collection's sort (kk:t405-hook-attribute [ruling] A),
    /// shown where both list their keys and every key of one is apart from every key of the
    /// other (`definedness::disjoint_map_concatenation`, `definedness::keys_disjoint`).
    DisjointMapKeys,
}

impl DomainEvaluator {
    /// Whether the evaluator shows its condition of `term` in `definition`.
    fn shows(self, definition: &BackendDefinition, term: &Term) -> bool {
        match self {
            Self::DisjointSetOperands => {
                crate::definedness::disjoint_set_concatenation(definition, term)
            }
            Self::DisjointMapKeys => {
                crate::definedness::disjoint_map_concatenation(definition, term)
            }
        }
    }
}

/// The domain a settled catalogue entry states of a hook at its signature.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HookDomain {
    /// Every argument of the signature's sorts has a value.
    Every,
    /// Exactly the arguments where every atom holds have a value.
    Exactly(&'static [DomainAtom]),
    /// The arguments where every atom holds have a value; elsewhere the entry states nothing
    /// (another entry's open point, or no sentence), so the application's definedness there is
    /// left open.
    Includes(&'static [DomainAtom]),
}

/// One row of [`HOST_HOOK_DOMAINS`].
#[derive(Clone, Copy, Debug)]
pub struct HookDomainRow {
    /// The hook.
    pub hook: &'static str,
    /// The sorts of its arguments the row speaks of.
    pub parameters: &'static [HostSort],
    /// The sort of its result the row speaks of.
    pub result: HostSort,
    /// The domain the entry states.
    pub domain: HookDomain,
    /// The catalogue entry that states the domain, with the items read.
    pub entry: &'static str,
}

/// The domains of the backend's own hooks, one row per hook, each read from the catalogue entry
/// it cites, which states that hook's values at the signature named (application is strict, so
/// the row speaks of defined arguments only). A hook no settled entry gives a domain has no row,
/// and its application's definedness stays open where no evaluation and no ceil equation of the
/// definition states it: no hook is assumed total. A row is read only at a symbol declared at its
/// signature ([`host_hook_row`]), by the definedness walk and the solver
/// (`definedness::apply_ceil_equation`, `definedness`'s discharge of a ceil an equation's facts
/// imply, `smt::functional`'s domain plan) and by the simplifier's reading of the hooks' own
/// definedness ([`hook_definedness`], the rows of [`HookDomain::Every`]).
///
/// `INT.pow` and `INT.powmod` have no row: their domain at a negative exponent is
/// int-pow-negative's open point (kk:t202-int-pow-negative), stated where it is read
/// (`definedness::power_domain_in_every_reading` at a symbolic power; a ground one is the
/// evaluator's, [`int_pow_within`]). `FLOAT.round`, `FLOAT.int2float`,
/// `FLOAT.maxValue` and `FLOAT.minValue` have none: at a non-positive field the unsettled
/// kk:t442-float-nonpositive-format-field states neither a value nor its absence. Nor have
/// `MINT.udiv` and `MINT.urem`, whose zero divisor is the unsettled kk:t441-mint-division-by-zero
/// and whose other arguments no settled entry speaks of, nor `STRING.string2int`
/// (kk:t466-string-int-conversions-off-syntax, unsettled).
///
/// An unsettled entry backs a row where its domain is the same under every one of its readings:
/// such a fact rests on no reading, so a decision by the row records none. `BYTES.padLeft` and
/// `BYTES.padRight` are so read from kk:t181-pad-at-least, whose readings part only on how many
/// bytes the padding adds, and `STRING.base2string` from
/// kk:t466-string-int-conversions-off-syntax, whose readings part only on the letters' case.
///
/// A row whose domain rests on an open point only in a span of one integer argument states the
/// span by [`DomainAtom::OutsideOpenSpan`]: the domain every reading gives outside it, and the
/// point's definedness inside it, asked only where a step's path does not exclude the span.
/// `STRING.chr`'s row is so read: kk:t174-chr-off-range (settled) gives a value at every code
/// point's number, 0 to 1114111, and none elsewhere, and at a surrogate's number, 55296 to 57343,
/// its value is kk:t712-chrchar-surrogate's point, whose readings are those of
/// string-surrogate-code-points (kk:t802-string-surrogate-characters): its default
/// `scalar-values-only` gives no value there.
///
/// `SET.concat`'s row states disjointness of its operands, a condition no integer comparison
/// states: its named evaluator shows it of a set and a difference by that set
/// ([`DomainEvaluator::DisjointSetOperands`]), and elsewhere the row gives no domain. `MAP.concat`'s
/// row states kk:t36-map-concat's domain, keys disjoint, shown of two operands that list their
/// keys pairwise apart ([`DomainEvaluator::DisjointMapKeys`]). The term builder merges every
/// concatenation with a map of listed keys into one map (`Term::collection_application`), whose
/// own definedness the walk states (the disequalities of its keys and their absence from its
/// rest), so an application the row meets holds two operands of unlisted keys, and the row gives
/// it no domain: such a concatenation's definedness stays open, never assumed.
pub const HOST_HOOK_DOMAINS: &[HookDomainRow] = {
    use DomainComparison::{Le, Lt};
    use DomainOperand::{Arg, Int as Number, LengthOf};
    use HostSort::{Bool, Bytes, Float, Int, MInt, Map, Set, String};
    const FLOAT_COMPARISON: &[HostSort] = &[Float, Float];
    const FLOAT_COMPARISONS: &str = "kk:t144-float-comparisons (1)-(4), under both readings: \
        each comparison of two floats is a Bool, whichever value an Infinity token names";
    const INT_DIVISION: &str = "kk:t31-int-division: a value at every divisor but 0, none at 0";
    // No catalogue entry is given to the Int comparisons alone: their values are what
    // kk:t405-hook-attribute (A) gives a production hooked INT.eq or INT.ne at the library's
    // signature, the comparison domains.md:1322-1333 states ("whether two integers are ...
    // equal, or unequal"), a Bool at every two integers; (D) makes Int the integers, so no
    // argument lies outside what that sentence covers. Only these two are listed: they are the
    // comparisons a negated condition reads as an equality
    // (`confluence::conditions::solved_unit_linear_equality`); the order comparisons are as total
    // by the same sentence and are not listed yet.
    const INT_EQUALITY: &str = "kk:t405-hook-attribute (A), (D) with domains.md:1322-1333: \
        whether two integers are equal or unequal, a Bool at every two integers";
    // kk:t181-pad-at-least is unsettled, but its readings part only on how many bytes the
    // padding adds: its [ruling] reason states, outside the readings, no value at a negative
    // length or at a value outside [0..255] (a stated #False), and every reading gives a padding
    // of the input, a value, at a length of at least 0 and a value in [0..255]. The domain so
    // rests on no reading, and the row states it alone; the number of bytes added stays the
    // point's and is no premise of the row.
    const BYTES_PAD: &[DomainAtom] = &[
        DomainAtom::AtLeast(1, 0),
        DomainAtom::AtLeast(2, 0),
        DomainAtom::Below(2, 256),
    ];
    const BYTES_PAD_ENTRY: &str = "kk:t181-pad-at-least, domain identical under every reading: \
        a value at LEN >= 0 and 0 <= VAL < 256, none elsewhere";
    &[
        HookDomainRow {
            hook: "BYTES.bytes2string",
            parameters: &[Bytes],
            result: String,
            domain: HookDomain::Every,
            entry: "kk:t461-bytes-string-char-map: each byte the code point of its value",
        },
        HookDomainRow {
            hook: "FLOAT.eq",
            parameters: FLOAT_COMPARISON,
            result: Bool,
            domain: HookDomain::Every,
            entry: FLOAT_COMPARISONS,
        },
        HookDomainRow {
            hook: "FLOAT.lt",
            parameters: FLOAT_COMPARISON,
            result: Bool,
            domain: HookDomain::Every,
            entry: FLOAT_COMPARISONS,
        },
        HookDomainRow {
            hook: "FLOAT.le",
            parameters: FLOAT_COMPARISON,
            result: Bool,
            domain: HookDomain::Every,
            entry: FLOAT_COMPARISONS,
        },
        HookDomainRow {
            hook: "FLOAT.gt",
            parameters: FLOAT_COMPARISON,
            result: Bool,
            domain: HookDomain::Every,
            entry: FLOAT_COMPARISONS,
        },
        HookDomainRow {
            hook: "FLOAT.ge",
            parameters: FLOAT_COMPARISON,
            result: Bool,
            domain: HookDomain::Every,
            entry: FLOAT_COMPARISONS,
        },
        HookDomainRow {
            hook: "STRING.find",
            parameters: &[String, String, Int],
            result: Int,
            domain: HookDomain::Every,
            entry: "kk:t172-find-out-of-range, kk:t184-find-negative-index, \
                kk:t185-find-empty-needle (2), and kk:t245-rfind-direction (4) under both \
                readings: findString speaks at every index",
        },
        HookDomainRow {
            hook: "INT.eq",
            parameters: &[Int, Int],
            result: Bool,
            domain: HookDomain::Every,
            entry: INT_EQUALITY,
        },
        HookDomainRow {
            hook: "INT.ne",
            parameters: &[Int, Int],
            result: Bool,
            domain: HookDomain::Every,
            entry: INT_EQUALITY,
        },
        HookDomainRow {
            hook: "INT.tdiv",
            parameters: &[Int, Int],
            result: Int,
            domain: HookDomain::Exactly(&[DomainAtom::NonZero(1)]),
            entry: INT_DIVISION,
        },
        HookDomainRow {
            hook: "INT.tmod",
            parameters: &[Int, Int],
            result: Int,
            domain: HookDomain::Exactly(&[DomainAtom::NonZero(1)]),
            entry: INT_DIVISION,
        },
        HookDomainRow {
            hook: "INT.ediv",
            parameters: &[Int, Int],
            result: Int,
            domain: HookDomain::Exactly(&[DomainAtom::NonZero(1)]),
            entry: INT_DIVISION,
        },
        HookDomainRow {
            hook: "INT.emod",
            parameters: &[Int, Int],
            result: Int,
            domain: HookDomain::Exactly(&[DomainAtom::NonZero(1)]),
            entry: INT_DIVISION,
        },
        HookDomainRow {
            hook: "INT.shl",
            parameters: &[Int, Int],
            result: Int,
            domain: HookDomain::Exactly(&[DomainAtom::AtLeast(1, 0)]),
            entry: "kk:t200-int-shift-log2: a value at every count N >= 0, none at N < 0",
        },
        HookDomainRow {
            hook: "INT.shr",
            parameters: &[Int, Int],
            result: Int,
            domain: HookDomain::Exactly(&[DomainAtom::AtLeast(1, 0)]),
            entry: "kk:t200-int-shift-log2: a value at every count N >= 0, none at N < 0",
        },
        HookDomainRow {
            hook: "INT.log2",
            parameters: &[Int],
            result: Int,
            domain: HookDomain::Exactly(&[DomainAtom::AtLeast(0, 1)]),
            entry: "kk:t200-int-shift-log2: a value at every X > 0, none at X <= 0",
        },
        HookDomainRow {
            hook: "INT.bitRange",
            parameters: &[Int, Int, Int],
            result: Int,
            domain: HookDomain::Exactly(&[DomainAtom::AtLeast(1, 0), DomainAtom::AtLeast(2, 0)]),
            entry: "kk:t201-int-bitrange: a value at IDX >= 0 and LEN >= 0, none elsewhere",
        },
        HookDomainRow {
            hook: "INT.signExtendBitRange",
            parameters: &[Int, Int, Int],
            result: Int,
            domain: HookDomain::Exactly(&[DomainAtom::AtLeast(1, 0), DomainAtom::AtLeast(2, 1)]),
            entry: "kk:t201-int-bitrange: a value at IDX >= 0 and LEN >= 1, none elsewhere",
        },
        HookDomainRow {
            hook: "BYTES.padLeft",
            parameters: &[Bytes, Int, Int],
            result: Bytes,
            domain: HookDomain::Exactly(BYTES_PAD),
            entry: BYTES_PAD_ENTRY,
        },
        HookDomainRow {
            hook: "BYTES.padRight",
            parameters: &[Bytes, Int, Int],
            result: Bytes,
            domain: HookDomain::Exactly(BYTES_PAD),
            entry: BYTES_PAD_ENTRY,
        },
        HookDomainRow {
            hook: "MINT.sdiv",
            parameters: &[MInt, MInt],
            result: MInt,
            domain: HookDomain::Includes(&[DomainAtom::NonZero(1)]),
            entry: "kk:t828-mint-signed-division-negative: a value at every divisor whose \
                signed reading is not 0; the zero divisor is kk:t441-mint-division-by-zero's",
        },
        HookDomainRow {
            hook: "MINT.srem",
            parameters: &[MInt, MInt],
            result: MInt,
            domain: HookDomain::Includes(&[DomainAtom::NonZero(1)]),
            entry: "kk:t828-mint-signed-division-negative: a value at every divisor whose \
                signed reading is not 0; the zero divisor is kk:t441-mint-division-by-zero's",
        },
        HookDomainRow {
            hook: "SET.concat",
            parameters: &[Set, Set],
            result: Set,
            domain: HookDomain::Exactly(&[DomainAtom::Evaluated(
                DomainEvaluator::DisjointSetOperands,
            )]),
            entry: "kk:t35-set-concat-overlap (1), (2): a value where the two sets share no \
                item, none where they share one; at a Set cell collection's sort \
                kk:t405-hook-attribute [ruling] A: the collection of both where no instance is \
                shared (a shared one is kk:t207-hook-result-sort (5)'s, never shown here)",
        },
        HookDomainRow {
            hook: "MAP.concat",
            parameters: &[Map, Map],
            result: Map,
            domain: HookDomain::Exactly(&[DomainAtom::Evaluated(DomainEvaluator::DisjointMapKeys)]),
            entry: "kk:t36-map-concat [ruling] and [ruling.kore] (2), (3): a value where the two \
                maps have no key in common, none where they have one; at a Map cell \
                collection's sort the same, by kk:t405-hook-attribute [ruling] A",
        },
        HookDomainRow {
            hook: "STRING.chr",
            parameters: &[Int],
            result: String,
            domain: HookDomain::Exactly(&[
                DomainAtom::AtLeast(0, 0),
                DomainAtom::Below(0, 1_114_112),
                DomainAtom::OutsideOpenSpan {
                    position: 0,
                    low: 55_296,
                    high: 57_344,
                    point: crate::open_point::OpenPoint::STRING_SURROGATE_CODE_POINTS,
                    absent: crate::open_point::SCALAR_VALUES_ONLY,
                },
            ]),
            entry: "kk:t174-chr-off-range (2), (5): a value at every code point's number, 0 to \
                1114111 (kk:t713-string-code-point-above-255 above 255), none elsewhere; at a \
                surrogate's number, 55296 to 57343, kk:t712-chrchar-surrogate, whose readings are \
                kk:t802-string-surrogate-characters': none under scalar-values-only",
        },
        HookDomainRow {
            hook: "STRING.ord",
            parameters: &[String],
            result: Int,
            domain: HookDomain::Exactly(&[
                DomainAtom::Compare(Number(1), Le, LengthOf(0)),
                DomainAtom::Compare(LengthOf(0), Lt, Number(2)),
            ]),
            entry: "kk:t174-chr-off-range (4): a value exactly at a string of one code point, \
                whose length is 1 (kk:t713-string-code-point-above-255), under both readings of \
                kk:t802-string-surrogate-characters",
        },
        // The three BYTES rows rest on no reading: each states, in every mode, a value exactly
        // inside the bounds and none outside (kk:t405-hook-attribute A, and (B) at the #False or
        // #Bottom the text writes). `BYTES.getMInt` and `BYTES.updateMInt` have none
        // (kk:t538-bytes-mint-signedness).
        HookDomainRow {
            hook: "BYTES.get",
            parameters: &[Bytes, Int],
            result: Int,
            domain: HookDomain::Exactly(&[
                DomainAtom::Compare(Number(0), Le, Arg(1)),
                DomainAtom::Compare(Arg(1), Lt, LengthOf(0)),
            ]),
            entry: "domains.md 2114-2115 (#False at an index that is not valid) with \
                kk:t177-bytes-valid-index (settled): a valid index of one byte is 0 <= I < \
                lengthBytes(B); a value there, the byte, and none elsewhere \
                (kk:t405-hook-attribute A, (B))",
        },
        HookDomainRow {
            hook: "BYTES.update",
            parameters: &[Bytes, Int, Int],
            result: Bytes,
            domain: HookDomain::Exactly(&[
                DomainAtom::Compare(Number(0), Le, Arg(1)),
                DomainAtom::Compare(Arg(1), Lt, LengthOf(0)),
                DomainAtom::Compare(Number(0), Le, Arg(2)),
                DomainAtom::Compare(Arg(2), Lt, Number(256)),
            ]),
            entry: "domains.md 2101-2105: #False where the value is not in [0..255] or the index \
                is not valid, 0 <= I < lengthBytes(B) (kk:t177-bytes-valid-index); a value \
                elsewhere, with no truncation of the value (kk:t405-hook-attribute A, (B))",
        },
        HookDomainRow {
            hook: "BYTES.substr",
            parameters: &[Bytes, Int, Int],
            result: Bytes,
            domain: HookDomain::Exactly(&[
                DomainAtom::Compare(Number(0), Le, Arg(1)),
                DomainAtom::Compare(Arg(1), Le, Arg(2)),
                DomainAtom::Compare(Arg(2), Le, LengthOf(0)),
            ]),
            entry: "kk:t520-bytes-substr (settled): #Bottom where START < 0, END < START or \
                lengthBytes(B) < END, a value elsewhere, the empty Bytes at START == END == \
                lengthBytes(B) included (kk:t405-hook-attribute A, (B))",
        },
        HookDomainRow {
            hook: "STRING.base2string",
            parameters: &[Int, Int],
            result: String,
            domain: HookDomain::Exactly(&[DomainAtom::AtLeast(1, 2), DomainAtom::Below(1, 37)]),
            entry: "kk:t466-string-int-conversions-off-syntax (6), (7), domain identical under \
                every reading: a value at every integer, a negative one included, at a radix 2 to \
                36, none at another radix; its readings part only on the letters' case",
        },
    ]
};

/// The row of [`HOST_HOOK_DOMAINS`] of `symbol`'s hook, where `symbol` is declared at the row's
/// signature: one argument sort per parameter, each a declared sort of the parameter's domain
/// kind in `definition`, the result too, and every machine-integer position one sort. A symbol
/// declared otherwise is not one the entry speaks of, and its definedness is left open.
pub fn host_hook_row(
    definition: &BackendDefinition,
    symbol: &crate::term::Symbol,
) -> Option<&'static HookDomainRow> {
    let hook = symbol.attributes.hook.as_deref()?;
    let row = HOST_HOOK_DOMAINS.iter().find(|row| row.hook == hook)?;
    let machine = |sort: &&Sort| {
        definition
            .domain_kind(sort)
            .is_some_and(|kind| matches!(kind, DomainKind::MInt(_)))
    };
    let one_machine_sort = {
        let mut machine_sorts = symbol
            .argument_sorts
            .iter()
            .chain([&symbol.result_sort])
            .filter(machine);
        machine_sorts
            .next()
            .is_none_or(|first| machine_sorts.all(|other| other == first))
    };
    (symbol.argument_sorts.len() == row.parameters.len()
        && symbol
            .argument_sorts
            .iter()
            .zip(row.parameters)
            .all(|(sort, parameter)| parameter.declared_at(definition, symbol, sort))
        && row
            .result
            .declared_at(definition, symbol, &symbol.result_sort)
        && one_machine_sort)
        .then_some(row)
}

/// The domain [`HOST_HOOK_DOMAINS`] states of `term`, an application of a backend hook at a
/// symbol declared at its row's signature ([`host_hook_row`]), as predicates over its arguments:
/// [`TableDomain::Exactly`] for the rows of [`HookDomain::Every`] (no predicate) and
/// [`HookDomain::Exactly`], [`TableDomain::Includes`] for those of [`HookDomain::Includes`].
/// `None` for every other term, and where an atom cannot be stated in `definition`: an
/// `AtLeast` needs a total `INT.ge` of `smt-hook` `>=`, or else `INT.le` of `<=`, over the
/// argument's sort (`definedness::int_at_least`), a `Below` a total `INT.lt` of `smt-hook` `<`
/// (`definedness::int_below`), and a `NonZero` the zero of the argument's sort.
pub fn host_hook_domain(definition: &BackendDefinition, term: &Term) -> Option<TableDomain> {
    let TermKind::Application {
        symbol, arguments, ..
    } = term.kind()
    else {
        return None;
    };
    let host = symbol
        .attributes
        .hook
        .as_deref()
        .and_then(HookName::parse)
        .is_some_and(|name| !matches!(name.kind(), HookNamespace::Plugin | HookNamespace::Other));
    if !host {
        return None;
    }
    let row = host_hook_row(definition, symbol)?;
    let state = |atoms: &[DomainAtom]| -> Option<Vec<crate::rule::Predicate>> {
        atoms
            .iter()
            .filter(
                |atom| !matches!(atom, DomainAtom::Evaluated(evaluator) if evaluator.shows(definition, term)),
            )
            .map(|atom| domain_atom_condition(definition, term, arguments, *atom))
            .collect()
    };
    Some(match row.domain {
        HookDomain::Every => TableDomain::Exactly(Vec::new()),
        HookDomain::Exactly(atoms) => TableDomain::Exactly(state(atoms)?),
        HookDomain::Includes(atoms) => TableDomain::Includes(state(atoms)?),
    })
}

/// The condition `atom` of a row states of `term`, the application of its hook to `arguments`
/// ([`host_hook_domain`]); `None` where it cannot be stated in `definition`, and at an
/// [`DomainAtom::Evaluated`] atom (one its evaluator shows adds none and is not passed here).
fn domain_atom_condition(
    definition: &BackendDefinition,
    term: &Term,
    arguments: &[Term],
    atom: DomainAtom,
) -> Option<crate::rule::Predicate> {
    use crate::rule::Predicate;
    match atom {
        // Not shown: the condition is not stated, and the domain is not given.
        DomainAtom::Evaluated(_) => None,
        DomainAtom::NonZero(position) => {
            let argument = arguments.get(position)?;
            let sort = argument.sort();
            let zero = match definition.domain_kind(&sort)? {
                DomainKind::Int => "0".to_owned(),
                DomainKind::MInt(crate::term::MIntWidth::Bits(width)) => {
                    format!("0p{width}")
                }
                _ => return None,
            };
            let zero = definition.domain_value(sort, zero).ok()?;
            Some(Predicate::Not(Arc::new(Predicate::Equals(
                argument.clone(),
                zero,
            ))))
        }
        DomainAtom::AtLeast(position, bound) => crate::definedness::int_at_least(
            definition,
            arguments.get(position)?,
            &bound.to_string(),
        ),
        DomainAtom::Below(position, bound) => {
            crate::definedness::int_below(definition, arguments.get(position)?, &bound.to_string())
        }
        DomainAtom::Compare(left, comparison, right) => {
            compare_condition(definition, arguments, left, comparison, right)
        }
        DomainAtom::OutsideOpenSpan {
            position,
            low,
            high,
            ..
        } => {
            let argument = arguments.get(position)?;
            if let Some(value) = read_int(argument) {
                // A literal: outside the span the atom holds; inside it the point is the
                // evaluator's to answer, and the row gives no domain.
                return (value < BigInt::from(low) || value >= BigInt::from(high))
                    .then_some(Predicate::True);
            }
            Some(Predicate::Or(
                vec![
                    Predicate::Not(Arc::new(open_span(definition, argument, low, high)?)),
                    Predicate::Defined(term.clone()),
                ]
                .into(),
            ))
        }
    }
}

/// `low <= argument < high` as a predicate of `definition` ([`DomainAtom::OutsideOpenSpan`]).
fn open_span(
    definition: &BackendDefinition,
    argument: &Term,
    low: i64,
    high: i64,
) -> Option<crate::rule::Predicate> {
    Some(crate::rule::Predicate::And(
        vec![
            crate::definedness::int_at_least(definition, argument, &low.to_string())?,
            crate::definedness::int_below(definition, argument, &high.to_string())?,
        ]
        .into(),
    ))
}

/// The condition `left comparison right` of a [`DomainAtom::Compare`] over `arguments`, stated
/// by the definition's integer comparisons: where one side is an integer, as a bound of the
/// other (`int_at_least`, `int_below`; `x <= n` is `x < n + 1` and `n < x` is `n + 1 <= x` over
/// the integers), and otherwise by the comparison itself (`int_comparison`, `INT.le` or
/// `INT.lt`). An argument that is an integer literal is that integer, so the condition at it is
/// the same bound a row's [`DomainAtom::AtLeast`] or [`DomainAtom::Below`] states. A comparison of
/// two integers is decided here. `None` where the definition cannot state it.
fn compare_condition(
    definition: &BackendDefinition,
    arguments: &[Term],
    left: DomainOperand,
    comparison: DomainComparison,
    right: DomainOperand,
) -> Option<crate::rule::Predicate> {
    use crate::definedness::{int_at_least, int_below, int_comparison};
    // An operand as an integer (`Ok`) or as a term of the integers (`Err`).
    let operand = |operand: DomainOperand| -> Option<Result<BigInt, Term>> {
        Some(match operand {
            DomainOperand::Int(value) => Ok(BigInt::from(value)),
            DomainOperand::Arg(position) => {
                let argument = arguments.get(position)?;
                read_int(argument).ok_or_else(|| argument.clone())
            }
            DomainOperand::LengthOf(position) => {
                Err(length_of(definition, arguments.get(position)?)?)
            }
        })
    };
    let strict = comparison == DomainComparison::Lt;
    Some(match (operand(left)?, operand(right)?) {
        (Ok(left), Ok(right)) => {
            if (strict && left < right) || (!strict && left <= right) {
                crate::rule::Predicate::True
            } else {
                crate::rule::Predicate::False
            }
        }
        // `n <= x`, or `n < x` as `n + 1 <= x`.
        (Ok(bound), Err(other)) => {
            let bound = if strict { bound + 1 } else { bound };
            int_at_least(definition, &other, &bound.to_string())?
        }
        // `x < n`, or `x <= n` as `x < n + 1`.
        (Err(other), Ok(bound)) => {
            let bound = if strict { bound } else { bound + 1 };
            int_below(definition, &other, &bound.to_string())?
        }
        (Err(left), Err(right)) => int_comparison(
            definition,
            if strict { "INT.lt" } else { "INT.le" },
            &left,
            &right,
        )?,
    })
}

/// The length of `argument`, a string or a byte array ([`DomainOperand::LengthOf`]): the
/// application of the definition's `STRING.length` or `BYTES.length` symbol, by the host kind of
/// the argument's sort, over that sort: one without sort parameters, declared at one argument of
/// that sort and a result of an Int sort, with exactly one value at every argument (`total`), so
/// that the comparisons over it state the argument's length. `None` where the argument's sort is
/// neither, or the definition declares no such symbol.
fn length_of(definition: &BackendDefinition, argument: &Term) -> Option<Term> {
    let sort = argument.sort();
    let hook = match definition.domain_kind(&sort)? {
        DomainKind::String => "STRING.length",
        DomainKind::Bytes => "BYTES.length",
        _ => return None,
    };
    let symbol = definition.symbols().values().find(|candidate| {
        candidate.sort_variables.is_empty()
            && candidate.attributes.hook.as_deref() == Some(hook)
            && candidate
                .attributes
                .has_one_value(crate::term::OneValue::Exactly)
            && candidate.argument_sorts == [sort]
            && definition.domain_kind(&candidate.result_sort) == Some(DomainKind::Int)
    })?;
    Some(Term::application(
        symbol.clone(),
        Vec::new(),
        vec![argument.clone()],
    ))
}

/// The open region of `term`, a symbolic application of a backend hook whose row states its
/// domain with a span [`DomainAtom::OutsideOpenSpan`] (`STRING.chr`'s, at a surrogate's
/// number): the span, where the definedness is the point's; the stated region, the row's other
/// conditions outside the span, where every reading gives a value; and under the reading
/// `absent` the stated region as the definedness it picks (no value in the span). A reading
/// that states nothing there (`rest`) picks none, and the opaque `\ceil` is its answer; under
/// another reading none is picked either, and the definedness in the span stays opaque.
/// `None` for every other term, and where a condition cannot be stated in `definition`.
pub(crate) fn open_span_region(
    definition: &BackendDefinition,
    term: &Term,
) -> Option<crate::definedness::OpenRegion> {
    use crate::rule::Predicate;
    let TermKind::Application {
        symbol, arguments, ..
    } = term.kind()
    else {
        return None;
    };
    let host = symbol
        .attributes
        .hook
        .as_deref()
        .and_then(HookName::parse)
        .is_some_and(|name| !matches!(name.kind(), HookNamespace::Plugin | HookNamespace::Other));
    if !host {
        return None;
    }
    let HookDomain::Exactly(atoms) = host_hook_row(definition, symbol)?.domain else {
        return None;
    };
    let (position, low, high, point, absent) = atoms.iter().find_map(|atom| match *atom {
        DomainAtom::OutsideOpenSpan {
            position,
            low,
            high,
            point,
            absent,
        } => Some((position, low, high, point, absent)),
        _ => None,
    })?;
    let argument = arguments.get(position)?;
    if read_int(argument).is_some() {
        return None;
    }
    let span = open_span(definition, argument, low, high)?;
    let within = atoms
        .iter()
        .filter(|atom| !matches!(atom, DomainAtom::OutsideOpenSpan { .. }))
        .map(|atom| domain_atom_condition(definition, term, arguments, *atom))
        .collect::<Option<Vec<_>>>()?;
    let stated = Predicate::And(
        within
            .iter()
            .cloned()
            .chain([Predicate::Not(Arc::new(span.clone()))])
            .collect(),
    );
    let open = Predicate::And(within.into_iter().chain([span]).collect());
    let reading = crate::open_point::chosen_reading(point, false);
    Some(crate::definedness::OpenRegion {
        point,
        readings: vec![reading],
        open,
        picked: (reading == Some(absent)).then(|| stated.clone()),
        stated,
        unstated: reading == Some(crate::open_point::REST),
    })
}

/// A domain [`host_hook_domain`] states of an application, over its arguments; each holds only
/// with the arguments' own definedness, which the caller states beside it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TableDomain {
    /// The application is defined exactly where every predicate holds.
    Exactly(Vec<crate::rule::Predicate>),
    /// The application is defined where every predicate holds; elsewhere its definedness is
    /// open.
    Includes(Vec<crate::rule::Predicate>),
}

/// k-rust's reading of the definedness of a hooked application: what its hook decides of it
/// without the definition's equations ([`hook_definedness`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum HookDefinedness {
    /// Defined wherever its arguments are.
    Defined,
    /// `\bottom` in every model.
    Undefined,
    /// The hook leaves it open.
    Unknown,
}

/// The definedness of `term`, an application of a partial hooked symbol that no ceil theory
/// states, as far as its hook decides it without the definition's equations. Each answer is the
/// application's `\ceil` on defined arguments, so the simplifier
/// (`simplify`'s `defined_where_its_arguments_are`) and the solver's domain of the application
/// ([`hook_domain`], read by `smt::functional::domain_plan`) read this one judgement and cannot
/// judge one term differently.
///
/// [`Defined`](HookDefinedness::Defined): every argument of its sorts has a value, by the entry
/// of a hook the definition's table serves or by the text of one of the backend's own hooks
/// ([`defined_on_every_argument`]); the value is one the definition leaves to the
/// implementation and its class gives it one ([`implementation_chosen`], `defined`); or the
/// evaluator's verdict says so ([`evaluated_definedness`]). Also `Defined`: `choice`,
/// `Set2List`, `keys_list` and `values` of a collection that stores two or more items, whatever
/// they are ([`member_order_site`]): on a defined argument it has two or more members, so the
/// application has a member and a listing in every model, although which one is open
/// (kk:t451-collection-member-order).
/// [`Undefined`](HookDefinedness::Undefined) and every other answer: the evaluator's verdict.
/// The readings without an evaluation come first, since only the last evaluates the hook.
/// A failure of the evaluator is returned: the simplifier reports it, the solver reads it as an
/// open definedness.
pub(crate) fn hook_definedness(
    definition: &BackendDefinition,
    term: &Term,
) -> Stoppable<Result<HookDefinedness, BuiltinError>> {
    let several_members = || match term.kind() {
        TermKind::Application {
            symbol, arguments, ..
        } => symbol
            .attributes
            .hook
            .as_deref()
            .is_some_and(|hook| member_order_site(hook, arguments)),
        _ => false,
    };
    if defined_on_every_argument(definition, term)
        || implementation_chosen(term).is_some_and(|chosen| chosen.defined)
        || several_members()
    {
        return Ok(Ok(HookDefinedness::Defined));
    }
    evaluated_definedness(definition, term)
}

/// The definedness of `term`, a hooked application on constructor-like arguments that term
/// simplification left unevaluated, by its evaluator's verdict, which does not depend on the
/// evaluation mode. [`Defined`](HookDefinedness::Defined): the evaluator gives a value (left
/// unevaluated outside an execution where only an execution chooses it, `crate::evaluation`), a
/// result above a result size bound (`ResultTooLarge`, reported only where the hook has a value),
/// or one of several values the definition admits (`Unspecified` with `defined`), so its `\ceil`
/// holds although its value is not computed. [`Undefined`](HookDefinedness::Undefined): the
/// evaluator answers [`Undefinedness::Stated`], `\bottom` in every model.
/// [`Unknown`](HookDefinedness::Unknown): any other term or outcome, the `\bottom` outside the
/// inputs a description covers ([`Undefinedness::Undescribed`]) included. An evaluation applies
/// no equation of the definition: it is one hook evaluation on literal arguments, which ends.
pub(crate) fn evaluated_definedness(
    definition: &BackendDefinition,
    term: &Term,
) -> Stoppable<Result<HookDefinedness, BuiltinError>> {
    let TermKind::Application {
        symbol, arguments, ..
    } = term.kind()
    else {
        return Ok(Ok(HookDefinedness::Unknown));
    };
    // A range map is the application of the `RANGEMAP` constructors, never constructor-like, and
    // the `RANGEMAP` evaluator reads an argument only where it is a ground range map written
    // with Int bounds and constructor-like values, answering `NotApplicable` (here `Unknown`)
    // elsewhere (`rangemap`): its evaluation is the same one hook evaluation on literal
    // arguments.
    let range_map = symbol
        .attributes
        .hook
        .as_deref()
        .and_then(HookName::parse)
        .is_some_and(|name| name.kind() == HookNamespace::RangeMap);
    if symbol.attributes.hook.is_none()
        || !(range_map
            || arguments
                .iter()
                .all(|argument| argument.attributes().constructor_like))
    {
        return Ok(Ok(HookDefinedness::Unknown));
    }
    // Only the application's own definedness is read, which a value the definition leaves open
    // has in every model: the evaluation marks no path (`crate::path_facts`).
    Ok(
        crate::path_facts::suspend(|| evaluate_in_definition(term, definition))?.map(|result| {
            match result {
                BuiltinResult::Value(_)
                | BuiltinResult::Stands
                | BuiltinResult::Unsupported(
                    UnsupportedHookReason::ResultTooLarge { .. }
                    | UnsupportedHookReason::ValueUncomputed { .. }
                    | UnsupportedHookReason::Unspecified { defined: true, .. },
                ) => HookDefinedness::Defined,
                BuiltinResult::Bottom(Undefinedness::Stated) => HookDefinedness::Undefined,
                _ => HookDefinedness::Unknown,
            }
        }),
    )
}

/// [`hook_definedness`] as the solver reads it: `Some(true)` where `term` is defined wherever its
/// arguments are, `Some(false)` where it is `\bottom` in every model, `None` where the hook
/// leaves it open or its evaluator fails.
#[cfg(any(feature = "z3", test))]
pub(crate) fn hook_domain(definition: &BackendDefinition, term: &Term) -> Stoppable<Option<bool>> {
    Ok(match hook_definedness(definition, term)? {
        Ok(HookDefinedness::Defined) => Some(true),
        Ok(HookDefinedness::Undefined) => Some(false),
        Ok(HookDefinedness::Unknown) | Err(_) => None,
    })
}

/// Evaluate a hook candidate with buffered execution state available.
///
/// This entry point establishes the console capability boundary without exposing buffered
/// descriptors to pure simplification.
pub(crate) fn evaluate_in_execution(
    term: &Term,
    definition: &BackendDefinition,
    execution: &mut ExecutionEvaluationContext,
) -> Stoppable<Result<BuiltinResult, BuiltinError>> {
    evaluate_with_context(
        term,
        Some(definition.sort_graph()),
        Some(definition),
        Some(execution),
        Some(crate::evaluation::current()),
        &mut None,
    )
    .layered()
}

/// What a loaded definition gives an evaluation beyond its declarations
/// ([`DeclarationFacts`]): the sort graph (`KEQUAL`, the collection hooks), the applied symbol's
/// collection metadata, the definition itself (its hook table, `IO`, `SUBSTITUTION`) and an
/// execution's console.
#[derive(Default)]
struct Loaded<'a> {
    sort_graph: Option<&'a SortGraph>,
    result_collection: Option<&'a crate::term::CollectionMetadata>,
    definition: Option<&'a BackendDefinition>,
    execution: Option<&'a mut ExecutionEvaluationContext>,
}

/// `mode`: the evaluation mode of a definition's evaluation, `None` for the context-free
/// [`evaluate`], which computes the evaluator's own value. `provided`: as for
/// [`evaluate_composed`].
fn evaluate_with_context(
    term: &Term,
    sort_graph: Option<&SortGraph>,
    definition: Option<&BackendDefinition>,
    execution: Option<&mut ExecutionEvaluationContext>,
    mode: Option<EvaluationMode>,
    provided: &mut Option<crate::hook_table::Provided>,
) -> HookResult<BuiltinResult> {
    let TermKind::Application {
        symbol,
        sort_arguments,
        arguments,
    } = term.kind()
    else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let Some(hook) = symbol.attributes.hook.as_deref() else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let unread = crate::hookless::unread_mark();
    let unread_pair = crate::term::head::unread_pair_mark();
    let constructor_unread = crate::open_point::constructor_unread_mark();
    let attribute_unread = crate::open_point::attribute_unread_mark();
    let default_silent = crate::open_point::default_silent_mark();
    let stops = crate::open_point::stops();
    let outcome = evaluate_composed(
        hook,
        arguments,
        &term.sort(),
        Totality::of(&symbol.attributes, sort_arguments),
        definition.map(|definition| definition as &dyn DeclarationFacts<Sort = Sort>),
        Loaded {
            sort_graph,
            result_collection: symbol.attributes.result_collection.as_ref(),
            definition,
            execution,
        },
        mode,
        provided,
    )
    .map_err(|failure| match failure {
        // A point the evaluator answers at the application names it (`at_open_point`).
        Unwind::Fail(failure) => Unwind::Fail(match *failure {
            BuiltinError::OpenPoint { points, .. }
                if points.iter().all(answered_at_the_application) =>
            {
                Box::new(BuiltinError::OpenPoint {
                    points,
                    term: term.clone(),
                })
            }
            failure => Box::new(failure),
        }),
        stop => stop,
    })?;
    // The point of a reading the evaluation's result rests on, left unread since the
    // evaluation began: what a hookless literal denotes at any site (`crate::hookless`), the
    // separation of a pair the pair-level route asked (`head::ReadingPair`), or a constructor
    // term's at most one value (kk:t400-ctor-functional's `one-value`,
    // `Term::at_most_one_element_read`). Where several are unread, every one of them is a true
    // reason the value is left open, and the answer names one: the first of that order,
    // whichever source's site asked first. The two readings of what a value denotes come
    // before the count of a term's values, which counts the values of terms holding them. A
    // count left open at a pair of points (t400's `one-value` with t397's `functional-axiom`,
    // `open_point::either_count_answer`) is left open at each, and names the first of them
    // here, as the field names one point; a strict run's stop names the set
    // (`open_point::stopped_since`). The separation of two constructor-like values by
    // `constructor{}()` alone (kk:t396-ctor-attribute-alone's `constructors-unless-equated`,
    // ruling a8) comes last.
    let unread_point = if crate::hookless::unread_since(unread) {
        Some(crate::open_point::OpenPoint::HOOKLESS_TOKEN_LITERAL)
    } else {
        crate::term::head::unread_pair_since(unread_pair)
            .or_else(|| {
                crate::open_point::constructor_unread_since(constructor_unread)
                    .map(crate::open_point::OpenPoints::first)
            })
            .or_else(|| {
                crate::open_point::attribute_unread_since(attribute_unread)
                    .then_some(crate::open_point::OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING)
            })
    };
    // Otherwise, the separation of two constructor-like values that the reading the work took,
    // `constructors-unless-equated`, states nothing of where `no-confusion` states it
    // (`head::ConstructorGround::DefaultStatesNothing`, ruling a8 2026-12-01): under the
    // reading taken, and recorded, the text leaves the value open there.
    let open_under_reading =
        unread_point.is_none() && crate::open_point::default_silent_since(default_silent);
    let unread_point = unread_point
        .map(|point| (point, "read by no reading"))
        .or_else(|| {
            open_under_reading.then_some((
                crate::open_point::OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING,
                "whose reading constructors-unless-equated states nothing there",
            ))
        });
    Ok(match outcome {
        // An evaluator that reduced nothing because its result rests on such a reading, and
        // took none, or took one that states nothing there, did not leave the application
        // unreduced for want of an evaluation: a strict run stops there, and work that withholds
        // the point, or takes a reading that leaves it so, leaves the value open, as the text
        // does.
        BuiltinResult::NotApplicable if let Some((unread_point, why)) = unread_point => {
            if let Some(points) = crate::open_point::stopped_since(&stops) {
                return Err(BuiltinError::OpenPoint {
                    points,
                    term: term.clone(),
                }
                .into());
            }
            BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                detail: format!("the value rests on the open point {unread_point}, {why}"),
                // Whether a value exists at all may rest on the reading too (a `Map`
                // concatenation whose keys differ only in hookless literals has one under
                // `distinct-elements` and none where two of them name one element), so neither
                // fact of `defined_at_defined_arguments` is shown.
                defined: false,
                defined_at_defined_arguments: false,
                at_a_silence: false,
                point: Some(unread_point),
            })
        }
        outcome => outcome,
    })
}

/// The composition [`evaluate_declared`] describes. Without `facts` (the context-free
/// [`evaluate`]) neither the kind checks nor `STRING.string2token` read a declaration; without
/// `mode` no value is withheld.
///
/// `provided`: set when a hook table served the application and the result is its outcome's
/// value or `\bottom`, to what the outcome gives beyond the result
/// ([`crate::hook_table::Provided`]), so that a route that classifies the result
/// ([`withheld_in_proof`]) reads the class the outcome carries ([`composed_outcome`]). A
/// `\bottom` the composition replaces by one of its alternatives is no longer the outcome, and
/// leaves it unset.
#[allow(clippy::too_many_arguments)]
fn evaluate_composed(
    hook: &str,
    arguments: &[Term],
    result_sort: &Sort,
    total: Totality,
    facts: Option<&dyn DeclarationFacts<Sort = Sort>>,
    loaded: Loaded<'_>,
    mode: Option<EvaluationMode>,
    provided: &mut Option<crate::hook_table::Provided>,
) -> HookResult<BuiltinResult> {
    let _application = Application::enter(total, arguments);
    // The readers take a domain value at a sort the definition hooks with a builtin domain for
    // that builtin's value (`reads_as_builtin`).
    let _sorts = HookSorts::enter(facts.and_then(|facts| facts.loaded_sorts()));
    // The record of the provided hooks this evaluation reads (`crate::provided_hooks`): the
    // entry of the table the dispatch consults, at every exit but the ones that read nothing of
    // its provider beyond its declaration, which pass the result through `exit`. A failure or a
    // stop propagated below is recorded.
    let hooks = match loaded.definition {
        Some(definition) => definition.hook_host(),
        None => crate::hook_table::context_free(),
    };
    // Declared defined where every argument is defined and the symbol is total; the totality is
    // read only at the exit whose recording depends on it (`Evaluation::exit`). The arguments'
    // definedness is read asking nothing (`arguments_defined_as_asked`): the record decides no
    // outcome.
    let declared_defined = if arguments_defined_as_asked() {
        total
    } else {
        Totality::Stated(false)
    };
    let evaluation = crate::provided_hooks::Evaluation::enter(hooks, hook, declared_defined);
    // The hooks' readers take an argument for a builtin value by its sort's name: a domain value
    // of `SortInt` for an integer, one of `SortBool` for a Boolean, one of `SortFloat` for a
    // Float, one of `SortMInt{Sort8{}}` for an 8-bit pattern, and `bitwidthMInt` takes 8 for any
    // term of that sort. That is the element the argument denotes only where the definition
    // gives its sort the builtin's kind, which the sort's hook states (kk:t405-hook-attribute D;
    // [ruling.kore] (1): the convention is keyed on the attribute, never on a name). A sort of
    // that name declared without the hook is a sort with domain values and no hook: its texts
    // (`true`, `07` and `7`, `01p8` and `1p8`) are its own, and a reader would take them for
    // values they are not, so that `07 ==Int 7` would hold of two terms the definition keeps
    // apart. A hook's description states its value only at arguments of the sorts it names
    // (kk:t405-hook-attribute [ruling.kore] (2)), so at such an argument it states nothing: the
    // application is not evaluated, and its outcome says why (`ArgumentSortUnhooked`, naming the
    // sort), so that it is deferred as an application without a description is, and not read as
    // arguments an evaluator failed to reduce. No symbolic identity of the hook applies either.
    // This one check stands for every reader and every namespace (`builtin_value_operands` says
    // which arguments each hook reads as builtin values).
    if let Some(facts) = facts
        && let Some(argument) = builtin_value_operands(hook, arguments)
            .find(|argument| misread_by_name(argument, facts))
    {
        return evaluation.exit(Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::ArgumentSortUnhooked {
                sort: crate::externalize::sort(&argument_sort(argument)).to_string(),
            },
        )));
    }
    // With a definition's declarations, every domain value the hook builds is recorded with the
    // kind it is built with, for the checks below.
    let built = facts.map(|_| BuiltDomainValues::record());
    // What a hook table's provider gave beyond the result: its outcome's class and an
    // undescribed outcome's alternatives (`crate::hook_table`).
    *provided = None;
    let result = evaluate_hook_with_context(
        hook,
        arguments,
        Some(result_sort),
        ResultCollection::declared(loaded.result_collection, loaded.sort_graph),
        loaded.sort_graph,
        facts,
        loaded.definition,
        loaded.execution,
        total,
        provided,
    )?;
    let result = match result {
        BuiltinResult::Value(value) => {
            // The builders spell a builtin value at its builtin sort's name (`\dv{SortBool{}}`),
            // which is that value at the application's declared sort only where the sort is that
            // name. Where the declared sort is another sort of the value's kind by its hook
            // (`SortB` hooked `BOOL.Bool`), the value is an element of it, its domain being the
            // hook's (kk:t405-hook-attribute D; kk:t207-hook-result-sort (1): the value of a
            // hooked symbol is an element of its declared result sort), and it is placed there.
            let (value, placed) =
                match facts.and_then(|facts| at_declared_domain(&value, result_sort, facts)) {
                    Some(at_sort) => (at_sort, Some(value)),
                    None => (value, None),
                };
            // A builtin hook declared at a sort whose hook gives its values another kind (a sort
            // hooked `FLOAT.Float` under another name, a token sort for a `STRING` result) builds
            // a domain value of another kind than the definition gives its sort: no value of the
            // application's sort.
            if let (Some(facts), Some(built)) = (facts, &built)
                && !built.of_their_sorts_kinds_but(facts, placed.as_ref())
            {
                return evaluation.exit(Ok(BuiltinResult::NotApplicable));
            }
            // The value is a value of the application's sort itself, or its injection when its
            // sort is a strict subsort of it, for every hook: KORE has no implicit subsorting, so
            // that injection is the one term of the result sort that denotes it. A value of any
            // other sort is no value of the application's sort. Without a definition's
            // declarations no sort is a strict subsort of another, so only a value of exactly the
            // result sort is kept.
            let Some(value) = hook_signature::member_of_result(value, Some(result_sort), facts)
            else {
                return evaluation.exit(Ok(BuiltinResult::NotApplicable));
            };
            BuiltinResult::Value(value)
        }
        result => result,
    };
    #[cfg(debug_assertions)]
    if let BuiltinResult::Value(value) = &result {
        debug_assert_value_of_sort(hook, value, result_sort);
    }
    // An evaluator's `\bottom` outside the arguments its hook's description covers is one model's
    // answer, beside every value of the result sort. A `total` declaration states that the
    // application has a value in every model, which excludes `\bottom`, and the text names
    // none: the application is left unevaluated with its value unknown on every route, with no
    // pick to take or mark. The declaration gives a value at arguments that have values, and
    // application is
    // pointwise, so it is defined only where every argument is (`arguments_defined`): a
    // provider's evaluator may answer `Undescribed` over an argument it reads as opaque, a
    // residual partial application among them.
    // The declaration is read only here, at the outcome it decides ([`Totality::read`]).
    if result == BuiltinResult::Bottom(Undefinedness::Undescribed) && declared_total() {
        return evaluation.exit(Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::Unspecified {
                detail: format!(
                    "{hook} outside the arguments its description covers, declared total: a \
                     value the definition does not determine"
                ),
                defined: arguments_defined(),
                defined_at_defined_arguments: true,
                at_a_silence: false,
                point: None,
            },
        )));
    }
    // The member `choice` gives of a collection of two or more items, and the order in which
    // `Set2List`, `keys_list` and `values` list two or more, are the open point
    // collection-member-order, where an execution leaves the application unevaluated
    // (`member_order`); every other evaluation leaves them as below.
    if mode == Some(EvaluationMode::Execution)
        && member_order_site(hook, arguments)
        && matches!(
            result,
            BuiltinResult::Value(_) | BuiltinResult::NotApplicable
        )
    {
        return evaluation.exit(Ok(member_order(hook)));
    }
    let outcome = composed_outcome(&result, provided.as_ref());
    // Every scoped site's hook is named in `chosen_value`, so its `\bottom` is never taken as
    // determined: it is `outside-domain`. A provided outcome carries its class itself.
    debug_assert!(
        result != BuiltinResult::Bottom(Undefinedness::Undescribed)
            || provided.is_some()
            || chosen_value(
                hook,
                arguments,
                HookOutcome::Bottom(Undefinedness::Undescribed),
                // The class does not depend on the declaration, which is not asked here.
                false
            )
            .is_some_and(|chosen| chosen.class == ChosenClass::OutsideDomain),
        "{hook}: an undescribed \\bottom that chosen_value does not classify"
    );
    // A provided outcome's class is the provider's statement ([`k_rust_hooks::Outcome`],
    // `HookOutcome::Served`); every other hook's is `chosen_value`'s reading of its evaluator's
    // outcome.
    // The declaration as this application's sites left it: asked once, if any asked it.
    let chosen =
        outcome.and_then(|outcome| chosen_value(hook, arguments, outcome, DECLARED_TOTAL.get()));
    if let Some(chosen) = chosen {
        // An execution leaves the member and the order of a collection of two or more items
        // unevaluated at the open point collection-member-order above, and answers the key `choice` gives of a range
        // map of two or more keys at the open point rangemap-choice-which-key, in its evaluator
        // (`rangemap::chosen_key`), which records the reading: none of them is marked.
        let answered_at_its_row = hook == "RANGEMAP.choice";
        debug_assert!(
            mode != Some(EvaluationMode::Execution)
                || answered_at_its_row
                || !matches!(chosen.class, ChosenClass::Order | ChosenClass::Item),
            "{hook}: an execution's collection member or order reached the marks"
        );
        // An outcome the definition leaves to the implementation (every class of `chosen_value`:
        // the order of `keys_list`, `values` and `Set2List` of two or more items, the item
        // `choice` gives, the result format of a Float operation over a binary32 and a binary64
        // operand, `minFloat` and `maxFloat` of
        // the two zeros, the names `substOne` gives, a Float rounding, a value outside a
        // described domain) is
        // computed only inside an execution, which runs a program and may take any outcome the
        // definition admits (the listing order and the item, collection-member-order, are
        // left unevaluated above instead, kk:t451-collection-member-order). Elsewhere a verdict that read it would hold only in k-rust's
        // choice, not in every model of the definition, so the application stays unevaluated
        // (`crate::evaluation`): defined where every model gives it a value and every argument
        // is defined, of unknown definedness otherwise (`ChosenValue::defined`). The outcome is
        // `Unsupported`, not
        // `NotApplicable`, so that a
        // simplifier records no normal-form certificate for it: its value claim would let
        // apartness tell it from a written list.
        // A class no registry row reads ([`ChosenClass::withheld_in_strict`]) is taken only by a
        // default-mode execution, as `open_point::chosen_or_picked` takes krust's pick only in a
        // default-mode scope: a strict execution, and an execution's work in no reading scope,
        // leave it unevaluated as `Proof` does, the detail naming the ruling. The value rests on
        // the scope's mode itself, so the mode is asked (`open_point::reads_in_default_mode`):
        // work done provisionally takes it only where the enclosing scope reads in default mode.
        let withheld_in_execution = mode == Some(EvaluationMode::Execution)
            && chosen.class.withheld_in_strict()
            && !crate::open_point::reads_in_default_mode();
        if (mode == Some(EvaluationMode::Proof) && chosen.withheld_in_proof)
            || withheld_in_execution
        {
            return evaluation.exit(Ok(BuiltinResult::Unsupported(
                UnsupportedHookReason::Unspecified {
                    detail: chosen_detail(&chosen),
                    // The class and the declaration give a value at defined arguments; an
                    // argument that denotes nothing makes the application denote nothing.
                    defined: chosen.defined && arguments_defined(),
                    defined_at_defined_arguments: chosen.defined,
                    at_a_silence: false,
                    point: None,
                },
            )));
        }
        // The outcome is taken: the paths that read it are one model's (`crate::path_facts`).
        // Only an `Execution` gets here; the context-free evaluation (no mode) is no run's.
        if mode.is_some() && !answered_at_its_row {
            crate::path_facts::note(crate::path_facts::PathFact::ChosenValue(chosen));
        }
    }
    // Under a `choice_sampling` seed that says so, the `\bottom` an evaluator gives outside the
    // inputs its hook's description covers is replaced by a value of the result sort, which is
    // as much a model's answer there (`undescribed_value`). It is replaced only where the outcome
    // is taken: a proof route withheld it above, and at a `total` symbol there is no pick. The
    // mark above is the one k-rust's own outcome notes; so a run whose definedness check of such
    // an application dropped its mark (a `suspend`ed evaluation, `crate::path_facts`) changes
    // under the seed without one.
    // A provided outcome offers its own alternatives, the argument ones as received.
    if result == BuiltinResult::Bottom(Undefinedness::Undescribed)
        && let Some(seed) = choice_sampling::seed()
        && let Some(value) = match provided.as_ref() {
            Some(provided) => {
                crate::hook_table::undescribed_alternative(seed, &provided.undescribed).cloned()
            }
            None => undescribed_value(hook, arguments),
        }
    {
        choice_sampling::taken(ChosenClass::OutsideDomain);
        if choice_sampling::defines(seed)
            && built
                .as_ref()
                .zip(facts)
                .is_none_or(|(built, facts)| built.of_their_sorts_kinds(facts))
            && let Some(value) = hook_signature::member_of_result(value, Some(result_sort), facts)
        {
            // The value is another model's, not the outcome the provider gave.
            *provided = None;
            return evaluation.exit(Ok(BuiltinResult::Value(value)));
        }
    }
    evaluation.exit(Ok(result))
}

/// The outcome [`chosen_value`] reads of `result`, the composition's result of an application:
/// [`Served`](HookOutcome::Served) with the class the outcome carries where a hook table served it
/// and `result` is its outcome's value or `\bottom` (`provided`, [`evaluate_composed`]), the
/// value or `\bottom` itself otherwise; `None` for any other result.
fn composed_outcome<'a>(
    result: &'a BuiltinResult,
    provided: Option<&crate::hook_table::Provided>,
) -> Option<HookOutcome<'a>> {
    match (result, provided) {
        (BuiltinResult::Value(_) | BuiltinResult::Bottom(_), Some(provided)) => {
            Some(HookOutcome::Served(provided.class))
        }
        (BuiltinResult::Value(value), None) => Some(HookOutcome::Value(value)),
        (BuiltinResult::Bottom(undefinedness), None) => Some(HookOutcome::Bottom(*undefinedness)),
        _ => None,
    }
}

/// A value of `hook`'s result sort that some model gives the application to `arguments`, where
/// the evaluator's `\bottom` is one model's answer outside the inputs the description covers
/// (`Undefinedness::Undescribed`), for the test-only chooser (`crate::choice_sampling`). The
/// description says nothing there, so every value of the sort is a model's; the one built is
/// the simplest the arguments give: `""` for `decodeBytes`'s `String`. (`String2Token` of a
/// text naming no element of its sort gives no such `\bottom`: it is the open point
/// string-to-token-no-element. Nor do `String2Int`, `String2Base` and `Base2String`: off their
/// stated domains they have no value in every model, kk:t466-string-int-conversions-off-syntax
/// and kk:t173-string2base-sign, so no model offers one.) `None` for every hook a hook table
/// serves, whose undescribed outcome states its own alternatives
/// ([`k_rust_hooks::Undefinedness::Undescribed`], `crate::hook_table::Provided`), which the
/// composition samples instead (the default table's BN128 sum and product offer their first
/// argument, the pairing `false`).
fn undescribed_value(hook: &str, _arguments: &[Term]) -> Option<Term> {
    match hook {
        "BYTES.decodeBytes" => Some(Term::string(String::new())),
        _ => None,
    }
}

/// Whether the operation `hook` names, at `arity` arguments, is defined only at arguments that
/// are builtin values at `position` (from 0), by the operation's own description, whatever sort
/// the symbol carrying the hook declares there: every argument of an `INT` operation is an
/// integer and every argument of a `BOOL` operation a Boolean (domains.md), and `KEQUAL.ite`'s
/// condition is a Boolean. An element no builtin domain holds is then no argument of the
/// operation, which gives it no value there. Narrower than [`reads_builtin_values`], which defers
/// name-misreads and so may take in an operand the operation reads as any term: here a hook
/// outside this list is never said to give no value, nor is a name the dispatch does not
/// evaluate at `arity` builtin values (an operation it does not know, or knows at another
/// arity), which has no description at that arity to be silent by.
#[must_use]
pub fn defined_only_at_builtin_values(hook: &str, arity: usize, position: usize) -> bool {
    let arguments: Vec<Term> = match HookName::parse(hook).map(HookName::kind) {
        Some(HookNamespace::Int) => (0..arity).map(|_| Term::int(BigInt::from(1))).collect(),
        Some(HookNamespace::Bool) => (0..arity).map(|_| Term::bool(true)).collect(),
        _ if hook == "KEQUAL.ite" && position == 0 && arity == 3 => vec![
            Term::bool(true),
            Term::int(BigInt::from(1)),
            Term::int(BigInt::from(2)),
        ],
        _ => return false,
    };
    position < arity
        && matches!(
            std::panic::catch_unwind(|| evaluate_hook(hook, &arguments)),
            Ok(Ok(Ok(BuiltinResult::Value(_) | BuiltinResult::Bottom(_))))
        )
}

/// Whether `hook` reads its arguments as builtin values, which its evaluator recognises by their
/// sorts' names. The `KEQUAL`, collection and `SUBSTITUTION` hooks compare, store and rebuild
/// their arguments as terms, whatever they denote, and `STRING.token2string` reads any domain
/// value's text as a token's; every other hook, one of a namespace added later included, is
/// taken to read builtin values, so that a new reader cannot skip the check in
/// [`evaluate_composed`].
fn reads_builtin_values(hook: &str) -> bool {
    hook != "STRING.token2string"
        && !matches!(
            HookName::parse(hook).map(HookName::kind),
            Some(
                HookNamespace::KEqual
                    | HookNamespace::List
                    | HookNamespace::Map
                    | HookNamespace::Set
                    | HookNamespace::RangeMap
                    | HookNamespace::Substitution
            )
        )
}

/// The arguments of an application of `hook` that its evaluator reads as builtin values, by their
/// sorts' names: every argument of a hook that reads builtin values ([`reads_builtin_values`]);
/// of the others, the Boolean condition of `KEQUAL.ite`, the integer index, length or bounds
/// of `LIST.get`, `LIST.make`, `LIST.range`, `LIST.update` and `LIST.updateAll`, and the
/// machine-integer index of `LIST.getMInt` and `LIST.updateMInt`. Their other
/// arguments are compared, stored or rebuilt as terms, whatever they denote.
fn builtin_value_operands<'a>(
    hook: &str,
    arguments: &'a [Term],
) -> impl Iterator<Item = &'a Term> + 'a {
    let every = reads_builtin_values(hook);
    let read: &'static [usize] = match hook {
        "KEQUAL.ite" | "LIST.make" => &[0],
        "LIST.get" | "LIST.update" | "LIST.updateAll" | "LIST.getMInt" | "LIST.updateMInt" => &[1],
        "LIST.range" => &[1, 2],
        _ => &[],
    };
    arguments
        .iter()
        .enumerate()
        .filter(move |(position, _)| every || read.contains(position))
        .map(|(_, argument)| argument)
}

/// Whether the hooks' readers would take `argument` for a builtin value its sort does not hold:
/// its sort's name gives it a builtin kind ([`DomainKind::named`]), and `facts` give the sort
/// another kind, or none. A sort's kind is its hook's (kk:t405-hook-attribute D), so a sort
/// named `SortInt`, `SortBool`, `SortString` or `SortBytes` declared without that hook is one
/// no reader reads, whether or not its texts would name one element under the builtin's reading.
fn misread_by_name(argument: &Term, facts: &dyn DeclarationFacts<Sort = Sort>) -> bool {
    let sort = argument_sort(argument);
    DomainKind::named(&*sort).is_some_and(|named| facts.domain_kind(&sort) != Some(named))
}

/// `value`, a domain value a hook's builder spelled at its builtin sort's name, as the same
/// value at `result_sort`, the application's declared sort, where that is another sort the
/// definition gives the value's kind by its hook ([`DeclarationFacts::domain_kind`]): the one
/// value of that kind, an element of the declared sort (kk:t405-hook-attribute D). `None` where
/// `value` is no such domain value, or already of `result_sort`.
///
/// This is the rule for which sort a hook's builtin result is written in, an Int's included.
/// A hooked symbol denotes a function into its declared result sort, so its value is an element
/// of that sort and is written there. Where the declared sort is hooked with the builtin's
/// domain under another name (`INT.add : (SortN, SortN) -> SortN`, `SortN` hooked `INT.Int`),
/// the integer the evaluator computed is an element of `SortN`, the sort's elements being its
/// hook's, and `\dv{SortN{}}("5")` is the one term that writes it; `\dv{SortInt{}}("5")` would
/// be a term of another sort, which no application of the symbol can be equal to. Where the
/// declared sort is the builtin's own name the value stays as built. Where the declared sort
/// has another kind or none (`KItem`, a sort without domain values, a `SortInt` the definition
/// declares without `INT.Int`), the declared sort does not say which sort of the builtin's kind
/// writes the value, and it is not placed: it stands as built only where that is a term of the
/// definition, of the kind the definition gives its sort, and a member of the declared sort (its
/// injection into a supersort). Anywhere else the builtin's value is outside the declared result
/// sort and the application has no value there; the result-sort checks after the placement
/// decide it (`of_their_sorts_kinds_but`, `member_of_result`).
///
/// The value's kind is its sort's hook's where `facts` give that sort a builtin domain: a value
/// a hook passes through from an argument (`KEQUAL.ite`'s branch) keeps its argument's sort,
/// which may be a sort hooked with the builtin's domain under another name, and its element is
/// the one that sort's hook gives it. So `\dv{SortN{}}("3")`, `SortN` hooked `INT.Int`, is the
/// integer 3, and at a declared `SortM`, a second sort hooked `INT.Int`, it is
/// `\dv{SortM{}}("3")`. Elsewhere the kind is the one the builders' spelling at a builtin's name
/// means ([`DomainKind::named`]), whatever the definition declares at that name. A token's text
/// (a sort of no builtin domain) denotes an element of its own sort only, so it is never placed.
///
/// The placed value writes the same code points as the built one, stored in the encoding of
/// the declared sort's name ([`payload_encoding`]), as a load stores a literal of that sort: a
/// `Bytes` value at `SortBytes` holds one byte per code point, and at a sort of another name
/// hooked `BYTES.Bytes` the UTF-8 of those code points. Each sort so has one payload per value,
/// and the placed value is the term its literal loads as. Every other kind's payload is UTF-8
/// at every name, so it is unchanged.
fn at_declared_domain(
    value: &Term,
    result_sort: &Sort,
    facts: &dyn DeclarationFacts<Sort = Sort>,
) -> Option<Term> {
    let TermKind::DomainValue { sort, value: text } = value.kind() else {
        return None;
    };
    if sort == result_sort {
        return None;
    }
    let kind = facts
        .domain_kind(sort)
        .filter(|kind| is_builtin_domain(*kind))
        .or_else(|| DomainKind::named(sort))?;
    if facts.domain_kind(result_sort) != Some(kind) {
        return None;
    }
    let (built, declared) = (payload_encoding(sort), payload_encoding(result_sort));
    let text = if built == declared {
        text.clone()
    } else {
        declared.store(&built.code_points(text))?
    };
    Some(Term::domain_value_of_canonical(kind, *result_sort, text))
}

/// Whether `kind` is a builtin domain's, whose elements its hook states whatever the sort's
/// name (kk:t405-hook-attribute D), and not a token sort's, whose texts are its own.
fn is_builtin_domain(kind: DomainKind) -> bool {
    match kind {
        DomainKind::Int
        | DomainKind::MInt(_)
        | DomainKind::Bool
        | DomainKind::String
        | DomainKind::Bytes
        | DomainKind::Float => true,
        DomainKind::Token | DomainKind::UnknownHook => false,
    }
}

/// The encoding a domain value of `sort` stores its code points in, chosen by the sort's name as
/// every KORE reader and writer chooses it (`kore::string::LiteralEncoding::of_domain_value`):
/// one byte per code point at `SortBytes`, their UTF-8 at every other name, a sort hooked
/// `BYTES.Bytes` under another name included.
pub(crate) fn payload_encoding(sort: &Sort) -> k_rust_kore::kore::string::LiteralEncoding {
    use k_rust_kore::kore::string::LiteralEncoding;
    if sort.is_builtin(BuiltinSort::Bytes) {
        LiteralEncoding::Bytes
    } else {
        LiteralEncoding::Utf8
    }
}

/// The sort of `term`, borrowed where the term holds it.
fn argument_sort(term: &Term) -> std::borrow::Cow<'_, Sort> {
    use std::borrow::Cow;
    match term.kind() {
        TermKind::DomainValue { sort, .. } | TermKind::Variable(Variable { sort, .. }) => {
            Cow::Borrowed(sort)
        }
        TermKind::Injection { target, .. } => Cow::Borrowed(target),
        TermKind::Application { symbol, .. } if symbol.sort_variables.is_empty() => {
            Cow::Borrowed(&symbol.result_sort)
        }
        _ => Cow::Owned(term.sort()),
    }
}

/// Evaluation does not change the sort of the term it evaluates: the value of an application
/// of `f : ... -> S` is a value of exactly `S` (KORE has no implicit subsorting), and a
/// collection value holds elements of exactly its collection's element sorts. With a definition,
/// the evaluation entry checks the sort itself in every build, and the domain values the hook
/// built against the kinds the definition gives their sorts (`term::domain`).
#[cfg(debug_assertions)]
fn debug_assert_value_of_sort(hook: &str, value: &Term, result_sort: &Sort) {
    debug_assert_eq!(
        &value.sort(),
        result_sort,
        "{hook} evaluated to a value of another sort than its application: {value:?}"
    );
    match value.kind() {
        // The items' summaries keep their sorts when they all agree, so a list is checked
        // without reading the items the hook did not touch.
        TermKind::List {
            definition,
            heads,
            rest,
        } => {
            let sort = &definition.element_sort;
            debug_assert!(
                heads.summary().extra.all_of_sorts(sort, sort)
                    && rest
                        .as_ref()
                        .is_none_or(|(_, tails)| tails.summary().extra.all_of_sorts(sort, sort)),
                "{hook} evaluated to a list holding an element of another sort than its \
                 collection's: {value:?}"
            );
        }
        // The elements' summary keeps their sorts when they all agree, so a set is checked
        // without reading the elements the hook did not touch.
        TermKind::Set {
            definition,
            elements,
            ..
        } => {
            debug_assert!(
                elements
                    .summary()
                    .extra
                    .all_of_sorts(&definition.element_sort, &definition.element_sort),
                "{hook} evaluated to a set holding an element of another sort than its \
                 collection's: {value:?}"
            );
        }
        // The entries' summary keeps their sorts when they all agree, so a map is checked
        // without reading the entries the hook did not touch.
        TermKind::Map {
            definition,
            entries,
            ..
        } => {
            debug_assert!(
                entries
                    .summary()
                    .extra
                    .all_of_sorts(&definition.key_sort, &definition.value_sort),
                "{hook} evaluated to a map holding a key or value of another sort than its \
                 collection's: {value:?}"
            );
        }
        _ => {}
    }
}

pub use k_rust_domain::{
    FloatTextRefusal, MAX_FLOAT_CANONICAL_BITS, MAX_INT_RESULT_BITS, canonical_float_text,
    float_canonical_bits_estimate, is_float_syntax,
};

/// Evaluate `hook` on `arguments` without an applied symbol, so without a declared result sort:
/// a collection hook that transforms a collection argument builds its result in that argument's
/// collection, and one that introduces a collection (`LIST.unit`, `MAP.keys`, ...) declines.
///
/// It consults the default table (`crate::hook_table::context_free`) without the composition
/// (`evaluate_composed`), so it records what it reads of a provided hook itself, by the same rule
/// (`crate::provided_hooks`).
pub fn evaluate_hook(
    hook: &str,
    arguments: &[Term],
) -> Stoppable<Result<BuiltinResult, BuiltinError>> {
    let evaluation =
        crate::provided_hooks::Evaluation::enter(crate::hook_table::context_free(), hook, false);
    let result = evaluate_hook_with_context(
        hook,
        arguments,
        None,
        ResultCollection::undeclared(None),
        None,
        None,
        None,
        None,
        false,
        &mut None,
    );
    evaluation.exit(result).layered()
}

/// Evaluate `hook` on `arguments` as an application whose declared result sort's collection is
/// `result` (`None`: its result sort is no collection sort).
#[cfg(test)]
pub(crate) fn evaluate_hook_into(
    hook: &str,
    arguments: &[Term],
    result: Option<&crate::term::CollectionMetadata>,
) -> Stoppable<Result<BuiltinResult, BuiltinError>> {
    evaluate_hook_with_context(
        hook,
        arguments,
        None,
        ResultCollection::declared(result, None),
        None,
        None,
        None,
        None,
        false,
        &mut None,
    )
    .layered()
}

/// `total`: the application's symbol is declared `total`, which decides the outcome of a hook
/// whose value at some arguments depends on the declaration (`STRING.string2token`), and whether
/// an application to which the hook's description gives no value is defined all the same
/// (`MINT.round`, `BYTES.lengthMInt` and `MINT.MInt2bytes` where no sentence names the value
/// the declaration states). An evaluation without an
/// applied symbol has no declaration, so it is not `total`.
///
/// `facts`: the declarations of the definition the application belongs to, which the `STRING`
/// evaluator reads; `definition`: the loaded definition, which the `IO` and `SUBSTITUTION`
/// evaluators read, and whose hook table serves the names its providers give, `KRYPTO`, `HASH`
/// and `SECP256K1` by default (without one, the default table with every constructor
/// requirement unidentified, `crate::hook_table::context_free`). A loaded definition is always
/// its own facts.
///
/// `provided`: set when the definition's hook table served the application, to what its
/// provider's outcome gives the composition beyond the result (`crate::hook_table::Provided`).
#[allow(clippy::too_many_arguments)]
fn evaluate_hook_with_context(
    hook: &str,
    arguments: &[Term],
    result_sort: Option<&Sort>,
    result_collection: ResultCollection<'_>,
    sort_graph: Option<&SortGraph>,
    facts: Option<&dyn DeclarationFacts<Sort = Sort>>,
    definition: Option<&BackendDefinition>,
    execution: Option<&mut ExecutionEvaluationContext>,
    total: impl Into<Totality>,
    provided: &mut Option<crate::hook_table::Provided>,
) -> HookResult<BuiltinResult> {
    let total = total.into();
    let _application = Application::enter(total, arguments);
    crate::stop::check()?;
    // A name the hook table serves is its provider's, before any namespace of the dispatch.
    let hooks = match definition {
        Some(definition) => definition.hook_host(),
        None => crate::hook_table::context_free(),
    };
    if let Some(result) = crate::hook_table::evaluate(hooks, hook, arguments, provided) {
        return result;
    }
    match hook {
        "INT.ediv" => return int_partial_binary(hook, arguments, euclidean_division),
        "INT.emod" => return int_partial_binary(hook, arguments, euclidean_modulus),
        "INT.tdiv" => return int_partial_binary(hook, arguments, truncating_division),
        "INT.tmod" => return int_partial_binary(hook, arguments, truncating_modulus),
        "INT.pow" => return int_pow(arguments),
        "INT.powmod" => return int_powmod(arguments),
        "INT.log2" => return int_log2(arguments),
        "INT.shl" => return int_shift(hook, arguments, false),
        "INT.shr" => return int_shift(hook, arguments, true),
        "INT.bitRange" => return int_bit_range(arguments),
        "INT.signExtendBitRange" => return int_sign_extend_bit_range(arguments),
        _ => {}
    }
    let result = match hook {
        "BOOL.or" => bool_or(arguments),
        "BOOL.orElse" => bool_or(arguments),
        "BOOL.and" => bool_and(arguments),
        "BOOL.andThen" => bool_and(arguments),
        "BOOL.xor" => bool_binary(hook, arguments, |left, right| left != right),
        "BOOL.eq" => bool_binary(hook, arguments, |left, right| left == right),
        "BOOL.ne" => bool_binary(hook, arguments, |left, right| left != right),
        "BOOL.not" => bool_not(arguments),
        "BOOL.implies" => bool_implies(arguments),
        "INT.gt" => int_compare(hook, arguments, Ordering::is_gt),
        "INT.ge" => int_compare(hook, arguments, Ordering::is_ge),
        "INT.eq" => int_compare(hook, arguments, Ordering::is_eq),
        "INT.le" => int_compare(hook, arguments, Ordering::is_le),
        "INT.lt" => int_compare(hook, arguments, Ordering::is_lt),
        "INT.ne" => int_compare(hook, arguments, Ordering::is_ne),
        "INT.add" => int_binary(hook, arguments, i64::checked_add, |left, right| {
            left + right
        }),
        "INT.sub" => int_binary(hook, arguments, i64::checked_sub, |left, right| {
            left - right
        }),
        "INT.mul" => int_binary(hook, arguments, i64::checked_mul, |left, right| {
            left * right
        }),
        "INT.abs" => int_abs(arguments),
        "INT.min" => int_binary(
            hook,
            arguments,
            |left, right| Some(left.min(right)),
            std::cmp::min,
        ),
        "INT.max" => int_binary(
            hook,
            arguments,
            |left, right| Some(left.max(right)),
            std::cmp::max,
        ),
        "INT.and" => int_binary(
            hook,
            arguments,
            |left, right| Some(left & right),
            |left, right| left & right,
        ),
        "INT.or" => int_binary(
            hook,
            arguments,
            |left, right| Some(left | right),
            |left, right| left | right,
        ),
        "INT.xor" => int_binary(
            hook,
            arguments,
            |left, right| Some(left ^ right),
            |left, right| left ^ right,
        ),
        "INT.not" => int_unary(hook, arguments, |value| !value),
        "KEQUAL.ite" => kequal_ite(arguments),
        "KEQUAL.eq" => kequal(arguments, false, sort_graph),
        "KEQUAL.ne" => kequal(arguments, true, sort_graph),
        "IO.logString" => return io_log_string(arguments),
        "IO.getc" => {
            return io_getc(arguments, result_sort, definition, execution);
        }
        "IO.read" => {
            return io_read(arguments, result_sort, execution);
        }
        "IO.putc" => {
            return io_putc(arguments, result_sort, definition, execution);
        }
        "IO.write" => {
            return io_write(arguments, result_sort, definition, execution);
        }
        "FFI.free" => return ffi_free(arguments, result_sort, facts),
        _ => {
            return match HookName::parse(hook).map(HookName::kind) {
                Some(HookNamespace::List) => {
                    list::evaluate(hook, arguments, sort_graph, result_collection, result_sort)
                }
                Some(HookNamespace::Map) => {
                    map::evaluate(hook, arguments, sort_graph, result_collection)
                }
                Some(HookNamespace::Set) => {
                    set::evaluate(hook, arguments, sort_graph, result_collection)
                }
                Some(HookNamespace::Bytes) => bytes::evaluate(hook, arguments, result_sort, total),
                Some(HookNamespace::Float) => float::evaluate(hook, arguments),
                Some(HookNamespace::MInt) => mint::evaluate(hook, arguments, result_sort, total),
                Some(HookNamespace::String) => {
                    string::evaluate(hook, arguments, string::Declaration { result_sort, facts })
                }
                Some(HookNamespace::Substitution) => {
                    substitution::evaluate(hook, arguments, definition)
                }
                Some(HookNamespace::RangeMap) => rangemap::evaluate(
                    hook,
                    arguments,
                    sort_graph,
                    definition
                        .zip(result_sort)
                        .and_then(|(definition, sort)| definition.range_map_symbols(sort)),
                    result_collection,
                ),
                Some(HookNamespace::Json) => json::evaluate(hook, arguments, definition),
                _ => Ok(BuiltinResult::Unsupported(
                    UnsupportedHookReason::NotImplemented,
                )),
            };
        }
    }?;
    Ok(result.into())
}

/// `FFI.free` at a declared result sort that cannot hold its value. K's text states `#free`'s
/// value, `.K`, at every argument (kk:t778-ffi-hooks-ffitype (2)), an element of `K`. A sort
/// holds it only where it is `SortK{}` or a sort above it (kk:t405-hook-attribute [ruling.kore]
/// (2) names `SortK{}` K's sort); at any other declared result sort (`(N) : N`, `N` hooked
/// `INT.Int`) the library's value lies outside the sort, and the application's value, an element
/// of that sort or none (kk:t207-hook-result-sort (1)), is the open point hook-at-declared-sort
/// at (7): under `hook-carries` the operation's graph at the declared sorts holds no pair there,
/// so the application has no value (the registry row's scope note at (7)); `dedup` is
/// `hook-carries`' at (7); under `rest` the interpretation gives it an element of the sort or
/// none, which krust leaves unevaluated. Where the sort can hold `.K` the hook is not
/// evaluated, as before: krust builds no `.K` here.
fn ffi_free(
    arguments: &[Term],
    result_sort: Option<&Sort>,
    facts: Option<&dyn DeclarationFacts<Sort = Sort>>,
) -> HookResult<BuiltinResult> {
    // Without a declared result sort (the context-free dispatch) nothing is known of the sort,
    // and the hook stays one the dispatch does not evaluate (`evaluated::NOT_EVALUATED`): only
    // a declaration's result sort decides the site.
    let k = Sort::simple("SortK");
    let holds_k = result_sort
        .is_none_or(|sort| *sort == k || facts.is_some_and(|facts| facts.check_subsort(&k, sort)));
    if holds_k {
        return Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::NotImplemented,
        ));
    }
    expect_arity("FFI.free", arguments, 1)?;
    let point = crate::open_point::OpenPoint::HOOK_AT_DECLARED_SORT;
    let reading = crate::open_point::chosen_reading(point, false);
    at_open_point(point, &[reading], &arguments[0], || match reading? {
        crate::open_point::HOOK_CARRIES | crate::open_point::DEDUP => {
            Some(Stated::Answer(BuiltinResult::Bottom(Undefinedness::Stated)))
        }
        _ => None,
    })
}

fn execution_context(
    execution: Option<&mut ExecutionEvaluationContext>,
) -> Result<&mut ExecutionEvaluationContext, BuiltinResult> {
    execution.ok_or(BuiltinResult::Unsupported(
        UnsupportedHookReason::NotImplemented,
    ))
}

fn io_getc(
    arguments: &[Term],
    result_sort: Option<&Sort>,
    definition: Option<&BackendDefinition>,
    execution: Option<&mut ExecutionEvaluationContext>,
) -> HookResult<BuiltinResult> {
    let Ok(execution) = execution_context(execution) else {
        return Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::NotImplemented,
        ));
    };
    expect_arity("IO.getc", arguments, 1)?;
    let Some(descriptor) = read_int(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    if descriptor != BigInt::ZERO {
        return Ok(unsupported_console_descriptor("IO.getc", &descriptor, 0));
    }
    let Some(result_sort) = result_sort else {
        return Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::NotImplemented,
        ));
    };
    let Some(byte) = execution.read(1).first().copied() else {
        let Some(definition) = definition else {
            return Ok(BuiltinResult::Unsupported(
                UnsupportedHookReason::NotImplemented,
            ));
        };
        const EOF_SYMBOL: &str = "Lbl'Hash'EOF";
        let Some(symbol) = definition.symbols().get(EOF_SYMBOL) else {
            return Ok(BuiltinResult::Unsupported(
                UnsupportedHookReason::ArgumentOutOfRange {
                    detail: format!("IO.getc result symbol {EOF_SYMBOL} is absent"),
                },
            ));
        };
        let value = Term::application(symbol.clone(), Vec::new(), Vec::new());
        return Ok(BuiltinResult::Value(inject_result(value, result_sort)));
    };
    Ok(BuiltinResult::Value(inject_result(
        int_term(BigInt::from(byte)),
        result_sort,
    )))
}

fn io_read(
    arguments: &[Term],
    result_sort: Option<&Sort>,
    execution: Option<&mut ExecutionEvaluationContext>,
) -> HookResult<BuiltinResult> {
    let Ok(execution) = execution_context(execution) else {
        return Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::NotImplemented,
        ));
    };
    expect_arity("IO.read", arguments, 2)?;
    let (Some(descriptor), Some(maximum)) = (read_int(&arguments[0]), read_int(&arguments[1]))
    else {
        return Ok(BuiltinResult::NotApplicable);
    };
    if descriptor != BigInt::ZERO {
        return Ok(unsupported_console_descriptor("IO.read", &descriptor, 0));
    }
    let Some(maximum) = maximum.to_usize() else {
        return Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::ArgumentOutOfRange {
                detail: format!("IO.read length {maximum} is not representable as usize"),
            },
        ));
    };
    let Some(result_sort) = result_sort else {
        return Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::NotImplemented,
        ));
    };
    // Each byte read is one character, the code point of its value, as for `IO.getc`. How many
    // of the characters that remain a read returns is the file's, as the characters are: the
    // read touches only the environment, and the console contract gives every one that remains,
    // up to `maximum` (`docs/compatibility.md`, "Strings and their literals").
    let bytes = execution.read(maximum);
    Ok(BuiltinResult::Value(inject_result(
        Term::string(console_text(bytes)),
        result_sort,
    )))
}

fn io_putc(
    arguments: &[Term],
    result_sort: Option<&Sort>,
    definition: Option<&BackendDefinition>,
    execution: Option<&mut ExecutionEvaluationContext>,
) -> HookResult<BuiltinResult> {
    let Ok(execution) = execution_context(execution) else {
        return Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::NotImplemented,
        ));
    };
    expect_arity("IO.putc", arguments, 2)?;
    let (Some(descriptor), Some(value)) = (read_int(&arguments[0]), read_int(&arguments[1])) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let Some(descriptor) = output_descriptor(&descriptor) else {
        return Ok(unsupported_console_descriptor("IO.putc", &descriptor, 1));
    };
    let Some(value) = value.to_u8() else {
        return Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::ArgumentOutOfRange {
                detail: format!("IO.putc value {value} is outside the byte range 0..=255"),
            },
        ));
    };
    let unit = io_k_unit("IO.putc", result_sort, definition);
    if !matches!(unit, BuiltinResult::Value(_)) {
        return Ok(unit);
    }
    execution.append("IO.putc", descriptor, Arc::<[u8]>::from([value]));
    Ok(unit)
}

fn io_write(
    arguments: &[Term],
    result_sort: Option<&Sort>,
    definition: Option<&BackendDefinition>,
    execution: Option<&mut ExecutionEvaluationContext>,
) -> HookResult<BuiltinResult> {
    let Ok(execution) = execution_context(execution) else {
        return Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::NotImplemented,
        ));
    };
    expect_arity("IO.write", arguments, 2)?;
    let Some(descriptor) = read_int(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    let Some(descriptor) = output_descriptor(&descriptor) else {
        return Ok(unsupported_console_descriptor("IO.write", &descriptor, 1));
    };
    let TermKind::DomainValue { sort, value } = arguments[1].kind() else {
        return Ok(BuiltinResult::NotApplicable);
    };
    // A sort hooked `STRING.String` is the Strings whatever its name (kk:t405-hook-attribute D).
    if !reads_as_builtin(sort, BuiltinSort::String, DomainKind::String) {
        return Ok(BuiltinResult::NotApplicable);
    }
    // Each character is written as one byte, its code point, as `IO.putc` writes one; a code
    // point above 255 has no byte.
    let Some(bytes) = value.as_utf8().ok().and_then(console_bytes) else {
        return Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::ArgumentOutOfRange {
                detail: "IO.write of a code point above 255, which is no byte".into(),
            },
        ));
    };
    let unit = io_k_unit("IO.write", result_sort, definition);
    if !matches!(unit, BuiltinResult::Value(_)) {
        return Ok(unit);
    }
    execution.append("IO.write", descriptor, Arc::<[u8]>::from(bytes));
    Ok(unit)
}

/// The `String` of console bytes: K's console hooks are POSIX operations on characters, and
/// `IO.getc` and `IO.putc` read and write one character as one byte, its code point; `IO.read`
/// and `IO.write` read and write a string of such characters, so each byte is the code point of
/// its value and back. (`domains.md` supports exactly the code points up to 255 in strings.)
pub(crate) fn console_text(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| char::from(*byte)).collect()
}

/// The console bytes of `text` (see [`console_text`]), `None` when a code point is above 255.
fn console_bytes(text: &str) -> Option<Vec<u8>> {
    text.chars()
        .map(|character| u8::try_from(u32::from(character)).ok())
        .collect()
}

fn io_k_unit(
    hook: &'static str,
    result_sort: Option<&Sort>,
    definition: Option<&BackendDefinition>,
) -> BuiltinResult {
    let (Some(result_sort), Some(definition)) = (result_sort, definition) else {
        return BuiltinResult::Unsupported(UnsupportedHookReason::NotImplemented);
    };
    let Some(dotk) = definition.symbols().get(WellKnownSymbol::DotK.as_str()) else {
        return BuiltinResult::Unsupported(UnsupportedHookReason::ArgumentOutOfRange {
            detail: format!(
                "{hook} result symbol {} is absent",
                WellKnownSymbol::DotK.as_str()
            ),
        });
    };
    if !dotk.sort_variables.is_empty() || !dotk.argument_sorts.is_empty() {
        return BuiltinResult::Unsupported(UnsupportedHookReason::ArgumentOutOfRange {
            detail: format!(
                "{hook} result symbol {} is not nullary",
                WellKnownSymbol::DotK.as_str()
            ),
        });
    }
    let mut dotk = dotk.as_ref().clone();
    dotk.result_sort = *result_sort;
    BuiltinResult::Value(Term::application(Arc::new(dotk), Vec::new(), Vec::new()))
}

fn output_descriptor(descriptor: &BigInt) -> Option<i32> {
    match descriptor.to_i32() {
        Some(descriptor @ (1 | 2)) => Some(descriptor),
        _ => None,
    }
}

fn unsupported_console_descriptor(
    hook: &'static str,
    descriptor: &BigInt,
    expected: i32,
) -> BuiltinResult {
    let direction = if expected == 0 { "input" } else { "output" };
    BuiltinResult::Unsupported(UnsupportedHookReason::ArgumentOutOfRange {
        detail: format!(
            "{hook} descriptor {descriptor} is not a supported console {direction} descriptor"
        ),
    })
}

fn inject_result(value: Term, result_sort: &Sort) -> Term {
    let source = value.sort();
    if &source == result_sort {
        value
    } else {
        Term::injection(source, *result_sort, value)
    }
}

fn io_log_string(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("IO.logString", arguments, 1)?;
    let TermKind::DomainValue { sort, value } = arguments[0].kind() else {
        return Ok(BuiltinResult::NotApplicable);
    };
    // A sort hooked `STRING.String` is the Strings whatever its name (kk:t405-hook-attribute D).
    if !reads_as_builtin(sort, BuiltinSort::String, DomainKind::String) {
        return Ok(BuiltinResult::NotApplicable);
    }
    let Ok(value) = value.as_utf8() else {
        return Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::ArgumentOutOfRange {
                detail: "IO.logString argument is not valid UTF-8".into(),
            },
        ));
    };
    Ok(BuiltinResult::Effect(BuiltinEffect::UserLog(
        value.to_owned(),
    )))
}

fn bool_or(arguments: &[Term]) -> HookResult<Option<Term>> {
    expect_arity("BOOL.or", arguments, 2)?;
    let [left, right] = arguments else {
        unreachable!()
    };
    Ok(match (read_bool(left), read_bool(right)) {
        (Some(true), _) | (_, Some(true)) => Some(bool_term(true)),
        (Some(false), Some(false)) => Some(bool_term(false)),
        _ => None,
    })
}

fn bool_and(arguments: &[Term]) -> HookResult<Option<Term>> {
    expect_arity("BOOL.and", arguments, 2)?;
    let [left, right] = arguments else {
        unreachable!()
    };
    Ok(match (read_bool(left), read_bool(right)) {
        (Some(false), _) | (_, Some(false)) => Some(bool_term(false)),
        (Some(true), Some(true)) => Some(bool_term(true)),
        _ => None,
    })
}

fn bool_binary(
    hook: &str,
    arguments: &[Term],
    operation: impl FnOnce(bool, bool) -> bool,
) -> HookResult<Option<Term>> {
    expect_arity(hook, arguments, 2)?;
    let [left, right] = arguments else {
        unreachable!()
    };
    Ok(read_bool(left)
        .zip(read_bool(right))
        .map(|(left, right)| bool_term(operation(left, right))))
}

fn bool_not(arguments: &[Term]) -> HookResult<Option<Term>> {
    expect_arity("BOOL.not", arguments, 1)?;
    Ok(read_bool(&arguments[0]).map(|value| bool_term(!value)))
}

fn bool_implies(arguments: &[Term]) -> HookResult<Option<Term>> {
    expect_arity("BOOL.implies", arguments, 2)?;
    let [left, right] = arguments else {
        unreachable!()
    };
    Ok(match (read_bool(left), read_bool(right)) {
        (Some(false), _) => Some(bool_term(true)),
        (Some(true), Some(right)) => Some(bool_term(right)),
        _ => None,
    })
}

/// Whether the order of the two integer arguments satisfies `holds`. Two operands that fit an
/// `i64` are compared as machine integers, which order as the integers they are.
fn int_compare(
    hook: &str,
    arguments: &[Term],
    holds: impl FnOnce(Ordering) -> bool,
) -> HookResult<Option<Term>> {
    expect_arity(hook, arguments, 2)?;
    if let Some((left, right)) = read_small_int(&arguments[0]).zip(read_small_int(&arguments[1])) {
        return Ok(Some(bool_term(holds(left.cmp(&right)))));
    }
    if let Some((left, right)) = read_int(&arguments[0]).zip(read_int(&arguments[1])) {
        return Ok(Some(bool_term(holds(left.cmp(&right)))));
    }
    // A term compared with itself: every integer is equal to itself, so each comparison's value
    // is the one it has at `Ordering::Equal` (`<=Int`, `>=Int`, `==Int` hold, `<Int`, `>Int`,
    // `=/=Int` fail) wherever the term is defined. The application is strict, so it is `\bottom`
    // where the term is not; the caller states that as the argument's definedness
    // (`simplify::hook_argument_definedness`), so `true = (t <=Int t)` reads `\ceil(t)`, and
    // `true = (t <Int t)` reads `\bottom`.
    //
    // The application compares each integer the term denotes with each, so that value is the
    // comparison's only where the term denotes one integer: a variable does, and a term in
    // which no count rests on a reading. Where the term holds a constructor no written sentence
    // states one value of, or a hookless literal, it denotes one integer only under
    // kk:t400-ctor-functional's `one-value`, or kk:t440-hookless-token-dv's sentence (b) (ruling
    // a8, which sites ask t400 (3')): under `at-least-one`, `t <Int t` with `t` denoting 1 and 2
    // compares 1 with 2 too. Each is asked here, where the value rests on it
    // ([`Term::at_most_one_element_read`]); not read, the application is left unevaluated,
    // which holds in every reading.
    if arguments[0] == arguments[1] && arguments[0].at_most_one_element_read() {
        return Ok(Some(bool_term(holds(Ordering::Equal))));
    }
    Ok(None)
}

/// `operation` of the two integer arguments. When both fit an `i64` and `small`, the same
/// operation on machine integers, gives a result (it gives `None` exactly when the integer result
/// does not fit), that result is the value, built without a `BigInt`.
fn int_binary(
    hook: &str,
    arguments: &[Term],
    small: impl FnOnce(i64, i64) -> Option<i64>,
    operation: impl FnOnce(BigInt, BigInt) -> BigInt,
) -> HookResult<Option<Term>> {
    expect_arity(hook, arguments, 2)?;
    if let Some(result) = read_small_int(&arguments[0])
        .zip(read_small_int(&arguments[1]))
        .and_then(|(left, right)| small(left, right))
    {
        return Ok(Some(Term::small_int(result)));
    }
    Ok(read_int(&arguments[0])
        .zip(read_int(&arguments[1]))
        .map(|(left, right)| int_term(operation(left, right))))
}

fn int_abs(arguments: &[Term]) -> HookResult<Option<Term>> {
    expect_arity("INT.abs", arguments, 1)?;
    Ok(read_int(&arguments[0]).map(|value| {
        if value.sign() == Sign::Minus {
            int_term(-value)
        } else {
            int_term(value)
        }
    }))
}

fn int_unary(
    hook: &str,
    arguments: &[Term],
    operation: impl FnOnce(BigInt) -> BigInt,
) -> HookResult<Option<Term>> {
    expect_arity(hook, arguments, 1)?;
    Ok(read_int(&arguments[0]).map(|value| int_term(operation(value))))
}

fn int_partial_binary(
    hook: &str,
    arguments: &[Term],
    operation: impl FnOnce(BigInt, BigInt) -> Option<BigInt>,
) -> HookResult<BuiltinResult> {
    expect_arity(hook, arguments, 2)?;
    let Some((left, right)) = read_int(&arguments[0]).zip(read_int(&arguments[1])) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    Ok(operation(left, right).map(int_term).map_or(
        BuiltinResult::Bottom(Undefinedness::Stated),
        BuiltinResult::Value,
    ))
}

fn truncating_division(left: BigInt, right: BigInt) -> Option<BigInt> {
    (!right.is_zero()).then(|| left / right)
}

fn truncating_modulus(left: BigInt, right: BigInt) -> Option<BigInt> {
    (!right.is_zero()).then(|| left % right)
}

fn euclidean_modulus(left: BigInt, right: BigInt) -> Option<BigInt> {
    if right.is_zero() {
        return None;
    }
    let modulus = right.abs();
    let remainder = left % &modulus;
    Some(if remainder.sign() == Sign::Minus {
        remainder + modulus
    } else {
        remainder
    })
}

fn euclidean_division(left: BigInt, right: BigInt) -> Option<BigInt> {
    let remainder = euclidean_modulus(left.clone(), right.clone())?;
    Some((left - remainder) / right)
}

/// The most bytes one `padRightBytes`, `padLeftBytes` or `Int2Bytes` application holds at once,
/// per byte of its result, beyond reading its arguments: 2, the result as the hook builds it, in
/// one buffer of exactly its length, and its copy into the term that holds it (see [`ResultCap`]).
///
/// Measured, not chosen: `bytes_hooks_hold_twice_their_result` in `builtin/bytes.rs` records the
/// most memory one application allocates and has not freed, with a counting allocator, at two
/// result lengths, for each hook and for padded inputs empty, one byte long, a quarter, half and
/// all but one byte as long as the result, and takes the factor as the growth of that peak per
/// byte of result between the two lengths, which leaves out the few bytes every application holds
/// whatever its length.
pub(crate) const BYTES_RESULT_PEAK_FACTOR: u64 = 2;

/// The largest result a hook whose result size an argument's value sets computes, in bytes: the
/// result of `R` bytes is computed exactly when `factor * R <= L`, `L` the memory the process may
/// use ([`Allowance`]) and `factor` the most bytes one application of the hook holds per byte of
/// its result, and when `R` is at most `target`, what one result may take on this target.
///
/// Above the cap the application itself cannot fit the memory the process is allowed: its
/// allocations would fail and abort the process, or get it killed while the result is written.
/// Below it the result is computed however large, and its cost, time linear in its size for these
/// hooks, is bounded by the step timeout, not by a chosen size. The allowance is not reduced by
/// what the run already holds (see [`crate::allowance`]), so a result within the cap that does
/// not fit in what is left fails as any other allocation does.
pub(crate) struct ResultCap<'a> {
    allowance: &'a Allowance,
    factor: u64,
    target: u64,
    target_reason: &'static str,
}

impl<'a> ResultCap<'a> {
    /// The cap of a hook holding `factor` bytes per byte of its result under `allowance`, and at
    /// most `target` bytes on this target, for the reason `target_reason`.
    pub(crate) const fn new(
        allowance: &'a Allowance,
        factor: u64,
        target: u64,
        target_reason: &'static str,
    ) -> Self {
        Self {
            allowance,
            factor,
            target,
            target_reason,
        }
    }

    /// The largest result computed, in bytes.
    pub(crate) const fn bytes(&self) -> u64 {
        let allowed = self.allowance.bytes() / self.factor;
        if allowed < self.target {
            allowed
        } else {
            self.target
        }
    }

    /// The limit that sets the cap, for the detail of a refusal: the allowance with its source and
    /// the factor, or the target.
    pub(crate) fn reason(&self) -> String {
        if self.allowance.bytes() / self.factor > self.target {
            return self.target_reason.to_owned();
        }
        let share = match self.factor {
            1 => "all".to_owned(),
            2 => "half".to_owned(),
            3 => "a third".to_owned(),
            4 => "a quarter".to_owned(),
            factor => format!("1/{factor}"),
        };
        let unit = if self.factor == 1 { "byte" } else { "bytes" };
        format!(
            "{share} of the {} this process may use ({}), since one application holds {} {unit} \
             per byte of its result",
            describe_bytes(self.allowance.bytes()),
            self.allowance.source(),
            self.factor,
        )
    }
}

/// A number of bytes for a message: exact below 1 KiB, otherwise in the largest binary unit it
/// reaches, with one decimal where it is not whole.
pub(crate) fn describe_bytes(bytes: u64) -> String {
    const UNITS: [&str; 6] = ["KiB", "MiB", "GiB", "TiB", "PiB", "EiB"];
    if bytes < 1 << 10 {
        return format!("{bytes} bytes");
    }
    let exponent = ((63 - bytes.leading_zeros()) / 10).min(6);
    let scaled = bytes as f64 / (1_u64 << (10 * exponent)) as f64;
    let text = format!("{scaled:.1}");
    let text = text.strip_suffix(".0").unwrap_or(&text);
    format!("{text} {}", UNITS[exponent as usize - 1])
}

/// The longest `Bytes` result whose length an argument's value sets on this target
/// ([`target_bytes_result_len`] of `isize::MAX`): 2^27 bytes, 128 MiB, on a 32-bit target, and
/// 2^59 bytes on a 64-bit one, where it never binds.
pub(crate) const TARGET_BYTES_RESULT_LEN: u64 = target_bytes_result_len(isize::MAX as u64);

// Checked where the backend is built for a 32-bit target (`k-rust-wasm` on wasm32), whose tests
// do not build there: the target term binds below what the 4 GiB address space allows.
const _: () = assert!(
    usize::BITS != 32
        || (TARGET_BYTES_RESULT_LEN == 1 << 27
            && TARGET_BYTES_RESULT_LEN < (1 << 32) / BYTES_RESULT_PEAK_FACTOR)
);

/// The longest `Bytes` result on a target whose largest allocation is `largest_allocation`
/// bytes: a sixteenth of it, `(largest_allocation + 1) / 16`.
///
/// A `Bytes` value is also rendered when a run reports it, and its rendering is the largest form
/// it takes. KORE has no escape shorter than `\xhh` for a byte outside printable ASCII, so the
/// KORE text of a value of length `L` takes up to `4L + 2` bytes and its KORE JSON (`\u00hh`)
/// up to `6L + 2`; the library's JSON response holds the value, its externalized copy, the JSON
/// string of its characters (up to `2L`), the KORE JSON text and the response embedding it, about
/// `16L` at once. A sixteenth of the largest allocation keeps that peak within half of a 32-bit
/// address space, and its largest single allocation, `6L + 2`, below `isize::MAX`, which Rust
/// refuses to exceed by panicking. On a 64-bit target the term is 2^59 bytes and never binds.
pub(crate) const fn target_bytes_result_len(largest_allocation: u64) -> u64 {
    largest_allocation.saturating_add(1) / 16
}

/// The largest result `^Int` and `<<Int` compute when the result's size is set by the value of an
/// argument (`^Int`'s exponent, `<<Int`'s shift amount), given the total size `arguments` of its
/// arguments and the `floor` of the result's unit: `max(floor, 2 * arguments)`.
///
/// The bound keeps the cost of one hook application polynomial in the size of its arguments, so
/// it refuses only a result that is large relative to them: one that the exponent or length,
/// written in a number of digits logarithmic in its value, makes exponentially larger than what
/// the run already holds. Within twice the arguments' size a result is at most what one `*Int`
/// makes from the same values (`Y *Int Y`), and `*Int` is not bounded: a program that grows a
/// value by multiplication pays in each step for what it already built, so `Y <<Int 1`,
/// `Y ^Int 1` and `Y ^Int 2` are computed whatever the size of `Y`, as `Y *Int 2` and
/// `Y *Int Y` are.
pub(crate) const fn result_size_limit(floor: u64, arguments: u64) -> u64 {
    let relative = arguments.saturating_mul(2);
    if relative > floor { relative } else { floor }
}

/// How the bit length of `|base| ^Int exponent` compares with `bound`, decided without computing
/// the power where possible.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum PowerSize {
    Fits,
    TooLarge,
    /// Not decided without computing the power.
    Undecided,
}

/// For `|base| >= 2` and `exponent >= 1`: whether `|base| ^Int exponent` has at most `bound` bits.
///
/// A positive integer `x` has `floor(log2 x) + 1` bits, so the power fits exactly when
/// `exponent * log2 |base| < bound`. For a power of two that product is the integer
/// `exponent * (bits - 1)`. Otherwise it is estimated in `f64` from the base's leading 64 bits:
/// once the minimum length `(bits - 1) * exponent + 1` is within the bound, the product is below
/// `2 * bound`, and the estimate's error (the truncated low bits, below `2^-62` in the
/// logarithm, and a few rounding steps, each relative to `2^-52`, in the logarithm, the product
/// and the bound's conversion) is below `bound * 2^-48`, far below the margin
/// `max(10^-6, bound * 2^-40)`. Only an estimate within that margin of the bound is left
/// `Undecided`, which no product of a base that is not a power of two and an exponent reaches
/// exactly, since its logarithm is irrational.
fn power_size(base: &BigInt, exponent: u64, bound: u64) -> PowerSize {
    let magnitude = base.magnitude();
    let bits = magnitude.bits();
    let Some(minimum) = (bits - 1)
        .checked_mul(exponent)
        .and_then(|minimum| minimum.checked_add(1))
    else {
        return PowerSize::TooLarge;
    };
    if minimum > bound {
        return PowerSize::TooLarge;
    }
    if magnitude.trailing_zeros() == Some(bits - 1) {
        // |base| = 2^(bits - 1): the power is 2^((bits - 1) * exponent), of `minimum` bits.
        return PowerSize::Fits;
    }
    let dropped = bits.saturating_sub(64);
    let leading = (magnitude >> dropped)
        .to_u64()
        .expect("at most 64 leading bits");
    // An estimate whose error the margin covers (above).
    let product = exponent as f64 * ((leading as f64).log2() + dropped as f64);
    let bound = bound as f64;
    let margin = (bound * 2f64.powi(-40)).max(1e-6);
    if product < bound - margin {
        PowerSize::Fits
    } else if product >= bound + margin {
        PowerSize::TooLarge
    } else {
        PowerSize::Undecided
    }
}

fn int_pow(arguments: &[Term]) -> HookResult<BuiltinResult> {
    int_pow_within(arguments, bounded_floor(MAX_INT_RESULT_BITS))
}

/// Whether a hook application's symbol is declared `total`, that is has exactly one value at
/// every argument (`SymbolAttributes::exactly_one_value`), as the dispatch hands it to the
/// evaluation: stated by the symbol's attributes or written sentences, or resting on
/// `functional{}()` alone (`SymbolAttributes::one_value_rests_on_functional_axiom`), a reading
/// of kk:t397-functional-attribute-alone.
///
/// The reading is not asked when the application is dispatched, since most outcomes of most hooks
/// do not depend on the declaration: it is asked by [`Self::read`] at the site whose outcome the
/// declaration decides ([`declared_total`], [`ChosenClass::defined_at_defined_arguments`], an
/// undescribed `\bottom` in [`evaluate_composed`]), so that a default-mode run records it only on
/// a result that rests on it, and a strict run stops only there and nowhere else.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Totality {
    /// The attributes or a written sentence state it (`true`), or nothing does (`false`).
    Stated(bool),
    /// Only `functional{}()` states it, under kk:t397's reading `functional-axiom`.
    RestsOnFunctionalAttribute,
}

impl Totality {
    /// The totality of an application of a symbol with `attributes` at its instance
    /// `sort_arguments`, read from them without asking anything: a computed symbol with exactly
    /// one value at this instance is total (`SymbolAttributes::exactly_one_value_at`: a written
    /// F1 sentence counts where it is written at this instance or at every one), and one whose
    /// one value rests on `functional{}()` alone is total under kk:t397's reading.
    #[must_use]
    pub fn of(attributes: &crate::term::SymbolAttributes, sort_arguments: &[Sort]) -> Self {
        if !attributes.is_computed() {
            Self::Stated(false)
        } else if attributes.exactly_one_value_at(sort_arguments) {
            Self::Stated(true)
        } else if attributes.one_value_rests_on_functional_axiom_at(sort_arguments) {
            Self::RestsOnFunctionalAttribute
        } else {
            Self::Stated(false)
        }
    }

    /// Whether the symbol is total, asking kk:t397's reading where only `functional{}()` states
    /// it (`open_point::rests_on_functional_axiom`): a default-mode run takes it and records it,
    /// a strict run stops here, and work that must hold in every reading answers no.
    #[must_use]
    pub fn read(self) -> bool {
        match self {
            Self::Stated(total) => total,
            Self::RestsOnFunctionalAttribute => crate::open_point::rests_on_functional_axiom(),
        }
    }
}

impl From<bool> for Totality {
    fn from(total: bool) -> Self {
        Self::Stated(total)
    }
}

thread_local! {
    /// Whether the symbol of the innermost hook application under evaluation on this thread is
    /// declared `total` ([`Application`]), its reading asked once where it is read
    /// ([`declared_total`]).
    static DECLARED_TOTAL: std::cell::Cell<Totality> =
        const { std::cell::Cell::new(Totality::Stated(false)) };
    /// Whether every argument of the innermost hook application under evaluation on this thread
    /// is defined by its own construction ([`Application`]), its reading asked once where it is
    /// read ([`arguments_defined`]).
    static ARGUMENTS_DEFINED: std::cell::Cell<ArgumentsDefined> =
        const { std::cell::Cell::new(ArgumentsDefined::Stated(false)) };
    /// Whether the one value of the innermost hook application under evaluation on this thread
    /// rests on `functional{}()` alone ([`Totality::RestsOnFunctionalAttribute`] when its
    /// [`Application`] was entered), kept apart from [`DECLARED_TOTAL`], which an asked reading
    /// overwrites with its answer ([`declared_total`]).
    static ONE_VALUE_FROM_FUNCTIONAL_ALONE: std::cell::Cell<bool> =
        const { std::cell::Cell::new(false) };
}

/// Whether the one value of the hook application under evaluation on this thread, if any,
/// rests on `functional{}()` alone, under kk:t397-functional-attribute-alone's reading
/// `functional-axiom`, and on no `total{}()` declaration or written one-value sentence; `false`
/// outside one. Asks nothing.
fn one_value_from_functional_alone() -> bool {
    ONE_VALUE_FROM_FUNCTIONAL_ALONE.get()
}

/// Whether every argument of a hook application is defined by its own construction, read from
/// the arguments without asking anything ([`Application::enter`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ArgumentsDefined {
    /// Every argument is `ceil_free` (`true`), or some argument owes a definedness no reading
    /// below states (`false`: unknown, not undefined).
    Stated(bool),
    /// Every argument is defined under kk:t207-hook-result-sort's reading `hook-carries` of
    /// hook-at-declared-sort (`Term::ceil_free_under_hook_carries`) and some argument only
    /// under it: it holds a collection at a sort where K's text does not state the hook, a map
    /// with two bindings of a text's own `MAP.Map` sort for instance.
    RestsOnHookCarries,
}

impl ArgumentsDefined {
    fn of(arguments: &[Term]) -> Self {
        if arguments
            .iter()
            .all(|argument| argument.attributes().ceil_free())
        {
            Self::Stated(true)
        } else if arguments.iter().all(Term::ceil_free_under_hook_carries) {
            Self::RestsOnHookCarries
        } else {
            Self::Stated(false)
        }
    }

    /// Whether every argument is defined, asking the reading `hook-carries` where it rests on
    /// it (`definedness::element_value_stated`, as the definedness walk asks it at the same
    /// collections): a default-mode scope takes and records it; strict work and work that takes
    /// no reading withhold it, and the arguments' definedness stays unknown (`false` asserts
    /// nothing, never that an argument is undefined).
    fn read(self) -> bool {
        match self {
            Self::Stated(defined) => defined,
            Self::RestsOnHookCarries => crate::definedness::element_value_stated(),
        }
    }
}

/// The evaluation of one hook application, whose symbol is declared `total` exactly when `total`
/// holds and whose arguments are `arguments`, for as long as the value lives: a site inside an
/// evaluator reads the declaration through [`declared_total`] ([`at_open_point`], and the
/// test-only chooser, `crate::choice_sampling`), and whether every argument is defined through
/// [`arguments_defined`], without every evaluator on the way taking them as arguments. The
/// dispatch of each application enters one ([`evaluate_hook_with_context`], and the composition
/// around it, [`evaluate_composed`]), so a nested evaluation, a context-free one included, reads
/// its own application's declaration and arguments and never its caller's. Scopes are dropped
/// innermost first, as local guards are; the guard is not `Send`, since the scope belongs to the
/// thread that entered it.
#[must_use = "the declaration holds only while the scope is alive"]
pub(crate) struct Application {
    enclosing: (Totality, ArgumentsDefined, bool),
    _thread: std::marker::PhantomData<*const ()>,
}

impl Application {
    pub(crate) fn enter(total: impl Into<Totality>, arguments: &[Term]) -> Self {
        let total = total.into();
        // `ceil_free`: no node of the argument owes definedness (its constructors, total
        // functions, domain values and element variables each denote exactly one element), so
        // it has a value in every model, whatever the path condition. An argument defined only
        // under a path fact is not counted: the evaluator reads no path condition. An argument
        // defined only under the reading `hook-carries` is counted where that reading is taken,
        // asked where the definedness is read ([`arguments_defined`]).
        let defined = ArgumentsDefined::of(arguments);
        let functional_alone = total == Totality::RestsOnFunctionalAttribute;
        Self {
            enclosing: (
                DECLARED_TOTAL.replace(total),
                ARGUMENTS_DEFINED.replace(defined),
                ONE_VALUE_FROM_FUNCTIONAL_ALONE.replace(functional_alone),
            ),
            _thread: std::marker::PhantomData,
        }
    }
}

impl Drop for Application {
    fn drop(&mut self) {
        DECLARED_TOTAL.set(self.enclosing.0);
        ARGUMENTS_DEFINED.set(self.enclosing.1);
        ONE_VALUE_FROM_FUNCTIONAL_ALONE.set(self.enclosing.2);
    }
}

use declaration_facts::LoadedSorts as SortTable;

thread_local! {
    /// The sorts of the definition whose hook application is under evaluation on this thread
    /// ([`HookSorts`]), `None` outside one or under a context-free evaluation with no enclosing
    /// definition.
    static HOOK_SORTS: std::cell::RefCell<Option<SortTable>> =
        const { std::cell::RefCell::new(None) };
}

/// The sorts of the definition a hook application is evaluated in, for as long as the value
/// lives, so that the domain readers ([`read_int`], [`read_small_int`], [`read_bool`], and the
/// `FLOAT` hooks' `float::float_text`) take a
/// domain value for the builtin value it denotes at every sort the definition gives that
/// builtin's kind by its hook, and not only at the sort of the builtin's KORE name
/// ([`reads_as_builtin`]). [`evaluate_composed`] enters one around every hook evaluation, with
/// the sorts its facts hold ([`DeclarationFacts::loaded_sorts`]), so the entry and
/// [`evaluate_declared`] over a loaded definition read alike. A nested evaluation with no
/// definition of its own (a context-free one) keeps the enclosing definition's sorts: the terms
/// it reads were built in that definition, and their sorts mean what that definition declares
/// them to mean.
#[must_use = "the sorts are read only while the scope is alive"]
pub(crate) struct HookSorts {
    enclosing: Option<Option<SortTable>>,
    _thread: std::marker::PhantomData<*const ()>,
}

impl HookSorts {
    pub(crate) fn enter(sorts: Option<&SortTable>) -> Self {
        let enclosing = sorts.map(|sorts| HOOK_SORTS.replace(Some(Arc::clone(sorts))));
        Self {
            enclosing,
            _thread: std::marker::PhantomData,
        }
    }
}

impl Drop for HookSorts {
    fn drop(&mut self) {
        if let Some(enclosing) = self.enclosing.take() {
            HOOK_SORTS.set(enclosing);
        }
    }
}

/// Whether the symbol of the hook application under evaluation on this thread is declared `total`
/// ([`Application`]); `false` outside one, where no declaration is read. A totality that rests on
/// `functional{}()` alone is asked here ([`Totality::read`]), at the first site of the application
/// that reads it, and its answer kept for the application's other sites.
pub(crate) fn declared_total() -> bool {
    let total = DECLARED_TOTAL.get().read();
    DECLARED_TOTAL.set(Totality::Stated(total));
    total
}

/// [`declared_total`] without asking: `Some` where the declaration is stated or a site of this
/// application asked kk:t397's reading already, `None` where it rests on `functional{}()` alone
/// and no site asked. A nested application's scope keeps its own answer, so a site of the inner
/// scope that asked leaves the outer one `None`.
pub(crate) fn declared_total_as_asked() -> Option<bool> {
    match DECLARED_TOTAL.get() {
        Totality::Stated(total) => Some(total),
        Totality::RestsOnFunctionalAttribute => None,
    }
}

/// Whether every argument of the hook application under evaluation on this thread is defined by
/// its own construction (`ceil_free`, [`Application`]); `false` outside one, where no argument
/// is read. Application is pointwise: an argument that denotes nothing makes the application
/// denote nothing, whatever the symbol's declaration, so an application left unevaluated is
/// known defined only where this holds. `false` asserts nothing: the arguments' definedness is
/// unknown.
///
/// Where an argument is defined only under kk:t207-hook-result-sort's reading `hook-carries`
/// (a collection of a text's own collection sort), the reading is asked here, at the first site
/// of the application that reads it, and its answer kept for the application's other sites: a
/// default-mode scope takes and records it, so the application over such a map is defined as
/// over the library's; strict work and work that takes no reading leave it unknown.
pub(crate) fn arguments_defined() -> bool {
    let defined = ARGUMENTS_DEFINED.get().read();
    ARGUMENTS_DEFINED.set(ArgumentsDefined::Stated(defined));
    defined
}

/// Whether every argument of the hook application under evaluation on this thread is defined,
/// read as [`arguments_defined`] reads it but asking nothing: `false` where it rests on the
/// reading `hook-carries` and no site of the application asked it. For a record that asks
/// nothing (`provided_hooks::Evaluation`), which takes the arguments' definedness as unknown
/// there and so over-reports at most (sound, as `provided_hooks::records` says).
fn arguments_defined_as_asked() -> bool {
    matches!(ARGUMENTS_DEFINED.get(), ArgumentsDefined::Stated(true))
}

/// Whether an application left unevaluated at an open point is defined in every reading that
/// remains: its symbol is declared `total` ([`declared_total`]), which gives exactly one value
/// at every tuple of arguments that have values (kk:t465's `function` and `total`), and every
/// argument has one ([`arguments_defined`]). At an argument of unknown definedness, a residual
/// partial application in particular, the application's definedness is that argument's, which
/// the declaration does not decide.
fn total_at_defined_arguments() -> bool {
    arguments_defined() && declared_total()
}

/// What the reading an open point's choice takes states of the hook application at the
/// instance, as krust computes it ([`at_open_point`]'s outcome, which is `None` where krust
/// computes nothing of what the reading states there).
pub(crate) enum Stated {
    /// The reading's answer: a value, or none (`\bottom`).
    Answer(BuiltinResult),
    /// The reading states nothing of the application at this instance: its entry says that
    /// there the application is as `rest` leaves it (kk:t202-int-pow-negative's
    /// `integer-power` at `|A| != 1`, "elsewhere as under rest"). What `rest` lets work
    /// conclude, the application left unevaluated with its definedness unknown (known defined
    /// only at a `total` symbol over defined arguments, [`total_at_defined_arguments`]), holds
    /// under every interpretation and so under this reading: it is the reading's answer,
    /// recorded, with no gap, in every mode.
    Nothing,
    /// The reading states that the application has a value at defined arguments and leaves
    /// which one unnamed (kk:t809-float-rem-special-operands' `nan-operand-nan`, "a NaN of the
    /// operands' format, which NaN datum not named"; kk:t143-float-special-operands' `abs-nan`
    /// and `neg-nan`). Computing a datum there would state more than the reading: the
    /// application left unevaluated is its answer, defined wherever its arguments are
    /// ([`arguments_defined`]) whatever the symbol's declaration, since the reading, not the
    /// declaration, gives it its value. Recorded, with no gap, in every mode. What the reading
    /// does state of that value is kept beside the application by the hooks that read it as an
    /// operand: at a Float NaN point, that it is a NaN of the operands' format (`float::SomeNan`).
    Unnamed,
}

/// How a hook's evaluator answers at `point`, an open point of the application whose argument
/// `at` holds it, where the choice of the point's parameter takes `readings` there
/// ([`crate::open_point::chosen_reading`]): a run in default mode takes them, records them, and
/// gives what they answer (`outcome`: [`Stated::Answer`]; [`Stated::Nothing`] where the
/// reading taken states nothing there, which leaves the application unevaluated with its
/// definedness unknown); work that must hold in every reading leaves the application
/// unevaluated with its definedness unknown; a strict run stops there
/// ([`BuiltinError::OpenPoint`], at the application, `evaluate_with_context`). Where the reading
/// taken states nothing here (`rest` always, whose `outcome` is `None`, or another reading's
/// [`Stated::Nothing`]), the unevaluated application is that reading's answer; where another
/// reading's `outcome` is `None`, krust computes nothing of what that reading states here, and
/// the application is left as work that holds in every reading leaves it.
///
/// At a symbol the definition declares `total`, an application left unevaluated whose every
/// argument is defined ([`arguments_defined`]) is defined (`Unspecified` with `defined`)
/// wherever it is left so: the declaration gives exactly one value at every tuple of arguments
/// that have values, whichever reading is taken or none, so the readings that remain (`rest`'s
/// "some value or none" narrowed to some value) all give it one, and its definedness is known.
/// Application is pointwise, so at an argument of unknown definedness (a residual application
/// of a partial function, say) the application denotes nothing wherever that argument does, and
/// its definedness stays unknown even at a `total` symbol ([`total_at_defined_arguments`]).
///
/// An evaluation that reads only the application's definedness (`crate::path_facts::suspend`:
/// the operand a decided `#if`, `andThenBool` or `orElseBool` discards, or any operand whose
/// value the result does not read) takes a reading, or stops, exactly where some reading the
/// instance admits gives the application no value ([`definedness_holds_in_every_reading`]).
/// Application is pointwise: an argument that denotes nothing makes every enclosing strict
/// application denote nothing, so the result's definedness rests on whether the operand has a
/// value at all, never on which value it has; that differs between the readings only where one
/// of them gives none.
///
/// Where the readings the choice takes give the application no value (`outcome` is `\bottom`)
/// at a symbol whose declaration states it one value ([`declared_total`]), the declaration
/// excludes no reading the registry's choice takes: a default-mode run takes the parameter's
/// default, and the one value meets that no value.
/// - Where the one value rests on `functional{}()` alone, the point is answered as above: the
///   application is `\bottom` under the readings, and the step that took it asks
///   kk:t397-functional-attribute-alone's reading of the one value it contradicts, so a
///   default-mode run, taking `functional-axiom` too, answers no model
///   (kk:t836-written-facts-no-denotation (c), "Through functional{}()"), and a strict run stops.
/// - Where `total{}()` or a written sentence states it, the application is withheld in every
///   mode ([`withheld_beside_stated_one_value`]): which entry rules that meeting is not settled.
/// - krust's own pick at a row decided `rest` ([`crate::open_point::chosen_or_picked`], taken
///   only in a default-mode scope) is no reading the registry's choice takes, and the
///   declaration excludes it: the application left unevaluated (`Unspecified`, `defined` where
///   every argument is: [`total_at_defined_arguments`]) is then krust's answer there, not the
///   registry's, which the run takes and records by the name `unspecified` (a krust pick,
///   `crate::open_point::UNSPECIFIED`), so that it names the row it answered; a strict run,
///   which takes the row's `rest`, still stops, and work in no scope withholds.
///
/// Where the choice gives a value, or takes no reading (an undecided parameter), the point is
/// answered as above.
fn at_open_point(
    point: crate::open_point::OpenPoint,
    readings: &[Option<&'static str>],
    at: &Term,
    outcome: impl FnOnce() -> Option<Stated>,
) -> HookResult<BuiltinResult> {
    let readings: Vec<_> = readings.iter().map(|reading| (point, *reading)).collect();
    at_open_points(point, &readings, at, outcome)
}

/// The argument a `LIST`, `SET` or `MAP` hook applied to `arguments`, its result built in
/// `result`, names where it is at a signature at which K's text does not state the hook: a
/// collection argument of a sort of kind `Other`, else the first argument where the declared
/// result sort is of that kind ([`crate::term::CollectionSortKind`]; kk:t207-hook-result-sort
/// (6), (7)). `None` where every collection sort of the signature is the library's or a cell
/// collection's, where kk:t405-hook-attribute [ruling.kore] (2) and (5) state the hook.
///
/// Not read, so `None`, at two kinds of application:
/// - a collection's unit, element and concatenation: an application of those is the
///   collection term that writes it, whose existence is asked where its definedness is read
///   (`term::element_open_point`), and a concatenation's shared map key or set element is
///   answered where it is found ([`repeat_at_declared_sort`], `SetSortKind::repeat_open_point`);
/// - a member or a listing of a collection that stores two items or more
///   ([`member_order_site`]): an execution leaves it unevaluated (`member_order`), defined
///   only where the collection is by its own construction ([`arguments_defined`]), and at a
///   sort of kind `Other` a collection of two items or more is defined only under
///   `hook-carries` (its concatenation's point, `CollectionSortKind::concat_open_point`), which
///   that definedness takes, records or stops at in the run's mode. Outside an execution the
///   member or listing the evaluator gives is krust's own (kk:t451-collection-member-order).
pub(super) fn undeclared_hook_site<'t>(
    hook: &str,
    arguments: &'t [Term],
    result: &ResultCollection<'_>,
) -> Option<&'t Term> {
    use crate::term::CollectionSortKind;
    if matches!(
        hook,
        "LIST.unit"
            | "LIST.element"
            | "LIST.concat"
            | "SET.unit"
            | "SET.element"
            | "SET.concat"
            | "MAP.unit"
            | "MAP.element"
            | "MAP.concat"
    ) || member_order_site(hook, arguments)
    {
        return None;
    }
    let other = |kind: CollectionSortKind| matches!(kind, CollectionSortKind::Other { .. });
    let kind = |argument: &Term| match argument.kind() {
        TermKind::Map { definition, .. } => Some(definition.map_kind),
        TermKind::Set { definition, .. } | TermKind::List { definition, .. } => {
            Some(definition.set_kind)
        }
        _ => None,
    };
    arguments
        .iter()
        .find(|argument| kind(argument).is_some_and(other))
        .or_else(|| {
            result
                .declared_kind()
                .is_some_and(other)
                .then(|| arguments.first())
                .flatten()
        })
}

/// A collection hook's `computed` answer at a signature at which K's text does not state the
/// hook, `at` naming the site ([`undeclared_hook_site`]). No sentence speaks of the hooked
/// symbol there, and its value is the open point hook-at-declared-sort
/// (kk:t207-hook-result-sort (7), and (6) at a List cell collection's sort): under
/// `hook-carries`, and `dedup`, which is `hook-carries`' at (6) and (7), the symbol is the
/// library operation at its declared sorts, whose value at these arguments is the one computed
/// ([ruling.kore] (2): the library operation's graph at the declared sorts); under `rest` it is
/// an element of the declared sort the interpretation chooses, or none, of which krust computes
/// nothing. So a decided answer, a value or `\bottom`, is answered at the point as every point
/// is ([`at_open_point`]): a default-mode run takes `hook-carries` and records it, a strict run
/// stops there, and a withholding scope leaves the application unevaluated. Work in no scope at
/// all reads as a default-mode run where its route collects the readings, and withholds
/// elsewhere ([`outside_every_scope_as_default`]). An answer that decides
/// nothing, the application left unevaluated, holds under every reading and is given as it is:
/// no step depends on the point there.
pub(super) fn carried_to_declared_sort(
    at: &Term,
    computed: BuiltinResult,
) -> HookResult<BuiltinResult> {
    if !matches!(computed, BuiltinResult::Value(_) | BuiltinResult::Bottom(_)) {
        return Ok(computed);
    }
    let point = crate::open_point::OpenPoint::HOOK_AT_DECLARED_SORT;
    outside_every_scope_as_default(|| {
        let reading = crate::open_point::chosen_reading(point, false);
        at_open_point(point, &[reading], at, || match reading? {
            crate::open_point::HOOK_CARRIES | crate::open_point::DEDUP => {
                Some(Stated::Answer(computed))
            }
            _ => None,
        })
    })
}

/// `work` at the point hook-at-declared-sort, read as a default-mode run reads it where no
/// reading scope is open on the thread, and in the scope that is open elsewhere.
///
/// Outside every scope there is no run, so no strict one: the work is no strict answer, and
/// a8's ruling (3) on kk:t207-hook-result-sort (2026-12-04) gives it the default treatment,
/// `hook-carries` taken and recorded, not a point withheld, where the route the work serves
/// gives the readings with its answer ([`crate::open_point::read_outside_scopes`]). The scope
/// opened for it records the reading into that collection, notes it as a fact of the path where
/// a collection of the path's facts is under way (`crate::path_facts`), and counts the point as
/// answered, so that no cache serves the value to work in a scope that reads otherwise. Where
/// no route collects the readings, a decision would show a value without the reading it rests
/// on (a8 Q-C3), so the work runs in no scope and withholds (a8's ruling (b), 2026-12-04):
/// withholding is never a wrong value. A withholding scope
/// ([`crate::open_point::ReadingScope::withholding`]) is left as it is: its work must hold in
/// every reading (the load, a strict run's state match), and it withholds.
fn outside_every_scope_as_default<T>(work: impl FnOnce() -> T) -> T {
    use crate::open_point::{
        ReadingMode, ReadingScope, collect_outside_scopes, outside_scopes_collected, scope_key,
    };
    if scope_key().is_some() || !outside_scopes_collected() {
        return work();
    }
    let scope = ReadingScope::enter(ReadingMode::Default);
    let value = work();
    collect_outside_scopes(scope.readings());
    value
}

/// A map argument `at` of a sort of kind `Other` that binds a key twice: its value is a
/// concatenation of maps with a key in common, which K's text does not state at that sort
/// (kk:t207-hook-result-sort (7)). Under `hook-carries`, and `dedup` (`hook-carries`' at (7)),
/// it is the library's concatenation, which has none there (kk:t36-map-concat), so the argument
/// is `\bottom`, and the application with it; under `rest` krust computes nothing. Answered as
/// a repeated set element is (`set::evaluate`): the argument has no value under the reading, so
/// a `total` declaration of the hook excludes nothing ([`answered_at_open_point`]).
pub(super) fn repeat_at_declared_sort(at: &Term) -> HookResult<BuiltinResult> {
    let point = crate::open_point::OpenPoint::HOOK_AT_DECLARED_SORT;
    outside_every_scope_as_default(|| {
        let reading = crate::open_point::chosen_reading(point, false);
        answered_at_open_point(point, &[(point, reading)], at, || match reading? {
            crate::open_point::HOOK_CARRIES | crate::open_point::DEDUP => {
                Some(Stated::Answer(BuiltinResult::Bottom(Undefinedness::Stated)))
            }
            _ => None,
        })
    })
}

/// Whether an existence basis of its declaration gives the hook application under evaluation on
/// this thread exactly one value at defined arguments, at an instance no sentence describes
/// (a8's ruling, 2026-12-02, existence bases (a)-(e)). The declaration's bases, read from the
/// application's [`Totality`] ([`declared_total`]):
///
/// - (a) a written functional (one-value) sentence, form F1, in the import closure;
/// - (e) `function{}()` beside `total{}()`, written, a hooked symbol's included
///   (kk:t465);
/// - (d) `functional{}()` alone, under kk:t397-functional-attribute-alone's reading
///   `functional-axiom` only: a default-mode run takes and records it; a strict run not granted
///   it stops at t397's point, and this answers that stop (`Err`, at `at`), so that a caller
///   asks nothing of the point it would read next (kk:t468-rand-uuid-results's).
///
/// The other two bases are the site's: (b) a hook-domain sentence stating a value at every
/// argument (kk:t140-float-ieee-references (7)) and (c) a decided reading stating existence (a
/// strict run stopping there). A site where one holds states the value and never asks this.
/// `Ok(false)` where no basis holds: the application has at most one value, and whether it has
/// one is t468's point. Every declaration reading asks it here: [`declaration_reading`], the
/// two-format one of `FLOAT`, and `MINT`'s at a sort that names no width.
pub(crate) fn declared_existence(at: &Term) -> HookResult<bool> {
    existence_basis(DECLARED_TOTAL.get(), at)
}

/// [`declared_existence`] of an application whose totality is `total`, the one its dispatch
/// entered ([`Application`]); a totality resting on `functional{}()` alone is asked through
/// the application's scope ([`declared_total`]), so its other sites read the same answer.
pub(crate) fn existence_basis(total: Totality, at: &Term) -> HookResult<bool> {
    let stops = crate::open_point::stops();
    let total = match total {
        Totality::Stated(total) => total,
        Totality::RestsOnFunctionalAttribute => declared_total(),
    };
    if !total && let Some(points) = crate::open_point::stopped_since(&stops) {
        return Err(BuiltinError::OpenPoint {
            points,
            term: at.clone(),
        }
        .into());
    }
    Ok(total)
}

/// A hook application withheld at a silence of the text that no entry and no registry row gives
/// a reading at: no value, nothing read or recorded, no stop in any mode (the application stays
/// as written; a run stops only where its answer needs the value). A `total` declaration, stated
/// or already asked, makes the application defined at defined arguments; otherwise its
/// definedness is left unknown, which claims nothing. `detail` says which silence it is.
pub(crate) fn withheld_at_a_silence(detail: String) -> BuiltinResult {
    let total = declared_total_as_asked() == Some(true);
    BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
        detail,
        defined: total && arguments_defined_as_asked(),
        defined_at_defined_arguments: total,
        point: None,
        // A silence with no reading: the held application denotes what each model gives it,
        // a value or none, so it is a final, not an unsupported hook (kk:t841's withholding is
        // the same kind).
        at_a_silence: true,
    })
}

/// The declaration reading of a hook application at arguments where no sentence of K's text and
/// no decided row states a value, so that only the applied symbol's declaration constrains it
/// (kk:t405-hook-attribute (14)). `at` holds the application, `detail` says why no sentence
/// reaches it.
///
/// - An existence basis of the declaration holds ([`declared_existence`]): the declaration
///   states exactly one value, which no sentence names (kk:t296-total-silent-hook (1), (3)).
///   The application left unevaluated is that value, defined wherever every argument is
///   ([`arguments_defined`]). Nothing is open, so no reading is taken or recorded and nothing
///   stops, in every mode.
/// - Otherwise the symbol is a function, so the application has at most one value, and whether
///   it has one is kk:t468-rand-uuid-results's point, decided `rest`
///   ([`crate::open_point::OpenPoint::RANDOM_AND_UUID_RESULTS`]), read as [`at_open_point`]
///   says: a default-mode run records `rest` and leaves the application unevaluated, its
///   definedness unknown; a strict run stops; work in no scope withholds. Where the one value
///   rests on `functional{}()` alone and a strict run takes no reading of
///   kk:t397-functional-attribute-alone, it stops at t397's point and asks nothing of t468.
///
/// A row that states a value at such arguments is no declaration reading: there the hook's
/// evaluator owes that value, and an evaluator krust lacks is its ticket, never this.
pub(crate) fn declaration_reading(at: &Term, detail: &str) -> HookResult<BuiltinResult> {
    if declared_existence(at)? {
        return Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::Unspecified {
                detail: format!(
                    "{detail}: declared total, the application has exactly one value, which no \
                     sentence names (kk:t296-total-silent-hook)"
                ),
                defined: arguments_defined(),
                defined_at_defined_arguments: true,
                at_a_silence: false,
                point: None,
            },
        ));
    }
    let point = crate::open_point::OpenPoint::RANDOM_AND_UUID_RESULTS;
    let reading = crate::open_point::chosen_reading(point, false);
    at_open_point(point, &[reading], at, || None)
}

/// [`at_open_point`] where the outcome rests on the readings of several parameters: `readings`
/// pairs each parameter's point with the reading its choice takes there
/// ([`crate::open_point::chosen_reading`]), `point`'s own among them, and every one is recorded,
/// or stopped at, together. `point` names the definedness of the application, as at
/// [`at_open_point`], and the halt, but where the run takes `point`'s own reading and not
/// another's: the halt names that other row, the one the run lacks
/// ([`crate::open_point::halt_point_of`]). One shared choice that several sites read
/// (search-at-length, whether `""` occurs at the length, at `findString`, `rfindString` and
/// `countAllOccurrences`) is recorded at each of them so.
fn at_open_points(
    point: crate::open_point::OpenPoint,
    readings: &[(crate::open_point::OpenPoint, Option<&'static str>)],
    at: &Term,
    outcome: impl FnOnce() -> Option<Stated>,
) -> HookResult<BuiltinResult> {
    if definedness_holds_in_every_reading(point) {
        // Every reading gives a value at defined arguments; at an argument with none, none
        // does. The definedness is the arguments', known only where each is defined.
        return Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::Unspecified {
                detail: format!(
                    "the application is at the open point {point}, where every reading the \
                     instance admits gives it a value, and only its definedness is read"
                ),
                defined: arguments_defined(),
                defined_at_defined_arguments: true,
                at_a_silence: false,
                point: Some(point),
            },
        ));
    }
    // At a symbol known not total the declaration excludes nothing, and the outcome is computed
    // only where the point is read (`answered_at_open_point`).
    if readings.iter().all(|(_, reading)| reading.is_some())
        && declared_total_as_asked() != Some(false)
    {
        // The outcome is a function of the readings alone: computing it takes and records none.
        let outcome = outcome();
        // The declaration is asked only where the readings give the application no value: a
        // value the readings name is the answer whatever the declaration, so a totality resting
        // on `functional{}()` alone is not asked there (kk:t397-functional-attribute-alone; a
        // reading is asked only where the answer changes with it).
        if let Some(Stated::Answer(BuiltinResult::Bottom(_))) = outcome {
            use crate::open_point::{UNSPECIFIED, is_krust_pick};
            let picked = readings
                .iter()
                .any(|(of, reading)| is_krust_pick(*of, *reading));
            if picked && declared_total() {
                // The declaration excludes krust's own pick, taken in default mode at a row
                // decided `rest`: krust's answer is then the value the declaration gives, which
                // no reading names, the application left unevaluated. That answer is krust's,
                // not the registry's, and is recorded as the pick `unspecified` in place of the
                // excluded one, so that the run names the row it answered there.
                let readings: Vec<_> = readings
                    .iter()
                    .map(|(of, reading)| {
                        let reading = if is_krust_pick(*of, *reading) {
                            Some(UNSPECIFIED)
                        } else {
                            *reading
                        };
                        (*of, reading)
                    })
                    .collect();
                return answered_at_open_point(point, &readings, at, || Some(Stated::Nothing));
            }
            // A one value that `total{}()` or a written sentence states, beside the no value the
            // readings taken give: withheld in every mode ([`withheld_beside_stated_one_value`]).
            if !picked && !one_value_from_functional_alone() && declared_total() {
                return Ok(withheld_beside_stated_one_value(point));
            }
            // At a one value resting on `functional{}()` alone, the readings' no value is taken
            // as any other answer (below): the application is `\bottom` under them, and the
            // step that took it asks kk:t397's reading of the one value it contradicts
            // (`simplify::claimed_one_value`), so a default-mode run, taking `functional-axiom`
            // too, meets the two and answers no model (kk:t836-written-facts-no-denotation (c),
            // "Through functional{}()").
        }
        return answered_at_open_point(point, readings, at, || outcome);
    }
    answered_at_open_point(point, readings, at, outcome)
}

/// The ticket under which a hook application is withheld where the readings its open point's
/// choice takes give it no value and its symbol's one value is stated otherwise than by
/// `functional{}()` alone ([`withheld_beside_stated_one_value`]).
pub(crate) const NO_VALUE_BESIDE_STATED_ONE_VALUE_TICKET: &str =
    "KK-KRUST-L3-NO-VALUE-BESIDE-STATED-ONE-VALUE";

/// A hook application at `point` whose readings taken (the parameter's decided default among
/// them) give it no value, at a symbol whose one value `function{}()` beside `total{}()` states
/// (kk:t465-total-with-function) or a written one-value sentence does: withheld in every mode
/// under [`NO_VALUE_BESIDE_STATED_ONE_VALUE_TICKET`], nothing read, recorded or stopped at, and
/// nothing claimed of its value or its definedness (a8's interim ruling, 2026-12-05).
///
/// The declaration does not exclude the readings: a default-mode run takes the parameter's
/// default, and the one value meets that no value. Whether such a text has no model, and which
/// entry names it, is not settled: kk:t836-written-facts-no-denotation's clause (c) reaches a
/// written sentence's one value and does not reach the one value t465 states, which it leaves to
/// t465 (its reason (6), the hook form, and (8)), and whether t465, or kk:t468-rand-uuid-results
/// and kk:t296-total-silent-hook, governs a ruled no-value row is KCore's to decide. So no answer
/// is given here, a value least of all.
fn withheld_beside_stated_one_value(point: crate::open_point::OpenPoint) -> BuiltinResult {
    BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
        detail: format!(
            "the application is at the open point {point}, whose readings taken give it no \
             value, beside the one value its declaration's total{{}}() or a written sentence \
             states: which entry rules the two is not settled (kk:t465-total-with-function, \
             kk:t836-written-facts-no-denotation (c)); ticket \
             {NO_VALUE_BESIDE_STATED_ONE_VALUE_TICKET}"
        ),
        defined: false,
        defined_at_defined_arguments: false,
        at_a_silence: false,
        point: None,
    })
}

/// Whether the evaluation of the hook application under way at `point` reads only its
/// definedness (`crate::path_facts::suspended`) where every reading the instance admits gives it
/// a value: the parameter's entry says so of every reading
/// ([`crate::open_point::some_reading_gives_no_value`] is false). What such an evaluation reads,
/// an application defined exactly where its arguments are ([`arguments_defined`]), then holds in
/// every reading: no step depends on the parameter there, so nothing is read, recorded or
/// stopped at, in every mode, and the point counts as answered so that no cache serves the
/// result to a read of the value ([`crate::open_point::holds_in_every_reading`]). Elsewhere, at
/// a point where some reading gives no value, the definedness read differs between the
/// readings, and the point is answered as at a step that reads the value. A one value the
/// symbol's declaration states excludes no reading: a reading's no value meets it
/// ([`at_open_points`]), so whether the text has a model there rests on the reading taken.
fn definedness_holds_in_every_reading(point: crate::open_point::OpenPoint) -> bool {
    let holds =
        crate::path_facts::suspended() && !crate::open_point::some_reading_gives_no_value(point);
    if holds {
        crate::open_point::holds_in_every_reading();
    }
    holds
}

/// [`at_open_point`] where no declaration excludes the readings taken: the point is answered.
/// An application left unevaluated is defined in every reading that remains exactly where its
/// symbol is declared `total` and every argument is defined ([`total_at_defined_arguments`]);
/// elsewhere its definedness is unknown. An argument holding a repeated set element (`set`'s
/// repeat, `\bottom` under `hook-carries`) is not defined by its construction, so the
/// declaration decides nothing there.
///
/// The declaration is read only where the application is left unevaluated, the one answer whose
/// definedness it decides: a reading's value is the answer whatever the declaration, and a stop
/// at `point` is one whatever it, so neither asks a totality that rests on `functional{}()` alone
/// (kk:t397; kk:t400's rule, a reading is asked only where the answer changes with it).
fn answered_at_open_point(
    point: crate::open_point::OpenPoint,
    readings: &[(crate::open_point::OpenPoint, Option<&'static str>)],
    at: &Term,
    outcome: impl FnOnce() -> Option<Stated>,
) -> HookResult<BuiltinResult> {
    let unknown = || {
        let defined = total_at_defined_arguments();
        BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
            detail: if defined {
                format!(
                    "the application is at the open point {point}, declared total, at defined \
                     arguments: it has a value, which no reading taken here gives"
                )
            } else {
                format!(
                    "the application is at the open point {point}, whose value no reading \
                     taken here gives"
                )
            },
            defined,
            defined_at_defined_arguments: declared_total(),
            at_a_silence: false,
            point: Some(point),
        })
    };
    match crate::open_point::answer_readings_of(point, readings) {
        crate::open_point::Answer::Read => Ok(match outcome() {
            Some(Stated::Answer(result)) => result,
            // The reading taken states nothing at this instance ("as rest leaves it"): the
            // application left unevaluated is its answer, as `rest`'s below.
            Some(Stated::Nothing) => unknown(),
            Some(Stated::Unnamed) => {
                BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                    detail: format!(
                        "the application is at the open point {point}, where the reading taken \
                     gives it a value it does not name"
                    ),
                    defined: arguments_defined(),
                    defined_at_defined_arguments: true,
                    at_a_silence: false,
                    point: Some(point),
                })
            }
            // The reading taken computes nothing here. Under `rest` (a default's) the
            // application left unevaluated with its definedness unknown is the reading's answer:
            // `rest` holds of the application only what holds under every interpretation, which
            // is exactly that. The reading is recorded (above) and the run goes on.
            None => unknown(),
        }),
        crate::open_point::Answer::Withhold => Ok(unknown()),
        // The stop names the row whose reading the run lacks, as the scope records it.
        crate::open_point::Answer::Open => Err(BuiltinError::OpenPoint {
            points: crate::open_point::halt_point_of(point, readings).into(),
            term: at.clone(),
        }
        .into()),
    }
}

/// Test builds: what an evaluator's open points give in a run's reading scope.
#[cfg(test)]
pub(crate) mod open_point_scopes {
    use super::{BuiltinError, BuiltinResult, HookResult};
    use crate::open_point::{OpenPoint, ParameterReading, ReadingMode, ReadingScope};
    use crate::stop::Unwind;

    /// What `evaluation` gives in a run's scope of reading mode `mode`: its result and the
    /// readings the scope recorded, or the open point at which it stopped (each hook stops at
    /// one point; a stop at a set of several fails the test).
    pub(crate) fn in_mode(
        mode: ReadingMode,
        evaluation: impl FnOnce() -> HookResult<BuiltinResult>,
    ) -> Result<(BuiltinResult, Vec<ParameterReading>), OpenPoint> {
        let scope = ReadingScope::enter(mode);
        match evaluation() {
            Ok(result) => Ok((result, scope.readings())),
            Err(Unwind::Fail(failure)) => match *failure {
                BuiltinError::OpenPoint { points, .. } => {
                    Err(points.single().expect("a hook stops at one point"))
                }
                failure => panic!("the evaluation failed: {failure:?}"),
            },
            Err(Unwind::Stop(stop)) => panic!("the evaluation stopped: {stop:?}"),
        }
    }

    /// What `evaluation` gives in a scope of reading mode `mode`, for a step that reports no
    /// stop as an error (a decider answering no where it is not read): its result, the readings
    /// the scope recorded, and the point the scope was opened at, if any. The readings the
    /// evaluation noted as facts of the path, which a run's leaves list, are the scope's
    /// (asserted): no reading reaches the path that the scope did not record, nor the reverse.
    pub(crate) fn in_scope<T>(
        mode: ReadingMode,
        evaluation: impl FnOnce() -> T,
    ) -> (
        T,
        Vec<ParameterReading>,
        Option<crate::open_point::OpenPoints>,
    ) {
        use crate::path_facts::PathFact;
        let scope = ReadingScope::enter(mode);
        let (result, facts) = crate::path_facts::collect(evaluation);
        let noted: Vec<_> = facts
            .all()
            .into_iter()
            .filter_map(|fact| match fact {
                PathFact::ParameterReading(reading) => Some(reading),
                _ => None,
            })
            .collect();
        let readings = scope.readings();
        assert_eq!(noted, readings, "the path's readings are the scope's");
        (result, readings, scope.opened())
    }

    /// `evaluation`, whose answer rests on `reading` of `point`, asks the point only where it
    /// answers ([`in_scope`]). Where it gives `answer` (`Some`), a default-mode run takes
    /// `reading`, records it and gives the answer, and a strict run stops at the point and gives
    /// `none`; where it answers nothing (`answer` is `None`), both give `none`, a default-mode
    /// run records nothing, and a strict run does not stop.
    pub(crate) fn assert_reads_only_where_answering<T: Clone + std::fmt::Debug + PartialEq>(
        point: OpenPoint,
        reading: &'static str,
        answer: Option<T>,
        none: T,
        evaluation: impl Fn() -> T,
    ) {
        let default = in_scope(ReadingMode::Default, &evaluation);
        let strict = in_scope(ReadingMode::Strict, &evaluation);
        match answer {
            Some(answer) => {
                assert_eq!(
                    default,
                    (answer, vec![ParameterReading::of(point, reading)], None),
                    "default"
                );
                assert_eq!(strict, (none, Vec::new(), Some(point.into())), "strict");
            }
            None => {
                assert_eq!(default, (none.clone(), Vec::new(), None), "default");
                assert_eq!(strict, (none, Vec::new(), None), "strict");
            }
        }
    }

    /// `evaluation` at the open point `point`: a strict run stops there, and a default-mode run
    /// takes `reading` of it, records it, and gives `expected`.
    pub(crate) fn assert_reads(
        point: OpenPoint,
        reading: &'static str,
        expected: &BuiltinResult,
        evaluation: impl Fn() -> HookResult<BuiltinResult>,
    ) {
        assert_eq!(
            in_mode(ReadingMode::Strict, &evaluation),
            Err(point),
            "strict"
        );
        assert_eq!(
            in_mode(ReadingMode::Default, &evaluation),
            Ok((expected.clone(), vec![ParameterReading::of(point, reading)])),
            "default"
        );
    }
}

/// [`at_open_point`] where the reading `absent` of `point`'s parameter gives the application no
/// value ([`Undefinedness::Stated`] under that reading), and each reading of `nothing` states
/// nothing of the application at every instance of the site ([`Stated::Nothing`]: its entry
/// says it is as `rest` leaves it there): the reading the parameter's choice takes is read as
/// [`at_open_point`] says. Any other reading leaves the application unevaluated with its
/// definedness unknown, which is `rest`'s answer.
fn absent_at_open_point(
    point: crate::open_point::OpenPoint,
    absent: &'static str,
    nothing: &[&'static str],
    at: &Term,
) -> HookResult<BuiltinResult> {
    let reading = crate::open_point::chosen_reading(point, false);
    at_open_point(point, &[reading], at, || match reading? {
        taken if taken == absent => {
            Some(Stated::Answer(BuiltinResult::Bottom(Undefinedness::Stated)))
        }
        taken if nothing.contains(&taken) => Some(Stated::Nothing),
        _ => None,
    })
}

/// A collection hook's `answer`, computed by term identity, where it rests on reading each of
/// `rests_on` as at most one element (a key replaced or removed in place, an element removed
/// with every element of it): the answer where it has one and each term is read so
/// ([`Term::at_most_one_element_read`]: a hookless literal's sentence (b) of
/// kk:t440-hookless-token-dv, a constructor's `one-value` of kk:t400), `None` otherwise. The
/// hook computes its answer first and collects the terms it rests on, and they are asked here,
/// only once the answer is settled: an application the hook leaves unevaluated for another
/// cause (a result that does not fit the declared collection) rests on no reading, so a strict
/// run does not stop there and a default-mode run records nothing. The sibling of
/// `answer_reading_one_values`, which asks `one-value` alone.
fn answer_reading_one_elements<'a>(
    answer: Option<Term>,
    rests_on: impl IntoIterator<Item = &'a Term>,
) -> Option<Term> {
    answer.filter(|_| rests_on.into_iter().all(Term::at_most_one_element_read))
}

/// A collection hook's `answer` where it rests on kk:t440-hookless-token-dv's sentences
/// wherever `holds_hookless` (the operands hold hookless literals that the answer compares):
/// the answer where it has one and the point is read there (`crate::hookless::decides`),
/// `None` otherwise. Asked only once the answer is settled, as at
/// [`answer_reading_one_elements`].
fn answer_reading_hookless(answer: Option<Term>, holds_hookless: bool) -> Option<Term> {
    answer.filter(|_| !holds_hookless || crate::hookless::decides().is_some())
}

/// What `compute` gives, asking the readings it rests on only where it answers (`answers`).
/// It is computed provisionally (`open_point::provisionally`), taking what a default-mode run
/// takes and asking nothing of the enclosing scope; the points it met come back unasked. Where
/// it gives no answer (a later pair of a decider's loop undecided, a result refused), they are
/// never asked, in any mode: nothing is recorded and a strict run does not stop where the hook
/// answers nothing. Where it answers, they are asked (`PendingReads::record`): a default-mode
/// run takes each, records it and notes it on the path, as had `compute` asked it there, and the
/// result is given, the work done once. Where the enclosing scope would not take them all (a
/// strict run's, a withholding one), `compute` runs again in it, asking each as it meets it, as
/// it always did: a strict run stops at the first, and work that holds in every reading
/// withholds.
pub(crate) fn asked_once_settled<T>(
    answers: impl FnOnce(&T) -> bool,
    mut compute: impl FnMut() -> T,
) -> T {
    // The answers of `constructors-unless-equated` where it states nothing
    // (`open_point::default_silent_since`) stand only where their asks are recorded: dropped or
    // asked again, they are forgotten.
    let silent = crate::open_point::default_silent_mark();
    let (value, pending) = crate::open_point::provisionally(&mut compute);
    if pending.is_empty() {
        return value;
    }
    if !answers(&value) {
        crate::open_point::forget_default_silent_since(silent);
        return value;
    }
    if pending.record() {
        return value;
    }
    crate::open_point::forget_default_silent_since(silent);
    compute()
}

/// What `compare` decides of one pair, and whether, deciding nothing, it took
/// `constructors-unless-equated` at a separation that reading states nothing of while
/// `no-confusion` states it (`open_point::default_silent_since`,
/// `head::ConstructorGround::DefaultStatesNothing`): such a pair is undecided under the
/// reading taken, and decided apart under `no-confusion`. A decider over several pairs
/// (`asked_once_settled`) that finds every other pair decided gives an answer open under the
/// reading taken, which rests on it, so it is asked (ruling a8 2026-12-01); a pair undecided
/// otherwise leaves the decider undecided asking nothing.
pub(super) fn undecided_by_default_silence<T: Decided>(compare: impl FnOnce() -> T) -> (T, bool) {
    let mark = crate::open_point::default_silent_mark();
    let decision = compare();
    let silent = !decision.decided() && crate::open_point::default_silent_since(mark);
    (decision, silent)
}

/// A comparison's outcome, decided or not ([`undecided_by_default_silence`]).
pub(super) trait Decided {
    fn decided(&self) -> bool;
}

impl Decided for bool {
    /// `true`: shown apart; `false` leaves the pair undecided.
    fn decided(&self) -> bool {
        *self
    }
}

impl<T> Decided for Option<T> {
    fn decided(&self) -> bool {
        self.is_some()
    }
}

/// Whether a hook's evaluation gives an answer: a value, `\bottom`, an effect, a failure, or the
/// application left unevaluated as a reading's answer ([`UnsupportedHookReason::Unspecified`]).
/// An application not evaluated (`NotApplicable`) or refused for another cause (a result above
/// the cap, an argument out of krust's range) gives none.
pub(crate) fn gives_an_answer(result: &HookResult<BuiltinResult>) -> bool {
    match result {
        Ok(BuiltinResult::NotApplicable) => false,
        Ok(BuiltinResult::Unsupported(reason)) => {
            matches!(reason, UnsupportedHookReason::Unspecified { .. })
        }
        _ => true,
    }
}

/// Whether `hook` applied to `arguments` depends on collection-member-order
/// (kk:t451-collection-member-order): `SET.choice`, `MAP.choice`, `SET.set2list`,
/// `MAP.keys_list` or `MAP.values` applied to a collection that stores two or more items,
/// except `values` of a closed map whose values are all one term, whose listing is that term
/// once per binding in every order ([`map::values_are_one_term`]). `false` elsewhere, and at a
/// collection of fewer stored items (with an opaque rest it may hold one member, so the
/// application waits for an instance).
fn member_order_site(hook: &str, arguments: &[Term]) -> bool {
    match hook {
        "SET.choice" | "SET.set2list" => set::member_order_site(arguments),
        "MAP.values" if map::values_are_one_term(arguments) => false,
        "MAP.choice" | "MAP.keys_list" | "MAP.values" => map::member_order_site(arguments),
        _ => false,
    }
}

/// An execution's outcome at the open point collection-member-order
/// (kk:t451-collection-member-order; kk:t206-collection-order-choice (3) and (5)): `hook` of a
/// collection that stores two or more items ([`member_order_site`]).
///
/// The text gives the application exactly one value, a member of the collection or a listing of
/// it, the same for the same collection (the hooks are functions of the collection alone), and
/// names none: which member, or which order, differs between the interpretations of every
/// reading of the point, `value-order` included, whose one total order on `KItem` is one the
/// interpretation fixes and the text does not name. So no value krust could compute holds in
/// every model, while the application itself denotes the right element in each one. The outcome
/// is the application left unevaluated, the end it gives in every model of every reading
/// (ruling a8, 2026-11-30): it rests on no reading, so in every mode, scope and seed nothing is
/// recorded and nothing stops, and an evaluation that reads only the application's definedness
/// (`crate::path_facts::suspend`) reads this same outcome.
///
/// The application left unevaluated is `defined` only where the collection is defined by its own
/// construction (`arguments_defined`). Application is pointwise: a collection one of whose items
/// denotes nothing denotes nothing, and so does its `choice` or listing, in every reading, so
/// over a residual partial application among the items (or a map's values) the application's
/// definedness is that item's, which the point does not decide. At a defined collection of two
/// or more members the application is defined, whatever its symbol's declaration says: the
/// collection has a member and a listing.
///
/// The marks `order` and `item` ([`ChosenClass::Order`], [`ChosenClass::Item`]) are not noted
/// by an execution: no value is taken. Outside an execution those classes still say why the
/// application is left unevaluated (`Proof`).
fn member_order(hook: &str) -> BuiltinResult {
    let point = crate::open_point::OpenPoint::COLLECTION_MEMBER_ORDER;
    BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
        detail: format!(
            "{hook} of two or more items is one member or listing that K's text names none of \
             (the open point {point}), so the application itself is its value in every model"
        ),
        defined: arguments_defined(),
        defined_at_defined_arguments: true,
        at_a_silence: false,
        point: Some(point),
    })
}

/// Whether an evaluator's open point is answered at the application itself (every point a
/// hook's evaluator answers through [`at_open_point`]), so that its failure names the
/// application rather than the argument holding it.
fn answered_at_the_application(point: crate::open_point::OpenPoint) -> bool {
    use crate::open_point::OpenPoint;
    [
        OpenPoint::INT_POW_NEGATIVE,
        OpenPoint::INT_POWMOD_NEGATIVE,
        OpenPoint::LIST_OFF_RANGE,
        OpenPoint::LIST_MINT_VARIANTS_OFF_RANGE,
        OpenPoint::MINT_DIVISION_BY_ZERO,
        OpenPoint::STRING_SURROGATE_CODE_POINTS,
        OpenPoint::MINT_KORE_WIDTH,
        OpenPoint::STRING_TO_TOKEN_NO_ELEMENT,
        OpenPoint::COLLECTION_ORDER_AND_CHOICE,
        OpenPoint::COLLECTION_MEMBER_ORDER,
        OpenPoint::FLOAT_FORMAT_NONPOSITIVE_FIELD,
        OpenPoint::FLOAT_MIN_VALUE_OFF_DOMAIN,
        OpenPoint::FLOAT_THIN_FORMAT_FINITE_DATA,
        // kk:t397-functional-attribute-alone's `functional-axiom` states the application's one
        // value, so an evaluator's stop at its point names the application, not an argument.
        OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING,
        OpenPoint::FLOAT_INEXACT_CONVERSION,
        OpenPoint::RAT2FLOAT_ABOVE_RANGE,
        OpenPoint::FLOAT_INEXACT_ARITHMETIC_ROUNDING,
        OpenPoint::FLOAT_EXP_SIN_COS_ATAN_ROUNDING,
        OpenPoint::FLOAT_TRANSCENDENTAL_ROUNDING,
        OpenPoint::FLOAT_ROOT_INEXACT_ROUNDING,
        OpenPoint::FLOAT_ROOT_NAN_OPERAND,
        OpenPoint::FLOAT_ROOT_INFINITE_OPERAND,
        OpenPoint::FLOAT_ROOT_ZERO_SIGN,
        OpenPoint::FLOAT_MAX_MIN_NAN_OPERAND,
        OpenPoint::FLOAT_ROUND_NAN_OPERAND,
        OpenPoint::FLOAT_TRANSCENDENTAL_NAN_OPERAND,
        OpenPoint::FLOAT_MAX_MIN_INFINITE_OPERAND,
        OpenPoint::FLOAT_ROUND_INFINITE_OPERAND,
        OpenPoint::FLOAT_LOG_INFINITY,
        OpenPoint::FLOAT_ARITH_INFINITE_OPERAND,
        OpenPoint::FLOAT_ARITH_INFINITE_DIVISOR,
        OpenPoint::FLOAT_ZERO_TIMES_INFINITY,
        OpenPoint::FLOAT_ARITH_INDETERMINATE,
        OpenPoint::ATAN2_ARGUMENT_ORDER,
        OpenPoint::FLOAT_ATAN2_IRRATIONAL_ROUNDING,
        OpenPoint::FLOAT_REM_ZERO_RESULT_SIGN,
        OpenPoint::FLOAT_REM_ZERO_DIVISOR,
        OpenPoint::FLOAT_REM_INFINITE_DIVIDEND,
        OpenPoint::FLOAT_REM_INFINITE_DIVISOR,
        OpenPoint::FLOAT_REM_NAN_OPERAND,
        OpenPoint::FLOAT_ARITH_NAN_OPERAND,
        OpenPoint::FLOAT_ARITH_MIXED_FORMATS,
        OpenPoint::FLOAT_TO_INT_NON_FINITE,
        OpenPoint::RANDOM_AND_UUID_RESULTS,
        OpenPoint::BYTES_TO_INT_EMPTY,
        OpenPoint::REPLACEAT_END_BOUND,
        OpenPoint::BYTES_NEGATIVE_START,
        OpenPoint::REPLACEAT_EMPTY_OFF_RANGE,
    ]
    .contains(&point)
}

/// `B ^Int E` (or the power inside `B ^%Int E C`) at a negative exponent, the open point
/// `point` (int-pow-negative, int-powmod-negative): the reading the parameter's policy takes at
/// `B`, and the integer power it states there, if any. Under `integer-power` the power at
/// `|B| = 1` is `1 / B^n`, 1 or -1 by the parity of the exponent, and is stated nowhere else;
/// under `no-value` it has no value. `stated-value-else-none` takes the reading that states a
/// value, at `|B| = 1` (kk:t202-int-pow-negative (6)).
fn negative_power(
    point: crate::open_point::OpenPoint,
    base: &BigInt,
    exponent: &BigInt,
) -> (Option<&'static str>, Option<Option<BigInt>>) {
    let unit = base.magnitude().is_one();
    let reading = crate::open_point::chosen_reading(point, unit);
    let power = match reading {
        Some(crate::open_point::INTEGER_POWER) => Some(unit.then(|| {
            let odd = (exponent & BigInt::one()).is_one();
            if base.sign() == Sign::Minus && odd {
                -BigInt::one()
            } else {
                BigInt::one()
            }
        })),
        Some(crate::open_point::NO_VALUE) => Some(None),
        _ => None,
    };
    (reading, power)
}

/// The `Source` attribute of a sentence of k-rust's embedded `domains.md`
/// (`k_rust::builtin::embedded`).
const EMBEDDED_DOMAINS: &str = "Source(krust-builtin://domains.md)";

/// The open point a ceil equation states a reading of, where `rule` is one of k-rust's own ceil
/// equations of `^Int` or `^%Int` (AM-12, `domains.md`:3082-3083, read from the embedded
/// `domains.md`, which the sentence's `Source` names): their conditions are the policy's
/// readings of int-pow-negative and int-powmod-negative at a negative exponent
/// (kk:t202-int-pow-negative, kk:t208-int-powmod-negative), no statement of K's text. Any
/// other ceil equation, one a definition writes for those symbols included, is an axiom of the
/// definition and names no point (`None`).
pub(crate) fn builtin_power_ceil_equation(
    rule: &crate::rule::RewriteRule,
) -> Option<crate::open_point::OpenPoint> {
    use crate::open_point::OpenPoint;
    if !rule
        .attributes
        .origins
        .iter()
        .any(|origin| origin.source.as_deref() == Some(EMBEDDED_DOMAINS))
    {
        return None;
    }
    let TermKind::Application { symbol, .. } = rule.lhs.kind() else {
        return None;
    };
    match symbol.attributes.hook.as_deref() {
        Some("INT.pow") => Some(OpenPoint::INT_POW_NEGATIVE),
        Some("INT.powmod") => Some(OpenPoint::INT_POWMOD_NEGATIVE),
        _ => None,
    }
}

/// The open point an application of `^Int` or `^%Int` may be at, and the readings the policy
/// takes at its base ([`negative_power`]): `None` for any other term and for an exponent that
/// is a non-negative integer.
///
/// The point is the hook's, at integers: it is found wherever the hook computes, at every
/// argument sort `definition` gives the integers by its hook
/// ([`BackendDefinition::has_domain`]), the builtin's name or another (`SortN` hooked
/// `INT.Int`), since the hook's evaluation reads its arguments there ([`reads_as_builtin`]) and
/// its answer at a negative exponent rests on the point there as at `SortInt`. The literals
/// are read as that evaluation reads them, in the definition's sorts ([`HookSorts`]). `None`
/// where an argument's sort is not the integers, as at a `SortInt` declared without the hook
/// `INT.Int` (kk:t405-hook-attribute D): the hook does not compute there (the evaluation entry
/// declines such arguments), and the exponent's text, `-1` included, is a value of a sort with
/// no hook, no negative integer.
pub(crate) fn power_point(
    definition: &crate::definition::BackendDefinition,
    term: &Term,
) -> Option<(crate::open_point::OpenPoint, Vec<Option<&'static str>>)> {
    use crate::open_point::{OpenPoint, chosen_reading};
    let TermKind::Application {
        symbol, arguments, ..
    } = term.kind()
    else {
        return None;
    };
    let point = match symbol.attributes.hook.as_deref() {
        Some("INT.pow") if arguments.len() == 2 => OpenPoint::INT_POW_NEGATIVE,
        Some("INT.powmod") if arguments.len() == 3 => OpenPoint::INT_POWMOD_NEGATIVE,
        _ => return None,
    };
    if !arguments
        .iter()
        .all(|argument| definition.has_domain(&argument.sort(), DomainKind::Int))
    {
        return None;
    }
    let _sorts = HookSorts::enter(Some(definition.sort_table()));
    if read_int(&arguments[1]).is_some_and(|exponent| exponent.sign() != Sign::Minus) {
        return None;
    }
    let readings = match read_int(&arguments[0]) {
        Some(base) => vec![chosen_reading(point, base.magnitude().is_one())],
        None => {
            let (unit, other) = (chosen_reading(point, true), chosen_reading(point, false));
            if unit == other {
                vec![unit]
            } else {
                vec![unit, other]
            }
        }
    };
    Some((point, readings))
}

/// Whether the ceil equation `rule` may state `term`'s definedness here. k-rust's own ceil
/// equations of `^Int` and `^%Int` ([`builtin_power_ceil_equation`]) at an exponent that may be
/// negative ([`power_point`]) are read only where a symbolic decider takes the policy's readings
/// at the base (`open_point::decides_symbolically`: a default-mode scope, which records them);
/// elsewhere that equation is not read, and the definedness every reading gives stands
/// (`definedness::power_domain_in_every_reading` at a symbolic power; at a ground one, which
/// that function leaves to the evaluator, the opaque `\ceil`, which holds in every reading).
/// Every other ceil equation, a definition's own
/// for those symbols included, may be read in every mode, and so may that equation where the
/// application is at no point (an argument of a sort not read as the integers included).
pub(crate) fn ceil_equation_may_state(
    definition: &crate::definition::BackendDefinition,
    rule: &crate::rule::RewriteRule,
    term: &Term,
) -> bool {
    if builtin_power_ceil_equation(rule).is_none() {
        return true;
    }
    match power_point(definition, term) {
        None => true,
        Some((point, readings)) => crate::open_point::decides_symbolically(point, &readings),
    }
}

/// `^Int` with `floor` as the floor of its result bound (`result_size_limit`).
///
/// `domains.md` describes `^Int` as "the exponentiation of two integers", of sort `Int`, and does
/// not declare it `total`. At a non-negative exponent it is the power. At a negative exponent K's
/// text states neither a value nor its absence, for any base (kk:t202-int-pow-negative): the
/// open point int-pow-negative ([`at_open_point`], [`negative_power`]). The integer power under
/// `integer-power` (at `|B| = 1`) is a value; where the reading taken states none, the
/// application has no value only under `no-value` and is left unevaluated otherwise.
fn int_pow_within(arguments: &[Term], floor: u64) -> HookResult<BuiltinResult> {
    expect_arity("INT.pow", arguments, 2)?;
    let Some((mut base, exponent)) = read_int(&arguments[0]).zip(read_int(&arguments[1])) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    if exponent.sign() == Sign::Minus {
        let point = crate::open_point::OpenPoint::INT_POW_NEGATIVE;
        let (reading, power) = negative_power(point, &base, &exponent);
        return at_open_point(point, &[reading], &arguments[1], || {
            Some(match power? {
                Some(power) => Stated::Answer(BuiltinResult::Value(int_term(power))),
                None if reading == Some(crate::open_point::NO_VALUE) => {
                    Stated::Answer(BuiltinResult::Bottom(Undefinedness::Stated))
                }
                // `integer-power` at `|A| != 1`: "elsewhere as under rest"
                // (t202-int-pow-negative/entry.toml:96).
                None => Stated::Nothing,
            })
        });
    }
    if base.is_one() {
        return Ok(BuiltinResult::Value(int_term(BigInt::one())));
    }
    if base == -BigInt::one() {
        // The parity of the two's complement.
        let odd = (&exponent & BigInt::one()).is_one();
        return Ok(BuiltinResult::Value(int_term(if odd {
            -BigInt::one()
        } else {
            BigInt::one()
        })));
    }
    if exponent.is_zero() {
        return Ok(BuiltinResult::Value(int_term(BigInt::one())));
    }
    if base.is_zero() {
        return Ok(BuiltinResult::Value(int_term(BigInt::zero())));
    }
    let limit = result_size_limit(floor, base.bits().saturating_add(exponent.bits()));
    // Described only when refused, by the operands' sizes (`describe_int`).
    let too_large = |base: String| {
        Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::ResultTooLarge {
                detail: format!(
                    "{base} ^Int {} needs more than {limit} bits",
                    describe_int(&exponent)
                ),
            },
        ))
    };
    let Some(mut remaining) = exponent.to_u64() else {
        return too_large(describe_int(&base));
    };
    let size = power_size(&base, remaining, limit);
    if size == PowerSize::TooLarge {
        return too_large(describe_int(&base));
    }
    // The base is squared in place below; an undecided size is checked after computing.
    let undecided_base = (size == PowerSize::Undecided).then(|| describe_int(&base));
    let mut result = BigInt::one();
    while remaining != 0 {
        crate::stop::check()?;
        if remaining & 1 == 1 {
            result *= &base;
        }
        remaining >>= 1;
        if remaining != 0 {
            base = &base * &base;
        }
    }
    // Only an `Undecided` size gets here above the bound.
    if let Some(base) = undecided_base
        && result.bits() > limit
    {
        return too_large(base);
    }
    Ok(BuiltinResult::Value(int_term(result)))
}

fn int_powmod(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("INT.powmod", arguments, 3)?;
    let Some((base, exponent, modulus)) = read_int(&arguments[0])
        .zip(read_int(&arguments[1]))
        .zip(read_int(&arguments[2]))
        .map(|((base, exponent), modulus)| (base, exponent, modulus))
    else {
        return Ok(BuiltinResult::NotApplicable);
    };
    // `A ^%Int B C` is equal in value to `(A ^Int B) %Int C` (kk:t203-int-powmod (1)): the
    // remainder of the t-division of the power by `C`, whose sign is that of the power, and
    // none at `C = 0`, whatever `A` and `B` (kk:t203-int-powmod (3)-(4), kk:t31-int-division).
    // `%` on `BigInt` is that remainder: it rounds the quotient towards zero, by `C` as signed.
    if modulus.is_zero() {
        return Ok(BuiltinResult::Bottom(Undefinedness::Stated));
    }
    // At a negative exponent the power is kk:t202-int-pow-negative's open question, and with it
    // the remainder (kk:t208-int-powmod-negative): the open point int-powmod-negative, whose
    // policy picks as int-pow-negative's does at the same base and exponent ([`negative_power`]).
    // Where the reading taken states the power, the value is its remainder; where it states
    // none, the remainder has no value under `no-value` and is left unevaluated otherwise.
    if exponent.sign() == Sign::Minus {
        let point = crate::open_point::OpenPoint::INT_POWMOD_NEGATIVE;
        let (reading, power) = negative_power(point, &base, &exponent);
        return at_open_point(point, &[reading], &arguments[1], || {
            Some(match power? {
                Some(power) => Stated::Answer(BuiltinResult::Value(int_term(power % &modulus))),
                None if reading == Some(crate::open_point::NO_VALUE) => {
                    Stated::Answer(BuiltinResult::Bottom(Undefinedness::Stated))
                }
                // `integer-power` at `|A| != 1`: "elsewhere as under rest"
                // (t208-int-powmod-negative/entry.toml:35).
                None => Stated::Nothing,
            })
        });
    }
    // A caller that bounds the results it uses (`result_bound`, the constant fold) also bounds
    // the work it pays for one. The square-and-multiply loop below takes, per bit of the exponent,
    // up to two products of values below the modulus and a reduction of each by the modulus, a
    // division of a value of twice the modulus' length; counted in the schoolbook way, a product
    // is the square of the modulus' bit length in bit operations and a reduction a small multiple
    // of one. The budget, a sixteenth of the bound squared (2^36 for the fold's 2^20-bit bound,
    // the work of a 4096-bit RSA exponentiation), keeps the whole loop near the cost of one
    // product of two values of the bound. Beyond it the application is not evaluated here; the
    // result itself is below the modulus, so only the work is bounded. An evaluation without a
    // bound, as in an execution, computes it.
    if let Some(bound) = result_bound()
        && exponent
            .bits()
            .saturating_mul(modulus.bits().saturating_mul(modulus.bits()))
            > bound.saturating_mul(bound) / 16
    {
        return Ok(BuiltinResult::NotApplicable);
    }
    // Each reduction below is the t-division remainder by `C`: congruent to what it reduces
    // modulo `C`, of magnitude below `|C|`, and of its sign or 0. So `result` stays congruent to
    // the power it stands for and of that power's sign, or is 0 where `C` divides that power,
    // and the last reduction is the one remainder with those properties: `(A ^Int B) %Int C`.
    // Invariant: after the step for bit `index`, `result` is `base^(exponent mod 2^(index+1))`
    // and `base` the original base to the power `2^(index+1)`, both reduced by the modulus; the
    // exponent is read by bit index, so a step costs no work proportional to its length.
    let mut base = base % &modulus;
    let mut result = BigInt::one();
    let bits = exponent.bits();
    for index in 0..bits {
        crate::stop::check()?;
        if exponent.bit(index) {
            result = (result * &base) % &modulus;
        }
        if index + 1 < bits {
            base = (&base * &base) % &modulus;
        }
    }
    // At `B = 0` the loop runs no step and the power is 1, whose remainder by `C = ±1` is 0.
    Ok(BuiltinResult::Value(int_term(result % modulus)))
}

fn int_log2(arguments: &[Term]) -> HookResult<BuiltinResult> {
    expect_arity("INT.log2", arguments, 1)?;
    let Some(value) = read_int(&arguments[0]) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    if value <= BigInt::zero() {
        return Ok(BuiltinResult::Bottom(Undefinedness::Stated));
    }
    Ok(BuiltinResult::Value(int_term(BigInt::from(
        value.bits() - 1,
    ))))
}

fn int_shift(hook: &str, arguments: &[Term], right: bool) -> HookResult<BuiltinResult> {
    int_shift_within(hook, arguments, right, bounded_floor(MAX_INT_RESULT_BITS))
}

/// `<<Int` (or `>>Int`, when `right`) with `floor` as the floor of a left shift's result bound
/// (`result_size_limit`).
fn int_shift_within(
    hook: &str,
    arguments: &[Term],
    right: bool,
    floor: u64,
) -> HookResult<BuiltinResult> {
    expect_arity(hook, arguments, 2)?;
    let Some((value, amount)) = read_int(&arguments[0]).zip(read_int(&arguments[1])) else {
        return Ok(BuiltinResult::NotApplicable);
    };
    // Shifting by a negative quantity is undefined (`#False` in `domains.md`) for both shifts.
    if amount.sign() == Sign::Minus {
        return Ok(BuiltinResult::Bottom(Undefinedness::Stated));
    }
    let shifts_left = !right;
    let limit = result_size_limit(floor, value.bits().saturating_add(amount.bits()));
    let too_large = || {
        Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::ResultTooLarge {
                detail: format!(
                    "{} <<Int {} needs more than {limit} bits",
                    describe_int(&value),
                    describe_int(&amount)
                ),
            },
        ))
    };
    if shifts_left
        && !value.is_zero()
        && amount
            .to_u64()
            .and_then(|amount| amount.checked_add(value.bits()))
            .is_none_or(|bits| bits > limit)
    {
        return too_large();
    }
    if let Some(magnitude) = amount.to_usize() {
        let result = if shifts_left {
            value << magnitude
        } else {
            value >> magnitude
        };
        return Ok(BuiltinResult::Value(int_term(result)));
    }
    if !shifts_left {
        return Ok(BuiltinResult::Value(int_term(
            if value.sign() == Sign::Minus {
                -BigInt::one()
            } else {
                BigInt::zero()
            },
        )));
    }
    if value.is_zero() {
        return Ok(BuiltinResult::Value(int_term(BigInt::zero())));
    }
    too_large()
}

/// The arguments of a bit-range hook (`INT.bitRange`, `INT.signExtendBitRange`): the integer,
/// the index and the length, or `None` when one of them is not an `Int` domain value.
fn bit_range_arguments(
    hook: &str,
    arguments: &[Term],
) -> HookResult<Option<(BigInt, BigInt, BigInt)>> {
    expect_arity(hook, arguments, 3)?;
    let [value, index, length] = arguments else {
        unreachable!()
    };
    Ok(read_int(value)
        .zip(read_int(index))
        .zip(read_int(length))
        .map(|((value, index), length)| (value, index, length)))
}

/// `value >>Int amount` for a natural `amount`: the floor of `value / 2^amount`, which is 0 or
/// -1 by the sign of `value` once the amount exceeds a machine word.
fn floor_shift(value: &BigInt, amount: &BigInt) -> BigInt {
    match amount.to_usize() {
        Some(amount) => value >> amount,
        None if value.sign() == Sign::Minus => -BigInt::one(),
        None => BigInt::zero(),
    }
}

/// `bitRangeInt(I, IDX, LEN)`, the `LEN` bits of `I`'s two's complement from bit `IDX` read as
/// an unsigned number: the value of its `domains.md` equation `(I >>Int IDX) modInt (1 <<Int
/// LEN)` (module `INT`). That right-hand side shifts by `IDX` and by `LEN`, and a shift by a
/// negative amount is `#False`, so the hook is undefined for a negative index or length.
///
/// A nonnegative `I >>Int IDX` is at most its own size whatever `LEN`. A negative one leaves
/// `LEN` bits, a run of ones up to the top of the range, so the result, not the equation's
/// `1 <<Int LEN`, is bounded as a `<<Int` result is (`result_size_limit` of the arguments'
/// total size): above it, `|I >>Int IDX| < 2^(LEN - 1)` and the result has exactly `LEN` bits.
fn int_bit_range(arguments: &[Term]) -> HookResult<BuiltinResult> {
    let hook = "INT.bitRange";
    let Some((value, index, length)) = bit_range_arguments(hook, arguments)? else {
        return Ok(BuiltinResult::NotApplicable);
    };
    if index.sign() == Sign::Minus || length.sign() == Sign::Minus {
        return Ok(BuiltinResult::Bottom(Undefinedness::Stated));
    }
    let shifted = floor_shift(&value, &index);
    let range = length.to_u64().unwrap_or(u64::MAX);
    if shifted.sign() != Sign::Minus && shifted.bits() <= range {
        return Ok(BuiltinResult::Value(int_term(shifted)));
    }
    // A nonnegative value longer than the range is masked to LEN bits, fewer than it has; a
    // negative one leaves a result of LEN bits, computed only within the result bound.
    let limit = result_size_limit(
        bounded_floor(MAX_INT_RESULT_BITS),
        value
            .bits()
            .saturating_add(index.bits())
            .saturating_add(length.bits()),
    );
    let Some(range) = usize::try_from(range)
        .ok()
        .filter(|_| shifted.sign() != Sign::Minus || range <= limit)
    else {
        return Ok(BuiltinResult::Unsupported(
            UnsupportedHookReason::ResultTooLarge {
                detail: format!(
                    "bitRangeInt({}, {}, {}) needs more than {limit} bits",
                    describe_int(&value),
                    describe_int(&index),
                    describe_int(&length)
                ),
            },
        ));
    };
    Ok(BuiltinResult::Value(int_term(
        shifted & ((BigInt::one() << range) - 1u8),
    )))
}

/// `signExtendBitRangeInt(I, IDX, LEN)`, the `LEN` bits of `I`'s two's complement from bit
/// `IDX` read as a `LEN`-bit two's-complement number: the value of its `domains.md` equation
/// `(bitRangeInt(I, IDX, LEN) +Int H) modInt (1 <<Int LEN) -Int H`, `H = 1 <<Int (LEN -Int 1)`
/// (module `INT`), the residue of `I >>Int IDX` modulo `2^LEN` in `[-2^(LEN - 1), 2^(LEN - 1))`.
/// That right-hand side shifts by `IDX`, `LEN` and `LEN - 1`, and a shift by a negative amount
/// is `#False`, so the hook is undefined for a negative index and for a length below 1. The
/// result is never larger than `I >>Int IDX`, so it is computed whatever the length.
fn int_sign_extend_bit_range(arguments: &[Term]) -> HookResult<BuiltinResult> {
    let hook = "INT.signExtendBitRange";
    let Some((value, index, length)) = bit_range_arguments(hook, arguments)? else {
        return Ok(BuiltinResult::NotApplicable);
    };
    if index.sign() == Sign::Minus || length.sign() != Sign::Plus {
        return Ok(BuiltinResult::Bottom(Undefinedness::Stated));
    }
    let shifted = floor_shift(&value, &index);
    let range = length.to_u64().unwrap_or(u64::MAX);
    // A magnitude of fewer than LEN bits lies in the signed range.
    if shifted.bits() < range {
        return Ok(BuiltinResult::Value(int_term(shifted)));
    }
    // Otherwise LEN is at most the shifted value's size, so the masks are no larger than it.
    let range = usize::try_from(range).expect("a length within an integer's size fits usize");
    let modulus = BigInt::one() << range;
    let low = shifted & (&modulus - 1u8);
    Ok(BuiltinResult::Value(int_term(
        if low.bit(range as u64 - 1) {
            low - modulus
        } else {
            low
        },
    )))
}

/// `#if C #then T #else E #fi` on a literal `C`: the operand `C` selects. The application is
/// strict, so its value is that operand under the definedness of the other one
/// (docs/compatibility.md, "Conditionals and Boolean connectives are strict"), which the
/// simplifier states as a deferred atom without evaluating the discarded operand
/// (`simplify::hook_argument_definedness`, `crate::deferred`; docs/compatibility.md,
/// "Conditionals evaluate only the operand they select").
fn kequal_ite(arguments: &[Term]) -> HookResult<Option<Term>> {
    expect_arity("KEQUAL.ite", arguments, 3)?;
    let [condition, then_value, else_value] = arguments else {
        unreachable!()
    };
    // The condition is a Boolean at every sort hooked `BOOL.Bool`, whatever its name
    // (kk:t405-hook-attribute D), as `read_bool` reads it.
    let condition_sort = condition.sort();
    if !reads_as_builtin(&condition_sort, BuiltinSort::Bool, DomainKind::Bool) {
        return Err(BuiltinError::UnexpectedSort {
            hook: "KEQUAL.ite".into(),
            expected: Sort::builtin(BuiltinSort::Bool),
            actual: condition_sort,
        }
        .into());
    }
    if then_value.sort() != else_value.sort() {
        return Err(BuiltinError::AlternativeSortsDiffer {
            then_sort: then_value.sort(),
            else_sort: else_value.sort(),
        }
        .into());
    }
    Ok(match read_bool(condition) {
        Some(true) => Some(then_value.clone()),
        Some(false) => Some(else_value.clone()),
        None => None,
    })
}

fn kequal(
    arguments: &[Term],
    negate: bool,
    sort_graph: Option<&SortGraph>,
) -> HookResult<Option<Term>> {
    expect_arity(if negate { "KEQUAL.ne" } else { "KEQUAL.eq" }, arguments, 2)?;
    if let (Some(left), Some(right)) = (
        k_sequence_injection(&arguments[0]),
        k_sequence_injection(&arguments[1]),
    ) {
        match match_injection_equality(sort_graph, left, right) {
            Some(
                InjectionEquality::Direct(left, right) | InjectionEquality::Split(left, right),
            ) => {
                return Ok(evaluate_equality(&left, &right, sort_graph)
                    .map(|equal| bool_term(equal != negate)));
            }
            Some(InjectionEquality::Distinct) => return Ok(Some(bool_term(negate))),
            // A cell and its collection (`cell-below-its-collection`): the two items may be one
            // value though their roots differ, so they are not compared by root either.
            Some(InjectionEquality::Withheld) => return Ok(None),
            Some(InjectionEquality::Unknown) | None => {
                // Items of sorts that may share values: compare the injected operands, which
                // separates two certified normal forms of different heads.
                let (Some(left), Some(right)) = (
                    k_sequence_item(&arguments[0]),
                    k_sequence_item(&arguments[1]),
                ) else {
                    unreachable!("both operands are one-element sequences of an injection")
                };
                return Ok(evaluate_equality(left, right, sort_graph)
                    .map(|equal| bool_term(equal != negate)));
            }
        }
    }
    // Every other pair of operands of one sort is compared whole. `K` is generated by the free
    // constructors `dotk` and `kseq`, so the empty sequence, a sequence of any length and an item
    // of sort `KItem` itself are values like a single injected item; two operands of a function
    // hooked `KEQUAL` on one other sort are values of that sort. Operands of two different sorts
    // (a function hooked `KEQUAL` on `Foo` and `Bar`) spell one value differently, `inj{Bar,
    // Foo}(z())` and `z()`, so their spellings are no evidence and the pair is left undecided.
    if arguments[0].sort() != arguments[1].sort() {
        return Ok(None);
    }
    Ok(evaluate_equality(&arguments[0], &arguments[1], sort_graph)
        .map(|equal| bool_term(equal != negate)))
}

/// R-val: strict hook operands, defined wherever the result exists, denote different
/// values when both are constructor-like and differ syntactically, or when they are apart.
///
/// The operands are of one sort: two constructor-like terms of different sorts may denote one
/// value (`v` and `inj{Val, KItem}(v)`), so a caller compares an item with a collection's
/// elements at a common sort (`collection_item`).
pub(super) fn values_differ(sorts: Option<&SortGraph>, left: &Term, right: &Term) -> bool {
    debug_assert_eq!(
        left.sort(),
        right.sort(),
        "values_differ compares operands of one sort: {left:?} and {right:?}"
    );
    // Two different constructor-like terms holding a value whose separation rests on a reading
    // (a hookless literal, a Float zero token or above-range literal: `head::ReadingPair`) may
    // differ only there: the apartness search decides them, reading the point where no other
    // pair does. Two other different constructor-like terms differ where
    // `Term::constructor_like_terms_separate` separates them, after every cheaper test: it reads
    // kk:t396-ctor-attribute-alone where every route rests on `constructor{}()` alone (ruling a8).
    (left.attributes().constructor_like
        && right.attributes().constructor_like
        && left != right
        && !left.holds_reading_pair_value()
        && !right.holds_reading_pair_value()
        && left.constructor_like_terms_separate(right))
        || crate::definedness::terms_apart_read(sorts, left, right)
}

/// A collection hook's `answer`, computed by term identity, where it rests on reading each of
/// `rests_on` as one element (two occurrences of one term read as one key, element or value):
/// the answer where it has one and each term's at most one value is read
/// ([`Term::at_most_one_element_read`]: kk:t440-hookless-token-dv's sentence (b) at a hookless
/// literal, the point `KEQUAL`'s `true` reads on the same literal, and kk:t400-ctor-functional's
/// `one-value` at a constructor no written sentence states one value of), `None` otherwise.
/// The hook computes its answer first and collects the terms it rests on, and they are asked
/// here, only once the answer is settled: an application the hook leaves unevaluated for
/// another cause (a later undecided binding, a result that does not fit the declared
/// collection) rests on no reading, so a strict run does not stop there and a default-mode run
/// records nothing.
pub(super) fn answer_reading_one_values<'a>(
    answer: Option<Term>,
    rests_on: impl IntoIterator<Item = &'a Term>,
) -> Option<Term> {
    answer.filter(|_| rests_on.into_iter().all(Term::at_most_one_element_read))
}

/// Whether two operands of `KEQUAL` denote equal values, or `None` when that is not decided.
///
/// Two constructor-like terms (values built from free constructors, domain values, injections
/// and collections) are equal exactly when they are the same term. Apart operands differ
/// wherever the strict hook has a result. Otherwise each operand is classified as the value
/// it denotes, with no evidence for an equation head (`NoEvidence`), and
/// the roots decide only when one of them is a free-constructor application and the other is a
/// fixed root too: different roots are different values, and two applications of one
/// free symbol are equal exactly when their arguments are.
fn evaluate_equality(left: &Term, right: &Term, sort_graph: Option<&SortGraph>) -> Option<bool> {
    let equal = equality_by_shape(left, right, sort_graph)?;
    // `true` identifies the element each side denotes with the other's, which holds only where
    // each side denotes one element. That holds of a variable, and of a term in which no
    // constructor's count rests on a reading, whatever the reading. A term holding a
    // constructor no written sentence states one value of denotes one element only under
    // kk:t400-ctor-functional's `one-value` (`Term::constructor_resting_on_one_value`), and a
    // term compared with itself is no exception (ruling a8, which sites ask t400 (3')): under
    // `at-least-one`, `c ==K c` with `c` denoting two elements also compares them with each
    // other. So it is asked here, where the answer rests on it; not read, the application is
    // left unevaluated. A hookless literal's sentence (b) is asked where its pair is compared
    // (`evaluate_hookless_equality`); the other reading pairs' values are one value each in
    // every reading.
    let one_value = || {
        left.constructor_resting_on_one_value()
            .or_else(|| right.constructor_resting_on_one_value())
            .is_none_or(|symbol| symbol.attributes.constructor_one_value_read())
    };
    (!equal || one_value()).then_some(equal)
}

/// [`evaluate_equality`]'s answer before `true` asks what it reads of the operands' value count.
fn equality_by_shape(left: &Term, right: &Term, sort_graph: Option<&SortGraph>) -> Option<bool> {
    if left.holds_reading_pair_value() || right.holds_reading_pair_value() {
        return evaluate_hookless_equality(left, right, sort_graph);
    }
    // Two equal constructor-like terms are one value; two different ones are different values
    // where `Term::constructor_like_terms_separate` separates them, which asks
    // kk:t396-ctor-attribute-alone's `constructors-unless-equated` where every route rests on
    // `constructor{}()` alone and kk:t407-overload-uncovered's row where the difference passes
    // through an overloaded production (ruling a8). Not separated, the pair is undecided: the
    // separation is the only route a constructor-like pair has here.
    if left.attributes().constructor_like && right.attributes().constructor_like {
        return if left == right {
            Some(true)
        } else {
            left.constructor_like_terms_separate(right).then_some(false)
        };
    }
    // Strict hook operands have values. Separate every pair the predicate layer separates,
    // so `a ==K b` is never less decided than `\equals(a, b)`, and on the ground the predicate
    // layer reads (`definedness::terms_apart_read`).
    if crate::definedness::terms_apart_read(sort_graph, left, right) {
        return Some(false);
    }
    evaluate_equality_by_roots(left, right, sort_graph)
}

/// [`evaluate_equality`] of operands one of which holds a hookless literal. A pair of literals of
/// different texts makes the operands different values only under kk:t440-hookless-token-dv's
/// sentence (a), and a literal equal to itself is one value only where it denotes at most one
/// element (sentence (b)): `false` needs the first where no other pair separates the operands,
/// `true` the second where the operands are equal through a literal. Each reads the point
/// ([`crate::hookless`]); a pair that decides in every reading decides first.
///
/// The other values whose separation rests on a reading ([`ReadingPair`]: the two zero tokens
/// of a Float format, a Float pair with an above-range side) are compared here too, through the
/// same pair-level route: `false` at such a pair needs its reading, and a value equal to itself
/// is one value in every reading, so `true` reads nothing there.
fn evaluate_hookless_equality(
    left: &Term,
    right: &Term,
    sort_graph: Option<&SortGraph>,
) -> Option<bool> {
    // A route that separates in every reading of kk:t396 decides here; one that rests on a
    // reading of it, or on none (`ConstructorGround::Unstated`), is left to the comparison by
    // roots below, which reads the ground where it decides.
    if crate::definedness::terms_apart_reading_free(sort_graph, left, right)
        .is_some_and(|apart| ConstructorGround::every_reading(apart.constructor_ground()))
    {
        return Some(false);
    }
    let (equal, rests_on) = hookless_equality_by_roots(left, right, sort_graph);
    match equal {
        Some(equal) if rests_on.is_empty() => Some(equal),
        Some(equal) => rests_on.read_all().then_some(equal),
        None => None,
    }
}

/// What [`hookless_equality_by_roots`] answers for a pair: whether its terms are equal under
/// the readings of the pairs whose separation rests on one (`None` where undecided), and which
/// of those readings the answer rests on (none where it holds in every reading).
type PairAnswer = (Option<bool>, ReadingPairs);

/// Of two sets of readings, each enough for an answer, the one to ask: one holding no
/// above-range pair that krust's pick reads as one infinity comes first, since no reading
/// separates such a pair (`ReadingPair::FloatAboveRangeOneInfinity`).
fn preferred_readings(first: Option<ReadingPairs>, second: ReadingPairs) -> ReadingPairs {
    first.map_or(second, |first| {
        if second.without_above_range() && !first.without_above_range() {
            second
        } else {
            first
        }
    })
}

/// [`evaluate_equality_by_roots`], keeping the pairs of hookless literals: the answer under
/// `distinct-elements` (`None` where undecided), and whether it rests on a hookless literal.
/// `Some(false)` with `false` holds in every reading: some pair differs whatever the literals
/// denote. Nothing here takes a reading; the caller does, from the second component.
///
/// Two collections of one sort are compared as the values they denote ([`compare_collections`]),
/// two sets of one size element by element ([`SetElements`]), whatever the depth of the sets
/// nested in one another. The hook runs between two stack checks of the simplifier on operands of
/// any height, so the comparisons still owed are frames on the heap rather than the native stack:
/// the pair being compared ([`PairFrame`]) above the two sets whose elements asked for it, above
/// the pair those sets are part of, and so on to the operands.
///
/// An element one set holds and the other does not is compared with each element of the other,
/// in both directions, so two one-element sets nested `n` levels deep would compare their
/// innermost elements `2^n` times. A pair's answer is a function of the pair, the sort graph and
/// the work's scope, which one comparison does not change: a reading the pair's comparison asks
/// for (an overload member's decomposition, kk:t407-overload-uncovered) is recorded, or the
/// strict stop opened, the first time it is compared, and the apartness walk restores the note
/// it keeps of hookless literals (`Term::apart_reading_free`). So the answer of a pair whose
/// comparison went through two sets is kept for the rest of the comparison, and sets nested `n`
/// levels deep compare `2n` pairs of sets. The answer of a pair compared without going through
/// sets is not kept: comparing it again costs no more than finding it, and two sets of many
/// literals ask for many such pairs.
fn hookless_equality_by_roots(
    left: &Term,
    right: &Term,
    sort_graph: Option<&SortGraph>,
) -> PairAnswer {
    enum Frame {
        Pair(PairFrame),
        Set(SetElements),
    }
    /// The answer of the frame last finished, for the frame below it.
    enum Finished {
        Pair(PairAnswer),
        Set(CollectionComparison),
    }
    let mut kept = rustc_hash::FxHashMap::<(Term, Term), PairAnswer>::default();
    let mut frames = vec![Frame::Pair(PairFrame::new((left.clone(), right.clone())))];
    let mut finished = None;
    loop {
        match frames
            .last_mut()
            .expect("the operands' frame is the last finished")
        {
            Frame::Pair(pair) => {
                let step = match finished.take() {
                    None => pair.advance(sort_graph),
                    Some(Finished::Set(comparison)) => match pair.take(comparison) {
                        Some(answer) => PairStep::Answer(answer),
                        None => pair.advance(sort_graph),
                    },
                    Some(Finished::Pair(_)) => unreachable!("a pair waits only on two sets"),
                };
                match step {
                    PairStep::Sets(left, right) => {
                        frames.push(Frame::Set(SetElements::new(left, right)));
                    }
                    PairStep::Answer(answer) => {
                        let Some(Frame::Pair(pair)) = frames.pop() else {
                            unreachable!("the frame finished is the pair's")
                        };
                        if frames.is_empty() {
                            return answer;
                        }
                        if pair.through_sets {
                            kept.insert(pair.pair, answer);
                        }
                        finished = Some(Finished::Pair(answer));
                    }
                }
            }
            Frame::Set(set) => {
                match finished.take() {
                    None => {}
                    Some(Finished::Pair(answer)) => set.take(answer),
                    Some(Finished::Set(_)) => unreachable!("two sets wait only on a pair"),
                }
                match set.advance(sort_graph, &kept) {
                    SetStep::Compare(pair) => frames.push(Frame::Pair(PairFrame::new(pair))),
                    SetStep::Answer(comparison) => {
                        frames.pop();
                        finished = Some(Finished::Set(comparison));
                    }
                }
            }
        }
    }
}

/// A pair compared by [`hookless_equality_by_roots`]: the pairs of its subterms still to compare,
/// one at a time from a work list, and what those compared so far found.
struct PairFrame {
    pair: (Term, Term),
    pending: Vec<(Term, Term)>,
    undecided: bool,
    /// The readings under which some pair compared so far differs, the preferred of those found
    /// ([`preferred_readings`]).
    differ_at: Option<ReadingPairs>,
    equal_at_hookless: bool,
    /// Whether some pair of sets of one size was compared element by element.
    through_sets: bool,
}

/// What a [`PairFrame`] needs next: its answer, or the comparison of two sets of one size.
enum PairStep {
    Answer(PairAnswer),
    Sets(Term, Term),
}

impl PairFrame {
    fn new(pair: (Term, Term)) -> Self {
        Self {
            pending: vec![pair.clone()],
            pair,
            undecided: false,
            differ_at: None,
            equal_at_hookless: false,
            through_sets: false,
        }
    }

    /// Notes that a pair compared differs under `readings`.
    fn differs_at(&mut self, readings: ReadingPairs) {
        self.differ_at = Some(preferred_readings(self.differ_at, readings));
    }

    /// Compares the pending pairs until the answer is known or two sets of one size are to be
    /// compared element by element.
    fn advance(&mut self, sort_graph: Option<&SortGraph>) -> PairStep {
        fn fixed(term: &Term) -> Option<Fixed<'_>> {
            match classify_value(term, &mut NoEvidence) {
                Head::Fixed(fixed) => Some(fixed),
                Head::Open(_) | Head::Residual => None,
            }
        }
        while let Some((left, right)) = self.pending.pop() {
            if left == right {
                // One term is one value where it denotes at most one element: a hookless
                // literal's sentence (b), and in every reading for any other value.
                self.equal_at_hookless |=
                    left.holds_hookless_literal() || right.holds_hookless_literal();
                continue;
            }
            // Two different constructor-like terms without a value whose separation rests on a
            // reading differ where `Term::constructor_like_terms_separate` separates them, which
            // reads kk:t396-ctor-attribute-alone where every route rests on `constructor{}()`
            // alone; elsewhere (a constructor against a domain value, t396 (13), or a route the
            // default states nothing of) the pair is undecided.
            if !left.holds_reading_pair_value()
                && !right.holds_reading_pair_value()
                && left.attributes().constructor_like
                && right.attributes().constructor_like
            {
                if left.constructor_like_terms_separate(&right) {
                    return PairStep::Answer((Some(false), ReadingPairs::default()));
                }
                self.undecided = true;
                continue;
            }
            if let (Some(left_root), Some(right_root)) = (fixed(&left), fixed(&right)) {
                match compare_roots(left_root, right_root) {
                    // Distinct roots separate on the ground their pair rests on
                    // (`ConstructorGround::separates`): none of kk:t396's at a constructor
                    // against a domain value or a collection (t396 (13)).
                    RootComparison::Distinct(witness)
                        if left_root.root() == FixedRoot::FreeConstructor
                            || right_root.root() == FixedRoot::FreeConstructor =>
                    {
                        if ConstructorGround::separates(ConstructorGround::of_distinct_roots(
                            witness, left_root, right_root,
                        )) {
                            return PairStep::Answer((Some(false), ReadingPairs::default()));
                        }
                        self.undecided = true;
                        continue;
                    }
                    RootComparison::ArityMismatch
                        if left_root.root() == FixedRoot::FreeConstructor
                            || right_root.root() == FixedRoot::FreeConstructor =>
                    {
                        return PairStep::Answer((Some(false), ReadingPairs::default()));
                    }
                    // Two applications of one free symbol are equal exactly when their arguments
                    // are. For an overloaded production at uncovered arguments that is
                    // `overload-equal`'s injectivity, decomposed only where its family's reading
                    // separates (kk:t407-overload-uncovered), as `evaluate_equality_by_roots`
                    // asks: a written form F3 decides it reading nothing, default mode records
                    // the reading, a strict run stops at the row.
                    RootComparison::SameApplication(same)
                        if left_root.root() == FixedRoot::FreeConstructor =>
                    {
                        if !crate::open_point::separates_overloaded(&left, &right) {
                            self.undecided = true;
                            continue;
                        }
                        self.pending.extend(
                            same.pairs()
                                .map(|(left, right)| (left.clone(), right.clone())),
                        );
                        continue;
                    }
                    RootComparison::DomainValues => {
                        // Different texts of one sort, one of which holds a value whose
                        // separation may rest on a reading, since a pair of other literals was
                        // apart above: its route says which.
                        match ReadingPair::of_domain_values(&left, &right) {
                            Some(pair) => self.differs_at(ReadingPairs::of(pair)),
                            None => {
                                return PairStep::Answer((Some(false), ReadingPairs::default()));
                            }
                        }
                        continue;
                    }
                    RootComparison::Collections(_) => {
                        match compare_collections(&left, &right) {
                            CollectionComparison::Elements => {
                                self.through_sets = true;
                                return PairStep::Sets(left.clone(), right.clone());
                            }
                            comparison => {
                                if let Some(answer) = self.take(comparison) {
                                    return PairStep::Answer(answer);
                                }
                            }
                        }
                        continue;
                    }
                    _ => {}
                }
            }
            match (left.kind(), right.kind()) {
                (TermKind::Injection { .. }, TermKind::Injection { .. }) => {
                    match match_injection_equality(sort_graph, &left, &right) {
                        Some(
                            InjectionEquality::Direct(left, right)
                            | InjectionEquality::Split(left, right),
                        ) => self.pending.push((left, right)),
                        Some(InjectionEquality::Distinct) => {
                            return PairStep::Answer((Some(false), ReadingPairs::default()));
                        }
                        Some(InjectionEquality::Unknown | InjectionEquality::Withheld) | None => {
                            self.undecided = true;
                        }
                    }
                }
                _ => self.undecided = true,
            }
        }
        PairStep::Answer(if let Some(readings) = self.differ_at {
            (Some(false), readings)
        } else if self.undecided {
            (None, ReadingPairs::default())
        } else if self.equal_at_hookless {
            (Some(true), ReadingPairs::of(ReadingPair::HooklessTexts))
        } else {
            (Some(true), ReadingPairs::default())
        })
    }

    /// Takes what two collections of a pending pair are as values; the pair's answer where that
    /// decides it.
    fn take(&mut self, comparison: CollectionComparison) -> Option<PairAnswer> {
        match comparison {
            CollectionComparison::Differ => return Some((Some(false), ReadingPairs::default())),
            CollectionComparison::DifferAt(readings) => self.differs_at(readings),
            CollectionComparison::Pairs(pairs) => self.pending.extend(pairs),
            CollectionComparison::Undecided => self.undecided = true,
            CollectionComparison::Elements => {
                unreachable!("two sets of one size are compared in a frame of their own")
            }
        }
        None
    }
}

/// What two collections of one sort are as values ([`compare_collections`]).
enum CollectionComparison {
    /// Different values in every reading of what the hookless literals they hold denote.
    Differ,
    /// Different values where the work takes every one of these readings ([`ReadingPairs`]):
    /// distinct hookless literals denote distinct elements, the two zero tokens of a Float
    /// format two zeros; what is compared here decides them in no other reading.
    DifferAt(ReadingPairs),
    /// Equal exactly when the two terms of every pair are.
    Pairs(Vec<(Term, Term)>),
    /// Two sets of one size, compared element by element ([`SetElements`]).
    Elements,
    Undecided,
}

/// Two collections of one sort compared as the values they denote, in every reading of what the
/// hookless literals they hold denote, where both are constructor-like and rest-free; any other
/// pair is undecided.
///
/// Such a collection denotes exactly the finite list, set or map of its items
/// ([`TermKind::Map`]). A list's length is its number of items, and so is a set's or a map's
/// size wherever the term is defined: two of its elements (keys) denoting one element make it
/// `\bottom`. `KEQUAL` is strict, so it has a result only where both operands are defined, and
/// different numbers of items make the operands different values in every reading:
/// `SetItem(k) ==K .Set` is `false` whatever the literal `k` denotes. Two lists of one length
/// are equal exactly when their items are, position by position. Two maps of one size whose keys
/// are the same terms are equal exactly when the values each key binds are (a key denotes the
/// same elements in both); a key one map holds and the other does not leaves them undecided
/// here. Two sets of one size are compared element by element ([`SetElements`]), not position by
/// position: their order is k-rust's term order, not part of what they denote.
fn compare_collections(left: &Term, right: &Term) -> CollectionComparison {
    if left.sort() != right.sort()
        || !left.attributes().constructor_like
        || !right.attributes().constructor_like
    {
        return CollectionComparison::Undecided;
    }
    match (left.kind(), right.kind()) {
        (
            TermKind::List {
                heads: left,
                rest: None,
                ..
            },
            TermKind::List {
                heads: right,
                rest: None,
                ..
            },
        ) => {
            if left.len() != right.len() {
                return CollectionComparison::Differ;
            }
            CollectionComparison::Pairs(left.iter().cloned().zip(right.iter().cloned()).collect())
        }
        (
            TermKind::Map {
                entries: left,
                rest: None,
                ..
            },
            TermKind::Map {
                entries: right,
                rest: None,
                ..
            },
        ) => {
            if left.len() != right.len() {
                return CollectionComparison::Differ;
            }
            let mut pairs = Vec::with_capacity(left.len());
            for (key, value) in left.iter() {
                let Some((_, bound)) = right
                    .search(key)
                    .ok()
                    .and_then(|position| right.get(position))
                else {
                    return CollectionComparison::Undecided;
                };
                pairs.push((value.clone(), bound.clone()));
            }
            CollectionComparison::Pairs(pairs)
        }
        (
            TermKind::Set {
                elements: left,
                rest: None,
                ..
            },
            TermKind::Set {
                elements: right,
                rest: None,
                ..
            },
        ) => {
            if left.len() != right.len() {
                return CollectionComparison::Differ;
            }
            CollectionComparison::Elements
        }
        _ => CollectionComparison::Undecided,
    }
}

/// Two rest-free constructor-like sets of one size, compared element by element: a frame of
/// [`hookless_equality_by_roots`]. Wherever both are defined they have one number of elements,
/// so they are equal exactly when every element of one is an element of the other. An element
/// one set holds and the other does not hold as a term is outside the other where it differs from
/// each of the other's elements, each pair compared as [`evaluate_hookless_equality`] compares
/// its operands, taking no reading: where it differs from each of them in every reading the sets
/// differ in every reading, and where it differs from each of them, from some only under
/// `distinct-elements`, they differ there. Every element is tried for the first before the second
/// is answered, so `{k1, k2}` against `{k3}` rests on no reading and `{k1, k2}` against
/// `{k2, k3}` on `distinct-elements`; an element not decided different from some element of the
/// other decides nothing.
struct SetElements {
    left: Term,
    right: Term,
    /// Whether the right set's elements are being looked for in the left one, after the left's
    /// in the right one.
    reversed: bool,
    /// The position of the element being looked for.
    element: usize,
    /// Where the element is not one of the other set's elements as a term, the position of the
    /// next of them to compare it with; those before it are decided different from it.
    other: Option<usize>,
    /// How the element differs from the other set's elements compared with it so far.
    outside: Outside,
    /// The readings under which some element found outside the other set is so, the
    /// preferred of those found ([`preferred_readings`]).
    differ_at: Option<ReadingPairs>,
}

/// How an element is outside a set ([`SetElements`]).
enum Outside {
    /// It differs from each of the set's elements in every reading.
    EveryReading,
    /// It differs from each of them where the work takes every one of these readings, from
    /// some only there.
    At(ReadingPairs),
}

/// What a [`SetElements`] needs next: its answer, or the answer of a pair of elements.
enum SetStep {
    Answer(CollectionComparison),
    Compare((Term, Term)),
}

impl SetElements {
    fn new(left: Term, right: Term) -> Self {
        Self {
            left,
            right,
            reversed: false,
            element: 0,
            other: None,
            outside: Outside::EveryReading,
            differ_at: None,
        }
    }

    /// Looks for the elements of each set in the other until the answer is known or a pair of
    /// elements is to be compared whose answer is not in `kept`.
    fn advance(
        &mut self,
        sort_graph: Option<&SortGraph>,
        kept: &rustc_hash::FxHashMap<(Term, Term), PairAnswer>,
    ) -> SetStep {
        fn elements(set: &Term) -> &Items<Term> {
            let TermKind::Set { elements, .. } = set.kind() else {
                unreachable!("the frame compares two sets")
            };
            elements
        }
        loop {
            let (elements, others) = if self.reversed {
                (elements(&self.right), elements(&self.left))
            } else {
                (elements(&self.left), elements(&self.right))
            };
            let Some(element) = elements.get(self.element) else {
                if !self.reversed {
                    self.reversed = true;
                    self.element = 0;
                    continue;
                }
                return SetStep::Answer(match self.differ_at {
                    Some(readings) => CollectionComparison::DifferAt(readings),
                    None => CollectionComparison::Undecided,
                });
            };
            let next = match self.other {
                Some(next) => next,
                None if others.search(element).is_ok() => {
                    self.element += 1;
                    continue;
                }
                None => {
                    self.outside = Outside::EveryReading;
                    0
                }
            };
            let Some(other) = others.get(next) else {
                match self.outside {
                    Outside::EveryReading => return SetStep::Answer(CollectionComparison::Differ),
                    Outside::At(readings) => {
                        self.differ_at = Some(preferred_readings(self.differ_at, readings));
                    }
                }
                self.element += 1;
                self.other = None;
                continue;
            };
            // Passed over only where apart in every reading of kk:t396; a pair whose route
            // rests on a reading of it is compared, which reads the ground where it decides.
            if crate::definedness::terms_apart_reading_free(sort_graph, element, other)
                .is_some_and(|apart| ConstructorGround::every_reading(apart.constructor_ground()))
            {
                self.other = Some(next + 1);
                continue;
            }
            self.other = Some(next);
            let pair = (element.clone(), other.clone());
            match kept.get(&pair) {
                Some(&answer) => self.take(answer),
                None => return SetStep::Compare(pair),
            }
        }
    }

    /// Takes the answer of the element being looked for and the other set's element it was
    /// compared with.
    fn take(&mut self, answer: PairAnswer) {
        let Some(next) = self.other else {
            unreachable!("an answer comes for an element being compared")
        };
        match answer {
            (Some(false), readings) if readings.is_empty() => {}
            (Some(false), readings) => {
                self.outside = Outside::At(match self.outside {
                    Outside::EveryReading => readings,
                    Outside::At(before) => before.with(readings),
                });
            }
            (Some(true) | None, _) => {
                self.element += 1;
                self.other = None;
                return;
            }
        }
        self.other = Some(next + 1);
    }
}

/// Compare operands after the shared apartness walk found no separation.
/// That walk already visits free-constructor argument pairs and equivalent injection
/// operands, so the pairs below them need not be scanned for apartness again.
///
/// The answer is `Some(false)` when some pair reached through free-constructor arguments and
/// equivalent injection operands is decided unequal, otherwise `None` when some such pair is
/// undecided, otherwise `Some(true)`; it does not depend on the order the pairs are visited in,
/// so they are kept on a work list rather than the native stack. The hook runs between two
/// stack checks of the simplifier on operands of any height.
#[deny(clippy::wildcard_enum_match_arm)]
fn evaluate_equality_by_roots(
    left: &Term,
    right: &Term,
    sort_graph: Option<&SortGraph>,
) -> Option<bool> {
    fn fixed(term: &Term) -> Option<Fixed<'_>> {
        match classify_value(term, &mut NoEvidence) {
            Head::Fixed(fixed) => Some(fixed),
            Head::Open(_) | Head::Residual => None,
        }
    }
    let mut undecided = false;
    let mut pending = vec![(left.clone(), right.clone())];
    while let Some((left, right)) = pending.pop() {
        if left.attributes().constructor_like && right.attributes().constructor_like {
            if left != right {
                // Different values, except where they differ only through an overloaded
                // production at uncovered arguments (kk:t407-overload-uncovered).
                if left.constructor_like_terms_separate(&right) {
                    return Some(false);
                }
                undecided = true;
            }
            continue;
        }
        if let (Some(left_root), Some(right_root)) = (fixed(&left), fixed(&right))
            && (left_root.root() == FixedRoot::FreeConstructor
                || right_root.root() == FixedRoot::FreeConstructor)
        {
            match compare_roots(left_root, right_root) {
                // Separating, or decomposing, an overloaded production at uncovered arguments
                // is `overload-equal`'s, made only where its family's reading separates.
                RootComparison::Distinct(_) | RootComparison::SameApplication(_)
                    if left != right && !crate::open_point::separates_overloaded(&left, &right) =>
                {
                    undecided = true;
                }
                // Distinct roots separate on the ground their pair rests on
                // (`ConstructorGround::separates`): a free constructor against a domain value or
                // a collection rests on nothing of kk:t396 (t396 (13)), and stays undecided.
                RootComparison::Distinct(witness) => {
                    if ConstructorGround::separates(ConstructorGround::of_distinct_roots(
                        witness, left_root, right_root,
                    )) {
                        return Some(false);
                    }
                    undecided = true;
                }
                RootComparison::ArityMismatch => return Some(false),
                // Two applications of one free symbol are equal exactly when their arguments
                // are.
                RootComparison::SameApplication(same) => pending.extend(
                    same.pairs()
                        .map(|(left, right)| (left.clone(), right.clone())),
                ),
                // One symbol whose sort arguments are one only on some instances.
                RootComparison::OpenSortArguments => undecided = true,
                RootComparison::DomainValues
                | RootComparison::Injections
                | RootComparison::Collections(_) => {
                    unreachable!("one of the two roots is a free-constructor application")
                }
            }
            continue;
        }
        match (left.kind(), right.kind()) {
            (TermKind::Injection { .. }, TermKind::Injection { .. }) => {
                match match_injection_equality(sort_graph, &left, &right) {
                    Some(
                        InjectionEquality::Direct(left, right)
                        | InjectionEquality::Split(left, right),
                    ) => pending.push((left, right)),
                    Some(InjectionEquality::Distinct) => return Some(false),
                    Some(InjectionEquality::Unknown | InjectionEquality::Withheld) | None => {
                        undecided = true;
                    }
                }
            }
            (TermKind::DomainValue { .. }, TermKind::DomainValue { .. }) => {
                if left != right {
                    return Some(false);
                }
            }
            _ if left == right => {}
            _ => undecided = true,
        }
    }
    (!undecided).then_some(true)
}

pub(crate) fn k_sequence_item(term: &Term) -> Option<&Term> {
    let injection = k_sequence_injection(term)?;
    let TermKind::Injection { term: item, .. } = injection.kind() else {
        unreachable!("k_sequence_injection returns an injection")
    };
    Some(item)
}

/// The element a one-item K sequence `kseq(item, dotk)` holds: the injected term where `item`
/// is an injection into `KItem`, else `item` itself, a term of sort `KItem`; `None` for any
/// other term. Two one-item sequences are equal exactly when their elements are: `kseq` is a
/// free constructor and injections are injective.
pub(crate) fn k_sequence_element(term: &Term) -> Option<&Term> {
    let item = k_sequence_head(term)?;
    match item.kind() {
        TermKind::Injection { term: element, .. } => Some(element),
        _ if item.sort().is_builtin(BuiltinSort::KItem) => Some(item),
        _ => None,
    }
}

fn k_sequence_injection(term: &Term) -> Option<&Term> {
    k_sequence_head(term).filter(|item| matches!(item.kind(), TermKind::Injection { .. }))
}

/// The item of a one-item K sequence `kseq(item, dotk)`.
fn k_sequence_head(term: &Term) -> Option<&Term> {
    let TermKind::Application {
        symbol, arguments, ..
    } = term.kind()
    else {
        return None;
    };
    let [first, tail] = arguments.as_slice() else {
        return None;
    };
    let TermKind::Application {
        symbol: tail_symbol,
        arguments: tail_arguments,
        ..
    } = tail.kind()
    else {
        return None;
    };
    (symbol.is(WellKnownSymbol::KSeq)
        && tail_symbol.is(WellKnownSymbol::DotK)
        && tail_arguments.is_empty())
    .then_some(first)
}

/// Whether a domain value of `sort` is read as a value of the builtin `builtin`, whose domain
/// kind is `kind`: at the sort of the builtin's KORE name, as every reader has read it, and at
/// any other sort the definition of the hook application under evaluation ([`HookSorts`]) gives
/// that kind by its hook.
///
/// A sort's domain values denote the elements its hook's domain gives them, whatever the sort is
/// named (kk:t405-hook-attribute D, keyed on the hook attribute alone): in a definition that
/// declares `SortN` with `hook{}("INT.Int")`, `\dv{SortN{}}("3")` is the integer 3, the same
/// element `\dv{SortInt{}}("3")` is where `SortInt` carries that hook. A hook whose description
/// reads an Int argument, a bound, a key or an index, reads that integer, so it reads it at
/// `SortN` as at `SortInt`. The test of the other sort is the definition's
/// (`BackendDefinition::has_domain`, over the same table of sorts), so a site that states what a
/// hook evaluation computes asks that and agrees with these readers; one that reads the
/// arguments as the evaluation reads them opens a [`HookSorts`] scope itself ([`power_point`]).
/// Outside such a scope, and under one whose facts are no loaded definition's (the frontend's
/// constant fold), only the name is read, as before: no other sort's kind is known there (the
/// SMT encoding, which maps sorts by name, reads through these readers too, and is not reached).
///
/// The fast path is the name; the definition is consulted only for another sort. A sort of the
/// builtin's name that the definition declares without the builtin's hook is still read by its
/// name here; the hook evaluation entry refuses such an argument before any reader sees it
/// (`misread_by_name`).
pub(crate) fn reads_as_builtin(sort: &Sort, builtin: BuiltinSort, kind: DomainKind) -> bool {
    sort.is_builtin(builtin)
        || HOOK_SORTS.with_borrow(|sorts| {
            sorts
                .as_ref()
                .is_some_and(|sorts| crate::definition::has_domain_in(sorts, sort, kind))
        })
}

/// Whether a domain value of `sort` is known to be no Int, in the definition under evaluation
/// ([`HookSorts`]): `sort` is a builtin domain by its hook other than `Int`, and shares no subsort
/// with any sort of the definition that is `Int`'s (by its hook, or by `SortInt`'s name), so no
/// injection of one of its values into a common supersort is an Int's (kk:t401-inj-ctor-distinct
/// (2)). `false` outside such a scope, at a sort of no builtin domain, and wherever the order
/// does not decide an overlap.
pub(super) fn domain_apart_from_int(sort: &Sort, graph: &SortGraph) -> bool {
    if sort.is_builtin(BuiltinSort::Int) {
        return false;
    }
    HOOK_SORTS.with_borrow(|sorts| {
        let Some(sorts) = sorts.as_ref() else {
            return false;
        };
        if !crate::definition::domain_kind_in(sorts, sort)
            .is_some_and(|kind| kind != DomainKind::Int)
        {
            return false;
        }
        sorts
            .iter()
            .filter(|(_, info)| info.parameters.is_empty())
            .map(|(name, _)| Sort::simple(name.clone()))
            .filter(|other| {
                other.is_builtin(BuiltinSort::Int)
                    || crate::definition::has_domain_in(sorts, other, DomainKind::Int)
            })
            .all(|int| graph.known_overlap(sort, &int) == Some(false))
    })
}

pub(super) fn read_bool(term: &Term) -> Option<bool> {
    let TermKind::DomainValue { sort, value } = term.kind() else {
        return None;
    };
    if !reads_as_builtin(sort, BuiltinSort::Bool, DomainKind::Bool) {
        return None;
    }
    match value.as_utf8().ok()? {
        "true" => Some(true),
        "false" => Some(false),
        _ => None,
    }
}

/// The unsigned residue of the machine integer `term` denotes, when it is a domain value of a
/// machine-integer sort in its canonical text (the `MINT` hooks' own reader, `mint::read_mint`).
pub(crate) fn mint_residue(term: &Term) -> Option<num_bigint::BigUint> {
    mint::read_mint(term).map(|word| word.residue)
}

pub(super) fn read_int(term: &Term) -> Option<BigInt> {
    let TermKind::DomainValue { sort, value } = term.kind() else {
        return None;
    };
    reads_as_builtin(sort, BuiltinSort::Int, DomainKind::Int)
        .then(|| value.as_utf8().ok()?.parse().ok())
        .flatten()
}

/// The value of an `Int` domain value that fits an `i64`, read without a `BigInt`. A text that
/// `i64` reads (an optional sign and decimal digits) is read by [`read_int`] as the same integer;
/// any other text, one too large included, gives `None`, and the caller falls back on
/// [`read_int`].
fn read_small_int(term: &Term) -> Option<i64> {
    let TermKind::DomainValue { sort, value } = term.kind() else {
        return None;
    };
    if !reads_as_builtin(sort, BuiltinSort::Int, DomainKind::Int) {
        return None;
    }
    value.as_utf8().ok()?.parse().ok()
}

pub(super) fn bool_term(value: bool) -> Term {
    Term::bool(value)
}

pub(super) fn int_term(value: BigInt) -> Term {
    Term::int(value)
}

/// An integer operand as a refusal or diagnostic message shows it: in decimal when it has at most
/// 64 bits, otherwise by its size, so that a message about a value too large to compute does not
/// cost the decimal rendering of its operands, which grows faster than linearly in their length.
pub(crate) fn describe_int(value: &BigInt) -> String {
    let bits = value.bits();
    if bits <= 64 {
        value.to_string()
    } else if value.sign() == Sign::Minus {
        format!("a negative {bits}-bit integer")
    } else {
        format!("a {bits}-bit integer")
    }
}

pub(super) fn expect_arity(hook: &str, arguments: &[Term], expected: usize) -> HookResult<()> {
    if arguments.len() == expected {
        Ok(())
    } else {
        Err(BuiltinError::WrongArity {
            hook: hook.into(),
            expected,
            actual: arguments.len(),
        }
        .into())
    }
}

pub(super) fn expect_sort(hook: &str, term: &Term, expected: &Sort) -> HookResult<()> {
    let actual = term.sort();
    if &actual == expected {
        Ok(())
    } else {
        Err(BuiltinError::UnexpectedSort {
            hook: hook.into(),
            expected: *expected,
            actual,
        }
        .into())
    }
}

#[cfg(test)]
mod tests {
    use std::{sync::Arc, time::Duration};

    use super::*;
    use crate::{
        stop::{Stop, StopCause},
        term::{
            AlgebraicAxioms, CollectionSymbols, FunctionType, HeadRole, ListDefinition,
            MapDefinition, SortNode, Symbol, SymbolAttributes, SymbolType, Variable,
        },
        timeout::{StepTimeoutController, StepTimeoutOptions},
    };

    fn hooked(hook: &str, result_sort: Sort, arguments: Vec<Term>) -> Term {
        let argument_sorts = arguments.iter().map(Term::sort).collect();
        Term::application(
            Arc::new(Symbol {
                name: format!("hook-{hook}").into(),
                sort_variables: Vec::new(),
                argument_sorts,
                result_sort,
                attributes: {
                    let mut attributes =
                        SymbolAttributes::constructor().with_declared_function(true);
                    attributes.set_symbol_type(SymbolType::Function(FunctionType::Total));
                    attributes.hook = Some(hook.into());
                    attributes
                },
            }),
            Vec::new(),
            arguments,
        )
    }

    fn k_sequence(item: Term) -> Term {
        let item_sort = item.sort();
        let k_item_sort = Sort::simple("SortKItem");
        let k_sort = Sort::simple("SortK");
        Term::application(
            Arc::new(Symbol::constructor(
                "kseq",
                vec![k_item_sort, k_sort],
                k_sort,
            )),
            Vec::new(),
            vec![
                Term::injection(item_sort, k_item_sort, item),
                Term::application(
                    Arc::new(Symbol::constructor("dotk", Vec::new(), k_sort)),
                    Vec::new(),
                    Vec::new(),
                ),
            ],
        )
    }

    /// `symbol`, an ordinary constructor, with its one value stated (form F1) as a kompiled text
    /// states it: no equality over it rests on kk:t400-ctor-functional's reading.
    fn stated(mut symbol: Symbol) -> Symbol {
        symbol.attributes =
            symbol
                .attributes
                .with_stated_facts(crate::term::StatedSymbolFacts::new(
                    true,
                    false,
                    Default::default(),
                ));
        symbol
    }

    #[test]
    fn fu17_equality_checks_every_constructor_argument() {
        let int = Sort::simple("SortInt");
        let p = Arc::new(stated(Symbol::constructor(
            "p",
            vec![int, int],
            Sort::simple("SortPair"),
        )));
        let pair = |name, value| {
            Term::application(
                p.clone(),
                Vec::new(),
                vec![
                    Term::variable(Variable::new(name, int)),
                    int_term(BigInt::from(value)),
                ],
            )
        };
        let left = pair("A", 1);
        assert_eq!(evaluate_equality(&left, &pair("B", 2), None), Some(false));
        assert_eq!(evaluate_equality(&left, &pair("B", 1), None), None);
        assert_eq!(evaluate_equality(&left, &left, None), Some(true));
        assert_eq!(evaluate_equality(&pair("B", 2), &left, None), Some(false));
    }

    /// `KEQUAL` on `cell(a, a)` against `b`, where `cell` carries the unit law
    /// (`SymbolAttributes::unit_law`): the default `constructors-unless-equated` states no
    /// distinctness of `cell` (kk:t396 (11), ruling a8 2026-12-01), while `no-confusion` states
    /// it, so the equality is undecided, and an undecided answer records no reading and stops
    /// nowhere (k-rust-a8's ruling Q-O4 of 2026-12-04, `Term::constructor_like_terms_separate`):
    /// the hook does not apply, in either mode, nothing recorded. The contrast differs only in
    /// the binary constructor, `pair`, which carries no unit law: `false` in either mode,
    /// reading nothing (kk:t396 (4)). Before the ruling a default run recorded the reading and
    /// left the value open at kk:t396's point, and a strict run stopped there.
    #[test]
    fn equality_the_default_states_nothing_of_is_undecided_recording_nothing() {
        use crate::open_point::ReadingMode;
        use open_point_scopes::in_mode;
        let s = Sort::simple("SortS");
        let constant = |name: &str| {
            Term::application(
                Arc::new(Symbol::constructor(name, vec![], s)),
                vec![],
                vec![],
            )
        };
        let (a, b) = (constant("a"), constant("b"));
        let binary = |name: &str, unit_law: bool| {
            let mut symbol = Symbol::constructor(name, vec![s, s], s);
            symbol.attributes.unit_law = unit_law;
            Term::application(Arc::new(symbol), vec![], vec![a.clone(), a.clone()])
        };
        let equality =
            |left: Term| hooked("KEQUAL.eq", Sort::simple("SortBool"), vec![left, b.clone()]);
        let celled = equality(binary("cell", true));
        let evaluated =
            |term: &Term| evaluate_with_context(term, None, None, None, None, &mut None);
        let paired = equality(binary("pair", false));
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            assert_eq!(
                in_mode(mode, || evaluated(&celled)),
                Ok((BuiltinResult::NotApplicable, vec![])),
                "{mode:?}"
            );
            assert_eq!(
                in_mode(mode, || evaluated(&paired)),
                Ok((BuiltinResult::Value(bool_term(false)), vec![])),
                "{mode:?}"
            );
        }
    }

    /// `KEQUAL`'s `true` on two copies of a term holding a constructor no written sentence
    /// states one value of compares each element the term denotes with each, which is `true`
    /// only where it denotes one: kk:t400-ctor-functional's `one-value` (ruling a8, which sites
    /// ask t400 (3')). Outside a run it is withheld (no answer), a default-mode scope takes and
    /// records it, and a strict one stops there. A variable compared with itself denotes one
    /// element in every reading and asks nothing. `false` on different constructor terms rests
    /// on no confusion, not on the count: on `dotk` against a free constructor no sentence
    /// equates, on kk:t396-ctor-attribute-alone (4)'s distinctness, which holds in every
    /// reading, so it is `false` outside a run too and reads nothing. Against a constructor a
    /// written equation equates with a variable, the readings of kk:t396 part, and `false`
    /// rests on `constructors-unless-equated` alone, which work outside a run withholds and a
    /// default-mode scope records. A constructor whose one-value sentence (F1) is written asks
    /// nothing at `true`.
    #[test]
    fn equality_of_identical_constructor_terms_asks_the_count() {
        use crate::open_point::{
            CONSTRUCTORS_UNLESS_EQUATED, ONE_VALUE, OpenPoint, ReadingMode, ReadingScope,
        };
        let k = Sort::simple("SortK");
        let dotk = Arc::new(Symbol::constructor("dotk", vec![], k));
        let other = Arc::new(Symbol::constructor("other", vec![], k));
        let term = |symbol: &Arc<Symbol>| Term::application(symbol.clone(), vec![], vec![]);
        let mut equated = Symbol::constructor("equated", vec![], k);
        equated.attributes.equated_with_variable = true;
        let equated = term(&Arc::new(equated));
        let (left, right) = (term(&dotk), term(&other));
        let variable = Term::variable(Variable::new("X", k));
        assert_eq!(evaluate_equality(&left, &left, None), None);
        assert_eq!(evaluate_equality(&left, &right, None), Some(false));
        assert_eq!(evaluate_equality(&left, &equated, None), None);
        {
            let scope = ReadingScope::enter(ReadingMode::Default);
            assert_eq!(evaluate_equality(&left, &right, None), Some(false));
            assert_eq!(scope.readings(), []);
        }
        {
            let scope = ReadingScope::enter(ReadingMode::Default);
            assert_eq!(evaluate_equality(&left, &equated, None), Some(false));
            assert_eq!(scope.readings(), [CONSTRUCTORS_UNLESS_EQUATED]);
        }
        {
            let scope = ReadingScope::enter(ReadingMode::Default);
            assert_eq!(evaluate_equality(&variable, &variable, None), Some(true));
            assert!(scope.readings().is_empty());
            assert_eq!(evaluate_equality(&left, &left, None), Some(true));
            assert_eq!(scope.readings(), [ONE_VALUE]);
        }
        {
            let stops = crate::open_point::stops();
            let _scope = ReadingScope::enter(ReadingMode::Strict);
            assert_eq!(evaluate_equality(&variable, &variable, None), Some(true));
            assert_eq!(crate::open_point::stopped_since(&stops), None);
            assert_eq!(evaluate_equality(&left, &left, None), None);
            assert_eq!(
                crate::open_point::stopped_since(&stops),
                Some(OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT.into())
            );
        }
        let mut stated = Symbol::constructor("unit", vec![], k);
        stated.attributes =
            stated
                .attributes
                .with_stated_facts(crate::term::StatedSymbolFacts::new(
                    true,
                    false,
                    Default::default(),
                ));
        let stated = term(&Arc::new(stated));
        assert_eq!(evaluate_equality(&stated, &stated, None), Some(true));
    }

    /// `KEQUAL` on `two(p, 0.0)` and `two(q, z)`, `p` a constructor a written equation equates
    /// with a variable: `p` against `q` is apart only under `constructors-unless-equated`
    /// (t396 (4)), `0.0` against `-0.0` only under `written-sign`, and `0.0` against `1.0` in
    /// every reading. Against `1.0`, `false` reads nothing in either mode: the zero position is
    /// apart on the stronger ground, so the `p` position asks nothing. Against `-0.0`, both
    /// positions rest on a reading: a default-mode run answers `false` on `p` against `q`,
    /// recording `constructors-unless-equated`, while a strict run stops there and leaves the
    /// comparison unevaluated. The contrast differs only in the second operand's Float.
    /// Operands holding such a value reach `evaluate_hookless_equality`, never
    /// `evaluate_equality_by_roots`, whose `constructor_like_terms_separate` passes over a
    /// position apart only by a reading in any case.
    #[test]
    fn equality_of_constructor_terms_apart_at_a_float_rests_on_the_strongest_position() {
        use crate::open_point::{
            CONSTRUCTORS_UNLESS_EQUATED, OpenPoint, ReadingMode, ReadingScope,
        };
        use crate::term::DomainKind;
        let k = Sort::simple("SortK");
        let float_sort = Sort::builtin(BuiltinSort::Float);
        let two = Arc::new(Symbol::constructor("two", vec![k, float_sort], k));
        let mut equated = Symbol::constructor("equated", vec![], k);
        equated.attributes.equated_with_variable = true;
        let constant = |symbol: Symbol| Term::application(Arc::new(symbol), vec![], vec![]);
        let (p, q) = (
            constant(equated),
            constant(Symbol::constructor("q", vec![], k)),
        );
        let two_of = |left: &Term, text: &str| {
            let float = Term::domain_value_of(DomainKind::Float, float_sort, text);
            Term::application(Arc::clone(&two), vec![], vec![left.clone(), float])
        };
        let left = two_of(&p, "0.0");
        let in_scope = |right: &Term, mode| {
            let scope = ReadingScope::enter(mode);
            let equal = evaluate_equality(&left, right, None);
            (equal, scope.readings().to_vec(), scope.opened())
        };
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            assert_eq!(
                in_scope(&two_of(&q, "1.0"), mode),
                (Some(false), Vec::new(), None),
                "{mode:?}"
            );
        }
        let zero = two_of(&q, "-0.0");
        assert_eq!(
            in_scope(&zero, ReadingMode::Default),
            (Some(false), vec![CONSTRUCTORS_UNLESS_EQUATED], None)
        );
        assert_eq!(
            in_scope(&zero, ReadingMode::Strict),
            (
                None,
                Vec::new(),
                Some(OpenPoint::CONSTRUCTOR_ATTRIBUTE_MEANING.into())
            )
        );
    }

    /// An `Int` term compared with itself takes the comparison's value at equal operands only
    /// where it denotes one integer (ruling a8, which sites ask t400 (3')). A variable does in
    /// every reading: no scope stops or records. A constructor application of sort `Int` whose
    /// one value no written sentence states does only under kk:t400-ctor-functional's
    /// `one-value`: a strict run stops at it and leaves the comparison unevaluated, a
    /// default-mode run takes the value and records the reading. The contrast differs only in
    /// the compared term.
    #[test]
    fn an_int_term_compared_with_itself_asks_the_count_unless_it_denotes_one_integer() {
        use crate::open_point::{ONE_VALUE, OpenPoint, ReadingMode, ReadingScope};
        let int = Sort::builtin(BuiltinSort::Int);
        let symbol = Arc::new(Symbol::constructor("c", vec![], int));
        let constant = Term::application(symbol, vec![], vec![]);
        let variable = Term::variable(Variable::new("I", int));
        let le =
            |term: &Term| int_compare("INT.le", &[term.clone(), term.clone()], Ordering::is_le);
        let truth = Ok(Some(bool_term(true)));
        {
            let stops = crate::open_point::stops();
            let _scope = ReadingScope::enter(ReadingMode::Strict);
            assert_eq!(le(&variable), truth);
            assert_eq!(crate::open_point::stopped_since(&stops), None);
            assert_eq!(le(&constant), Ok(None));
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

    /// `KEQUAL` over operands 20,000 free-constructor applications deep, on a 256 KiB thread:
    /// the equality walks the common spine with its pending pairs on the heap (a recursion per
    /// level overflowed here in every build). The operands share no node and end in a variable,
    /// so neither is constructor-like and the spine is walked to its end, where `X` against a
    /// copy of `X` is equal and `X` against `Y` undecided. They are built and dropped on a
    /// larger thread, since dropping a term recurses.
    #[test]
    fn equality_of_deep_operands_is_decided_on_a_small_stack() {
        const LEVELS: usize = 20_000;
        std::thread::Builder::new()
            .stack_size(64 << 20)
            .spawn(|| {
                let sort = Sort::simple("SortS");
                let wrap = Arc::new(stated(Symbol::constructor("w", vec![sort], sort)));
                let chain = |name: &str| {
                    (0..LEVELS).fold(Term::variable(Variable::new(name, sort)), |term, _| {
                        Term::application(wrap.clone(), Vec::new(), vec![term])
                    })
                };
                let (x, x_copy, y) = (chain("X"), chain("X"), chain("Y"));
                let decided = std::thread::scope(|scope| {
                    std::thread::Builder::new()
                        .stack_size(256 * 1024)
                        .spawn_scoped(scope, || {
                            (
                                evaluate_equality(&x, &x_copy, None),
                                evaluate_equality(&x, &y, None),
                            )
                        })
                        .unwrap()
                        .join()
                        .unwrap()
                });
                assert_eq!(decided, (Some(true), None));
            })
            .unwrap()
            .join()
            .unwrap();
    }

    /// Identifying axioms permit different roots or arguments to denote the same value.
    #[test]
    fn algebraic_equality_decides_only_syntactic_identity() {
        let sort = Sort::simple("SortElem");
        let constant = |name| {
            Term::application(
                Arc::new(stated(Symbol::constructor(name, Vec::new(), sort))),
                Vec::new(),
                Vec::new(),
            )
        };
        let a = constant("a");
        let b = constant("b");
        for axioms in [
            AlgebraicAxioms::assoc(),
            AlgebraicAxioms::comm(),
            AlgebraicAxioms::idem(),
            AlgebraicAxioms::unit(),
        ] {
            let mut g = Symbol::constructor("g", vec![sort; 2], sort);
            g.attributes
                .set_symbol_type(SymbolType::Function(FunctionType::Total));
            g.attributes = g.attributes.with_algebraic_axioms(axioms);
            let g = Arc::new(g);
            let apply = |x, y| Term::application(g.clone(), Vec::new(), vec![x, y]);
            let ab = apply(a.clone(), b.clone());
            assert_eq!(evaluate_equality(&ab, &ab, None), Some(true));
            for (left, right) in [
                (
                    apply(a.clone(), ab.clone()),
                    apply(apply(a.clone(), a.clone()), b.clone()),
                ),
                (ab.clone(), apply(b.clone(), a.clone())),
                (apply(a.clone(), a.clone()), a.clone()),
            ] {
                assert_eq!(evaluate_equality(&left, &right, None), None);
                assert_eq!(evaluate_equality(&right, &left, None), None);
                assert!(!left.concrete_after_normalization());
            }
        }
    }

    #[test]
    fn fu17_equality_leaves_algebraic_argument_mismatches_undecided() {
        let sort = Sort::simple("SortElem");
        let c = Arc::new(stated(Symbol::constructor(
            "c",
            vec![Sort::simple("SortInt")],
            sort,
        )));
        let constant =
            |value| Term::application(c.clone(), Vec::new(), vec![int_term(BigInt::from(value))]);
        for (axioms, associative) in [
            (AlgebraicAxioms::assoc(), true),
            (AlgebraicAxioms::idem(), false),
        ] {
            let mut g = Symbol::constructor("g", vec![sort, sort], sort);
            g.attributes
                .set_symbol_type(SymbolType::Function(FunctionType::Total));
            g.attributes = g.attributes.with_algebraic_axioms(axioms);
            let g = Arc::new(g);
            let apply = |left, right| Term::application(g.clone(), Vec::new(), vec![left, right]);
            let x = Term::variable(Variable::new("X", sort));
            let y = Term::variable(Variable::new("Y", sort));
            let left = apply(constant(1), x);
            let right = apply(
                apply(constant(1), constant(if associative { 2 } else { 1 })),
                y,
            );
            // Associativity makes the sides equal at X = g(c(2), Y); idempotence
            // makes them equal at X = Y, since g(c(1), c(1)) = c(1).
            // Their differing first arguments therefore cannot refute equality.
            assert_eq!(evaluate_equality(&left, &right, None), None);
            assert_eq!(evaluate_equality(&right, &left, None), None);
            assert_eq!(evaluate_equality(&left, &left, None), Some(true));
        }
    }

    #[test]
    fn kequal_treats_signed_and_unsigned_int_literals_as_equal() {
        // `+3` and `3` are one integer, so the `Int` kind builds them as one term.
        let int = |text| {
            Term::domain_value_of(crate::term::DomainKind::Int, Sort::simple("SortInt"), text)
        };
        let arguments = [k_sequence(int("3")), k_sequence(int("+3"))];

        assert_eq!(
            evaluate_hook("KEQUAL.eq", &arguments),
            Ok(Ok(BuiltinResult::Value(bool_term(true))))
        );
        assert_eq!(
            evaluate_hook("KEQUAL.ne", &arguments),
            Ok(Ok(BuiltinResult::Value(bool_term(false))))
        );
    }

    /// `inj{Int, KItem}(I)` and `inj{Bool, KItem}(true)` are distinct where the subsort order
    /// shows `Int` and `Bool` incomparable: a common value would be the injection of a value of
    /// a common subsort, which `true`, built by a constructor of `Bool`, is not. Without the
    /// order nothing relates the two sources, and `Bool` may be below `Int` in a definition, so
    /// the context-free entry leaves the comparison undecided.
    #[test]
    fn kequal_decides_distinct_sort_injections() {
        let arguments = [
            k_sequence(Term::variable(Variable::new("I", Sort::simple("SortInt")))),
            k_sequence(bool_term(true)),
        ];
        let mut sorts = SortGraph::default();
        sorts.insert(
            "SortKItem",
            [
                crate::term::Name::from("SortInt"),
                crate::term::Name::from("SortBool"),
            ],
        );
        sorts.insert("SortInt", []);
        sorts.insert("SortBool", []);

        for (negate, value) in [(false, false), (true, true)] {
            assert!(
                matches!(
                    kequal(&arguments, negate, Some(&sorts)),
                    Ok(Some(found)) if found == bool_term(value)
                ),
                "negate: {negate}"
            );
        }
        for hook in ["KEQUAL.eq", "KEQUAL.ne"] {
            assert_eq!(
                evaluate_hook(hook, &arguments),
                Ok(Ok(BuiltinResult::NotApplicable)),
                "{hook}"
            );
        }
    }

    /// `KEQUAL` of two hookless literals of different texts rests on the point
    /// hookless-token-literal (`crate::hookless`): a strict scope stops there, a default-mode
    /// one reads `distinct-elements` and gives `false`, and work that withholds the point (a
    /// load analysis, a proof's state match, a probe) leaves the value open, defined as the
    /// symbol's declaration says, recording no reading and stopping nowhere. The contrast, two
    /// `Int` literals, is `false` in every scope with no reading.
    #[test]
    fn kequal_of_hookless_literals_is_left_open_where_the_point_is_withheld() {
        use crate::open_point::{
            DISTINCT_ELEMENTS, OpenPoint, ParameterReading, ReadingMode, ReadingScope,
        };
        use open_point_scopes::in_mode;
        let point = OpenPoint::HOOKLESS_TOKEN_LITERAL;
        let at = |left, right| hooked("KEQUAL.eq", Sort::simple("SortBool"), vec![left, right]);
        let token =
            |text: &str| Term::domain_value_of(DomainKind::Token, Sort::simple("SortKey"), text);
        let evaluate = |term: &Term| evaluate_with_context(term, None, None, None, None, &mut None);
        let hookless = at(token("k1"), token("k2"));
        let decided = at(Term::int(1), Term::int(2));
        assert_eq!(
            in_mode(ReadingMode::Strict, || evaluate(&hookless)),
            Err(point)
        );
        assert_eq!(
            in_mode(ReadingMode::Default, || evaluate(&hookless)),
            Ok((
                BuiltinResult::Value(bool_term(false)),
                vec![ParameterReading::of(point, DISTINCT_ELEMENTS)]
            ))
        );
        for mode in [ReadingMode::Strict, ReadingMode::Default] {
            assert_eq!(
                in_mode(mode, || evaluate(&decided)),
                Ok((BuiltinResult::Value(bool_term(false)), Vec::new())),
                "{mode:?}"
            );
        }
        let withholding = ReadingScope::withholding();
        assert!(matches!(
            evaluate(&hookless),
            Ok(BuiltinResult::Unsupported(
                UnsupportedHookReason::Unspecified { .. }
            ))
        ));
        assert!(matches!(
            evaluate(&decided),
            Ok(BuiltinResult::Value(value)) if value == bool_term(false)
        ));
        assert_eq!(withholding.opened(), None);
        assert!(withholding.readings().is_empty());
    }

    /// float-zero-literal-sign at `KEQUAL`: `0.0 ==K -0.0` is `false` only where the work takes
    /// `written-sign`. A default-mode run takes and records it, a strict run stops there, and
    /// withholding work leaves the value open. `0.0 ==K 0.0` is `true` and `0.0 ==K 1.0` is
    /// `false` in every scope with no reading, and so is `true` of one application holding a
    /// zero.
    #[test]
    fn kequal_of_the_two_zero_tokens_reads_written_sign() {
        use crate::open_point::{
            OpenPoint, ParameterReading, ReadingMode, ReadingScope, WRITTEN_SIGN,
        };
        use open_point_scopes::in_mode;
        let point = OpenPoint::FLOAT_ZERO_LITERAL_SIGN;
        let at = |left, right| hooked("KEQUAL.eq", Sort::simple("SortBool"), vec![left, right]);
        let float = |text: &str| {
            Term::domain_value_of(DomainKind::Float, Sort::builtin(BuiltinSort::Float), text)
        };
        let evaluate = |term: &Term| evaluate_with_context(term, None, None, None, None, &mut None);
        let zeros = at(float("0.0"), float("-0.0"));
        let decided = [
            (at(float("0.0"), float("0.0")), true),
            (at(float("-0.0"), float("-0.0")), true),
            (at(float("0.0"), float("1.0")), false),
            (at(float("0.0"), float("-0.0f")), false),
        ];
        assert_eq!(
            in_mode(ReadingMode::Strict, || evaluate(&zeros)),
            Err(point)
        );
        assert_eq!(
            in_mode(ReadingMode::Default, || evaluate(&zeros)),
            Ok((
                BuiltinResult::Value(bool_term(false)),
                vec![ParameterReading::of(point, WRITTEN_SIGN)]
            ))
        );
        for mode in [ReadingMode::Strict, ReadingMode::Default] {
            for (term, expected) in &decided {
                assert_eq!(
                    in_mode(mode, || evaluate(term)),
                    Ok((BuiltinResult::Value(bool_term(*expected)), Vec::new())),
                    "{mode:?} {term:?}"
                );
            }
        }
        let withholding = ReadingScope::withholding();
        assert!(matches!(
            evaluate(&zeros),
            Ok(BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                point: Some(unread),
                ..
            })) if unread == point
        ));
        for (term, expected) in &decided {
            assert!(matches!(
                evaluate(term),
                Ok(BuiltinResult::Value(value)) if value == bool_term(*expected)
            ));
        }
        assert_eq!(withholding.opened(), None);
        assert!(withholding.readings().is_empty());
    }

    /// `KEQUAL` of collections holding hookless literals. Collections of different sizes are
    /// different values wherever both are defined, whatever the literals denote: a set, list or
    /// map holding `k1` against the empty one, and `{k1, k2}` against `{k3}`, are `false` in a
    /// strict scope and a default-mode one alike, with no reading; so are `{a(k1), b(k1)}` and
    /// `{a(k2), a(k3)}`, of one size, since `b(k1)` differs from both elements of the other by
    /// its constructor. Sets of one size that differ only by which literals they hold rest on
    /// the point hookless-token-literal: `{k1}` against `{k2}`, `{k1, k2}` against `{k2, k3}`,
    /// and `{a(k1), b(k1)}` against `{a(k2), b(k3)}`, whose every element is separated from the
    /// other set's only by a pair of literals, stop in a strict scope and are `false` under
    /// `distinct-elements`, as do one-item lists of `k1` and `k2`. Maps binding `k1` to `1` and to
    /// `2` are `false` with no reading; maps binding `k1` and `k2` stay undecided. A set equal to
    /// itself through a literal is `true` under that reading (sentence (b)); `Int` sets decide in
    /// every scope with no reading.
    #[test]
    fn kequal_of_collections_holding_hookless_literals_reads_the_point_only_where_sizes_agree() {
        use crate::open_point::{DISTINCT_ELEMENTS, OpenPoint, ReadingMode};
        use open_point_scopes::{assert_reads, in_mode};
        let point = OpenPoint::HOOKLESS_TOKEN_LITERAL;
        let symbols = CollectionSymbols {
            unit: "unit".into(),
            element: "element".into(),
            concat: "concat".into(),
        };
        let set_definition = |element: &str, set: &str| {
            Arc::new(ListDefinition {
                symbols: symbols.clone(),
                element_sort: Sort::simple(element),
                list_sort: set.into(),
                set_kind: crate::term::SetSortKind::Library,
            })
        };
        let key_sets = set_definition("SortKey", "SortSet");
        let wrapped_sets = set_definition("SortWrapped", "SortWrappedSet");
        let int_sets = set_definition("SortInt", "SortIntSet");
        let key_lists = set_definition("SortKey", "SortList");
        let key_lists_again = key_lists.clone();
        let key_maps = Arc::new(MapDefinition {
            symbols: symbols.clone(),
            key_sort: Sort::simple("SortKey"),
            value_sort: Sort::simple("SortInt"),
            map_sort: "SortMap".into(),
            map_kind: crate::term::CollectionSortKind::Library,
        });
        let key_maps_again = key_maps.clone();
        let token =
            |text: &str| Term::domain_value_of(DomainKind::Token, Sort::simple("SortKey"), text);
        let wrap = |name: &str, text: &str| {
            Term::application(
                Arc::new(Symbol::constructor(
                    name,
                    vec![Sort::simple("SortKey")],
                    Sort::simple("SortWrapped"),
                )),
                Vec::new(),
                vec![token(text)],
            )
        };
        let keys = |texts: &[&str]| {
            Term::set(
                key_sets.clone(),
                texts.iter().map(|text| token(text)).collect(),
                None,
            )
        };
        let wrapped = |elements: &[(&str, &str)]| {
            Term::set(
                wrapped_sets.clone(),
                elements
                    .iter()
                    .map(|(name, text)| wrap(name, text))
                    .collect(),
                None,
            )
        };
        let ints = |values: &[i64]| {
            Term::set(
                int_sets.clone(),
                values
                    .iter()
                    .map(|value| int_term(BigInt::from(*value)))
                    .collect(),
                None,
            )
        };
        let at = |left: Term, right: Term| {
            hooked("KEQUAL.eq", Sort::simple("SortBool"), vec![left, right])
        };
        let evaluate = |term: &Term| evaluate_with_context(term, None, None, None, None, &mut None);
        let value = |value: bool| BuiltinResult::Value(bool_term(value));

        let differ_in_every_reading = [
            (keys(&["k1"]), keys(&[])),
            (keys(&["k1", "k2"]), keys(&["k3"])),
            (k_sequence(keys(&["k1"])), k_sequence(keys(&[]))),
            (
                Term::list(key_lists.clone(), vec![token("k1")], None),
                Term::list(key_lists, Vec::new(), None),
            ),
            (
                Term::map(
                    key_maps.clone(),
                    vec![(token("k1"), int_term(BigInt::one()))],
                    None,
                ),
                Term::map(key_maps, Vec::new(), None),
            ),
            (
                wrapped(&[("a", "k1"), ("b", "k1")]),
                wrapped(&[("a", "k2"), ("a", "k3")]),
            ),
            (ints(&[1]), ints(&[])),
            (ints(&[1]), ints(&[2])),
        ];
        for (left, right) in differ_in_every_reading {
            let comparison = at(left, right);
            for mode in [ReadingMode::Strict, ReadingMode::Default] {
                assert_eq!(
                    in_mode(mode, || evaluate(&comparison)),
                    Ok((value(false), Vec::new())),
                    "{mode:?}: {comparison:?}"
                );
            }
        }

        let differ_at_the_literals = [
            (keys(&["k1"]), keys(&["k2"])),
            (keys(&["k1", "k2"]), keys(&["k2", "k3"])),
            (
                wrapped(&[("a", "k1"), ("b", "k1")]),
                wrapped(&[("a", "k2"), ("b", "k3")]),
            ),
        ];
        for (left, right) in differ_at_the_literals {
            let comparison = at(left, right);
            assert_reads(point, DISTINCT_ELEMENTS, &value(false), || {
                evaluate(&comparison)
            });
        }

        // Lists of one length compare position by position; maps of one size binding the same
        // keys compare the values each key binds, in every reading; a key only one map binds
        // leaves the pair undecided, neither stopping nor reading.
        let key_list = |text: &str| Term::list(key_lists_again.clone(), vec![token(text)], None);
        assert_reads(point, DISTINCT_ELEMENTS, &value(false), || {
            evaluate(&at(key_list("k1"), key_list("k2")))
        });
        let key_map = |key: &str, bound: i64| {
            Term::map(
                key_maps_again.clone(),
                vec![(token(key), int_term(BigInt::from(bound)))],
                None,
            )
        };
        let rebound = at(key_map("k1", 1), key_map("k1", 2));
        let other_key = at(key_map("k1", 1), key_map("k2", 1));
        for mode in [ReadingMode::Strict, ReadingMode::Default] {
            assert_eq!(
                in_mode(mode, || evaluate(&rebound)),
                Ok((value(false), Vec::new())),
                "{mode:?}"
            );
            assert!(
                matches!(
                    in_mode(mode, || evaluate(&other_key)),
                    Ok((result, readings))
                        if !matches!(result, BuiltinResult::Value(_)) && readings.is_empty()
                ),
                "{mode:?}"
            );
        }

        let one_through_a_literal = at(keys(&["k1", "k2"]), keys(&["k1", "k2"]));
        assert_reads(point, DISTINCT_ELEMENTS, &value(true), || {
            evaluate(&one_through_a_literal)
        });
        let one_int_set = at(ints(&[1, 2]), ints(&[1, 2]));
        for mode in [ReadingMode::Strict, ReadingMode::Default] {
            assert_eq!(
                in_mode(mode, || evaluate(&one_int_set)),
                Ok((value(true), Vec::new())),
                "{mode:?}"
            );
        }
    }

    /// The hookless literal `text` of sort `SortKey`.
    fn hookless_key(text: &str) -> Term {
        Term::domain_value_of(DomainKind::Token, Sort::simple("SortKey"), text)
    }

    /// `depth` sets nested in one another, each holding one element, the innermost `innermost`:
    /// the set of level `n` is of sort `SortSet<n>`, whose elements are of the sort of level
    /// `n - 1`, `innermost`'s at the bottom.
    fn nested_sets(depth: usize, innermost: Term) -> Term {
        let symbols = CollectionSymbols {
            unit: "unit".into(),
            element: "element".into(),
            concat: "concat".into(),
        };
        let mut element_sort = innermost.sort();
        let mut term = innermost;
        for level in 1..=depth {
            let set_sort = format!("SortSet{level}");
            let definition = Arc::new(ListDefinition {
                symbols: symbols.clone(),
                element_sort,
                list_sort: set_sort.as_str().into(),
                set_kind: crate::term::SetSortKind::Library,
            });
            element_sort = Sort::simple(set_sort.as_str());
            term = Term::set(definition, vec![term], None);
        }
        term
    }

    /// `KEQUAL.eq` of `left` and `right`.
    fn kequal_eq(left: Term, right: Term) -> Term {
        hooked("KEQUAL.eq", Sort::simple("SortBool"), vec![left, right])
    }

    /// `KEQUAL` of two sets nested in one another `depth` levels deep, one element in each, is
    /// decided at every depth. Where the innermost elements are the hookless literals `k1` and
    /// `k2`, each level holds one element the other does not hold as a term and the two differ
    /// only at the literals: `false` under `distinct-elements`, and a strict scope stops. Where
    /// they are `a(k1)` and `b(k1)`, of two free constructors, they differ in every reading:
    /// `false` in both modes with no reading. Two equal operands that share no node are equal
    /// through the literal: `true` under `distinct-elements`.
    #[test]
    fn kequal_of_sets_nested_in_one_another_is_decided_at_every_depth() {
        use crate::open_point::{DISTINCT_ELEMENTS, OpenPoint, ReadingMode};
        use open_point_scopes::{assert_reads, in_mode};
        let evaluate = |term: &Term| evaluate_with_context(term, None, None, None, None, &mut None);
        for depth in [1, 8, 9, 64] {
            let literals = kequal_eq(
                nested_sets(depth, hookless_key("k1")),
                nested_sets(depth, hookless_key("k2")),
            );
            assert_reads(
                OpenPoint::HOOKLESS_TOKEN_LITERAL,
                DISTINCT_ELEMENTS,
                &BuiltinResult::Value(bool_term(false)),
                || evaluate(&literals),
            );
        }
        let operand = nested_sets(64, hookless_key("k1"));
        let equal = kequal_eq(operand.clone(), operand.unshared_copy());
        assert_reads(
            OpenPoint::HOOKLESS_TOKEN_LITERAL,
            DISTINCT_ELEMENTS,
            &BuiltinResult::Value(bool_term(true)),
            || evaluate(&equal),
        );
        let sort = Sort::simple("SortItem");
        let wrapped = |name: &str| {
            Term::application(
                Arc::new(Symbol::constructor(
                    name,
                    vec![Sort::simple("SortKey")],
                    sort,
                )),
                Vec::new(),
                vec![hookless_key("k1")],
            )
        };
        let constructors = kequal_eq(nested_sets(64, wrapped("a")), nested_sets(64, wrapped("b")));
        for mode in [ReadingMode::Strict, ReadingMode::Default] {
            let decided = in_mode(mode, || evaluate(&constructors));
            assert!(
                matches!(
                    &decided,
                    Ok((BuiltinResult::Value(found), readings))
                        if *found == bool_term(false) && readings.is_empty()
                ),
                "{mode:?}: a(k1) and b(k1) nested 64 levels deep are different values"
            );
        }
    }

    /// Two sets nested in one another `DEEP_NESTED_SETS` levels deep whose innermost elements
    /// are the hookless literals `k1` and `k2` are compared on a small native stack and in little
    /// memory, in both modes: each level's pair of sets is compared in two orders, and each order
    /// once, so the comparison holds a few hundred bytes a level.
    #[test]
    fn kequal_of_deeply_nested_sets_is_decided_on_a_small_stack_in_little_memory() {
        use crate::open_point::{DISTINCT_ELEMENTS, OpenPoint};
        use open_point_scopes::assert_reads;
        const DEEP_NESTED_SETS: usize = 2_000;
        const PEAK_BOUND: u64 = 2 << 20;
        std::thread::Builder::new()
            .stack_size(64 << 20)
            .spawn(|| {
                let literals = kequal_eq(
                    nested_sets(DEEP_NESTED_SETS, hookless_key("k1")),
                    nested_sets(DEEP_NESTED_SETS, hookless_key("k2")),
                );
                let peak = std::thread::scope(|scope| {
                    std::thread::Builder::new()
                        .stack_size(256 * 1024)
                        .spawn_scoped(scope, || {
                            let ((), peak) = crate::peak_memory::peak_during(|| {
                                assert_reads(
                                    OpenPoint::HOOKLESS_TOKEN_LITERAL,
                                    DISTINCT_ELEMENTS,
                                    &BuiltinResult::Value(bool_term(false)),
                                    || {
                                        evaluate_with_context(
                                            &literals, None, None, None, None, &mut None,
                                        )
                                    },
                                );
                            });
                            peak
                        })
                        .unwrap()
                        .join()
                        .unwrap()
                });
                assert!(peak <= PEAK_BOUND, "peak {peak} bytes");
            })
            .unwrap()
            .join()
            .unwrap();
    }

    /// `K` values built from `dotk`, `kseq` and items of sort `KItem` (with or without an
    /// injection), and operands of a user sort that are not `K` values, on both sides of
    /// `KEQUAL.eq`/`KEQUAL.ne`; operands of two different sorts are left undecided.
    #[test]
    fn kequal_compares_whole_k_sequences() {
        let k_item = Sort::simple("SortKItem");
        let k = Sort::simple("SortK");
        let kseq = Arc::new(Symbol::constructor("kseq", vec![k_item, k], k));
        let dotk = Term::application(
            Arc::new(Symbol::constructor("dotk", Vec::new(), k)),
            Vec::new(),
            Vec::new(),
        );
        let seq =
            |item: Term, tail: Term| Term::application(kseq.clone(), Vec::new(), vec![item, tail]);
        // `kseq` and `dotk` are the prelude's, which no sentence gives one value; the items and
        // the user's constructors are ordinary ones whose sentences are written as a kompiled
        // text writes them: one value (F1), one way (F3) and apart from the others of their sort
        // (F2), so that no separation here rests on kk:t396-ctor-attribute-alone. Each is in
        // kk:t401-inj-ctor-distinct's scope at the sort injected into its own (`SortInt` below
        // `SortKItem`, `SortBar` below `SortFoo`), as a text with one `sortInjection{}()` symbol
        // and those subsorts records it, so the convention parts it from those injections.
        let written = |mut symbol: Symbol, apart: &[&str]| {
            let source = if symbol.result_sort == k_item {
                Sort::simple("SortInt")
            } else {
                Sort::simple("SortBar")
            };
            symbol.attributes = symbol
                .attributes
                .with_stated_facts(crate::term::StatedSymbolFacts::new(
                    true,
                    true,
                    apart
                        .iter()
                        .map(|name| crate::term::Name::from(*name))
                        .collect(),
                ))
                .with_injection_sources_apart(std::collections::BTreeSet::from([source]));
            symbol
        };
        let item = |name: &str| {
            let other = if name == "a" { "b" } else { "a" };
            Term::application(
                Arc::new(written(
                    Symbol::constructor(name, Vec::new(), k_item),
                    &[other],
                )),
                Vec::new(),
                Vec::new(),
            )
        };
        let injected = |value: i64| {
            Term::injection(
                Sort::simple("SortInt"),
                k_item,
                int_term(BigInt::from(value)),
            )
        };
        let tail = Term::variable(Variable::new("K", k));
        let a = item("a");
        let b = item("b");
        let a_b = seq(a.clone(), seq(b.clone(), dotk.clone()));
        // Operands of a user symbol hooked `KEQUAL.eq` on a sort `Foo` above `Bar`: not K
        // sequences at all.
        let foo = Sort::simple("SortFoo");
        let user = |name: &str, sort: &Sort, arguments: Vec<Term>| {
            let argument_sorts = arguments.iter().map(Term::sort).collect();
            let other = if name == "x" { "y" } else { "x" };
            Term::application(
                Arc::new(written(
                    Symbol::constructor(name, argument_sorts, *sort),
                    &[other],
                )),
                Vec::new(),
                arguments,
            )
        };
        let x = user("x", &foo, Vec::new());
        let y_1 = user("y", &foo, vec![int_term(BigInt::from(1))]);
        let z = Term::injection(
            Sort::simple("SortBar"),
            foo,
            user("z", &Sort::simple("SortBar"), Vec::new()),
        );
        let cases = [
            (dotk.clone(), dotk.clone(), Some(true)),
            (dotk.clone(), seq(a.clone(), dotk.clone()), Some(false)),
            (
                seq(a.clone(), dotk.clone()),
                seq(a.clone(), dotk.clone()),
                Some(true),
            ),
            (
                seq(a.clone(), dotk.clone()),
                seq(b.clone(), dotk.clone()),
                Some(false),
            ),
            (a_b.clone(), a_b.clone(), Some(true)),
            (a_b.clone(), seq(a.clone(), dotk.clone()), Some(false)),
            (
                seq(injected(1), dotk.clone()),
                seq(a.clone(), dotk.clone()),
                Some(false),
            ),
            (
                seq(injected(1), a_b.clone()),
                seq(injected(1), a_b.clone()),
                Some(true),
            ),
            (seq(a.clone(), tail.clone()), dotk.clone(), Some(false)),
            (
                seq(a.clone(), tail.clone()),
                seq(b.clone(), dotk.clone()),
                Some(false),
            ),
            (tail.clone(), tail.clone(), Some(true)),
            (
                seq(a.clone(), tail.clone()),
                seq(a.clone(), dotk.clone()),
                None,
            ),
            (tail.clone(), dotk.clone(), None),
            (y_1.clone(), y_1.clone(), Some(true)),
            (x.clone(), y_1.clone(), Some(false)),
            (z.clone(), x.clone(), Some(false)),
        ];
        // Operands of two different sorts, `Foo` and `Bar` (one value, `z()`, spelled at each),
        // and `KItem` and `K`: no answer.
        let bare_z = user("z", &Sort::simple("SortBar"), Vec::new());
        let cases = cases.into_iter().chain([
            (z.clone(), bare_z.clone(), None),
            (x.clone(), bare_z, None),
            (a.clone(), seq(a.clone(), dotk.clone()), None),
        ]);
        // `true` on equal operands holding `kseq` or `dotk`, which no written sentence gives one
        // value, reads each as one element, kk:t400-ctor-functional's `one-value`, an operand
        // compared with itself included (ruling a8, which sites ask t400 (3')): each hook runs
        // in a default-mode scope, which takes it and records it there and nowhere else.
        for (left, right, expected) in cases {
            for (left, right) in [(&left, &right), (&right, &left)] {
                let arguments = [left.clone(), right.clone()];
                let reads_one_value =
                    expected == Some(true) && left.constructor_resting_on_one_value().is_some();
                let result = |hook| {
                    let scope = crate::open_point::ReadingScope::enter(
                        crate::open_point::ReadingMode::Default,
                    );
                    let value = match evaluate_hook(hook, &arguments) {
                        Ok(Ok(BuiltinResult::Value(value))) => read_bool(&value),
                        Ok(Ok(BuiltinResult::NotApplicable)) => None,
                        other => panic!("{hook} on {left:?} and {right:?}: {other:?}"),
                    };
                    let expected_readings: &[_] = if reads_one_value {
                        &[crate::open_point::ONE_VALUE]
                    } else {
                        &[]
                    };
                    assert_eq!(scope.readings(), expected_readings, "{hook} on {left:?}");
                    value
                };
                assert_eq!(result("KEQUAL.eq"), expected, "{left:?} ==K {right:?}");
                assert_eq!(
                    result("KEQUAL.ne"),
                    expected.map(|equal| !equal),
                    "{left:?} =/=K {right:?}"
                );
            }
        }
    }

    #[test]
    fn boolean_hooks_short_circuit_unknown_arguments() {
        let unknown = Term::variable(Variable::new("B", Sort::simple("SortBool")));
        let false_and_unknown = hooked(
            "BOOL.and",
            Sort::simple("SortBool"),
            vec![bool_term(false), unknown.clone()],
        );
        let true_and_unknown = hooked(
            "BOOL.and",
            Sort::simple("SortBool"),
            vec![bool_term(true), unknown],
        );

        assert_eq!(
            evaluate(&false_and_unknown),
            Ok(Ok(BuiltinResult::Value(bool_term(false))))
        );
        assert_eq!(
            evaluate(&true_and_unknown),
            Ok(Ok(BuiltinResult::NotApplicable))
        );
    }

    #[test]
    fn integer_hooks_preserve_arbitrary_precision() {
        let left = BigInt::parse_bytes(b"99999999999999999999999999999999999999", 10).unwrap();
        let right = BigInt::from(2);
        let addition = hooked(
            "INT.add",
            Sort::simple("SortInt"),
            vec![int_term(left.clone()), int_term(right.clone())],
        );
        let comparison = hooked(
            "INT.gt",
            Sort::simple("SortBool"),
            vec![int_term(left.clone()), int_term(right)],
        );

        assert_eq!(
            evaluate(&addition),
            Ok(Ok(BuiltinResult::Value(int_term(left + 2))))
        );
        assert_eq!(
            evaluate(&comparison),
            Ok(Ok(BuiltinResult::Value(bool_term(true))))
        );
    }

    #[test]
    fn int_pow_handles_exponents_beyond_u32() {
        let beyond_u32 = BigInt::one() << 32;
        let enormous: BigInt = BigInt::one() << 40;

        assert_eq!(
            evaluate_hook("INT.pow", &[int_term(BigInt::one()), int_term(beyond_u32)]),
            Ok(Ok(BuiltinResult::Value(int_term(BigInt::one()))))
        );
        assert_eq!(
            evaluate_hook(
                "INT.pow",
                &[int_term(BigInt::zero()), int_term(enormous.clone())],
            ),
            Ok(Ok(BuiltinResult::Value(int_term(BigInt::zero()))))
        );
        assert_eq!(
            evaluate_hook(
                "INT.pow",
                &[
                    int_term(BigInt::from(-1)),
                    int_term(&enormous + BigInt::one()),
                ],
            ),
            Ok(Ok(BuiltinResult::Value(int_term(BigInt::from(-1)))))
        );
        assert!(matches!(
            evaluate_hook("INT.pow", &[int_term(BigInt::from(2)), int_term(enormous)]),
            Ok(Ok(BuiltinResult::Unsupported(
                UnsupportedHookReason::ResultTooLarge { .. }
            )))
        ));
        // A negative exponent is the open point int-pow-negative: the default's `no-value` at a
        // base other than 1 and -1 in a default-mode run.
        let _scope =
            crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
        assert_eq!(
            evaluate_hook(
                "INT.pow",
                &[int_term(BigInt::from(2)), int_term(BigInt::from(-1))],
            ),
            Ok(Ok(BuiltinResult::Bottom(Undefinedness::Stated)))
        );
    }

    /// A left shift whose result would exceed the integer result bound is reported as too large
    /// rather than allocated; a zero value and results within the bound are still computed.
    #[test]
    fn int_shl_beyond_the_result_bound_is_unsupported() {
        let shl = |value: BigInt, amount: BigInt| {
            evaluate_hook("INT.shl", &[int_term(value), int_term(amount)])
        };
        for amount in [
            BigInt::one() << 32u32,
            (BigInt::one() << 32u32) + 1,
            BigInt::one() << 40u32,
        ] {
            assert!(
                matches!(
                    shl(BigInt::one(), amount.clone()),
                    Ok(Ok(BuiltinResult::Unsupported(
                        UnsupportedHookReason::ResultTooLarge { .. }
                    )))
                ),
                "1 <<Int {amount}"
            );
            assert_eq!(
                shl(BigInt::zero(), amount.clone()),
                Ok(Ok(BuiltinResult::Value(int_term(BigInt::zero())))),
                "0 <<Int {amount}"
            );
        }
        assert_eq!(
            shl(BigInt::from(3), BigInt::from(100)),
            Ok(Ok(BuiltinResult::Value(int_term(
                BigInt::from(3) << 100u32
            ))))
        );
    }

    /// `A ^%Int B C` is `(A ^Int B) %Int C`, the remainder of the t-division of the power by `C`,
    /// whose sign is that of the power whatever the sign of `C`, and has no value at `C = 0`
    /// (kk:t203-int-powmod, krs/semantics/kore/texts/t203-int-powmod/entry.toml:15, its points
    /// :17-21, reasons (3)-(4) :26-27). Not SMT-LIB's Euclidean `mod` its `smt-hook` names, which
    /// is 2 at `(-2) ^%Int 3 5` (reason (5) :28).
    #[test]
    fn powmod_is_the_t_division_remainder_of_the_power() {
        let powmod = |base: i64, exponent: i64, modulus: i64| {
            evaluate_hook(
                "INT.powmod",
                &[
                    int_term(BigInt::from(base)),
                    int_term(BigInt::from(exponent)),
                    int_term(BigInt::from(modulus)),
                ],
            )
        };
        let value = |value: i64| Ok(Ok(BuiltinResult::Value(int_term(BigInt::from(value)))));
        for (base, exponent, modulus, expected) in [
            // t203's points (entry.toml:17-20).
            (2, 3, 5, 3),
            (-2, 3, 5, -3),
            (-2, 3, -5, -3),
            (-2, 2, 5, 4),
            // The sign is the power's, never the modulus': a positive power by a negative
            // modulus, a negative power that `C` divides (0, not `-0` or `|C|`), and the
            // exponent 0, whose power 1 is divided by `C = ±1` to 0.
            (2, 3, -5, 3),
            (-1, 1, 5, -1),
            (-3, 5, 7, -5),
            (-2, 3, 8, 0),
            (-2, 3, -4, 0),
            (5, 0, 7, 1),
            (-5, 0, 1, 0),
            (0, 0, -1, 0),
            (0, 3, 5, 0),
        ] {
            assert_eq!(
                powmod(base, exponent, modulus),
                value(expected),
                "{base} ^%Int {exponent} {modulus}"
            );
        }
        // The square-and-multiply against the definition, the power reduced once, on a grid.
        for base in -4i64..=4 {
            for exponent in 0u32..=6 {
                for modulus in (-6i64..=6).filter(|modulus| *modulus != 0) {
                    let expected = BigInt::from(base).pow(exponent) % BigInt::from(modulus);
                    assert_eq!(
                        powmod(base, exponent.into(), modulus),
                        Ok(Ok(BuiltinResult::Value(int_term(expected)))),
                        "{base} ^%Int {exponent} {modulus}"
                    );
                }
            }
        }
        // A negative exponent: the open point int-powmod-negative, at which a default-mode run
        // takes the policy's `integer-power` for the bases 1 and -1 (kk:t208-int-powmod-negative,
        // krs/semantics/kore/texts/t208-int-powmod-negative/entry.toml:34, `(-1) ^%Int -3 5 = -1`),
        // and the value is that power's t-division remainder.
        for (base, exponent, modulus, expected) in [
            (-1, -3, 5, -1),
            (-1, -1, 7, -1),
            (-1, -3, -7, -1),
            (-1, -2, 7, 1),
            (1, -3, 5, 1),
            (1, -5, -7, 1),
            (1, -1, 1, 0),
            (-1, -1, -1, 0),
        ] {
            let scope =
                crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
            assert_eq!(
                powmod(base, exponent, modulus),
                value(expected),
                "{base} ^%Int {exponent} {modulus}"
            );
            assert_eq!(
                scope.readings(),
                vec![crate::open_point::parameter_reading!(
                    crate::open_point::OpenPoint::INT_POWMOD_NEGATIVE,
                    "integer-power"
                )],
                "{base} ^%Int {exponent} {modulus}"
            );
        }
        // `C = 0` has no value at every `A` and `B` (entry.toml:21, reason (4) :27), a negative
        // `B` included, where no reading is taken: the zero divisor alone decides it, as the
        // contrast at `C = 5` (a reading taken) shows.
        for (base, exponent) in [(2, 3), (-2, 3), (0, 0), (1, -1), (-1, -3), (2, -1)] {
            let scope =
                crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
            assert_eq!(
                powmod(base, exponent, 0),
                Ok(Ok(BuiltinResult::Bottom(Undefinedness::Stated))),
                "{base} ^%Int {exponent} 0"
            );
            assert_eq!(scope.readings(), Vec::new(), "{base} ^%Int {exponent} 0");
            if exponent < 0 {
                let _ = powmod(base, exponent, 5);
                assert_eq!(scope.readings().len(), 1, "{base} ^%Int {exponent} 5");
            }
        }
    }

    /// From one-word arguments, a result of exactly `MAX_INT_RESULT_BITS` bits is computed and
    /// one more bit is reported as too large, for `^Int` and `<<Int` alike.
    #[test]
    fn int_results_are_computed_up_to_the_result_bound() {
        let bound = BigInt::from(MAX_INT_RESULT_BITS);
        let too_large = |result: Stoppable<Result<BuiltinResult, BuiltinError>>| {
            matches!(
                result,
                Ok(Ok(BuiltinResult::Unsupported(
                    UnsupportedHookReason::ResultTooLarge { .. }
                )))
            )
        };
        for amount in [&bound - 1u8, bound.clone()] {
            let shifted = evaluate_hook(
                "INT.shl",
                &[int_term(BigInt::one()), int_term(amount.clone())],
            );
            let powered = evaluate_hook(
                "INT.pow",
                &[int_term(BigInt::from(2)), int_term(amount.clone())],
            );
            if amount < bound {
                let expected = Ok(Ok(BuiltinResult::Value(int_term(
                    BigInt::one() << amount.to_usize().unwrap(),
                ))));
                assert_eq!(shifted, expected, "1 <<Int {amount}");
                assert_eq!(powered, expected, "2 ^Int {amount}");
            } else {
                assert!(too_large(shifted), "1 <<Int {amount}");
                assert!(too_large(powered), "2 ^Int {amount}");
            }
        }
    }

    /// A refusal names an operand above 64 bits by its size, not its digits: the message of a
    /// result too large to compute must not cost the decimal rendering of its operands, which
    /// grows faster than linearly in their length (and was paid on every evaluation of `^Int`).
    #[test]
    fn a_refusal_describes_large_operands_by_their_size() {
        let base = num_traits::pow(BigInt::from(3), 200_000);
        let bits = base.bits();
        let amount = BigInt::from(1_u64 << 40);
        for (hook, operator) in [("INT.pow", "^Int"), ("INT.shl", "<<Int")] {
            let refused = evaluate_hook(hook, &[int_term(base.clone()), int_term(amount.clone())]);
            let Ok(Ok(BuiltinResult::Unsupported(UnsupportedHookReason::ResultTooLarge {
                detail,
            }))) = refused
            else {
                panic!("{hook}: {refused:?}");
            };
            assert!(
                detail.starts_with(&format!("a {bits}-bit integer {operator} 1099511627776 ")),
                "{hook}: {detail}"
            );
            assert!(detail.len() < 120, "{hook}: {detail}");
        }
        assert_eq!(describe_int(&BigInt::from(-5)), "-5");
        assert_eq!(
            describe_int(&-(BigInt::one() << 64u32)),
            "a negative 65-bit integer"
        );
    }

    /// A result is refused only when it is large relative to its arguments
    /// (`result_size_limit`): within twice their size it is computed whatever the floor, as
    /// `*Int` computes `Y *Int Y`; from small arguments the floor applies. A floor of 64 bits
    /// stands for `MAX_INT_RESULT_BITS` here.
    #[test]
    fn results_are_bounded_relative_to_their_arguments() {
        let floor = 64;
        let value = |result: HookResult<BuiltinResult>| match result {
            Ok(BuiltinResult::Value(term)) => read_int(&term),
            _ => None,
        };
        let refused = |result: HookResult<BuiltinResult>| {
            matches!(
                result,
                Ok(BuiltinResult::Unsupported(
                    UnsupportedHookReason::ResultTooLarge { .. }
                ))
            )
        };
        let pow = |base: &BigInt, exponent: u64| {
            int_pow_within(
                &[int_term(base.clone()), int_term(BigInt::from(exponent))],
                floor,
            )
        };
        let shl = |value: &BigInt, amount: u64| {
            int_shift_within(
                "INT.shl",
                &[int_term(value.clone()), int_term(BigInt::from(amount))],
                false,
                floor,
            )
        };
        // A 100-bit value, above the floor, as `*Int` can build one.
        let y = (BigInt::one() << 99u32) + 12_345u32;
        assert_eq!(value(pow(&y, 1)), Some(y.clone()));
        // 200 bits, within 2 * (100 + 2); 300 bits is not.
        assert_eq!(value(pow(&y, 2)), Some(&y * &y));
        assert!(refused(pow(&y, 3)));
        assert_eq!(value(shl(&y, 1)), Some(&y << 1u32));
        // 214 bits is exactly 2 * (100 + 7), 7 being the length of the shift amount.
        assert_eq!(value(shl(&y, 114)), Some(&y << 114u32));
        assert!(refused(shl(&y, 115)));
        // From one- and two-bit arguments, the floor.
        assert_eq!(value(shl(&BigInt::one(), 63)), Some(BigInt::one() << 63u32));
        assert!(refused(shl(&BigInt::one(), 64)));
        assert_eq!(
            value(pow(&BigInt::from(2), 63)),
            Some(BigInt::one() << 63u32)
        );
        assert!(refused(pow(&BigInt::from(2), 64)));
        assert!(refused(pow(&BigInt::from(3), 41)));
        assert_eq!(
            value(pow(&BigInt::from(3), 40)),
            Some(num_traits::pow(BigInt::from(3), 40))
        );
        assert_eq!(result_size_limit(64, 10), 64);
        assert_eq!(result_size_limit(64, 33), 66);
        assert_eq!(result_size_limit(64, u64::MAX), u64::MAX);
    }

    /// The size of a power is decided before it is computed, so a power above the bound is
    /// never computed only to be refused (`3 ^Int 700000` has at least 700,001 bits, below a
    /// bound of 2^20 bits, and in fact 1,109,474, above it); and the decision agrees with the
    /// exact length.
    #[test]
    fn power_size_is_decided_before_computing() {
        let bound = 1 << 20;
        for (base, exponent, expected) in [
            (3, 700_000, PowerSize::TooLarge),
            (-3, 700_000, PowerSize::TooLarge),
            (3, 600_000, PowerSize::Fits),
            (2, bound, PowerSize::TooLarge),
            (2, bound - 1, PowerSize::Fits),
            (-2, bound - 1, PowerSize::Fits),
            (4, bound / 2, PowerSize::TooLarge),
            (4, bound / 2 - 1, PowerSize::Fits),
        ] {
            assert_eq!(
                power_size(&BigInt::from(base), exponent, bound),
                expected,
                "{base} ^Int {exponent}"
            );
        }
        // log2 of 3 * 2^199 + 12345 is about 200.585: 5227 * 200.585 < 2^20 < 5228 * 200.585,
        // and both exponents pass the minimum-length check (200 * 5228 + 1 < 2^20).
        let large_base = (BigInt::from(3) << 199u32) + 12_345u32;
        assert_eq!(power_size(&large_base, 5_228, bound), PowerSize::TooLarge);
        assert_eq!(power_size(&large_base, 5_227, bound), PowerSize::Fits);
        // Against the exact length, for small bounds: a decided answer is never wrong.
        for bound in [8u64, 63, 64, 65, 200, 1000] {
            for base in 2u32..300 {
                for exponent in 1u32..80 {
                    let bits = BigInt::from(base).pow(exponent).bits();
                    match power_size(&BigInt::from(base), u64::from(exponent), bound) {
                        PowerSize::Fits => assert!(bits <= bound, "{base}^{exponent} {bound}"),
                        PowerSize::TooLarge => assert!(bits > bound, "{base}^{exponent} {bound}"),
                        PowerSize::Undecided => {
                            panic!("{base}^{exponent} against {bound} left undecided")
                        }
                    }
                }
            }
        }
    }

    /// `domains.md`: shifting by a negative quantity is `#False`, in either direction and
    /// whatever the shifted value; it is not a shift the other way.
    #[test]
    fn int_shift_by_a_negative_amount_is_undefined() {
        for hook in ["INT.shl", "INT.shr"] {
            for (value, amount) in [(8, -1), (0, -1), (-8, -2)] {
                assert_eq!(
                    evaluate_hook(
                        hook,
                        &[
                            int_term(BigInt::from(value)),
                            int_term(BigInt::from(amount))
                        ],
                    ),
                    Ok(Ok(BuiltinResult::Bottom(Undefinedness::Stated))),
                    "{value} {hook} {amount}"
                );
            }
            assert_eq!(
                evaluate_hook(
                    hook,
                    &[int_term(BigInt::one()), int_term(-(BigInt::one() << 70u32))]
                ),
                Ok(Ok(BuiltinResult::Bottom(Undefinedness::Stated))),
                "{hook} by -2^70"
            );
        }
    }

    #[test]
    fn int_shift_beyond_usize_is_computed_or_unsupported() {
        let beyond_usize = BigInt::one() << usize::BITS;

        assert_eq!(
            evaluate_hook(
                "INT.shr",
                &[int_term(BigInt::from(8)), int_term(beyond_usize.clone())],
            ),
            Ok(Ok(BuiltinResult::Value(int_term(BigInt::zero()))))
        );
        assert_eq!(
            evaluate_hook(
                "INT.shr",
                &[int_term(BigInt::from(-8)), int_term(beyond_usize.clone()),],
            ),
            Ok(Ok(BuiltinResult::Value(int_term(BigInt::from(-1)))))
        );
        assert_eq!(
            evaluate_hook(
                "INT.shl",
                &[int_term(BigInt::zero()), int_term(beyond_usize.clone())],
            ),
            Ok(Ok(BuiltinResult::Value(int_term(BigInt::zero()))))
        );
        assert!(matches!(
            evaluate_hook(
                "INT.shl",
                &[int_term(BigInt::one()), int_term(beyond_usize)],
            ),
            Ok(Ok(BuiltinResult::Unsupported(
                UnsupportedHookReason::ResultTooLarge { .. }
            )))
        ));
    }

    /// `bitRangeInt` and `signExtendBitRangeInt` are the functions their `domains.md` equations
    /// in module `INT` state:
    ///
    /// - `bitRangeInt(I, IDX, LEN) = (I >>Int IDX) modInt (1 <<Int LEN)`;
    /// - `signExtendBitRangeInt(I, IDX, LEN) = (bitRangeInt(I, IDX, LEN) +Int H) modInt
    ///   (1 <<Int LEN) -Int H`, `H = 1 <<Int (LEN -Int 1)`.
    ///
    /// Each right-hand side is composed here from the backend's own `>>Int`, `<<Int`, `modInt`,
    /// `+Int` and `-Int`, and is undefined wherever one of its steps is (a shift by a negative
    /// amount); the hooks must give exactly that, on negative and multi-word integers and on
    /// indices beyond any machine word.
    #[test]
    fn bit_ranges_are_the_value_of_their_domains_equations() {
        // One step of a right-hand side; `None` is undefined, in an operand or in the step.
        let step = |hook: &str, operands: &[&Option<BigInt>]| -> Option<BigInt> {
            let operands = operands
                .iter()
                .map(|operand| (*operand).clone().map(int_term))
                .collect::<Option<Vec<_>>>()?;
            match evaluate_hook(hook, &operands) {
                Ok(Ok(BuiltinResult::Value(value))) => Some(read_int(&value).unwrap()),
                Ok(Ok(BuiltinResult::Bottom(Undefinedness::Stated))) => None,
                other => panic!("{hook} on {operands:?}: {other:?}"),
            }
        };
        let hook = |hook: &str, arguments: [&BigInt; 3]| -> Option<BigInt> {
            let arguments = arguments.map(|argument| int_term(argument.clone()));
            match evaluate_hook(hook, &arguments) {
                Ok(Ok(BuiltinResult::Value(value))) => Some(read_int(&value).unwrap()),
                Ok(Ok(BuiltinResult::Bottom(Undefinedness::Stated))) => None,
                other => panic!("{hook} on {arguments:?}: {other:?}"),
            }
        };
        let one = Some(BigInt::one());
        let large = BigInt::one() << 70u32;
        let values = (-300..300)
            .map(BigInt::from)
            .chain([
                &large - 1u8,
                large.clone(),
                &large + 1u8,
                -&large - 1u8,
                -large.clone(),
                -&large + 1u8,
            ])
            .collect::<Vec<_>>();
        let indices = [-2, -1, 0, 1, 3, 64]
            .map(BigInt::from)
            .into_iter()
            .chain([BigInt::one() << 64u32])
            .collect::<Vec<_>>();
        let lengths = [-2, -1, 0, 1, 3, 8, 65].map(BigInt::from);
        let (mut defined, mut undefined) = (0, 0);
        for value in &values {
            for index in &indices {
                for length in &lengths {
                    let (i, idx, len) = (
                        Some(value.clone()),
                        Some(index.clone()),
                        Some(length.clone()),
                    );
                    let modulus = step("INT.shl", &[&one, &len]);
                    let bit_range = step("INT.emod", &[&step("INT.shr", &[&i, &idx]), &modulus]);
                    let half = step("INT.shl", &[&one, &step("INT.sub", &[&len, &one])]);
                    let sign_extended = step(
                        "INT.sub",
                        &[
                            &step(
                                "INT.emod",
                                &[&step("INT.add", &[&bit_range, &half]), &modulus],
                            ),
                            &half,
                        ],
                    );
                    let arguments = [value, index, length];
                    assert_eq!(
                        hook("INT.bitRange", arguments),
                        bit_range,
                        "bitRangeInt({value}, {index}, {length})"
                    );
                    assert_eq!(
                        hook("INT.signExtendBitRange", arguments),
                        sign_extended,
                        "signExtendBitRangeInt({value}, {index}, {length})"
                    );
                    for result in [&bit_range, &sign_extended] {
                        if result.is_some() {
                            defined += 1;
                        } else {
                            undefined += 1;
                        }
                    }
                }
            }
        }
        assert!(defined > 0 && undefined > 0, "{defined} {undefined}");
    }

    /// The bit-range hooks are bounded by the size of their result, not by the `1 <<Int LEN` of
    /// their equations: a value of a few bits is computed whatever the length, and only a result
    /// above the `Int` result bound (`result_size_limit`), the run of ones a negative value
    /// leaves in a long unsigned range, is refused. Undefinedness is decided before size.
    #[test]
    fn bit_ranges_are_bounded_by_their_result_not_by_two_to_the_length() {
        let length = BigInt::one() << 30u32;
        let evaluate = |hook: &str, value: i64, index: i64| {
            evaluate_hook(
                hook,
                &[
                    int_term(BigInt::from(value)),
                    int_term(BigInt::from(index)),
                    int_term(length.clone()),
                ],
            )
        };
        assert_eq!(
            evaluate("INT.bitRange", 5, 0),
            Ok(Ok(BuiltinResult::Value(int_term(BigInt::from(5)))))
        );
        assert_eq!(
            evaluate("INT.signExtendBitRange", -1, 0),
            Ok(Ok(BuiltinResult::Value(int_term(BigInt::from(-1)))))
        );
        let refused = evaluate("INT.bitRange", -1, 0);
        assert!(
            matches!(
                refused,
                Ok(Ok(BuiltinResult::Unsupported(
                    UnsupportedHookReason::ResultTooLarge { .. }
                )))
            ),
            "{refused:?}"
        );
        assert_eq!(
            evaluate("INT.bitRange", -1, -1),
            Ok(Ok(BuiltinResult::Bottom(Undefinedness::Stated)))
        );
    }

    #[test]
    fn int_equality_is_reflexive_on_function_patterns() {
        let argument = hooked(
            "TEST.function",
            Sort::simple("SortInt"),
            vec![Term::variable(Variable::new("X", Sort::simple("SortInt")))],
        );

        assert_eq!(
            evaluate_hook("INT.eq", &[argument.clone(), argument.clone()]),
            Ok(Ok(BuiltinResult::Value(bool_term(true))))
        );
        assert_eq!(
            evaluate_hook("INT.ne", &[argument.clone(), argument]),
            Ok(Ok(BuiltinResult::Value(bool_term(false))))
        );
    }

    /// K31: a comparison of a term with itself has, where the term is defined, the value it has
    /// at equal operands, for every integer and string comparison; the caller states the term's
    /// definedness (`simplify::hook_argument_definedness`). Different symbolic operands stay
    /// undecided.
    #[test]
    fn a_comparison_of_a_term_with_itself_has_its_value_at_equal_operands() {
        let applied = |sort: &str| {
            hooked(
                "TEST.function",
                Sort::simple(sort),
                vec![Term::variable(Variable::new("X", Sort::simple(sort)))],
            )
        };
        let (int, string) = (applied("SortInt"), applied("SortString"));
        for (hook, value) in [
            ("INT.eq", true),
            ("INT.ne", false),
            ("INT.le", true),
            ("INT.ge", true),
            ("INT.lt", false),
            ("INT.gt", false),
        ] {
            assert_eq!(
                evaluate_hook(hook, &[int.clone(), int.clone()]),
                Ok(Ok(BuiltinResult::Value(bool_term(value)))),
                "{hook}"
            );
        }
        for (hook, value) in [
            ("STRING.eq", true),
            ("STRING.ne", false),
            ("STRING.le", true),
            ("STRING.ge", true),
            ("STRING.lt", false),
            ("STRING.gt", false),
        ] {
            assert_eq!(
                evaluate_hook(hook, &[string.clone(), string.clone()]),
                Ok(Ok(BuiltinResult::Value(bool_term(value)))),
                "{hook}"
            );
        }
        let other = |sort: &str| Term::variable(Variable::new("Y", Sort::simple(sort)));
        assert!(!matches!(
            evaluate_hook("INT.le", &[int, other("SortInt")]),
            Ok(Ok(BuiltinResult::Value(_)))
        ));
        assert!(!matches!(
            evaluate_hook("STRING.lt", &[string, other("SortString")]),
            Ok(Ok(BuiltinResult::Value(_)))
        ));
    }

    #[test]
    fn kequal_decides_distinct_constructor_like_collections() {
        let symbols = CollectionSymbols {
            unit: "unit".into(),
            element: "element".into(),
            concat: "concat".into(),
        };
        let map_definition = Arc::new(MapDefinition {
            symbols: symbols.clone(),
            key_sort: Sort::simple("SortInt"),
            value_sort: Sort::simple("SortInt"),
            map_sort: "SortMap".into(),
            map_kind: crate::term::CollectionSortKind::Library,
        });
        let list_definition = Arc::new(ListDefinition {
            symbols,
            element_sort: Sort::simple("SortInt"),
            list_sort: "SortList".into(),
            set_kind: crate::term::SetSortKind::Library,
        });
        let left_map = Term::map(
            map_definition.clone(),
            vec![(int_term(BigInt::one()), int_term(BigInt::from(2)))],
            None,
        );
        let right_map = Term::map(
            map_definition,
            vec![(int_term(BigInt::one()), int_term(BigInt::from(3)))],
            None,
        );
        let left_list = Term::list(list_definition.clone(), vec![int_term(BigInt::one())], None);
        let right_list = Term::list(list_definition, vec![int_term(BigInt::from(2))], None);

        assert_eq!(evaluate_equality(&left_map, &right_map, None), Some(false));
        assert_eq!(
            evaluate_equality(&left_list, &right_list, None),
            Some(false)
        );
        assert_eq!(evaluate_equality(&left_map, &left_map, None), Some(true));
    }

    /// The kind of `String2Token`'s value is the one the definition gives the application's
    /// result sort, so without a definition no token is built (with one, `tests::domain_values`
    /// of the crate).
    #[test]
    fn string_to_token_without_a_definition_builds_nothing() {
        let application = hooked(
            "STRING.string2token",
            Sort::simple("SortIdentifier"),
            vec![Term::string("alpha")],
        );

        assert_eq!(evaluate(&application), Ok(Ok(BuiltinResult::NotApplicable)));
    }

    fn evaluate_int(
        hook: &str,
        arguments: &[i64],
    ) -> Stoppable<Result<BuiltinResult, BuiltinError>> {
        evaluate_hook(
            hook,
            &arguments
                .iter()
                .copied()
                .map(BigInt::from)
                .map(int_term)
                .collect::<Vec<_>>(),
        )
    }

    fn float_term(value: &str) -> Term {
        Term::raw_domain_value(Sort::simple("SortFloat"), value)
    }

    /// `hook` (`FLOAT.round` or `FLOAT.int2float`) at `arguments`, an inexact conversion: its
    /// input is no datum of the target format, so its value is the open point
    /// float-inexact-conversion (kk:t142-float-inexact-rounding). A default-mode run takes
    /// `nearest-even`, records it and gives `expected`, the input rounded to nearest, ties to
    /// even; a strict run stops at the point.
    fn assert_converts_to_nearest_even(hook: &str, arguments: &[Term], expected: &str) {
        use crate::open_point::{
            NEAREST_EVEN, OpenPoint, ParameterReading, ReadingMode, ReadingScope,
        };
        const POINT: OpenPoint = OpenPoint::FLOAT_INEXACT_CONVERSION;
        {
            let scope = ReadingScope::enter(ReadingMode::Default);
            assert_eq!(
                evaluate_hook(hook, arguments),
                Ok(Ok(BuiltinResult::Value(float_term(expected)))),
                "{hook}{arguments:?}"
            );
            assert_eq!(
                scope.readings(),
                [ParameterReading::of(POINT, NEAREST_EVEN)],
                "{hook}{arguments:?}"
            );
        }
        let _scope = ReadingScope::enter(ReadingMode::Strict);
        let result = evaluate_hook(hook, arguments);
        assert!(
            matches!(
                result,
                Ok(Err(BuiltinError::OpenPoint { points, .. })) if points == POINT
            ),
            "{hook}{arguments:?} strict: {result:?}"
        );
    }

    /// `minFloat` or `maxFloat` (`hook`) at `arguments`, two data of one value of which the text
    /// names neither (`cause`, the entry and clause that say so): left unevaluated, defined, no
    /// open point, in a default-mode run reading nothing, and the same in no scope.
    fn assert_min_max_names_neither(hook: &str, arguments: &[Term], cause: &str) {
        use crate::open_point::{ReadingMode, ReadingScope};
        let check = |outcome: Stoppable<Result<BuiltinResult, BuiltinError>>| match outcome {
            Ok(Ok(BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                detail,
                defined: true,
                defined_at_defined_arguments: true,
                at_a_silence: false,
                point: None,
            }))) => assert!(detail.contains(cause), "{hook}{arguments:?}: {detail}"),
            other => panic!("{hook}{arguments:?}: {other:?}"),
        };
        {
            let scope = ReadingScope::enter(ReadingMode::Default);
            check(evaluate_hook(hook, arguments));
            assert!(scope.readings().is_empty(), "{hook}{arguments:?}");
        }
        check(evaluate_hook(hook, arguments));
    }

    /// `hook` at `arguments`, whose value rests on which zero a zero token among them names
    /// (float-zero-literal-sign, kk:t290-float-literal-neg-zero): a default-mode run takes
    /// `written-sign`, records it and gives `expected`, and work in no scope leaves the
    /// application unevaluated at that point.
    fn assert_written_sign(hook: &str, arguments: &[Term], expected: BuiltinResult) {
        use crate::open_point::{
            OpenPoint, ParameterReading, ReadingMode, ReadingScope, WRITTEN_SIGN,
        };
        const POINT: OpenPoint = OpenPoint::FLOAT_ZERO_LITERAL_SIGN;
        {
            let scope = ReadingScope::enter(ReadingMode::Default);
            assert_eq!(
                evaluate_hook(hook, arguments),
                Ok(Ok(expected)),
                "{hook}{arguments:?}"
            );
            assert_eq!(
                scope.readings(),
                [ParameterReading::of(POINT, WRITTEN_SIGN)],
                "{hook}{arguments:?}"
            );
        }
        assert!(
            matches!(
                evaluate_hook(hook, arguments),
                Ok(Ok(BuiltinResult::Unsupported(
                    UnsupportedHookReason::Unspecified {
                        point: Some(POINT),
                        ..
                    }
                )))
            ),
            "{hook}{arguments:?} in no scope"
        );
    }

    #[test]
    fn float_representation_hooks_use_canonical_k_tokens() {
        // `--Float 0.0f` is the point neg-zero, whose default `neg-flip-zero` a default-mode
        // evaluation takes.
        let _default =
            crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
        let cases = [
            (
                "FLOAT.precision",
                vec![float_term("0.1f")],
                BuiltinResult::Value(int_term(BigInt::from(24))),
            ),
            (
                "FLOAT.exponentBits",
                vec![float_term("0.1p53x11")],
                BuiltinResult::Value(int_term(BigInt::from(11))),
            ),
            (
                "FLOAT.sign",
                vec![float_term("-0.0p24x8")],
                BuiltinResult::Value(bool_term(true)),
            ),
            (
                "FLOAT.isNaN",
                vec![float_term("NaNp53x11")],
                BuiltinResult::Value(bool_term(true)),
            ),
            (
                "FLOAT.neg",
                vec![float_term("0.1")],
                BuiltinResult::Value(float_term("-1.0000000000000001e-01p53x11")),
            ),
            (
                "FLOAT.neg",
                vec![float_term("0.1f")],
                BuiltinResult::Value(float_term("-1.00000001e-01p24x8")),
            ),
            (
                "FLOAT.neg",
                vec![float_term("0.0f")],
                BuiltinResult::Value(float_term("-0e+00p24x8")),
            ),
            (
                "FLOAT.neg",
                vec![float_term("-Infinity")],
                BuiltinResult::Value(float_term("Infinityp53x11")),
            ),
        ];

        for (hook, arguments, expected) in cases {
            assert_eq!(evaluate_hook(hook, &arguments), Ok(Ok(expected)), "{hook}");
        }
    }

    /// `ArgumentOutOfRange` whose detail contains every one of `needles`.
    fn assert_uncomputed_format(
        outcome: Stoppable<Result<BuiltinResult, BuiltinError>>,
        needles: &[&str],
        case: &str,
    ) {
        let Ok(Ok(BuiltinResult::Unsupported(UnsupportedHookReason::ArgumentOutOfRange {
            detail,
        }))) = outcome
        else {
            panic!("{case}: expected ArgumentOutOfRange, got {outcome:?}");
        };
        for needle in needles {
            assert!(
                detail.contains(needle),
                "{case}: {detail:?} lacks {needle:?}"
            );
        }
    }

    /// A Float of a format other than binary32 and binary64 is a value the backend does not
    /// compute: the hooks that read only the suffix, the `NaN` lexeme and the sign evaluate on
    /// every format whose fields are at least 2, and every other hook, or any hook on a field of
    /// 1, is the unsupported-hook outcome naming the format. A field of 0 names no format, so the
    /// token names no Float.
    #[test]
    fn float_tokens_reject_unsupported_or_malformed_ground_formats() {
        let int = |value: i64| BuiltinResult::Value(int_term(BigInt::from(value)));
        let boolean = |value: bool| BuiltinResult::Value(bool_term(value));
        let cases = [
            ("FLOAT.precision", "-1.0p113x15", int(113)),
            ("FLOAT.exponentBits", "-1.0p113x15", int(15)),
            ("FLOAT.sign", "-1.0p113x15", boolean(true)),
            ("FLOAT.isNaN", "-1.0p113x15", boolean(false)),
            ("FLOAT.precision", "NaNp113x15", int(113)),
            ("FLOAT.exponentBits", "NaNp113x15", int(15)),
            ("FLOAT.isNaN", "NaNp113x15", boolean(true)),
            ("FLOAT.sign", "-1e-30p11x5", boolean(true)),
            ("FLOAT.precision", "1.0p2x2", int(2)),
            ("FLOAT.precision", "1.0p053x011", int(53)),
            ("FLOAT.exponentBits", "1.0p024x008", int(8)),
        ];
        for (hook, token, expected) in cases {
            assert_eq!(
                evaluate_hook(hook, &[float_term(token)]),
                Ok(Ok(expected)),
                "{hook}({token})"
            );
        }
        // The sign of a zero token of a format the evaluator reads from the token alone is that
        // of the zero it names.
        assert_written_sign("FLOAT.sign", &[float_term("0e0p2x2")], boolean(false));
        // The sign of the NaN of such a format is the point nan-literal-sign: a default-mode
        // scope takes `one-positive-nan` and records it, and work in no scope withholds.
        {
            use crate::open_point::{
                ONE_POSITIVE_NAN, OpenPoint, ParameterReading, ReadingMode, ReadingScope,
            };
            const POINT: OpenPoint = OpenPoint::FLOAT_NAN_LITERAL_IDENTITY;
            let nan = [float_term("NaNp113x15")];
            let scope = ReadingScope::enter(ReadingMode::Default);
            assert_eq!(evaluate_hook("FLOAT.sign", &nan), Ok(Ok(boolean(false))));
            assert_eq!(
                scope.readings(),
                [ParameterReading::of(POINT, ONE_POSITIVE_NAN)]
            );
            drop(scope);
            assert!(matches!(
                evaluate_hook("FLOAT.sign", &nan),
                Ok(Ok(BuiltinResult::Unsupported(
                    UnsupportedHookReason::Unspecified {
                        point: Some(POINT),
                        ..
                    }
                )))
            ));
        }
        assert_eq!(
            evaluate_hook("FLOAT.precision", &[float_term("1.0p99999999999x8")]),
            Ok(Ok(BuiltinResult::Value(int_term(BigInt::from(
                99_999_999_999_i64
            )))))
        );
        assert_eq!(
            evaluate_hook("FLOAT.exponentBits", &[float_term("1.0p8x99999999999")]),
            Ok(Ok(BuiltinResult::Value(int_term(BigInt::from(
                99_999_999_999_i64
            )))))
        );
        // absFloat is exact at every format whose fields are at least 2.
        assert_eq!(
            evaluate_hook("FLOAT.abs", &[float_term("-1.0p2x8")]),
            Ok(Ok(BuiltinResult::Value(float_term("1e0p2x8"))))
        );
        // So is the quotient of two values of one such format (re-pinned: `/Float` there was the
        // unsupported-hook outcome before the arithmetic was computed at every format), and
        // `rootFloat`, not computed there, is the outcome naming the format.
        assert_eq!(
            evaluate_hook(
                "FLOAT.div",
                &[float_term("1.0p113x15"), float_term("1.0p113x15")],
            ),
            Ok(Ok(BuiltinResult::Value(float_term("1e0p113x15"))))
        );
        assert_uncomputed_format(
            evaluate_hook(
                "FLOAT.root",
                &[float_term("2.0p113x15"), int_term(BigInt::from(2))],
            ),
            &["FLOAT.root", "p113x15"],
            "root(2.0p113x15, 2)",
        );
        // A value the literal reader holds exactly at a huge precision is negated exactly.
        assert_eq!(
            evaluate_hook("FLOAT.neg", &[float_term("1.0p99999999999x8")]),
            Ok(Ok(BuiltinResult::Value(float_term("-1e0p99999999999x8"))))
        );
        // A field of 1 names a format k-rust does not compute, for every hook.
        for token in ["1.0p1x8", "1.0p8x1", "NaNp1x1"] {
            for hook in [
                "FLOAT.precision",
                "FLOAT.exponentBits",
                "FLOAT.sign",
                "FLOAT.isNaN",
                "FLOAT.abs",
            ] {
                let format = &token[token.find('p').unwrap()..];
                assert_uncomputed_format(
                    evaluate_hook(hook, &[float_term(token)]),
                    &[hook, format],
                    &format!("{hook}({token})"),
                );
            }
        }
        // An operand of a format the backend does not read is never read as binary64, whichever
        // operand it is (`minFloat`, whose value is one operand, kk:t523-float-max-min (2)); a
        // comparison with one is the same gap.
        for (left, right) in [("1.0", "0.1p11x5"), ("0.1p11x5", "1.0")] {
            assert_uncomputed_format(
                evaluate_hook("FLOAT.min", &[float_term(left), float_term(right)]),
                &["FLOAT.min", "p11x5"],
                &format!("min({left}, {right})"),
            );
        }
        // A hook of `MIXED_FORMAT_HOOKS` at two formats, computed or not, is the open point
        // float-arith-mixed-formats (kk:t145-float-arith-two-formats), which reads no operand's
        // value (moved from the uncomputed-format refusals below).
        for (hook, left, right) in [
            ("FLOAT.div", "1.0", "0.1p11x5"),
            ("FLOAT.div", "1.0p113x15", "1.0"),
            ("FLOAT.add", "1.0p113x15", "1.0p24x200"),
        ] {
            let outcome = evaluate_hook(hook, &[float_term(left), float_term(right)]);
            assert!(
                matches!(
                    &outcome,
                    Ok(Ok(BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                        point: Some(point),
                        ..
                    }))) if *point == crate::open_point::OpenPoint::FLOAT_ARITH_MIXED_FORMATS
                ),
                "{hook}({left}, {right}): {outcome:?}"
            );
        }
        // A comparison has a value over any two formats, computed exactly as real numbers.
        for (hook, holds) in [("FLOAT.lt", false), ("FLOAT.eq", true)] {
            for (left, right) in [("1.0", "1.0p113x15"), ("1.0p113x15", "1.0p24x200")] {
                assert_eq!(
                    evaluate_hook(hook, &[float_term(left), float_term(right)]),
                    Ok(Ok(boolean(holds))),
                    "{hook}({left}, {right})"
                );
            }
        }
        // k-rust's pick for `minFloat` at two formats takes the operand format that contains the
        // other: for p113x15 and binary64 that is p113x15, which the backend does not compute;
        // for p113x15 and p24x200 no operand format contains the other.
        for (left, right) in [("1.0p113x15", "1.0"), ("1.0", "1.0p113x15")] {
            assert_uncomputed_format(
                evaluate_hook("FLOAT.min", &[float_term(left), float_term(right)]),
                &["FLOAT.min", "p113x15"],
                &format!("min({left}, {right})"),
            );
        }
        assert_uncomputed_format(
            evaluate_hook(
                "FLOAT.min",
                &[float_term("1.0p113x15"), float_term("1.0p24x200")],
            ),
            &["FLOAT.min", "p113x15", "p24x200"],
            "min(1.0p113x15, 1.0p24x200)",
        );
        // A field of 0 names no format.
        for token in ["1.0p0x8", "1.0p24x0", "NaNp00x11"] {
            for hook in ["FLOAT.precision", "FLOAT.abs"] {
                assert_eq!(
                    evaluate_hook(hook, &[float_term(token)]),
                    Ok(Err(BuiltinError::InvalidFloatToken {
                        hook: hook.into(),
                        token: token.into(),
                    })),
                    "{hook}({token})"
                );
            }
        }
        // A Float domain value names an element in FLOAT-SYNTAX only; spellings that general
        // float parsers also read name none.
        for token in [
            "not-a-float",
            "inf",
            "inff",
            "-infinity",
            "nan",
            "-NaN",
            "-.5",
            " 1.0",
            "1.0 ",
            "1e",
            "0x1p3",
        ] {
            assert_eq!(
                evaluate_hook("FLOAT.sign", &[float_term(token)]),
                Ok(Err(BuiltinError::InvalidFloatToken {
                    hook: "FLOAT.sign".into(),
                    token: token.into(),
                })),
                "{token:?}"
            );
        }
        for (token, negative) in [
            ("+Infinity", false),
            ("-Infinityf", true),
            ("-0.5e-3d", true),
            (".5p24x8", false),
            ("7.", false),
        ] {
            assert_eq!(
                evaluate_hook("FLOAT.sign", &[float_term(token)]),
                Ok(Ok(BuiltinResult::Value(bool_term(negative)))),
                "{token:?}"
            );
        }

        let symbolic = Term::variable(Variable::new("F", Sort::simple("SortFloat")));
        assert_eq!(
            evaluate_hook("FLOAT.sign", &[symbolic]),
            Ok(Ok(BuiltinResult::NotApplicable))
        );
    }

    #[test]
    fn float_unary_hooks_cover_ieee_special_values() {
        // `absFloat(-0.0)` is the point abs-zero, whose default `abs-positive-zero` a
        // default-mode evaluation takes.
        let _default =
            crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
        let cases = [
            ("FLOAT.abs", "-Infinityf", float_term("Infinityp24x8")),
            ("FLOAT.abs", "-0.0", float_term("0e+00p53x11")),
            ("FLOAT.floor", "1.75f", float_term("1.00000000e+00p24x8")),
            (
                "FLOAT.ceil",
                "-1.25",
                float_term("-1.0000000000000000e+00p53x11"),
            ),
            ("FLOAT.trunc", "-1.75f", float_term("-1.00000000e+00p24x8")),
            // Moved: truncFloat of the least negative subnormal was -0.0, IEEE's signed zero; a
            // zero result is a zero of unstated sign now (kk:t247-float-round-integral (4)),
            // pinned in `float::tests`.
            // Moved: floorFloat(NaN) was IEEE 754's NaN, which no sentence states; it is the
            // declaration reading now (`float::unary`).
        ];

        for (hook, argument, expected) in cases {
            assert_eq!(
                evaluate_hook(hook, &[float_term(argument)]),
                Ok(Ok(BuiltinResult::Value(expected))),
                "{hook}({argument})"
            );
        }
    }

    /// The one-format arithmetic hooks give IEEE 754's results. An inexact result
    /// (`0.1 +Float 0.2`, a tie) is float-inexact-arithmetic-rounding's default `nearest-even`,
    /// which a default-mode run takes; the exact ones hold in no scope. Moved: `0.1 +Float 0.2`
    /// was evaluated in no scope, which now withholds it (cause: the hooks rounded an inexact
    /// result without asking the row). Moved: `Infinityf *Float 0.0f` was IEEE 754's NaN token,
    /// a datum no sentence names (kk:t849's float-zero-times-infinity states only some NaN of
    /// the format); it is that row's NaN now, the application kept (`float::tests`, FLOATINF).
    #[test]
    fn float_arithmetic_hooks_match_native_ieee_results() {
        {
            let _run =
                crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
            assert_eq!(
                evaluate_hook("FLOAT.add", &[float_term("0.1"), float_term("0.2")]),
                Ok(Ok(BuiltinResult::Value(float_term(
                    "3.0000000000000004e-01p53x11"
                )))),
                "FLOAT.add(0.1, 0.2) in a default-mode run"
            );
        }
        let cases = [
            ("FLOAT.add", "1.5f", "2.25f", "3.75000000e+00p24x8"),
            ("FLOAT.sub", "1.5f", "2.25f", "-7.50000000e-01p24x8"),
            ("FLOAT.mul", "1.5f", "2.25f", "3.37500000e+00p24x8"),
            ("FLOAT.div", "1.5f", "2.0f", "7.50000000e-01p24x8"),
            (
                "FLOAT.add",
                "1.40129846e-45p24x8",
                "0.0f",
                "1.40129846e-45p24x8",
            ),
        ];

        for (hook, left, right, expected) in cases {
            assert_eq!(
                evaluate_hook(hook, &[float_term(left), float_term(right)]),
                Ok(Ok(BuiltinResult::Value(float_term(expected)))),
                "{hook}({left}, {right})"
            );
        }
        // `/Float` at a zero divisor is the point zero-divisor of
        // kk:t143-float-special-operands, whose policy `per-case` picks `signed-limits` at a
        // nonzero dividend and `nan-and-negative-zero` at a zero one: a strict run stops there,
        // and only a default-mode run takes the pick. Moved: `0.0 /Float 0.0` was the token
        // `NaN` under `nan-and-negative-zero`; that reading states a NaN and names no datum, so
        // the application stays unevaluated, defined (pinned in `float::tests` beside the other
        // NaNs, FLOATROWS-4 item 0).
        // 1/+0 is +inf and 1/-0 is -inf under `signed-limits`: the quotient also rests on which
        // zero `0.0` names, so the run reads float-zero-literal-sign beside zero-divisor.
        {
            use crate::open_point::{OpenPoint, ParameterReading, ReadingMode};
            let evaluation =
                || float::evaluate("FLOAT.div", &[float_term("1.0"), float_term("0.0")]);
            assert_eq!(
                open_point_scopes::in_mode(ReadingMode::Strict, evaluation),
                Err(OpenPoint::FLOAT_ZERO_DIVISOR),
                "strict"
            );
            assert_eq!(
                open_point_scopes::in_mode(ReadingMode::Default, evaluation),
                Ok((
                    BuiltinResult::Value(float_term("Infinityp53x11")),
                    vec![
                        ParameterReading::of(
                            OpenPoint::FLOAT_ZERO_DIVISOR,
                            crate::open_point::SIGNED_LIMITS
                        ),
                        ParameterReading::of(
                            OpenPoint::FLOAT_ZERO_LITERAL_SIGN,
                            crate::open_point::WRITTEN_SIGN
                        ),
                    ]
                )),
                "default"
            );
        }
    }

    /// `rootFloat(F, N)` at a finite nonzero `F` and `N >= 1` is the real Nth root where that is
    /// a datum (kk:t522-float-root (3), kk:t819-float-root-off-domain (3)), with nothing read. An
    /// inexact root is the point of kk:t843-float-root-inexact
    /// (`float::tests::an_inexact_root_reads_its_rounding_row_and_an_exact_root_nothing`).
    /// Moved: rootFloat was IEEE 754 rootn at every argument, which no sentence states off the
    /// domain: a negative operand at an even degree and a degree of 0 or below (t819 (4), (6)),
    /// and an infinite or NaN operand (t522 (6)) are given no value now, not rootn's NaN, zero or
    /// infinity; `rootFloat(2.0, 2)`, inexact, is no longer taken outside a reading scope.
    #[test]
    fn float_root_is_the_real_root_where_that_is_a_datum() {
        let cases = [
            ("4.0f", 2, "2.00000000e+00p24x8"),
            ("8.0f", 3, "2.00000000e+00p24x8"),
            ("-8.0", 3, "-2.0000000000000000e+00p53x11"),
            ("27.0", 3, "3.0000000000000000e+00p53x11"),
            ("2.0", 1, "2.0000000000000000e+00p53x11"),
        ];
        for (value, degree, expected) in cases {
            assert_eq!(
                evaluate_hook(
                    "FLOAT.root",
                    &[float_term(value), int_term(BigInt::from(degree))],
                ),
                Ok(Ok(BuiltinResult::Value(float_term(expected)))),
                "root({value}, {degree})"
            );
        }
        for (value, degree) in [
            ("-4.0f", 2),
            ("-8.0", 4),
            ("2.0", 0),
            ("16.0", -4),
            ("4.0", -1),
            ("Infinityf", 2),
            ("-Infinity", 2),
            ("-Infinity", 3),
            ("Infinity", -3),
            ("-Infinity", -3),
            ("-Infinityf", 4),
            ("-0.0", -2),
            ("-0.0", -3),
            ("0.0f", -3),
        ] {
            let outcome = evaluate_hook(
                "FLOAT.root",
                &[float_term(value), int_term(BigInt::from(degree))],
            );
            assert!(
                !matches!(outcome, Ok(Ok(BuiltinResult::Value(_)))),
                "root({value}, {degree}): {outcome:?}"
            );
        }
        // The root of a positive zero token at N >= 1 is that zero, resting only on which zero
        // the token names. Moved: the negative zero's rows (-0.0f and -0.0 at 2, +0 by IEEE
        // `rootn`; -0.0 at 3) now read row float-root-zero-sign as well, `operand-sign` giving
        // the operand, and are pinned by
        // `float::tests::a_root_of_a_zero_is_that_zero_reading_float_root_zero_sign` (cause:
        // FLOATROOT).
        for (value, degree, expected) in [("0.0", 2, "0e+00p53x11"), ("0.0", 3, "0e+00p53x11")] {
            assert_written_sign(
                "FLOAT.root",
                &[float_term(value), int_term(BigInt::from(degree))],
                BuiltinResult::Value(float_term(expected)),
            );
        }
    }

    #[test]
    fn float_min_max_and_comparisons_follow_k_ieee_contracts() {
        let float_cases = [
            // Moved: minFloat(NaNf, 2.0f) and maxFloat(2.0, NaN) were fp.min's and fp.max's
            // other operand; the declaration reading now (`float::max_min_nan`).
        ];
        for (hook, left, right, expected) in float_cases {
            assert_eq!(
                evaluate_hook(hook, &[float_term(left), float_term(right)]),
                Ok(Ok(BuiltinResult::Value(float_term(expected)))),
                "{hook}({left}, {right})"
            );
        }
        // A format's two zeros: a zero whose sign the text does not state
        // (kk:t814-float-max-min-zero (4)), left unevaluated, defined, reading no zero token's
        // sign. The contrast differs only in the operands being one term twice: that datum, as
        // written.
        for (hook, left, right) in [("FLOAT.min", "-0.0f", "0.0f"), ("FLOAT.max", "-0.0", "0.0")] {
            assert_min_max_names_neither(
                hook,
                &[float_term(left), float_term(right)],
                "kk:t814-float-max-min-zero (4)",
            );
            let twice = [float_term(left), float_term(left)];
            assert_eq!(
                evaluate_hook(hook, &twice),
                Ok(Ok(BuiltinResult::Value(float_term(left)))),
                "{hook}({left}, {left})"
            );
        }

        let bool_cases = [
            ("FLOAT.lt", "1.0f", "2.0", true),
            ("FLOAT.le", "2.0f", "2.0", true),
            ("FLOAT.gt", "2.0f", "1.0", true),
            ("FLOAT.ge", "2.0f", "2.0", true),
            ("FLOAT.eq", "-0.0f", "0.0", true),
        ];
        for (hook, left, right, expected) in bool_cases {
            assert_eq!(
                evaluate_hook(hook, &[float_term(left), float_term(right)]),
                Ok(Ok(BuiltinResult::Value(bool_term(expected)))),
                "{hook}({left}, {right})"
            );
        }
        for hook in ["FLOAT.lt", "FLOAT.le", "FLOAT.gt", "FLOAT.ge", "FLOAT.eq"] {
            assert_eq!(
                evaluate_hook(hook, &[float_term("NaNf"), float_term("1.0")]),
                Ok(Ok(BuiltinResult::Value(bool_term(false)))),
                "{hook}(NaN, 1)"
            );
        }
    }

    /// Over a binary32 and a binary64 operand whose values differ, min/max are the operand of
    /// smaller (larger) value itself, as written, in its own format, whichever operand is the
    /// binary32 one (kk:t821-float-max-min-formats (3)). Two operands of one value are two data
    /// of which the text names neither (t821 (4)): unevaluated, defined, reading nothing, the
    /// zero beside the other format's zero among them (t821 (5)). A hook of `MIXED_FORMAT_HOOKS`
    /// (the arithmetic hooks, kk:t145-float-arith-two-formats) there is the registry's point
    /// float-arith-mixed-formats instead (`float::mixed_formats`).
    #[test]
    fn float_min_max_over_two_formats_is_an_operand_in_its_own_format() {
        let cases = [
            ("FLOAT.max", "0.1f", "2.0", "2.0"),
            ("FLOAT.max", "2.0", "0.1f", "2.0"),
            ("FLOAT.min", "0.1f", "2.0", "0.1f"),
            ("FLOAT.min", "2.0", "0.1f", "0.1f"),
            // maxFloat(NaNf, 2.0): a NaN operand is the declaration reading (`float::max_min_nan`).
        ];
        for (hook, left, right, expected) in cases {
            assert_eq!(
                evaluate_hook(hook, &[float_term(left), float_term(right)]),
                Ok(Ok(BuiltinResult::Value(float_term(expected)))),
                "{hook}({left}, {right})"
            );
        }
        for (hook, left, right) in [
            ("FLOAT.max", "0.5f", "0.5"),
            ("FLOAT.max", "0.5", "0.5f"),
            ("FLOAT.min", "-0.0f", "0.0"),
            ("FLOAT.min", "0.0", "-0.0f"),
        ] {
            assert_min_max_names_neither(
                hook,
                &[float_term(left), float_term(right)],
                "kk:t821-float-max-min-formats (4)",
            );
        }
        // Comparisons need no destination: they compare the exact values.
        let comparisons = [
            ("FLOAT.lt", "0.1f", "0.1", false),
            ("FLOAT.gt", "0.1f", "0.1", true),
            ("FLOAT.eq", "0.1f", "0.1", false),
            ("FLOAT.eq", "0.5f", "0.5", true),
            ("FLOAT.lt", "0.1", "0.1f", true),
        ];
        for (hook, left, right, expected) in comparisons {
            assert_eq!(
                evaluate_hook(hook, &[float_term(left), float_term(right)]),
                Ok(Ok(BuiltinResult::Value(bool_term(expected)))),
                "{hook}({left}, {right})"
            );
        }
    }

    #[test]
    fn float_round_uses_ieee_ties_to_even_and_target_format() {
        // 1 + 2^-24 and 1 + 3 * 2^-24 are ties in binary32, no datum of it: an inexact conversion,
        // whose value a default-mode run takes as `nearest-even`'s, the even neighbour (1 and
        // 1 + 2^-22).
        for (value, expected) in [
            ("1.000000059604644775390625p53x11", "1.00000000e+00p24x8"),
            ("1.000000178813934326171875p53x11", "1.00000024e+00p24x8"),
        ] {
            assert_converts_to_nearest_even(
                "FLOAT.round",
                &[
                    float_term(value),
                    int_term(BigInt::from(24)),
                    int_term(BigInt::from(8)),
                ],
                expected,
            );
        }
        // A datum of the target format converts to itself under every reading.
        let cases = [
            ("0.1f", 53, 11, "1.0000000149011612e-01p53x11"),
            // Moved (FLOATROWS-6): roundFloat(Infinity, 24, 8) is kk:t847's
            // float-round-infinite-operand, whose `infinity-kept` value a run takes only under that
            // reading; with no reading taken it is the open point
            // (an_infinite_operand_reads_the_max_min_round_and_log_rows).
            // Moved: roundFloat(NaN, 24, 8) was IEEE 754's NaN; the declaration reading now.
        ];
        for (value, precision, exponent_bits, expected) in cases {
            assert_eq!(
                evaluate_hook(
                    "FLOAT.round",
                    &[
                        float_term(value),
                        int_term(BigInt::from(precision)),
                        int_term(BigInt::from(exponent_bits)),
                    ],
                ),
                Ok(Ok(BuiltinResult::Value(float_term(expected)))),
                "round({value}, {precision}, {exponent_bits})"
            );
        }
        // A zero converts to the zero of its sign: the result rests on which zero `-0.0` names.
        assert_written_sign(
            "FLOAT.round",
            &[
                float_term("-0.0"),
                int_term(BigInt::from(24)),
                int_term(BigInt::from(8)),
            ],
            BuiltinResult::Value(float_term("-0e+00p24x8")),
        );
    }

    /// A format argument names a format when both its fields are positive: every format whose
    /// fields are at least 2 is computed, a field of 1 is the uncomputed format's outcome
    /// (`ArgumentOutOfRange`) naming it, and a format whose arithmetic is beyond
    /// `MAX_FLOAT_CANONICAL_BITS` is a resource bound (`ResultTooLarge`). A field of zero or below
    /// is the open point float-format-nonpositive-field for `roundFloat`, `Int2Float`,
    /// `maxValueFloat` and `minValueFloat`, whatever the value, even a symbolic one or one of a
    /// format the backend does not compute.
    #[test]
    fn float_format_arguments_name_a_format_or_none() {
        let int = |value: i64| int_term(BigInt::from(value));
        let case = |hook: &str, arguments: &[Term]| {
            let texts = arguments
                .iter()
                .map(|argument| match argument.kind() {
                    TermKind::DomainValue { value, .. } => value.as_utf8().unwrap().to_owned(),
                    _ => "_".to_owned(),
                })
                .collect::<Vec<_>>();
            format!("{hook}({})", texts.join(", "))
        };
        let symbolic = Term::variable(Variable::new("F", Sort::simple("SortFloat")));
        let symbolic_int = Term::variable(Variable::new("I", Sort::simple("SortInt")));
        // Every format whose fields are at least 2 is a destination the backend computes.
        let computed = [
            (
                "FLOAT.round",
                vec![float_term("1.0"), int(2), int(8)],
                "1e0p2x8",
            ),
            (
                "FLOAT.round",
                vec![float_term("1.0"), int(113), int(15)],
                "1e0p113x15",
            ),
            (
                "FLOAT.round",
                vec![float_term("1.0p113x15"), int(53), int(11)],
                "1.0000000000000000e+00p53x11",
            ),
            ("FLOAT.int2float", vec![int(1), int(11), int(5)], "1e0p11x5"),
        ];
        for (hook, arguments, expected) in computed {
            assert_eq!(
                evaluate_hook(hook, &arguments),
                Ok(Ok(BuiltinResult::Value(float_term(expected)))),
                "{}",
                case(hook, &arguments)
            );
        }
        // A computed format whose input is no datum of it is an inexact conversion (0.1; 70000,
        // beyond p11x5's largest finite 65504; -2049, a tie): a default-mode run takes
        // `nearest-even` of float-inexact-conversion and gives its value there.
        let inexact = [
            (
                "FLOAT.round",
                vec![float_term("0.1"), int(11), int(5)],
                "999755859375e-13p11x5",
            ),
            (
                "FLOAT.int2float",
                vec![int(70_000), int(11), int(5)],
                "Infinityp11x5",
            ),
            (
                "FLOAT.int2float",
                vec![int(-2049), int(11), int(5)],
                "-2048e0p11x5",
            ),
        ];
        for (hook, arguments, expected) in inexact {
            assert_converts_to_nearest_even(hook, &arguments, expected);
        }
        for hook in ["FLOAT.maxValue", "FLOAT.minValue"] {
            assert!(matches!(
                evaluate_hook(hook, &[int(113), int(15)]),
                Ok(Ok(BuiltinResult::Value(_)))
            ));
        }
        let uncomputed = [
            (
                "FLOAT.round",
                vec![float_term("1.0"), int(1), int(8)],
                "p1x8",
            ),
            (
                "FLOAT.round",
                vec![float_term("1.0"), int(24), int(1)],
                "p24x1",
            ),
            ("FLOAT.int2float", vec![int(1), int(11), int(1)], "p11x1"),
            ("FLOAT.maxValue", vec![int(2), int(1)], "p2x1"),
            ("FLOAT.minValue", vec![int(1), int(8)], "p1x8"),
        ];
        for (hook, arguments, format) in uncomputed {
            assert_uncomputed_format(
                evaluate_hook(hook, &arguments),
                &[hook, format],
                &case(hook, &arguments),
            );
        }
        // A precision of 2^40 names a format, at which 1.0 is a value; rounding to it needs exact
        // arithmetic beyond MAX_FLOAT_CANONICAL_BITS, a resource bound of the build (ruling a8),
        // so the outcome is a result above a size bound, not an argument out of range.
        let beyond = vec![float_term("1.0"), int(1 << 40), int(8)];
        let outcome = evaluate_hook("FLOAT.round", &beyond);
        let Ok(Ok(BuiltinResult::Unsupported(UnsupportedHookReason::ResultTooLarge { detail }))) =
            &outcome
        else {
            panic!(
                "{}: expected ResultTooLarge, got {outcome:?}",
                case("FLOAT.round", &beyond)
            );
        };
        for needle in [
            "FLOAT.round",
            "p1099511627776x8",
            "MAX_FLOAT_CANONICAL_BITS",
        ] {
            assert!(detail.contains(needle), "{detail:?} lacks {needle:?}");
        }
        let undefined = [
            ("FLOAT.round", vec![float_term("1.0"), int(0), int(8)]),
            ("FLOAT.round", vec![float_term("1.0"), int(-1), int(8)]),
            ("FLOAT.round", vec![float_term("1.0"), int(24), int(-3)]),
            (
                "FLOAT.round",
                vec![float_term("1.0p113x15"), int(0), int(8)],
            ),
            ("FLOAT.round", vec![symbolic.clone(), int(0), int(8)]),
            ("FLOAT.int2float", vec![int(1), int(24), int(0)]),
            (
                "FLOAT.int2float",
                vec![symbolic_int.clone(), int(0), int(8)],
            ),
            // No format has 0 exponent bits, whatever the precision.
            (
                "FLOAT.round",
                vec![float_term("1.0"), symbolic_int.clone(), int(0)],
            ),
            ("FLOAT.maxValue", vec![int(0), int(0)]),
            ("FLOAT.maxValue", vec![int(-24), int(8)]),
            ("FLOAT.minValue", vec![int(0), int(0)]),
            ("FLOAT.minValue", vec![int(53), int(-1)]),
            ("FLOAT.minValue", vec![symbolic_int.clone(), int(0)]),
        ];
        // Moved by float-format-nonpositive-field (kk:t442-float-nonpositive-format-field): no
        // longer a silent `\bottom`, but the open point, whose default `no-value` a default-mode
        // run takes and records, and at which a strict run stops.
        for (hook, arguments) in undefined {
            for mode in [
                crate::open_point::ReadingMode::Default,
                crate::open_point::ReadingMode::Strict,
            ] {
                let scope = crate::open_point::ReadingScope::enter(mode);
                let result = evaluate_hook(hook, &arguments);
                match mode {
                    crate::open_point::ReadingMode::Default => {
                        assert_eq!(
                            result,
                            Ok(Ok(BuiltinResult::Bottom(Undefinedness::Stated))),
                            "{}",
                            case(hook, &arguments)
                        );
                        assert_eq!(
                            scope.readings(),
                            [crate::open_point::ParameterReading::of(
                                crate::open_point::OpenPoint::FLOAT_FORMAT_NONPOSITIVE_FIELD,
                                crate::open_point::NO_VALUE
                            )],
                            "{}",
                            case(hook, &arguments)
                        );
                    }
                    crate::open_point::ReadingMode::Strict => assert!(
                        matches!(
                            result,
                            Ok(Err(BuiltinError::OpenPoint { points, .. }))
                                if points == crate::open_point::OpenPoint::FLOAT_FORMAT_NONPOSITIVE_FIELD
                        ),
                        "{}: {result:?}",
                        case(hook, &arguments)
                    ),
                }
            }
        }
        let not_applicable = [
            ("FLOAT.round", vec![symbolic.clone(), int(53), int(11)]),
            ("FLOAT.round", vec![symbolic, int(113), int(15)]),
            (
                "FLOAT.round",
                vec![float_term("1.0"), symbolic_int.clone(), int(11)],
            ),
            (
                "FLOAT.int2float",
                vec![symbolic_int.clone(), int(53), int(11)],
            ),
            ("FLOAT.maxValue", vec![symbolic_int.clone(), int(11)]),
            ("FLOAT.minValue", vec![int(24), symbolic_int]),
        ];
        for (hook, arguments) in not_applicable {
            assert_eq!(
                evaluate_hook(hook, &arguments),
                Ok(Ok(BuiltinResult::NotApplicable)),
                "{}",
                case(hook, &arguments)
            );
        }
    }

    #[test]
    fn float_integer_conversions_are_arbitrary_precision_and_ties_to_even() {
        let int_to_float_cases = [
            (
                BigInt::from(16_777_217_u64),
                24,
                8,
                "1.67772160e+07p24x8",
            ),
            (
                BigInt::from(9_007_199_254_740_993_u64),
                53,
                11,
                "9.0071992547409920e+15p53x11",
            ),
            (
                BigInt::parse_bytes(
                    b"10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000",
                    10,
                )
                .unwrap(),
                53,
                11,
                "Infinityp53x11",
            ),
        ];
        // Each integer is no datum of its format (2^24 + 1 and 2^53 + 1 are ties, 10^363 is
        // beyond binary64's range): an inexact conversion, whose value a default-mode run takes
        // as `nearest-even`'s.
        for (integer, precision, exponent_bits, expected) in int_to_float_cases {
            assert_converts_to_nearest_even(
                "FLOAT.int2float",
                &[
                    int_term(integer),
                    int_term(BigInt::from(precision)),
                    int_term(BigInt::from(exponent_bits)),
                ],
                expected,
            );
        }

        let float_to_int_cases = [
            ("10.5", 10),
            ("11.5", 12),
            ("-10.5f", -10),
            ("1.40129846e-45p24x8", 0),
        ];
        for (value, expected) in float_to_int_cases {
            assert_eq!(
                evaluate_hook("FLOAT.float2int", &[float_term(value)]),
                Ok(Ok(BuiltinResult::Value(int_term(BigInt::from(expected))))),
                "float2int({value})"
            );
        }
        // `Float2Int` is total, and NaN and the infinities have no nearest integer: the value
        // there is not given by the definition, in every format, one the backend does not
        // compute included (decided from the token, as `isNaN` is).
        for value in [
            "Infinity",
            "-Infinityf",
            "NaNf",
            "NaN",
            "NaNp113x15",
            "Infinityp113x15",
            "-Infinityp11x5",
            "+Infinityp99999999999x8",
        ] {
            assert!(
                matches!(
                    evaluate_hook("FLOAT.float2int", &[float_term(value)]),
                    Ok(Ok(BuiltinResult::Unsupported(
                        UnsupportedHookReason::Unspecified { .. }
                    )))
                ),
                "float2int({value})"
            );
        }
    }

    /// A finite Float of any format whose fields are at least 2 has a nearest integer, which
    /// `Float2Int` computes exactly (the tie 1.5 to the even 2); one of a format with a field of
    /// 1 is still not read.
    #[test]
    fn float_to_int_of_a_finite_generic_format_is_its_nearest_integer() {
        assert_eq!(
            evaluate_hook("FLOAT.float2int", &[float_term("1.5p113x15")]),
            Ok(Ok(BuiltinResult::Value(int_term(BigInt::from(2)))))
        );
        assert_eq!(
            evaluate_hook("FLOAT.float2int", &[float_term("-1234.75p20x8")]),
            Ok(Ok(BuiltinResult::Value(int_term(BigInt::from(-1235)))))
        );
        assert_uncomputed_format(
            evaluate_hook("FLOAT.float2int", &[float_term("1.5p2x1")]),
            &["FLOAT.float2int", "p2x1"],
            "float2int(1.5p2x1)",
        );
    }

    #[test]
    fn float_max_value_matches_ieee_format_limits() {
        let cases = [
            (24, 8, "3.40282347e+38p24x8"),
            (53, 11, "1.7976931348623157e+308p53x11"),
        ];
        for (precision, exponent_bits, expected) in cases {
            assert_eq!(
                evaluate_hook(
                    "FLOAT.maxValue",
                    &[
                        int_term(BigInt::from(precision)),
                        int_term(BigInt::from(exponent_bits)),
                    ],
                ),
                Ok(Ok(BuiltinResult::Value(float_term(expected)))),
                "maxValue({precision}, {exponent_bits})"
            );
        }
    }

    #[test]
    fn integer_fallback_hooks_match_kore_arithmetic() {
        let cases = [
            ("INT.tdiv", &[-5, -3][..], 1),
            ("INT.tmod", &[-5, -3][..], -2),
            ("INT.ediv", &[-5, -3][..], 2),
            ("INT.emod", &[-5, -3][..], 1),
            ("INT.pow", &[2, 10][..], 1_024),
            ("INT.powmod", &[-1, 3, 7][..], -1),
            ("INT.log2", &[1_024][..], 10),
            ("INT.and", &[6, 3][..], 2),
            ("INT.or", &[4, 3][..], 7),
            ("INT.xor", &[6, 3][..], 5),
            ("INT.shl", &[3, 4][..], 48),
            ("INT.shr", &[-16, 2][..], -4),
            ("INT.min", &[-2, 3][..], -2),
            ("INT.max", &[-2, 3][..], 3),
        ];
        for (hook, arguments, expected) in cases {
            assert_eq!(
                evaluate_int(hook, arguments),
                Ok(Ok(BuiltinResult::Value(int_term(BigInt::from(expected))))),
                "{hook}"
            );
        }
        assert_eq!(
            evaluate_int("INT.not", &[0]),
            Ok(Ok(BuiltinResult::Value(int_term(BigInt::from(-1)))))
        );
    }

    /// `~Int`, `&Int`, `xorInt` and `|Int` read the bits of the twos-complement representation
    /// of an integer with no width, a negative integer having bit 1 at every index from some
    /// index on, and so have a value at every argument: `~Int X` is `-X - 1`, and the others are
    /// the integer whose every bit is the and, the exclusive or and the inclusive or of the
    /// operands' bits. This is the settled ruling kk:t452-int-bitwise-twos-complement
    /// (krs/semantics/kore/texts/t452-int-bitwise-twos-complement/entry.toml:14), and these are
    /// every one of its points (:15-22). The points at 2^70 are past every 64-bit word, so a
    /// reading in a fixed width fails them; the fast path in machine integers and the
    /// arbitrary-precision path are both exercised.
    #[test]
    fn integer_bitwise_hooks_have_their_width_free_value_at_negative_arguments() {
        let two_70 = BigInt::from(1) << 70u32;
        let int = |value: i64| BigInt::from(value);
        let cases: [(&str, Vec<BigInt>, BigInt); 17] = [
            ("INT.not", vec![int(0)], int(-1)),
            ("INT.not", vec![int(5)], int(-6)),
            ("INT.not", vec![int(-1)], int(0)),
            ("INT.not", vec![int(-6)], int(5)),
            ("INT.not", vec![two_70.clone()], -two_70.clone() - 1),
            ("INT.and", vec![int(-6), int(3)], int(2)),
            ("INT.xor", vec![int(-6), int(3)], int(-7)),
            ("INT.or", vec![int(-6), int(3)], int(-5)),
            ("INT.and", vec![int(-6), int(-3)], int(-8)),
            ("INT.xor", vec![int(-6), int(-3)], int(7)),
            ("INT.or", vec![int(-6), int(-3)], int(-1)),
            ("INT.and", vec![int(12), int(-8)], int(8)),
            ("INT.xor", vec![int(12), int(-8)], int(-12)),
            ("INT.or", vec![int(12), int(-8)], int(-4)),
            ("INT.and", vec![int(-1), two_70.clone()], two_70.clone()),
            // The same point with its operands exchanged: the operation is symmetric (the
            // attribute `comm`, entry.toml reason (8)), and the arbitrary-precision path takes the
            // negative operand on either side.
            ("INT.and", vec![two_70.clone(), int(-1)], two_70.clone()),
            ("INT.xor", vec![int(-8), int(12)], int(-12)),
        ];
        for (hook, arguments, expected) in cases {
            let at = format!("{hook}{arguments:?}");
            assert_eq!(
                evaluate_hook(
                    hook,
                    &arguments.into_iter().map(int_term).collect::<Vec<_>>()
                ),
                Ok(Ok(BuiltinResult::Value(int_term(expected)))),
                "{at}"
            );
        }
    }

    /// `b ^Int -n` is the integer `1 / b^n` at `|b| = 1` under the reading `integer-power`, the
    /// policy's pick there (kk:t202-int-pow-negative), which a default-mode run takes and
    /// records; at a non-negative exponent the powers of 1 and -1 are determined. A strict run
    /// stops at every negative exponent, taking no reading, and work outside every run leaves
    /// the application unevaluated, its definedness unknown.
    #[test]
    fn unit_bases_have_a_power_for_every_exponent() {
        use crate::open_point::{OpenPoint, ReadingMode, ReadingScope};
        for (base, exponent, expected) in [
            (1, -1, 1),
            (1, -7, 1),
            (-1, -1, -1),
            (-1, -2, 1),
            (-1, -3, -1),
            (-1, 0, 1),
            (1, 0, 1),
        ] {
            let scope = ReadingScope::enter(ReadingMode::Default);
            assert_eq!(
                evaluate_int("INT.pow", &[base, exponent]),
                Ok(Ok(BuiltinResult::Value(int_term(BigInt::from(expected))))),
                "{base} ^Int {exponent}"
            );
            assert_eq!(
                scope.readings(),
                if exponent < 0 {
                    vec![crate::open_point::parameter_reading!(
                        OpenPoint::INT_POW_NEGATIVE,
                        "integer-power"
                    )]
                } else {
                    Vec::new()
                },
                "{base} ^Int {exponent}"
            );
            drop(scope);
            if exponent < 0 {
                let strict = ReadingScope::enter(ReadingMode::Strict);
                assert!(
                    matches!(
                        evaluate_int("INT.pow", &[base, exponent]),
                        Ok(Err(BuiltinError::OpenPoint { points, .. }))
                            if points == OpenPoint::INT_POW_NEGATIVE
                    ),
                    "{base} ^Int {exponent}"
                );
                assert_eq!(strict.opened(), Some(OpenPoint::INT_POW_NEGATIVE.into()));
                drop(strict);
                assert!(
                    matches!(
                        evaluate_int("INT.pow", &[base, exponent]),
                        Ok(Ok(BuiltinResult::Unsupported(
                            UnsupportedHookReason::Unspecified { defined: false, .. }
                        )))
                    ),
                    "{base} ^Int {exponent}"
                );
            }
        }
        let huge = -(BigInt::one() << 100u32) - 1u8;
        let _scope = ReadingScope::enter(ReadingMode::Default);
        assert_eq!(
            evaluate_hook("INT.pow", &[int_term(-BigInt::one()), int_term(huge)]),
            Ok(Ok(BuiltinResult::Value(int_term(-BigInt::one()))))
        );
    }

    /// At a hook's open point of a symbol declared `total` where the reading the parameter's
    /// choice takes gives the application no value (`2 ^Int -1`, `2 ^%Int -1 5`), the
    /// declaration's one value meets that no value, and the application is withheld
    /// ([`withheld_beside_stated_one_value`], a8's interim ruling of 2026-12-05): `Unspecified`
    /// claiming no definedness, under its ticket, in a strict and a default-mode run, in work
    /// that withholds, and outside every scope, taking no reading and stopping nowhere. Re-pinned
    /// at LP7FIX from "the declaration excludes that reading" (defined). Where the reading gives
    /// a value (`1 ^Int -3`, `integer-power`) the point is answered as at a partial symbol. The
    /// scope nests: an evaluation of another application, one not declared `total`, inside a
    /// `total` application's scope reads its own declaration, not the enclosing one.
    #[test]
    fn a_total_declaration_withholds_a_chosen_reading_without_a_value_in_every_scope() {
        use crate::open_point::{OpenPoint, ReadingMode, ReadingScope};
        use open_point_scopes::{assert_reads, in_mode};
        let declared = |total: bool| {
            move |hook: &str, arguments: &[Term]| {
                evaluate_hook_with_context(
                    hook,
                    arguments,
                    None,
                    ResultCollection::undeclared(None),
                    None,
                    None,
                    None,
                    None,
                    total,
                    &mut None,
                )
            }
        };
        let at_total = declared(true);
        let int = |value: i64| int_term(BigInt::from(value));
        let withheld = |result: &BuiltinResult| {
            matches!(
                result,
                BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                    detail,
                    defined: false,
                    defined_at_defined_arguments: false,
                    at_a_silence: false,
                    point: None,
                }) if detail.contains(NO_VALUE_BESIDE_STATED_ONE_VALUE_TICKET)
            )
        };
        let excluded = |result: &HookResult<BuiltinResult>| result.as_ref().is_ok_and(withheld);
        for (hook, arguments) in [
            ("INT.pow", vec![int(2), int(-1)]),
            ("INT.powmod", vec![int(2), int(-1), int(5)]),
        ] {
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                let result = in_mode(mode, || at_total(hook, &arguments));
                assert!(
                    matches!(
                        &result,
                        Ok((result, readings)) if withheld(result) && readings.is_empty()
                    ),
                    "{hook} {mode:?}: {result:?}"
                );
            }
            let withholding = ReadingScope::withholding();
            assert!(excluded(&at_total(hook, &arguments)), "{hook}: withholding");
            assert_eq!(withholding.opened(), None, "{hook}: withholding");
            drop(withholding);
            assert!(excluded(&at_total(hook, &arguments)), "{hook}: no scope");
        }
        assert_reads(
            OpenPoint::INT_POW_NEGATIVE,
            "integer-power",
            &BuiltinResult::Value(int(1)),
            || at_total("INT.pow", &[int(1), int(-3)]),
        );
        let _application = Application::enter(true, &[int(2), int(-1)]);
        assert_reads(
            OpenPoint::INT_POW_NEGATIVE,
            "no-value",
            &BuiltinResult::Bottom(Undefinedness::Stated),
            || declared(false)("INT.pow", &[int(2), int(-1)]),
        );
    }

    #[test]
    fn undefined_integer_operations_are_bottom() {
        assert_eq!(
            evaluate_int("INT.ediv", &[1, 0]),
            Ok(Ok(BuiltinResult::Bottom(Undefinedness::Stated)))
        );
        // A negative power of a base other than 1 and -1 is the policy's `no-value` in a
        // default-mode run (kk:t202-int-pow-negative), which records it.
        for (base, exponent) in [(2, -1), (0, -1), (-3, -2)] {
            let scope =
                crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
            assert_eq!(
                evaluate_int("INT.pow", &[base, exponent]),
                Ok(Ok(BuiltinResult::Bottom(Undefinedness::Stated))),
                "{base} ^Int {exponent}"
            );
            assert_eq!(
                scope.readings(),
                [crate::open_point::parameter_reading!(
                    crate::open_point::OpenPoint::INT_POW_NEGATIVE,
                    "no-value"
                )]
            );
        }
        assert_eq!(
            evaluate_int("INT.log2", &[0]),
            Ok(Ok(BuiltinResult::Bottom(Undefinedness::Stated)))
        );
        // `(A ^Int B) mod C` has no value where the policy's reading of int-powmod-negative at a
        // base other than 1 and -1, `no-value`, gives `A ^Int B` none, even where A is invertible
        // modulo C (kk:t208-int-powmod-negative), in a default-mode run.
        let _scope =
            crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
        for (base, exponent, modulus) in
            [(2, -1, 4), (3, -1, 7), (2, -1, 7), (-2, -3, 7), (0, -1, 5)]
        {
            assert_eq!(
                evaluate_int("INT.powmod", &[base, exponent, modulus]),
                Ok(Ok(BuiltinResult::Bottom(Undefinedness::Stated))),
                "{base} ^%Int {exponent} {modulus}"
            );
        }
    }

    #[test]
    fn native_hooks_observe_the_active_step_deadline() {
        let controller = StepTimeoutController::new(StepTimeoutOptions {
            manual: Some(Duration::ZERO),
            moving_average: false,
        });
        let _timer = controller.begin_step();

        assert!(matches!(
            evaluate_hook("INT.pow", &[int_term(2.into()), int_term(10.into())])
                .map_err(Stop::into_cause),
            Err(StopCause::Deadline(..))
        ));
    }

    /// An operation is said to be defined only at builtin values at a position only where the
    /// dispatch evaluates it at the symbol's arity: `INT.add` at two arguments, `BOOL.and` at two, `KEQUAL.ite`'s condition at three. The same operations at another arity, a name in
    /// `INT` the dispatch does not know, and `KEQUAL.ite`'s branches (any term) are not.
    #[test]
    fn an_operation_is_defined_only_at_builtin_values_at_its_own_arity() {
        for (hook, arity, position) in [("INT.add", 2, 0), ("BOOL.and", 2, 1), ("KEQUAL.ite", 3, 0)]
        {
            assert!(
                defined_only_at_builtin_values(hook, arity, position),
                "{hook}/{arity} at {position}"
            );
        }
        for (hook, arity, position) in [
            ("INT.add", 3, 0),
            ("INT.add", 2, 2),
            ("INT.noSuchOperation", 2, 0),
            ("KEQUAL.ite", 3, 1),
            ("KEQUAL.ite", 2, 0),
        ] {
            assert!(
                !defined_only_at_builtin_values(hook, arity, position),
                "{hook}/{arity} at {position}"
            );
        }
    }

    #[test]
    fn reports_wrong_builtin_arity() {
        let term = hooked(
            "INT.add",
            Sort::simple("SortInt"),
            vec![int_term(BigInt::from(1))],
        );

        assert_eq!(
            evaluate(&term),
            Ok(Err(BuiltinError::WrongArity {
                hook: "INT.add".into(),
                expected: 2,
                actual: 1,
            }))
        );
    }

    #[test]
    fn krypto_wrong_arity_is_an_error_not_a_fallthrough() {
        let dummy = Term::raw_domain_value(Sort::simple("SortBytes"), "");
        let cases = [
            ("KRYPTO.keccak256", 1),
            ("HASH.keccak256", 1),
            ("KRYPTO.keccak256raw", 1),
            ("KRYPTO.sha256", 1),
            ("HASH.sha256", 1),
            ("KRYPTO.sha3256", 1),
            ("HASH.sha3_256", 1),
            ("KRYPTO.sha512_256raw", 1),
            ("KRYPTO.ripemd160", 1),
            ("HASH.ripemd160", 1),
            ("KRYPTO.ecdsaPubKey", 1),
            ("KRYPTO.ecdsaRecover", 4),
            ("SECP256K1.ecdsaRecover", 4),
        ];

        for (hook, expected) in cases {
            let arguments = vec![dummy.clone(); expected + 1];
            assert_eq!(
                evaluate_hook(hook, &arguments),
                Ok(Err(BuiltinError::WrongArity {
                    hook: hook.into(),
                    expected,
                    actual: expected + 1,
                })),
                "{hook}"
            );
        }
    }

    #[test]
    fn raw_hash_hooks_are_evaluated_through_the_public_dispatcher() {
        let empty = bytes::bytes_term(&[]);

        for hook in ["KRYPTO.sha256raw", "KRYPTO.ripemd160raw"] {
            assert!(
                matches!(
                    evaluate_hook(hook, std::slice::from_ref(&empty)),
                    Ok(Ok(BuiltinResult::Value(_)))
                ),
                "{hook}"
            );
        }
    }

    #[test]
    fn bn128_validity_hooks_are_registered_with_the_public_evaluator() {
        let dummy = Term::raw_domain_value(Sort::simple("SortCapabilityAuditDummy"), "dummy");

        for hook in ["KRYPTO.bn128valid", "KRYPTO.bn128g2valid"] {
            assert_eq!(
                evaluate_hook(hook, &[dummy.clone(), dummy.clone()]),
                Ok(Err(BuiltinError::WrongArity {
                    hook: hook.into(),
                    expected: 1,
                    actual: 2,
                })),
                "{hook}"
            );
        }
    }

    #[test]
    fn bn128_arithmetic_hooks_are_registered_with_the_public_evaluator() {
        let dummy = Term::raw_domain_value(Sort::simple("SortCapabilityAuditDummy"), "dummy");

        for hook in ["KRYPTO.bn128add", "KRYPTO.bn128mul"] {
            let arguments = vec![dummy.clone(); 3];
            assert_eq!(
                evaluate_hook(hook, &arguments),
                Ok(Err(BuiltinError::WrongArity {
                    hook: hook.into(),
                    expected: 2,
                    actual: 3,
                })),
                "{hook}"
            );
        }
    }

    #[test]
    fn bn128_pairing_hook_is_registered_with_the_public_evaluator() {
        let dummy = Term::raw_domain_value(Sort::simple("SortCapabilityAuditDummy"), "dummy");
        let arguments = vec![dummy; 3];

        assert_eq!(
            evaluate_hook("KRYPTO.bn128ate", &arguments),
            Ok(Err(BuiltinError::WrongArity {
                hook: "KRYPTO.bn128ate".into(),
                expected: 2,
                actual: 3,
            }))
        );
    }

    /// Equality expectations from declared roles, extended by R-val for certified roots.
    /// Independent of the classifier and apartness implementation. A free constructor's
    /// application against a domain value or a collection is undecided: no reading of
    /// kk:t396-ctor-attribute-alone speaks of that pair (t396 (13), "Nothing makes a constructor
    /// apart from a domain value"; a collection symbol carries no `constructor{}()`). Against a
    /// certified normal form of a production kk:t818-kore-anywhere-apart's row speaks of
    /// (`SymbolAttributes::anywhere_production`) it is apart under the row's default
    /// `congruence-apart`, the reading of the default-mode run the comparison is made in, and
    /// against a certified application of another symbol without `constructor{}()` undecided
    /// (t396 (6)). Against an injection, a free constructor's or a certified application is
    /// apart in every reading where kk:t401-inj-ctor-distinct's convention, as the text records
    /// it on the symbol, parts the pair (settled), and undecided elsewhere (ruling a8,
    /// APARTSTEP: an `anywhere` head against an injection is unstated).
    fn role_equality(left: &Term, right: &Term) -> Option<bool> {
        let free = |symbol: &Symbol| symbol.attributes.head_role() == HeadRole::FreeConstructor;
        // The convention parts `application` from `injection`: the symbol has no sort
        // variables, the injection's target is its result sort, and its source is one the
        // convention holds at.
        let convention_parts =
            |application: &Term, injection: &Term| match (application.kind(), injection.kind()) {
                (
                    TermKind::Application {
                        symbol,
                        sort_arguments,
                        ..
                    },
                    TermKind::Injection { source, target, .. },
                ) => {
                    sort_arguments.is_empty()
                        && symbol.sort_variables.is_empty()
                        && *target == symbol.result_sort
                        && symbol.attributes.apart_from_injection(source)
                }
                _ => false,
            };
        let certified = |term: &Term| {
            matches!(term.kind(), TermKind::Application { symbol, .. }
                if symbol.attributes.head_role() == HeadRole::EquationHead
                    && term.attributes().value_claimed())
        };
        let value_or_collection = |kind: &TermKind| {
            matches!(
                kind,
                TermKind::DomainValue { .. }
                    | TermKind::Map { .. }
                    | TermKind::List { .. }
                    | TermKind::Set { .. }
            )
        };
        let constructor_like =
            left.attributes().constructor_like && right.attributes().constructor_like;
        match (left.kind(), right.kind()) {
            (
                TermKind::Application {
                    symbol: left_symbol,
                    sort_arguments: left_sorts,
                    ..
                },
                TermKind::Application {
                    symbol: right_symbol,
                    sort_arguments: right_sorts,
                    ..
                },
            ) if ((free(left_symbol) && certified(right))
                || (certified(left) && free(right_symbol)))
                && (left_symbol.name != right_symbol.name || left_sorts != right_sorts) =>
            {
                // R-val: a free constructor and a certified normal form of an anywhere
                // production are apart under kk:t818's `congruence-apart`; nothing states a
                // certified application of another symbol apart from the constructor's, nor the
                // production's from an overloaded constructor's (`head::reads_anywhere_row`).
                let (production, constructor) = if free(left_symbol) {
                    (right_symbol, left_symbol)
                } else {
                    (left_symbol, right_symbol)
                };
                crate::term::head::reads_anywhere_row(
                    &production.attributes,
                    &constructor.attributes,
                )
                .then_some(false)
            }
            // R-val: two certified normal forms with different roots are apart; no constructor
            // is involved (`ApartLeaf::Roots`).
            (
                TermKind::Application {
                    symbol: left_symbol,
                    sort_arguments: left_sorts,
                    ..
                },
                TermKind::Application {
                    symbol: right_symbol,
                    sort_arguments: right_sorts,
                    ..
                },
            ) if certified(left)
                && certified(right)
                && (left_symbol.name != right_symbol.name || left_sorts != right_sorts) =>
            {
                Some(false)
            }
            (TermKind::Application { .. }, TermKind::Injection { .. }) if certified(left) => {
                convention_parts(left, right).then_some(false)
            }
            (TermKind::Injection { .. }, TermKind::Application { .. }) if certified(right) => {
                convention_parts(right, left).then_some(false)
            }
            (
                TermKind::Application {
                    symbol: left_symbol,
                    sort_arguments: left_sorts,
                    arguments: left_arguments,
                },
                TermKind::Application {
                    symbol: right_symbol,
                    sort_arguments: right_sorts,
                    arguments: right_arguments,
                },
            ) if free(left_symbol) && free(right_symbol) => {
                if left_symbol != right_symbol
                    || left_sorts != right_sorts
                    || left_arguments.len() != right_arguments.len()
                {
                    return Some(false);
                }
                // Different where one argument pair is, undecided where none is and one is
                // undecided.
                let answers = left_arguments
                    .iter()
                    .zip(right_arguments)
                    .map(|(left, right)| role_equality(left, right))
                    .collect::<Vec<_>>();
                if answers.contains(&Some(false)) {
                    Some(false)
                } else if answers.contains(&None) {
                    None
                } else {
                    Some(true)
                }
            }
            (TermKind::Application { symbol, .. }, TermKind::Injection { .. }) if free(symbol) => {
                convention_parts(left, right).then_some(false)
            }
            (TermKind::Injection { .. }, TermKind::Application { symbol, .. }) if free(symbol) => {
                convention_parts(right, left).then_some(false)
            }
            (TermKind::Application { symbol, .. }, other)
            | (other, TermKind::Application { symbol, .. })
                if free(symbol) && value_or_collection(other) =>
            {
                None
            }
            // Without a sort order, two injections into one sort from one source are equal
            // exactly when their operands are (an injection is injective); from different
            // sources, a constructor-like operand of one may be the injection of the other's
            // operand where one source is below the other, so nothing is decided.
            (
                TermKind::Injection {
                    source: left_source,
                    target: left_target,
                    term: left_operand,
                },
                TermKind::Injection {
                    source: right_source,
                    target: right_target,
                    term: right_operand,
                },
            ) => {
                if left_target != right_target {
                    Some(false)
                } else if left_source == right_source {
                    role_equality(left_operand, right_operand)
                } else if constructor_like {
                    Some(left == right)
                } else {
                    None
                }
            }
            (TermKind::DomainValue { .. }, TermKind::DomainValue { .. }) => Some(left == right),
            _ if left == right => Some(true),
            // Two other constructor-like terms (a domain value against an injection) are
            // different values.
            _ if constructor_like => Some(false),
            _ => None,
        }
    }

    /// Builtin equality preserves the role decisions and separates certified roots under R-val, on
    /// every ordered pair of a set of terms covering each root kind: domain values, free
    /// constructors over values and over function applications (which bypass the
    /// constructor-like shortcut), applications of one symbol with different arities, an
    /// algebraic application, equation heads with and without the certificate, injections,
    /// a list, a function application, a macro, and those
    /// terms under one free constructor.
    ///
    /// Moved (cause: APARTSTEP, ruling a8 (b)): an application against an injection is decided
    /// only where kk:t401-inj-ctor-distinct's convention parts the pair; the certified normal
    /// forms of the `anywhere` heads `wrap` and `wout`, and the constructor `k` outside the
    /// convention's scope, are now undecided against injections (were `false`).
    #[test]
    fn equality_decides_the_pairs_it_decided_by_symbol_role() {
        let sort = Sort::simple("SortS");
        let symbol = |name: &str, arity: usize, build: &dyn Fn(&mut SymbolAttributes)| {
            let mut symbol = Symbol::constructor(name, vec![sort; arity], sort);
            build(&mut symbol.attributes);
            Arc::new(symbol)
        };
        let apply = |symbol: &Arc<Symbol>, arguments: Vec<Term>| {
            Term::application(symbol.clone(), Vec::new(), arguments)
        };
        // The free constructors are ordinary ones whose sentences are written as a kompiled text
        // writes them: one value (F1), one way (F3) and apart from each other (F2), so that the
        // role decisions rest on no reading of kk:t396-ctor-attribute-alone.
        let ordinary = |attributes: &mut SymbolAttributes| {
            *attributes =
                attributes
                    .clone()
                    .with_stated_facts(crate::term::StatedSymbolFacts::new(
                        true,
                        true,
                        ["c", "d", "k"]
                            .into_iter()
                            .map(crate::term::Name::from)
                            .collect(),
                    ));
        };
        // `c` and `d` are in kk:t401-inj-ctor-distinct's scope at both injected sorts (`SortSub`
        // and `SortOther` below `SortS`), as a text with one `sortInjection{}()` symbol records
        // them; `k` is outside it (as every symbol of a text with several such symbols), so the
        // convention parts the first two from the injections below and `k` from none.
        let parted = |attributes: &mut SymbolAttributes| {
            ordinary(attributes);
            *attributes =
                attributes
                    .clone()
                    .with_injection_sources_apart(std::collections::BTreeSet::from([
                        Sort::simple("SortSub"),
                        Sort::simple("SortOther"),
                    ]));
        };
        let c = symbol("c", 1, &parted);
        let d = symbol("d", 1, &parted);
        let k = symbol("k", 1, &ordinary);
        let assoc = symbol("g", 2, &|attributes| {
            attributes.set_symbol_type(SymbolType::Function(FunctionType::Total));
            *attributes = attributes
                .clone()
                .with_algebraic_axioms(AlgebraicAxioms::assoc());
        });
        // `wrap` heads unconditional anywhere equations, so kk:t818-kore-anywhere-apart's row
        // speaks of it; `wout` is an anywhere production that heads none, outside the row's
        // scope (t818 (7)).
        let wrap = symbol("wrap", 1, &|attributes| {
            *attributes = attributes.clone().into_anywhere_production_for_test(true);
        });
        let wout = symbol("wout", 1, &|attributes| {
            *attributes = attributes.clone().into_anywhere_production_for_test(false);
        });
        let function = symbol("f", 1, &|attributes| {
            attributes.set_symbol_type(SymbolType::Function(FunctionType::Total));
        });
        let residual = symbol("m", 1, &|attributes| attributes.macro_or_alias = true);
        let one = Term::raw_domain_value(sort, "1");
        let two = Term::raw_domain_value(sort, "2");
        let f_one = apply(&function, vec![one.clone()]);
        let f_two = apply(&function, vec![two.clone()]);
        let sub = Sort::simple("SortSub");
        let list = Term::list(
            Arc::new(ListDefinition {
                symbols: CollectionSymbols {
                    unit: "unit".into(),
                    element: "element".into(),
                    concat: "concat".into(),
                },
                element_sort: Sort::simple("SortS"),
                list_sort: "SortList".into(),
                set_kind: crate::term::SetSortKind::Library,
            }),
            vec![f_one.clone()],
            None,
        );
        let c_one = apply(&c, vec![one.clone()]);
        let wrap_one = apply(&wrap, vec![one.clone()]);
        let certified_wrap_one = wrap_one.with_evaluated_mark_for_test();
        let certified_wout_one = apply(&wout, vec![one.clone()]).with_evaluated_mark_for_test();
        {
            use crate::open_point::{
                CONGRUENCE_APART, OpenPoint, ReadingMode, ReadingScope, stopped_since, stops,
            };
            // `c` and a certified normal form of `wrap` have different fixed roots, apart by
            // kk:t818's row alone (`ConstructorGround::AnywhereCongruence`; `wrap` carries no
            // `constructor{}()`, so kk:t396 says nothing of the pair, t396 (6)): a default run
            // takes and records `congruence-apart`, a strict run stops at the row, and work
            // outside a run withholds. Without the certificate, `wrap` may reduce to a value
            // rooted at `c`, and the comparison stays undecided.
            for (left, right) in [(&c_one, &certified_wrap_one), (&certified_wrap_one, &c_one)] {
                assert_eq!(evaluate_equality(left, right, None), None);
                {
                    let scope = ReadingScope::enter(ReadingMode::Default);
                    assert_eq!(evaluate_equality(left, right, None), Some(false));
                    assert_eq!(scope.readings(), [CONGRUENCE_APART]);
                }
                let before = stops();
                let _strict = ReadingScope::enter(ReadingMode::Strict);
                assert_eq!(evaluate_equality(left, right, None), None);
                assert_eq!(
                    stopped_since(&before),
                    Some(OpenPoint::KORE_ANYWHERE_APART.into())
                );
            }
            // The contrasts, which differ from it only in what speaks of the pair: `wout`'s
            // normal form, outside the row's scope (t818 (7)), and the domain value `1` (t396
            // (13), "Nothing makes a constructor apart from a domain value") are apart from
            // `c(1)` by nothing, so the equality is undecided in every mode, nothing read and
            // nothing stopped at.
            for (left, right) in [
                (&c_one, &certified_wout_one),
                (&certified_wout_one, &c_one),
                (&c_one, &one),
                (&one, &c_one),
            ] {
                assert_eq!(evaluate_equality(left, right, None), None);
                for mode in [ReadingMode::Default, ReadingMode::Strict] {
                    let before = stops();
                    let scope = ReadingScope::enter(mode);
                    assert_eq!(evaluate_equality(left, right, None), None, "{mode:?}");
                    assert!(scope.readings().is_empty(), "{mode:?}");
                    assert_eq!(stopped_since(&before), None, "{mode:?}");
                }
            }
        }
        assert_eq!(evaluate_equality(&c_one, &wrap_one, None), None);
        assert_eq!(evaluate_equality(&wrap_one, &c_one, None), None);
        let base = vec![
            one.clone(),
            two.clone(),
            c_one,
            apply(&c, vec![f_one.clone()]),
            apply(&c, vec![f_two.clone()]),
            apply(&d, vec![f_one.clone()]),
            apply(&k, vec![f_one.clone()]),
            apply(&k, vec![f_one.clone(), f_two.clone()]),
            apply(&assoc, vec![f_one.clone(), one.clone()]),
            apply(&assoc, vec![f_one.clone(), two.clone()]),
            wrap_one,
            certified_wrap_one,
            certified_wout_one,
            Term::injection(sub, sort, f_one.clone()),
            Term::injection(sub, sort, two.clone()),
            Term::injection(Sort::simple("SortOther"), sort, f_two.clone()),
            list,
            f_one.clone(),
            apply(&residual, vec![f_one.clone()]),
        ];
        let terms = base
            .iter()
            .cloned()
            .chain(base.iter().map(|term| apply(&c, vec![term.clone()])))
            .collect::<Vec<_>>();
        let mut answers = [0_usize; 3];
        // The role decisions are those of a default-mode run, which takes the readings they rest
        // on: `true` on operands holding a constructor with no one-value sentence (F1) reads each
        // as one element, kk:t400-ctor-functional's `one-value`, an operand compared with itself
        // included (`equality_of_identical_constructor_terms_asks_the_count`; work outside a run
        // withholds it, ruling a8, which sites ask t400 (3')), and a free constructor
        // against a certified normal form of `wrap` is apart by kk:t818's `congruence-apart`
        // (above). Against a domain value or a collection it is apart under no reading
        // (`role_equality`).
        let _default =
            crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
        for left in &terms {
            for right in &terms {
                let expected = role_equality(left, right);
                assert_eq!(
                    evaluate_equality(left, right, None),
                    expected,
                    "{left:?} against {right:?}"
                );
                answers[match expected {
                    Some(true) => 0,
                    Some(false) => 1,
                    None => 2,
                }] += 1;
            }
        }
        assert!(answers.iter().all(|&count| count > 0), "{answers:?}");
    }

    /// The value `hook` gives `arguments` in the context-free evaluation, which computes the
    /// evaluator's own value in every class, in a default-mode run: at an open point it takes
    /// the default reading (a zero token's `written-sign` of float-zero-literal-sign, among
    /// them), where work in no scope would leave the application unevaluated.
    fn evaluator_value(hook: &str, arguments: &[Term]) -> Term {
        let _default =
            crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
        match evaluate_hook(hook, arguments) {
            Ok(Ok(BuiltinResult::Value(value))) => value,
            other => panic!("{hook} is evaluated: {other:?}"),
        }
    }

    /// The class [`chosen_value`] names for the evaluator's value of `hook` on `arguments`.
    fn chosen_class(hook: &str, arguments: &[Term]) -> Option<ChosenClass> {
        let value = evaluator_value(hook, arguments);
        chosen_value(hook, arguments, HookOutcome::Value(&value), false).map(|chosen| chosen.class)
    }

    /// What [`chosen_value`] names for the outcome of `hook`, a hook the default table serves, on
    /// `arguments` in the context-free evaluation (`total` when its symbol is declared `total`):
    /// the class the provider's outcome carries, as the composition reads it
    /// ([`composed_outcome`]).
    fn served_chosen(hook: &str, arguments: &[Term], total: bool) -> Option<ChosenValue> {
        let mut provided = None;
        let result = match evaluate_hook_with_context(
            hook,
            arguments,
            None,
            ResultCollection::undeclared(None),
            None,
            None,
            None,
            None,
            total,
            &mut provided,
        ) {
            Ok(result) => result,
            Err(_) => panic!("{hook} gives a result"),
        };
        assert!(provided.is_some(), "{hook} is served: {result:?}");
        composed_outcome(&result, provided.as_ref())
            .and_then(|outcome| chosen_value(hook, arguments, outcome, total))
    }

    /// `Base2String`'s letter case is the open point base2string-letter-case
    /// (`string::base_to_string`), no class: no result in a radix inside `2..=36` is classified,
    /// one with a letter digit or not.
    #[test]
    fn base_to_string_in_its_radices_is_no_class() {
        for (value, radix) in [(255, 16), (-10, 36), (9, 16), (255, 10), (-9, 36), (5, 2)] {
            assert_eq!(
                chosen_class("STRING.base2string", &[Term::int(value), Term::int(radix)]),
                None,
                "Base2String({value}, {radix})"
            );
        }
    }

    /// `minFloat` and `maxFloat` choose no value anywhere: of a format's two zeros, in either
    /// order, the text names neither (kk:t814-float-max-min-zero (4)), one datum of the two and
    /// no open point, so the evaluator leaves the application unevaluated, defined, picking
    /// nothing (was class `signed-zero`); two zeros of one sign, a zero beside another value,
    /// and a NaN beside a zero are determined. Two formats are no class either: two zeros of two
    /// formats are one of the two data, unnamed, and a zero beside a value of the other format is
    /// determined (kk:t821-float-max-min-formats (3), (4); `float::min_max_two_formats`).
    #[test]
    fn min_and_max_choose_no_value() {
        const ONE_FORMAT: &str = "kk:t814-float-max-min-zero (4)";
        const TWO_FORMATS: &str = "kk:t821-float-max-min-formats (4)";
        for (hook, left, right, cause) in [
            ("FLOAT.min", "0.0", "-0.0", ONE_FORMAT),
            ("FLOAT.min", "-0.0", "0.0", ONE_FORMAT),
            ("FLOAT.max", "-0.0", "0.0", ONE_FORMAT),
            ("FLOAT.max", "0.0", "-0.0", ONE_FORMAT),
            ("FLOAT.min", "0.0f", "-0.0f", ONE_FORMAT),
            ("FLOAT.max", "-0.0f", "0.0f", ONE_FORMAT),
            ("FLOAT.min", "0.0f", "-0.0", TWO_FORMATS),
        ] {
            assert_min_max_names_neither(hook, &[float_term(left), float_term(right)], cause);
        }
        for (hook, left, right) in [
            ("FLOAT.min", "1.0", "-0.0"),
            // Moved: minFloat(NaN, 0.0) left the rows; a NaN operand is the declaration reading.
            ("FLOAT.max", "0.0", "0.0"),
            ("FLOAT.max", "-0.0", "-0.0"),
        ] {
            assert_eq!(
                chosen_class(hook, &[float_term(left), float_term(right)]),
                None,
                "{hook}({left}, {right})"
            );
        }
        // A zero result of `+Float` is the point zero-result-sign of
        // kk:t143-float-special-operands, which only a run reads (no context-free value), and no
        // class: whatever zero a run's reading gives, nothing marks it.
        for zero in ["0.0", "-0.0"] {
            let arguments = [float_term("0.0"), float_term("-0.0")];
            let value = float_term(zero);
            assert_eq!(
                chosen_value("FLOAT.add", &arguments, HookOutcome::Value(&value), false),
                None,
                "FLOAT.add(0.0, -0.0) = {zero}"
            );
        }
        assert_eq!(
            chosen_class("FLOAT.min", &[float_term("0.0f"), float_term("1.0")]),
            None,
            "minFloat(0.0f, 1.0)"
        );
    }

    /// GAP A1: how many characters a `#read` returns is the file's, as the characters are: the
    /// read touches only the environment, whose console contract gives both
    /// (`docs/compatibility.md`, "Strings and their literals"), so no read is classified,
    /// whatever its count, through the injection into the declared sort too.
    #[test]
    fn a_read_is_no_class_whatever_its_count() {
        let arguments = [Term::int(0), Term::int(4)];
        let class = |value: Term| {
            chosen_value("IO.read", &arguments, HookOutcome::Value(&value), false)
                .map(|chosen| chosen.class)
        };
        assert_eq!(class(Term::string("AB")), None);
        assert_eq!(
            class(Term::injection(
                Sort::builtin(BuiltinSort::String),
                Sort::simple("SortIOString"),
                Term::string("ABC"),
            )),
            None
        );
        assert_eq!(class(Term::string("A")), None);
        assert_eq!(class(Term::string("")), None);
        assert_eq!(
            chosen_value("IO.read", &arguments, HookOutcome::Unknown, false),
            None
        );
    }

    /// Every class that is a hook's value is withheld outside an execution.
    #[test]
    fn every_value_class_is_withheld_in_proofs() {
        // `signFloat` of a NaN is no class: its sign is the decided registry point
        // nan-literal-sign, read in the evaluator (`float::float_sign`).
        assert_eq!(
            chosen_value(
                "FLOAT.sign",
                &[float_term("NaN")],
                HookOutcome::Unknown,
                false
            ),
            None
        );
        // `Float2Int` at a tie, class float-rounding.
        let tie = [float_term("0.5")];
        let tie_value = Term::int(0);
        assert!(
            chosen_value(
                "FLOAT.float2int",
                &tie,
                HookOutcome::Value(&tie_value),
                false
            )
            .unwrap()
            .withheld_in_proof
        );
        assert_eq!(
            chosen_value(
                "FLOAT.sign",
                &[float_term("-0.0")],
                HookOutcome::Unknown,
                false
            ),
            None
        );
        assert_eq!(
            chosen_value(
                "FLOAT.div",
                &[float_term("1.0"), float_term("2.0")],
                HookOutcome::Unknown,
                false
            ),
            None
        );
        assert_eq!(
            [
                ChosenClass::Order,
                ChosenClass::Item,
                ChosenClass::FreshName,
                ChosenClass::EffectOrder,
                ChosenClass::FreshAssociation,
                ChosenClass::FloatRounding,
                ChosenClass::OutsideDomain,
                ChosenClass::RangeMapOrder,
                ChosenClass::FloatSpelling,
                ChosenClass::JsonTerm,
                ChosenClass::JsonEdgeTerm,
                ChosenClass::JsonText,
            ]
            .map(ChosenClass::name),
            [
                "order",
                "item",
                "fresh-name",
                "effect-order",
                "fresh-association",
                "float-rounding",
                "outside-domain",
                "rangemap-order",
                "float-spelling",
                "json-term",
                "json-edge-term",
                "json-text",
            ]
        );
    }

    /// `Float2String(F)` is one string the text does not name (kk:t471-float2string-spelling):
    /// the class `float-spelling` wherever the evaluator writes a string for `F`, at binary64 and
    /// at another format whose fields are at least 2, and nowhere it writes none (a format with a
    /// field of 1, a non-ground argument). It names no row, is withheld in a strict execution,
    /// and the detail of its withheld application cites t471.
    #[test]
    fn the_float_spelling_cites_its_ruling() {
        let class = ChosenClass::FloatSpelling;
        assert!(class.withheld_in_strict() && !class.may_be_undefined());
        let chosen = |argument: Term| {
            chosen_value(
                "STRING.float2string",
                &[argument],
                HookOutcome::Unknown,
                true,
            )
            .map(|chosen| chosen.class)
        };
        for token in [
            "1.5",
            "1.0f",
            "-Infinity",
            "NaN",
            "1.5p20x8",
            "1.e400p53x11",
        ] {
            assert_eq!(chosen(float_term(token)), Some(class), "{token}");
        }
        assert_eq!(chosen(float_term("1.0p1x8")), None);
        assert_eq!(
            chosen(Term::variable(Variable::new(
                "F",
                Sort::simple("SortFloat")
            ))),
            None
        );
        let detail = chosen_detail(&ChosenValue::new("STRING.float2string".into(), class));
        assert!(
            detail.contains("kk:t471-float2string-spelling") && detail.contains("no registry row"),
            "{detail}"
        );
    }

    /// The order of a range map's `keys_list` and `values` at two or more pairs is the class
    /// `rangemap-order`, which no registry row reads: the detail of its withheld application,
    /// outside an execution and in a strict one, names kk:t566-rangemap-keys-list-values.
    #[test]
    fn the_range_map_order_cites_its_ruling() {
        let class = ChosenClass::RangeMapOrder;
        assert!(class.withheld_in_strict() && !class.may_be_undefined());
        for other in [
            ChosenClass::Order,
            ChosenClass::Item,
            ChosenClass::FloatRounding,
            ChosenClass::OutsideDomain,
        ] {
            assert!(!other.withheld_in_strict(), "{other:?}");
        }
        let detail = chosen_detail(&ChosenValue::new("RANGEMAP.keys_list".into(), class));
        assert!(
            detail.contains("kk:t566-rangemap-keys-list-values")
                && detail.contains("no registry row"),
            "{detail}"
        );
    }

    /// GAP K1, narrowed by GAP A2: a `Float2Int` tie is `float-rounding` ("nearest" names two
    /// integers and no tie rule). The conversions and roots K1 classified there, where the
    /// destination does not hold the exact value (an overflow included) and `Int2Float` of 0, are
    /// determined by IEEE 754's roundTiesToEven (`docs/amendments.md`, AM-4 and AM-5), as is every
    /// conversion of a value the destination holds.
    #[test]
    fn only_a_float2int_tie_is_float_rounding() {
        let int = |value: &str| Term::int(value.parse::<BigInt>().unwrap());
        let open = [
            ("FLOAT.float2int", vec![float_term("2.5")]),
            ("FLOAT.float2int", vec![float_term("-0.5")]),
            ("FLOAT.float2int", vec![float_term("2.5f")]),
        ];
        for (hook, arguments) in &open {
            assert_eq!(
                chosen_class(hook, arguments),
                Some(ChosenClass::FloatRounding),
                "{hook}{arguments:?}"
            );
        }
        let determined = [
            (
                "FLOAT.int2float",
                vec![int("16777217"), Term::int(24), Term::int(8)],
            ),
            (
                "FLOAT.int2float",
                vec![int("0"), Term::int(53), Term::int(11)],
            ),
            (
                "FLOAT.int2float",
                vec![
                    int(&(BigInt::from(1_u8) << 200_usize).to_string()),
                    Term::int(24),
                    Term::int(8),
                ],
            ),
            (
                "FLOAT.round",
                vec![float_term("0.1"), Term::int(24), Term::int(8)],
            ),
            (
                "FLOAT.round",
                vec![float_term("1.0e300"), Term::int(24), Term::int(8)],
            ),
            ("FLOAT.root", vec![float_term("2.0"), Term::int(2)]),
            ("FLOAT.root", vec![float_term("4.0"), Term::int(4)]),
            (
                "FLOAT.int2float",
                vec![int("3"), Term::int(24), Term::int(8)],
            ),
            (
                "FLOAT.int2float",
                vec![int("9007199254740992"), Term::int(53), Term::int(11)],
            ),
            (
                "FLOAT.int2float",
                vec![int("-16777216"), Term::int(24), Term::int(8)],
            ),
            (
                "FLOAT.round",
                vec![float_term("0.5"), Term::int(24), Term::int(8)],
            ),
            (
                "FLOAT.round",
                vec![float_term("-0.0"), Term::int(24), Term::int(8)],
            ),
            // Moved: roundFloat(NaN, 24, 8) left the rows; the declaration reading now.
            (
                "FLOAT.round",
                vec![float_term("Infinity"), Term::int(24), Term::int(8)],
            ),
            (
                "FLOAT.round",
                vec![float_term("0.1f"), Term::int(53), Term::int(11)],
            ),
            ("FLOAT.float2int", vec![float_term("2.4")]),
            ("FLOAT.float2int", vec![float_term("-3.6")]),
            ("FLOAT.float2int", vec![float_term("3.0")]),
            ("FLOAT.root", vec![float_term("4.0"), Term::int(2)]),
            ("FLOAT.root", vec![float_term("27.0"), Term::int(3)]),
            ("FLOAT.root", vec![float_term("0.125f"), Term::int(3)]),
            ("FLOAT.root", vec![float_term("2.0"), Term::int(1)]),
            ("FLOAT.root", vec![float_term("1.0"), Term::int(1_000_000)]),
            // The square root of 2^-1074 is 2^-537, a float.
            (
                "FLOAT.root",
                vec![float_term("4.9406564584124654e-324"), Term::int(2)],
            ),
        ];
        for (hook, arguments) in &determined {
            assert_eq!(chosen_class(hook, arguments), None, "{hook}{arguments:?}");
        }
    }

    /// GAP K1: where a description gives no value and does not exclude every value, k-rust's
    /// value is `outside-domain`, of unknown definedness at a partial symbol: `rootFloat` in a
    /// degree of 0 or below, and of a negative value or `-0.0` in an even degree, and the ECDSA
    /// failure values. A recovered key or a public key is determined (a hex `String` whose letter
    /// digits are lowercase, AM-2). GAP A2: `floorFloat`, `ceilFloat` and `truncFloat` are IEEE
    /// 754's roundToIntegral (`docs/amendments.md`, AM-6), so every argument is determined, a NaN,
    /// an infinity and a non-integer rounding to a zero among them. In a positive degree,
    /// `rootFloat` of a zero other than `-0.0` in an even degree and of a negative value in an
    /// odd degree is no class (kk:t522-float-root, kk:t819-float-root-off-domain; AM-11's root
    /// part superseded).
    #[test]
    fn values_outside_a_described_domain_are_outside_domain() {
        // Moved: rootFloat of a negative value or -Infinity in an even degree, and in a degree of
        // 0 or below, had rootn's value, of this class; it is given no value now
        // (kk:t819-float-root-off-domain (4), (6); `float::root`), so no class is read there.
        let open = [
            ("FLOAT.root", vec![float_term("-0.0"), Term::int(2)]),
            ("FLOAT.root", vec![float_term("-0.0f"), Term::int(4)]),
        ];
        for (hook, arguments) in &open {
            assert_eq!(
                chosen_class(hook, arguments),
                Some(ChosenClass::OutsideDomain),
                "{hook}{arguments:?}"
            );
            let value = evaluator_value(hook, arguments);
            let partial = chosen_value(hook, arguments, HookOutcome::Value(&value), false).unwrap();
            assert!(!partial.defined && partial.withheld_in_proof, "{hook}");
            let total = chosen_value(hook, arguments, HookOutcome::Value(&value), true).unwrap();
            assert!(total.defined, "{hook}");
        }
        // The ECDSA failure values are the default table's: their class is the one the provider's
        // chosen outcome carries, and no arm names the hooks, so the value read without its
        // outcome is no class.
        let failures = [
            (
                "KRYPTO.ecdsaRecover",
                vec![
                    bytes::bytes_term(b""),
                    Term::int(29),
                    bytes::bytes_term(b""),
                    bytes::bytes_term(b""),
                ],
            ),
            (
                "SECP256K1.ecdsaRecover",
                vec![
                    bytes::bytes_term(b""),
                    Term::int(29),
                    bytes::bytes_term(b""),
                    bytes::bytes_term(b""),
                ],
            ),
            ("KRYPTO.ecdsaPubKey", vec![bytes::bytes_term(b"")]),
            ("KRYPTO.ecdsaPubKey", vec![bytes::bytes_term(&[0; 32])]),
        ];
        for (hook, arguments) in &failures {
            let partial = served_chosen(hook, arguments, false).unwrap();
            assert_eq!(partial.class, ChosenClass::OutsideDomain, "{hook}");
            assert_eq!(&*partial.hook, *hook);
            assert!(!partial.defined && partial.withheld_in_proof, "{hook}");
            assert!(
                served_chosen(hook, arguments, true).unwrap().defined,
                "{hook}"
            );
            let value = evaluator_value(hook, arguments);
            assert_eq!(
                chosen_value(hook, arguments, HookOutcome::Value(&value), false),
                None,
                "{hook}"
            );
        }
        // Moved: `ceilFloat(-0.0)`, `truncFloat(0.0)`, `floorFloat(0.5)`, `ceilFloat(-0.5)` and
        // `truncFloat(-0.7f)` left the rows: a zero result is a zero of unstated sign
        // (kk:t247-float-round-integral (4)), no value taken, so no class is read.
        let determined = [
            ("FLOAT.floor", vec![float_term("-0.5")]),
            ("FLOAT.floor", vec![float_term("1.5")]),
            ("FLOAT.floor", vec![float_term("2.0")]),
            ("FLOAT.trunc", vec![float_term("-2.7")]),
            // Moved: floorFloat(NaN) and rootFloat(NaN, N) left the rows; the declaration
            // reading now.
            ("FLOAT.ceil", vec![float_term("-Infinity")]),
            ("FLOAT.root", vec![float_term("0.0"), Term::int(2)]),
            ("FLOAT.root", vec![float_term("0.0f"), Term::int(3)]),
            ("FLOAT.root", vec![float_term("-0.0"), Term::int(3)]),
            // Moved: rootFloat of an infinity left the rows; no value now (kk:t522-float-root
            // (6)).
            ("FLOAT.root", vec![float_term("-8.0"), Term::int(3)]),
            ("FLOAT.root", vec![float_term("-2.0f"), Term::int(5)]),
            ("FLOAT.root", vec![float_term("-2.0"), Term::int(1)]),
        ];
        for (hook, arguments) in &determined {
            assert_eq!(chosen_class(hook, arguments), None, "{hook}{arguments:?}");
        }
        let public_key = evaluator_value(
            "KRYPTO.ecdsaPubKey",
            &[bytes::bytes_term(b"0123456789abcdef0123456789abcdef")],
        );
        assert!(krypto_writes_a_letter_digit(&public_key), "{public_key:?}");
        assert_eq!(
            served_chosen(
                "KRYPTO.ecdsaPubKey",
                &[bytes::bytes_term(b"0123456789abcdef0123456789abcdef")],
                false
            ),
            None
        );
    }

    /// Whether `value` is a `String` holding a letter digit.
    fn krypto_writes_a_letter_digit(value: &Term) -> bool {
        string::read_string(value).is_some_and(|text| text.chars().any(|c| c.is_ascii_alphabetic()))
    }

    /// GAP A1: a hex output is two lowercase hexadecimal digits per byte (AM-2), so no digest or
    /// key is classified, one holding a letter digit included, under every spelling of the hook;
    /// nor is a raw digest.
    #[test]
    fn hex_outputs_are_determined() {
        for hook in [
            "KRYPTO.keccak256",
            "HASH.keccak256",
            "KRYPTO.sha256",
            "HASH.sha256",
            "KRYPTO.sha3256",
            "HASH.sha3_256",
            "KRYPTO.ripemd160",
            "HASH.ripemd160",
        ] {
            let arguments = [bytes::bytes_term(b"")];
            assert!(
                krypto_writes_a_letter_digit(&evaluator_value(hook, &arguments)),
                "{hook}"
            );
            assert_eq!(chosen_class(hook, &arguments), None, "{hook}");
            let digits = Term::string("0123456789");
            assert_eq!(
                chosen_value(hook, &arguments, HookOutcome::Value(&digits), false),
                None,
                "{hook}"
            );
            let chosen = chosen_value(hook, &arguments, HookOutcome::Unknown, false);
            assert_eq!(chosen, None, "{hook}: the case needs the value");
        }
        for hook in [
            "KRYPTO.keccak256raw",
            "KRYPTO.sha256raw",
            "KRYPTO.ripemd160raw",
        ] {
            assert_eq!(
                chosen_class(hook, &[bytes::bytes_term(b"")]),
                None,
                "{hook}"
            );
        }
    }

    /// kk:t461-bytes-string-char-map, settled: `String2Bytes` on the code points 0 to 255 and
    /// `Bytes2String` on every byte sequence, Latin-1 letters and the bytes no UTF-8 sequence holds
    /// included, are the values the text states (latin1), through the dispatch: one byte per code
    /// point of the same value. A stated value is no open point, so a run of either mode gives it,
    /// records no reading and does not stop, and work in no scope gives it too. No value is a
    /// class. (Moved: GAP A1 called these values determined by AM-1, now retired; then they were
    /// the decided open point bytes-string-char-map, a recorded reading, until the entry settled.)
    #[test]
    fn byte_conversions_are_the_settled_map_and_no_class() {
        use crate::open_point::ReadingMode;
        use open_point_scopes::in_mode;
        for (hook, argument, value) in [
            (
                "BYTES.string2bytes",
                Term::string(""),
                bytes::bytes_term(b""),
            ),
            (
                "BYTES.string2bytes",
                Term::string("a"),
                bytes::bytes_term(b"a"),
            ),
            (
                "BYTES.string2bytes",
                Term::string("\u{e9}\u{ff}"),
                bytes::bytes_term(&[0xe9, 0xff]),
            ),
            (
                "BYTES.bytes2string",
                bytes::bytes_term(b""),
                Term::string(""),
            ),
            (
                "BYTES.bytes2string",
                bytes::bytes_term(b"a"),
                Term::string("a"),
            ),
            (
                "BYTES.bytes2string",
                bytes::bytes_term(&[0xe9, 0xff, 0x80]),
                Term::string("\u{e9}\u{ff}\u{80}"),
            ),
        ] {
            let arguments = [argument];
            let value = BuiltinResult::Value(value);
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                assert_eq!(
                    in_mode(mode, || Ok(evaluate_hook(hook, &arguments)??)),
                    Ok((value.clone(), Vec::new())),
                    "{hook} {mode:?}"
                );
            }
            assert!(
                matches!(evaluate_hook(hook, &arguments), Ok(Ok(ref given)) if *given == value),
                "{hook}"
            );
            assert_eq!(chosen_class(hook, &arguments), None, "{hook}");
            assert_eq!(
                chosen_value(hook, &arguments, HookOutcome::Unknown, false),
                None,
                "{hook}"
            );
        }
    }

    /// GAP K2 fix round 2: no `STRING.substr`, `STRING.find` or `STRING.rfind` value is a class
    /// here; their edges are registry rows read at the evaluator, or determined.
    ///
    /// Moved: `substrString` of an empty range strictly inside its string and `findString` past
    /// the length were `outside-domain` here; the first is the registry row
    /// substr-empty-range-inside, read as an open point by the evaluator
    /// (`string::empty_range_inside`), and the second is -1, no class. Moved again:
    /// `findString` from a negative start was `outside-domain` too; it is the registry row
    /// find-negative-index (`string::negative_index`), no class, and `substrString` off the valid
    /// indices at `START < END` is substr-negative-start or substr-end-past-length.
    #[test]
    fn a_string_value_outside_its_description_is_outside_domain() {
        let empty = Term::string("");
        let substr = |start: i64, end: i64| [Term::string("abc"), Term::int(start), Term::int(end)];
        for (start, end) in [(1, 1), (2, 2), (0, 0), (3, 3), (1, 2), (-1, 2), (0, 5)] {
            let chosen = chosen_value(
                "STRING.substr",
                &substr(start, end),
                HookOutcome::Value(&empty),
                true,
            );
            assert_eq!(
                chosen.map(|chosen| chosen.class),
                None,
                "substrString(abc, {start}, {end})"
            );
        }
        let found = Term::int(0);
        for hook in ["STRING.find", "STRING.rfind"] {
            // Moved: rfindString at -1 and 4 was `outside-domain` here; it is the registry rows
            // rfind-below-zero and rfind-direction, read at the evaluator, no class.
            for start in [-1, 4, 3, 0] {
                let arguments = [Term::string("abc"), Term::string("a"), Term::int(start)];
                let chosen = chosen_value(hook, &arguments, HookOutcome::Value(&found), false);
                assert_eq!(
                    chosen.map(|chosen| chosen.class),
                    None,
                    "{hook}(abc, a, {start})"
                );
            }
        }
    }

    /// GAP K2: an evaluator's `\bottom` at a scoped site (`decodeBytes`) is `outside-domain`, of
    /// open definedness at a partial symbol and defined at a `total` one; a `\bottom` the text
    /// determines is no class, at that hook too, and at the integer conversions, whose `\bottom`
    /// off their stated domains is determined.
    #[test]
    fn an_undescribed_bottom_is_outside_domain_and_a_stated_one_is_no_class() {
        let undescribed = HookOutcome::Bottom(Undefinedness::Undescribed);
        // Moved: `ordChar` off a single code point was a registry row of kk:t174-chr-off-range,
        // and is a stated `\bottom` since that entry is settled (cause: CHRROWS); `replaceAtBytes` no longer answers an undescribed
        // `\bottom` (kk:t177-bytes-valid-index, kk:t178-replaceat-end-bound). Moved: a partial
        // `String2Token` of a text that names no element of its sort is the parameter
        // string-to-token-no-element (kk:t529-string2token-hooked-sort), read at its evaluator
        // (`string::names_no_element`), which gives no undescribed `\bottom`, so no class.
        // Moved: `String2Int`, `String2Base` and `Base2String` were scoped sites here; off the
        // domains their sentences state they have no value in every model
        // (kk:t466-string-int-conversions-off-syntax, kk:t173-string2base-sign, settled), so
        // their evaluators answer `Stated` and no outcome of theirs is classified, an
        // undescribed one included (asserted below).
        let hook = "BYTES.decodeBytes";
        let chosen = chosen_value(hook, &[], undescribed, false).unwrap();
        assert_eq!(chosen.class, ChosenClass::OutsideDomain, "{hook}");
        assert!(!chosen.defined && chosen.withheld_in_proof, "{hook}");
        assert!(chosen_value(hook, &[], undescribed, true).unwrap().defined);
        assert_eq!(
            evaluate_hook(hook, &[Term::string("UTF-8"), bytes::bytes_term(&[0xff])]),
            Ok(Ok(BuiltinResult::Bottom(Undefinedness::Undescribed))),
            "{hook}"
        );
        for hook in [
            "BYTES.decodeBytes",
            "STRING.string2int",
            "STRING.string2base",
            "STRING.base2string",
        ] {
            assert_eq!(
                chosen_value(hook, &[], HookOutcome::Bottom(Undefinedness::Stated), false),
                None,
                "{hook}"
            );
        }
        for hook in [
            "STRING.string2int",
            "STRING.string2base",
            "STRING.base2string",
        ] {
            for total in [false, true] {
                assert_eq!(chosen_value(hook, &[], undescribed, total), None, "{hook}");
            }
        }
        for (hook, arguments) in [
            ("STRING.string2int", vec![Term::string("x")]),
            ("STRING.string2base", vec![Term::string("1"), Term::int(1)]),
            ("STRING.base2string", vec![Term::int(1), Term::int(1)]),
        ] {
            assert_eq!(
                evaluate_hook(hook, &arguments),
                Ok(Ok(BuiltinResult::Bottom(Undefinedness::Stated))),
                "{hook}"
            );
        }
        // kk:t174-chr-off-range, settled: off the characters the text states no value.
        for (hook, arguments) in [
            ("STRING.ord", vec![Term::string("ab")]),
            ("STRING.chr", vec![Term::int(-1)]),
        ] {
            assert_eq!(
                evaluate_hook(hook, &arguments),
                Ok(Ok(BuiltinResult::Bottom(Undefinedness::Stated))),
                "{hook}"
            );
        }
        // `replaceAtBytes` short of the end of its `Bytes` is the replaced `Bytes`, no class. Moved:
        // at the end bound it is the open point replaceat-end-bound
        // (kk:t178-replaceat-end-bound), no longer AM-7's determined value, and at a negative
        // index whose end is an index it is the open point bytes-negative-start
        // (kk:t447-replaceat-memset-negative-start), no longer an `outside-domain` `\bottom`
        // (`bytes::tests`). Moved again: that region was refused as unsupported while its entry
        // had no registry row; its parameter is now named (default `no-value`, which a
        // default-mode run takes), and outside a run's scope, as here, no reading is taken and
        // the application is left unevaluated, its definedness unknown.
        let replace = |index: i64, source: &[u8]| {
            [
                bytes::bytes_term(b"abc"),
                Term::int(index),
                bytes::bytes_term(source),
            ]
        };
        let inner = replace(0, b"xy");
        let value = bytes::bytes_term(b"xyc");
        assert_eq!(evaluator_value("BYTES.replaceAt", &inner), value);
        assert_eq!(chosen_class("BYTES.replaceAt", &inner), None);
        assert_eq!(
            chosen_value("BYTES.replaceAt", &inner, HookOutcome::Value(&value), false),
            None
        );
        assert!(matches!(
            evaluate_hook("BYTES.replaceAt", &replace(-1, b"xy")),
            Ok(Ok(BuiltinResult::Unsupported(
                UnsupportedHookReason::Unspecified { defined: false, .. }
            )))
        ));
        for (hook, arguments) in [
            ("INT.tdiv", vec![Term::int(1), Term::int(0)]),
            ("BYTES.replaceAt", replace(2, b"xy").to_vec()),
        ] {
            assert_eq!(
                evaluate_hook(hook, &arguments),
                Ok(Ok(BuiltinResult::Bottom(Undefinedness::Stated))),
                "{hook}"
            );
        }
    }

    /// GAP A1: the BN128 hooks are those of alt_bn128 (AM-3), so a sum, product or pairing of
    /// points is determined, and so is `isValidPoint` on every argument. Their `\bottom` outside
    /// the points (and for pairing lists of different lengths), which the description does not
    /// cover, is `outside-domain`, of open definedness at a partial symbol. No other hook's
    /// `\bottom` is classified. HM-10d: the default table serves them, so the class is the one
    /// the provider's outcome carries, which their entries declare; no arm names them.
    #[test]
    fn bn128_values_are_determined_and_a_non_point_is_outside_domain() {
        let point = Term::int(0);
        let undescribed = HookOutcome::Bottom(Undefinedness::Undescribed);
        for hook in [
            "KRYPTO.bn128add",
            "KRYPTO.bn128mul",
            "KRYPTO.bn128ate",
            "KRYPTO.bn128valid",
            "KRYPTO.bn128g2valid",
        ] {
            for outcome in [
                HookOutcome::Value(&point),
                HookOutcome::Unknown,
                undescribed,
            ] {
                assert_eq!(chosen_value(hook, &[], outcome, false), None, "{hook}");
            }
        }
        // An `Int` is no point in any model: the sum and the product are the undescribed
        // `\bottom`, the validity checks `false`.
        for (hook, arguments) in [
            ("KRYPTO.bn128add", vec![Term::int(0), Term::int(0)]),
            ("KRYPTO.bn128mul", vec![Term::int(0), Term::int(1)]),
        ] {
            let chosen = served_chosen(hook, &arguments, false).unwrap();
            assert_eq!(chosen.class, ChosenClass::OutsideDomain, "{hook}");
            assert!(!chosen.defined && chosen.withheld_in_proof, "{hook}");
            assert!(served_chosen(hook, &arguments, true).unwrap().defined);
        }
        for hook in ["KRYPTO.bn128valid", "KRYPTO.bn128g2valid"] {
            assert_eq!(served_chosen(hook, &[Term::int(0)], false), None, "{hook}");
        }
        // The served outcome's class is the one `chosen_value` gives, and its entry declares it:
        // `outside-domain` for exactly the six open-valued hooks.
        let served = HookOutcome::Served(Some(ChosenClass::OutsideDomain));
        let chosen = chosen_value("KRYPTO.bn128ate", &[], served, false).unwrap();
        assert_eq!(chosen.class, ChosenClass::OutsideDomain);
        assert!(!chosen.defined && chosen.withheld_in_proof);
        assert!(
            chosen_value("KRYPTO.bn128ate", &[], served, true)
                .unwrap()
                .defined
        );
        assert_eq!(
            chosen_value("KRYPTO.bn128ate", &[], HookOutcome::Served(None), false),
            None
        );
        let table = crate::hook_table::default_table();
        let open = crate::hook_table::default_table_names()
            .filter(|name| {
                let classes = &table.lookup(name).expect("served").entry().chosen_classes;
                assert!(
                    classes
                        .iter()
                        .all(|class| *class == k_rust_hooks::ChosenClass::OutsideDomain),
                    "{name}"
                );
                !classes.is_empty()
            })
            .collect::<std::collections::BTreeSet<_>>();
        assert_eq!(
            open,
            [
                "KRYPTO.bn128add",
                "KRYPTO.bn128ate",
                "KRYPTO.bn128mul",
                "KRYPTO.ecdsaPubKey",
                "KRYPTO.ecdsaRecover",
                "SECP256K1.ecdsaRecover",
            ]
            .into_iter()
            .collect()
        );
        assert_eq!(
            chosen_value(
                "BYTES.string2bytes",
                &[Term::string("a")],
                HookOutcome::Bottom(Undefinedness::Stated),
                false
            ),
            None
        );
        assert_eq!(
            chosen_value(
                "FLOAT.round",
                &[float_term("0.1"), Term::int(0), Term::int(8)],
                HookOutcome::Bottom(Undefinedness::Stated),
                false
            ),
            None
        );
    }

    /// A mark's identity is its hook and class: two values that differ only in `defined` are
    /// one mark, as the diagnostic they become is one.
    #[test]
    fn a_mark_is_its_hook_and_class() {
        let partial = ChosenValue::of_application(
            "KRYPTO.bn128add".into(),
            ChosenClass::OutsideDomain,
            false,
        );
        let total =
            ChosenValue::of_application("KRYPTO.bn128add".into(), ChosenClass::OutsideDomain, true);
        assert_ne!(partial.defined, total.defined);
        assert_eq!(partial, total);
        assert_eq!(partial.cmp(&total), std::cmp::Ordering::Equal);
    }

    /// Every hook is taken to read builtin values but the ones that read their arguments as
    /// terms (`KEQUAL`, the collections, `SUBSTITUTION`) or as tokens (`STRING.token2string`),
    /// so a hook of a namespace the dispatcher does not know yet is checked too.
    #[test]
    fn every_hook_but_the_term_readers_reads_builtin_values() {
        for hook in [
            "INT.add",
            "BOOL.and",
            "STRING.length",
            "STRING.string2token",
            "BYTES.length",
            "FLOAT.eq",
            "MINT.eq",
            "MINT.bitwidth",
            "KRYPTO.keccak256",
            "HASH.sha256",
            "IO.write",
            "IO.logString",
            "NEWNAMESPACE.operation",
        ] {
            assert!(reads_builtin_values(hook), "{hook}");
        }
        for hook in [
            "KEQUAL.eq",
            "KEQUAL.ite",
            "LIST.get",
            "MAP.lookup",
            "SET.in",
            "SUBSTITUTION.substOne",
            "STRING.token2string",
        ] {
            assert!(!reads_builtin_values(hook), "{hook}");
        }
    }

    /// The facts of a definition that declares `SortMInt{S}`, `SortFloat`, `SortString` and
    /// `SortBytes` with their builtins' hooks when `hooked`, and as token sorts otherwise.
    struct BuiltinNamedSorts {
        hooked: bool,
    }

    impl DeclarationFacts for BuiltinNamedSorts {
        type Sort = Sort;

        fn domain_kind(&self, sort: &Sort) -> Option<DomainKind> {
            let hook = match sort.node() {
                SortNode::Application { name, .. } => match name.as_ref() {
                    "SortMInt" => "MINT.MInt",
                    "SortFloat" => "FLOAT.Float",
                    "SortString" => "STRING.String",
                    "SortBytes" => "BYTES.Bytes",
                    "SortInt" => "INT.Int",
                    "SortBool" => "BOOL.Bool",
                    _ => return DomainKind::of_declared_sort(sort, true, None),
                },
                SortNode::Variable(_) => return None,
            };
            DomainKind::of_declared_sort(sort, true, self.hooked.then_some(hook))
        }

        fn has_domain_values(&self, _: &Sort) -> bool {
            true
        }

        fn is_kvar_sort(&self, _: &Sort) -> bool {
            false
        }

        fn check_subsort(&self, sub: &Sort, sup: &Sort) -> bool {
            sub == sup
        }
    }

    /// An argument is misread exactly where its sort's name gives it a builtin's kind and the
    /// definition, by the sort's hook, gives the sort another: a domain value, a variable and an
    /// application of an unhooked `SortMInt{Sort8{}}`, `SortFloat`, `SortInt`, `SortBool`,
    /// `SortString` or `SortBytes` (kk:t405-hook-attribute D: the kind is the hook's), and no
    /// argument of the same sort declared with its hook, nor of a sort whose name is no
    /// builtin's. The two cases differ only in the hook.
    #[test]
    fn an_argument_is_misread_where_its_name_and_its_kind_disagree_on_its_elements() {
        let word = Sort::application(k_rust_kore::names::MINT_SORT, vec![Sort::simple("Sort8")]);
        let arguments = |sort: &Sort, text: &str| {
            vec![
                Term::raw_domain_value(*sort, text),
                Term::variable(Variable::new("X", *sort)),
                hooked("TEST.any", *sort, Vec::new()),
            ]
        };
        for (with_hooks, misread) in [(false, true), (true, false)] {
            let facts = BuiltinNamedSorts { hooked: with_hooks };
            for argument in arguments(&word, "1p8")
                .into_iter()
                .chain(arguments(&Sort::builtin(BuiltinSort::Float), "1.0"))
                .chain(arguments(&Sort::builtin(BuiltinSort::Int), "7"))
                .chain(arguments(&Sort::builtin(BuiltinSort::Bool), "true"))
                .chain(arguments(&Sort::builtin(BuiltinSort::String), "a"))
                .chain(arguments(&Sort::builtin(BuiltinSort::Bytes), "a"))
            {
                assert_eq!(
                    misread_by_name(&argument, &facts),
                    misread,
                    "{argument:?}, hooked: {with_hooks}"
                );
            }
            for argument in arguments(&Sort::simple("SortWord"), "1p8") {
                assert!(
                    !misread_by_name(&argument, &facts),
                    "{argument:?}, hooked: {with_hooks}"
                );
            }
        }
    }

    /// The arguments each hook reads as builtin values: every argument of a hook that reads
    /// builtin values, and of the term-level hooks only the condition of `KEQUAL.ite` and the
    /// integer positions of the `LIST` hooks; a stored element, list or map is not read.
    #[test]
    fn the_term_level_hooks_read_only_their_condition_and_integer_operands() {
        let arguments = (0..4)
            .map(|index| Term::raw_domain_value(Sort::simple("SortX"), index.to_string()))
            .collect::<Vec<_>>();
        let positions = |hook: &str| {
            builtin_value_operands(hook, &arguments)
                .map(|argument| arguments.iter().position(|a| a == argument).unwrap())
                .collect::<Vec<_>>()
        };
        assert_eq!(positions("INT.add"), [0, 1, 2, 3]);
        assert_eq!(positions("KEQUAL.ite"), [0]);
        assert_eq!(positions("LIST.make"), [0]);
        assert_eq!(positions("LIST.get"), [1]);
        assert_eq!(positions("LIST.update"), [1]);
        assert_eq!(positions("LIST.updateAll"), [1]);
        assert_eq!(positions("LIST.getMInt"), [1]);
        assert_eq!(positions("LIST.updateMInt"), [1]);
        assert!(positions("LIST.sizeMInt").is_empty());
        assert_eq!(positions("LIST.range"), [1, 2]);
        assert!(positions("LIST.element").is_empty());
        assert!(positions("KEQUAL.eq").is_empty());
        assert!(positions("MAP.update").is_empty());
        assert!(positions("STRING.token2string").is_empty());
    }

    /// The machine-integer path of the `INT` comparisons and of the binary hooks that have one
    /// gives the term the `BigInt` arithmetic gives, on operands near zero, near the `i64`
    /// bounds (so that the results overflow `i64` and take the `BigInt` path), and anywhere.
    mod small_int_path {
        use proptest::prelude::*;

        use super::*;

        type Big = fn(&BigInt, &BigInt) -> Term;

        const HOOKS: [(&str, Big); 14] = [
            ("INT.gt", |left, right| Term::bool(left > right)),
            ("INT.ge", |left, right| Term::bool(left >= right)),
            ("INT.eq", |left, right| Term::bool(left == right)),
            ("INT.le", |left, right| Term::bool(left <= right)),
            ("INT.lt", |left, right| Term::bool(left < right)),
            ("INT.ne", |left, right| Term::bool(left != right)),
            ("INT.add", |left, right| Term::int(left + right)),
            ("INT.sub", |left, right| Term::int(left - right)),
            ("INT.mul", |left, right| Term::int(left * right)),
            ("INT.min", |left, right| Term::int(left.min(right).clone())),
            ("INT.max", |left, right| Term::int(left.max(right).clone())),
            ("INT.and", |left, right| Term::int(left & right)),
            ("INT.or", |left, right| Term::int(left | right)),
            ("INT.xor", |left, right| Term::int(left ^ right)),
        ];

        fn operand() -> impl Strategy<Value = i64> {
            prop_oneof![
                -3_i64..=3,
                (0_i64..=3).prop_map(|offset| i64::MIN + offset),
                (0_i64..=3).prop_map(|offset| i64::MAX - offset),
                any::<i64>(),
                any::<i32>().prop_map(i64::from),
            ]
        }

        fn check(left: i64, right: i64) -> Result<(), TestCaseError> {
            let (big_left, big_right) = (BigInt::from(left), BigInt::from(right));
            for (hook, big) in HOOKS {
                let arguments = [Term::int(big_left.clone()), Term::int(big_right.clone())];
                prop_assert_eq!(
                    evaluate_hook(hook, &arguments),
                    Ok(Ok(BuiltinResult::Value(big(&big_left, &big_right)))),
                    "{} {} {}",
                    hook,
                    left,
                    right
                );
            }
            Ok(())
        }

        #[test]
        fn at_the_bounds() {
            let edges = [i64::MIN, i64::MIN + 1, -1, 0, 1, i64::MAX - 1, i64::MAX];
            for left in edges {
                for right in edges {
                    check(left, right).unwrap();
                }
            }
        }

        proptest! {
            #![proptest_config(ProptestConfig::with_cases(512))]

            #[test]
            fn agrees_with_the_bigint_path(left in operand(), right in operand()) {
                check(left, right)?;
            }
        }

        /// `Term::small_int` writes the text `Term::int` writes.
        #[test]
        fn small_int_is_int() {
            for value in [
                i64::MIN,
                i64::MIN + 1,
                -10,
                -9,
                -1,
                0,
                1,
                9,
                10,
                100,
                i64::MAX,
            ] {
                assert_eq!(Term::small_int(value), Term::int(value));
                let TermKind::DomainValue { value: text, .. } =
                    Term::small_int(value).kind().clone()
                else {
                    unreachable!()
                };
                assert_eq!(text.as_utf8().unwrap(), value.to_string());
            }
        }
    }

    /// HM-11a: definedness by signature of a hook a table serves is its entry's declaration, read
    /// at the symbol's declared sorts. Loaded with the default table, every declaration below is
    /// defined on every argument exactly where it was when the backend named the hooks itself
    /// (`named_before`: the hex digests and their `HASH` aliases at one `Bytes` argument and a
    /// `String` result, the raw digests at one `Bytes` argument and a `Bytes` result, the two
    /// validity checks at one argument of any sort and a `Bool` result, and the backend's own
    /// `Bytes2String` at one `Bytes` argument and a `String` result); a partial entry, a name no
    /// entry gives, and a declaration at another signature are not. Loaded with an empty table no
    /// provided name has definedness by signature, and `Bytes2String`, the backend's own hook,
    /// keeps it. The simplifier's and the solver's judgements (`hook_definedness`, `hook_domain`)
    /// read the same answer on symbolic arguments, which no evaluation decides.
    #[test]
    fn definedness_by_signature_reads_a_served_hooks_entry() {
        use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

        let declarations: &[(&str, &[&str], &str)] = &[
            ("KRYPTO.keccak256", &["SortBytes"], "SortString"),
            ("HASH.keccak256", &["SortBytes"], "SortString"),
            ("KRYPTO.sha256", &["SortBytes"], "SortString"),
            ("HASH.sha256", &["SortBytes"], "SortString"),
            ("KRYPTO.sha3256", &["SortBytes"], "SortString"),
            ("HASH.sha3_256", &["SortBytes"], "SortString"),
            ("KRYPTO.ripemd160", &["SortBytes"], "SortString"),
            ("HASH.ripemd160", &["SortBytes"], "SortString"),
            ("KRYPTO.keccak256raw", &["SortBytes"], "SortBytes"),
            ("KRYPTO.sha256raw", &["SortBytes"], "SortBytes"),
            ("KRYPTO.sha512_256raw", &["SortBytes"], "SortBytes"),
            ("KRYPTO.ripemd160raw", &["SortBytes"], "SortBytes"),
            ("KRYPTO.bn128valid", &["SortG1Point"], "SortBool"),
            ("KRYPTO.bn128g2valid", &["SortG2Point"], "SortBool"),
            ("KRYPTO.bn128valid", &["SortInt"], "SortBool"),
            ("BYTES.bytes2string", &["SortBytes"], "SortString"),
            // Another signature than the entry's.
            ("KRYPTO.keccak256", &["SortString"], "SortString"),
            ("KRYPTO.keccak256", &["SortBytes"], "SortBytes"),
            ("HASH.sha256", &["SortBytes", "SortBytes"], "SortString"),
            ("KRYPTO.sha256raw", &["SortBytes"], "SortString"),
            ("KRYPTO.bn128valid", &["SortG1Point"], "SortInt"),
            (
                "KRYPTO.bn128valid",
                &["SortG1Point", "SortG1Point"],
                "SortBool",
            ),
            ("BYTES.bytes2string", &["SortString"], "SortString"),
            // The backend's own hooks of a total row of `HOST_HOOK_DOMAINS`, at its signature
            // and at another.
            ("FLOAT.eq", &["SortFloat", "SortFloat"], "SortBool"),
            ("FLOAT.lt", &["SortFloat", "SortFloat"], "SortBool"),
            ("FLOAT.le", &["SortFloat", "SortFloat"], "SortBool"),
            ("FLOAT.gt", &["SortFloat", "SortFloat"], "SortBool"),
            ("FLOAT.ge", &["SortFloat", "SortFloat"], "SortBool"),
            (
                "STRING.find",
                &["SortString", "SortString", "SortInt"],
                "SortInt",
            ),
            ("INT.eq", &["SortInt", "SortInt"], "SortBool"),
            ("INT.ne", &["SortInt", "SortInt"], "SortBool"),
            ("FLOAT.eq", &["SortFloat", "SortInt"], "SortBool"),
            ("STRING.find", &["SortString", "SortString"], "SortInt"),
            ("INT.ne", &["SortInt", "SortInt"], "SortInt"),
            // An order comparison, as total by its sentence, has no row yet.
            ("INT.lt", &["SortInt", "SortInt"], "SortBool"),
            // A row of a conditional domain: not defined on every argument.
            ("INT.tdiv", &["SortInt", "SortInt"], "SortInt"),
            // Partial entries, a served namespace's name no entry gives, a host hook not listed.
            ("KRYPTO.ecdsaPubKey", &["SortBytes"], "SortString"),
            (
                "SECP256K1.ecdsaRecover",
                &["SortBytes", "SortInt", "SortBytes", "SortBytes"],
                "SortBytes",
            ),
            (
                "KRYPTO.bn128add",
                &["SortG1Point", "SortG1Point"],
                "SortG1Point",
            ),
            ("KRYPTO.sha3", &["SortBytes"], "SortString"),
            ("BYTES.string2bytes", &["SortString"], "SortBytes"),
        ];
        // The facts the backend stated by name before the entries did.
        let named_before = |hook: &str, arguments: &[&str], result: &str| match hook {
            "KRYPTO.keccak256" | "HASH.keccak256" | "KRYPTO.sha256" | "HASH.sha256"
            | "KRYPTO.sha3256" | "HASH.sha3_256" | "KRYPTO.ripemd160" | "HASH.ripemd160"
            | "BYTES.bytes2string" => arguments == ["SortBytes"] && result == "SortString",
            "KRYPTO.keccak256raw"
            | "KRYPTO.sha256raw"
            | "KRYPTO.sha512_256raw"
            | "KRYPTO.ripemd160raw" => arguments == ["SortBytes"] && result == "SortBytes",
            "KRYPTO.bn128valid" | "KRYPTO.bn128g2valid" => {
                arguments.len() == 1 && result == "SortBool"
            }
            "FLOAT.eq" | "FLOAT.lt" | "FLOAT.le" | "FLOAT.gt" | "FLOAT.ge" => {
                arguments == ["SortFloat", "SortFloat"] && result == "SortBool"
            }
            "STRING.find" => {
                arguments == ["SortString", "SortString", "SortInt"] && result == "SortInt"
            }
            "INT.eq" | "INT.ne" => arguments == ["SortInt", "SortInt"] && result == "SortBool",
            _ => false,
        };
        let host = |hook: &str| {
            HookName::parse(hook).is_some_and(|name| {
                !matches!(name.kind(), HookNamespace::Plugin | HookNamespace::Other)
            })
        };
        let mut source = String::from(
            r#"[]
            module MAIN
              hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
              hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
              hooked-sort SortString{} [hook{}("STRING.String"), hasDomainValues{}()]
              hooked-sort SortBytes{} [hook{}("BYTES.Bytes"), hasDomainValues{}()]
              hooked-sort SortFloat{} [hook{}("FLOAT.Float"), hasDomainValues{}()]
              sort SortG1Point{} []
              sort SortG2Point{} []
              symbol g1{}(SortInt{}, SortInt{}) : SortG1Point{} [constructor{}()]
              symbol g2{}(SortInt{}, SortInt{}, SortInt{}, SortInt{}) : SortG2Point{} [constructor{}()]
            "#,
        );
        for (index, (hook, arguments, result)) in declarations.iter().enumerate() {
            let arguments = arguments
                .iter()
                .map(|sort| format!("{sort}{{}}"))
                .collect::<Vec<_>>()
                .join(", ");
            source.push_str(&format!(
                "  hooked-symbol h{index}{{}}({arguments}) : {result}{{}} \
                 [function{{}}(), hook{{}}(\"{hook}\")]\n"
            ));
        }
        source.push_str("endmodule []");
        let syntax = parse_definition(&source).expect("the fixture parses");
        let default = BackendDefinition::internalize(&syntax, "MAIN").expect("the fixture loads");
        let empty = BackendDefinition::internalize_with_hook_table(
            &syntax,
            "MAIN",
            crate::hook_table::new_table(),
        )
        .expect("the fixture loads with an empty table");
        assert!(empty.hook_table().is_empty());
        let mut defined_by_default = 0;
        for (index, (hook, arguments, result)) in declarations.iter().enumerate() {
            let variables = (0..arguments.len())
                .map(|position| format!("VarA{position}:{}{{}}", arguments[position]))
                .collect::<Vec<_>>()
                .join(", ");
            let pattern =
                parse_pattern(&format!("h{index}{{}}({variables})")).expect("the term parses");
            let expected_default = named_before(hook, arguments, result);
            let expected_empty = host(hook) && expected_default;
            defined_by_default += usize::from(expected_default);
            for (definition, expected, table) in [
                (&default, expected_default, "default"),
                (&empty, expected_empty, "empty"),
            ] {
                let application = definition
                    .internalize_term(&pattern, &[])
                    .expect("the term internalizes");
                let case = format!("{hook} at {arguments:?} -> {result}, {table} table");
                assert_eq!(
                    defined_on_every_argument(definition, &application),
                    expected,
                    "{case}"
                );
                assert_eq!(
                    hook_definedness(definition, &application)
                        .expect("the judgement does not stop")
                        .expect("the judgement does not fail"),
                    if expected {
                        HookDefinedness::Defined
                    } else {
                        HookDefinedness::Unknown
                    },
                    "{case}"
                );
                assert_eq!(
                    hook_domain(definition, &application).expect("the judgement does not stop"),
                    expected.then_some(true),
                    "{case}"
                );
            }
        }
        // 16 before the host rows grew; 22 with the Float comparisons (kk:t144) and `findString`
        // (kk:t172, t184, t185, t245 (4)) of `HOST_HOOK_DOMAINS`; 24 with `==Int` and `=/=Int`
        // (kk:t405 (A), (D)).
        assert_eq!(defined_by_default, 24);
    }

    /// How `KEQUAL` answers `left = right` over `definition` outside every scope and in each
    /// mode, against what each row expects: `Member`, two applications of one overload member
    /// with no written form F3 whose argument pairs are apart, which only kk:t407-overload-
    /// uncovered's `overload-equal` (T407SELF: a member's injectivity at uncovered arguments)
    /// separates: undecided outside every scope, `false` in default mode recording
    /// `overload-equal`, and a stop at overload-uncovered-arguments in strict mode, undecided;
    /// `Free(value)`, `value` in every scope, nothing asked. Returns the rows that differ.
    fn member_equality_mismatches(
        rows: &[(&BackendDefinition, &str, &str, KequalRow)],
    ) -> Vec<String> {
        use crate::open_point::{OpenPoint, ParameterReading, ReadingMode, ReadingScope};
        use k_rust_kore::kore::parser::parse_pattern;
        let mut mismatches = Vec::new();
        for &(definition, left, right, row) in rows {
            let term = |source: &str| {
                definition
                    .internalize_term(&parse_pattern(source).expect("the term parses"), &[])
                    .expect("the term internalizes")
            };
            let (left_term, right_term) = (term(left), term(right));
            let unscoped = evaluate_equality(&left_term, &right_term, None);
            let expected_unscoped = match row {
                KequalRow::Member => None,
                KequalRow::Free(value) => value,
            };
            if unscoped != expected_unscoped {
                mismatches.push(format!("{left} = {right} unscoped: {unscoped:?}"));
            }
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                let scope = ReadingScope::enter(mode);
                let got = evaluate_equality(&left_term, &right_term, None);
                let recorded = (scope.readings().to_vec(), scope.opened());
                drop(scope);
                let expected: (
                    Option<bool>,
                    Vec<ParameterReading>,
                    Option<crate::open_point::OpenPoints>,
                ) = match (row, mode) {
                    (KequalRow::Free(value), _) => (value, Vec::new(), None),
                    (KequalRow::Member, ReadingMode::Default) => (
                        Some(false),
                        vec![ParameterReading::at(
                            OpenPoint::OVERLOAD_UNCOVERED_ARGUMENTS,
                            "overload-equal",
                        )],
                        None,
                    ),
                    (KequalRow::Member, ReadingMode::Strict) => (
                        None,
                        Vec::new(),
                        Some(OpenPoint::OVERLOAD_UNCOVERED_ARGUMENTS.into()),
                    ),
                };
                if (got, recorded.0.clone(), recorded.1) != expected {
                    mismatches.push(format!("{left} = {right} {mode:?}: {got:?} {recorded:?}"));
                }
            }
        }
        mismatches
    }

    /// What a row of [`member_equality_mismatches`] expects.
    #[derive(Clone, Copy)]
    enum KequalRow {
        Member,
        Free(Option<bool>),
    }

    fn load_fixture(text: &str) -> BackendDefinition {
        let syntax =
            k_rust_kore::kore::parser::parse_definition(text).expect("the definition parses");
        BackendDefinition::internalize(&syntax, "MAIN").expect("the definition loads")
    }

    /// `KEQUAL` over `tests/fixtures/overload-members-no-one-way.kore` (the family {g, p, s},
    /// no form F3 written): a decomposition of a member against itself rests on its
    /// injectivity, whose ground here is kk:t407-overload-uncovered's `overload-equal`
    /// (T407SELF, KCore 2026-12-04, revising the same day's exclusion of P against P), asked
    /// by the walk of the operands (`evaluate_equality_by_roots`) before it decomposes:
    /// `p(X, a)` against `p(one, b)` is undecided outside every scope, false in default mode
    /// recording `overload-equal`, and a strict stop. `g` against itself is undecided reading
    /// nothing (a precision cost: at uncovered arguments T407SELF would separate it too). The
    /// contrasts: `k`, outside every family, decomposes reading nothing, also above a member;
    /// `p` over `tests/fixtures/overload-lift-arguments.kore`, stated one way by a written form
    /// F3. (OMCHECK: this is krust-overmember3 df5b9b8c8d's pin, re-expected under T407SELF.)
    #[test]
    fn an_overload_member_equality_decomposes_on_its_injectivity_ground() {
        let unwritten = load_fixture(include_str!(
            "../tests/fixtures/overload-members-no-one-way.kore"
        ));
        let written = load_fixture(include_str!(
            "../tests/fixtures/overload-lift-arguments.kore"
        ));
        let literals = load_fixture(include_str!(
            "../tests/fixtures/overload-members-no-one-way-literals.kore"
        ));
        let mismatches = member_equality_mismatches(&[
            (
                &unwritten,
                "p{}(X:SortInt{}, a{}())",
                "p{}(one{}(), b{}())",
                KequalRow::Member,
            ),
            (
                &unwritten,
                "s{}(X:SortKey{}, a{}())",
                "s{}(key{}(), b{}())",
                KequalRow::Member,
            ),
            (
                &unwritten,
                "k{}(p{}(X:SortInt{}, a{}()), a{}())",
                "k{}(p{}(one{}(), b{}()), a{}())",
                KequalRow::Member,
            ),
            (
                &unwritten,
                "g{}(X:SortExp{}, a{}())",
                "g{}(c{}(), b{}())",
                KequalRow::Free(None),
            ),
            (
                &unwritten,
                "g{}(c{}(), a{}())",
                "g{}(c{}(), b{}())",
                KequalRow::Free(None),
            ),
            (
                &unwritten,
                "k{}(X:SortExp{}, a{}())",
                "k{}(c{}(), b{}())",
                KequalRow::Free(Some(false)),
            ),
            (
                &literals,
                r#"k{}(inj{SortInt{}, SortExp{}}(\dv{SortInt{}}("1")), a{}())"#,
                r#"k{}(inj{SortInt{}, SortExp{}}(\dv{SortInt{}}("2")), b{}())"#,
                KequalRow::Free(Some(false)),
            ),
            (
                &written,
                "p{}(X:SortInt{}, c{}(), a{}())",
                "p{}(one{}(), c{}(), b{}())",
                KequalRow::Free(Some(false)),
            ),
        ]);
        assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
    }

    /// [`an_overload_member_equality_decomposes_on_its_injectivity_ground`] through the walk of
    /// operands holding hookless literals (`PairFrame::advance`), over
    /// `tests/fixtures/overload-members-no-one-way-literals.kore` (domain values at `SortInt`):
    /// its `SameApplication` arm asks the member's injectivity ground before it decomposes, so
    /// `p("1", a)` against `p("2", b)` is undecided outside every scope, false in default mode
    /// recording `overload-equal`, and a strict stop. (OMCHECK found the arm decomposing reading
    /// nothing: unscoped `Some(false)`, strict `Some(false)` beside the opened point.)
    #[test]
    fn an_overload_member_equality_over_hookless_literals_decomposes_on_its_injectivity_ground() {
        let literals = load_fixture(include_str!(
            "../tests/fixtures/overload-members-no-one-way-literals.kore"
        ));
        let mismatches = member_equality_mismatches(&[(
            &literals,
            r#"p{}(\dv{SortInt{}}("1"), a{}())"#,
            r#"p{}(\dv{SortInt{}}("2"), b{}())"#,
            KequalRow::Member,
        )]);
        assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
    }
}
