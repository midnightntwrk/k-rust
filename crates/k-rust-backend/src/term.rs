//! Immutable backend terms with cached synthetic attributes (`variables`, `evaluated`,
//! `constructor_like`): the layer-1 representation every algorithm shares; a responsibility, not
//! an algorithm; `Counter::TermConstructed` per construction; equality and order of two terms
//! keep their pending pairs on a work list below a bounded recursion, and so does apartness, so
//! they take a bounded native stack at any height.
//!
//! Storage and collection canonicalization invariants are checked by `tests/backend/term_order.rs`:
//!
//! ```toml algorithm-representation
//! id = "representation.backend.term"
//! name = "immutable backend term with a cached structural hash"
//! type = "k_rust_backend::term::Term"
//! sites = ["Term", "TermData", "Term::new", "Term::allocate", "synthesize_attributes",
//!     "set_kind_attributes", "marked_attributes", "Term::map", "Term::map_of_items", "Term::set",
//!     "Term::set_of_items", "Term::list", "Term::list_of_items", "order_collection",
//!     "Term::with_evaluated_cache", "Term::marked_evaluated", "calculate_hash", "ceil_free",
//!     "has_key_header", "fold_children", "k_cells", "may_be_rigid", "Term::eq", "Term::cmp",
//!     "equal_nodes", "order_nodes"]
//! invariant = """\
//! Term::allocate is the only place a TermData is built, and a TermData is never mutated after it is \
//! shared, except for the debug-only mark of definedness::check_ceil_free, which nothing else \
//! reads: Term and TermData keep their fields private. Term::allocate sets the stored hash to \
//! calculate_hash of the kind, so Eq for Term (pointer equality, or equal hash and equal kind) \
//! is structural equality of the kind, and Ord for Term is the derived order on the kind (a Sort \
//! orders by variant, name bytes and arguments, representation.backend.sort); below \
//! RECURSIVE_COMPARISON_LEVELS levels of recursion both continue on a work list (equal_nodes, \
//! order_nodes) that makes the derived comparisons of each pair of nodes in field order. \
//! Term::allocate also sets the stored ceil_free attribute to ceil_free of the kind, which reads \
//! only the kind and the children's stored ceil_free, so the stored value of every Term is \
//! the recursive definition of ceil_free evaluated at it; likewise has_macro_or_alias and \
//! k_cells, from the children's stored values. may_be_rigid, from the \
//! kind and the children's stored values, is false exactly when some node is a variable, a \
//! conjunction, a collection, or an application of a function, residual or uninterpreted symbol, \
//! the nodes at which rigid_apart_skeleton_hash and has_key_header stop. Only \
//! Term::map_of_items builds a Map kind: it unites entries in nondecreasing (key, value) order \
//! with those of a same-definition rest, which keeps that order, retaining repeated keys and \
//! bindings; Term::map orders its entries with order_collection first, and the other callers hand \
//! over entries edited from a map's in their order. Only Term::set_of_items builds a Set kind, \
//! with elements the same way, retaining repeated elements; Term::set orders them first. Only \
//! Term::list_of_items builds a List kind, in the items' given order: it joins the heads and \
//! tails of a same-definition list middle with its own, so no stored list has such a middle. \
//! Allocation synthesizes shape from the completed kind and every immediate child: a repeated \
//! map key or set element anywhere below a term excludes constructor_like and \
//! concrete_after_normalization; a collision root also excludes structural evaluated; an \
//! injection of an application of a cell collection's instance symbol anywhere below a term \
//! excludes constructor_like. \
//! with_evaluated_cache rebuilds through the same allocator from its immutable source: the kind \
//! is the source's, and an Application keeps every other stored attribute of the source, which \
//! equals the structural and kind-derived value for that kind (checked against recomputation in \
//! debug); other kinds recompute them. Only evaluated is overridden, with a collision root taking \
//! precedence. The conservative ceil_free attribute is separate from this hereditary shape \
//! exclusion."""
//! tests = ["crates/k-rust-backend/tests/backend/term_order.rs", "crates/k-rust-backend/src/tests/definedness.rs"]
//! ```
//!
//! Execution, search and proof check every configuration they reach for a macro or alias symbol
//! that preprocessing should have removed. The stored `has_macro_or_alias` attribute answers "is
//! there one" in O(1), and the preorder walk that names the first one runs only when there is:
//!
//! ```toml algorithm
//! id = "backend.term.macro_or_alias"
//! name = "search for a macro or alias symbol that survived into an executable term"
//! sites = ["Term::macro_or_alias_symbol", "Term::first_macro_or_alias_symbol", "Term::visit_symbols", "has_macro_or_alias"]
//! variable = "t = term nodes"
//! counters = []
//! no_counter = "the search has no dedicated counter; its callers run it once per configuration they reach"
//! span = "none"
//!
//! [[cost]]
//! mode = "no surviving symbol (stored has_macro_or_alias false)"
//! bound = "O(1)"
//!
//! [[cost]]
//! mode = "a surviving symbol"
//! bound = "O(t)"
//! ```

use std::{
    cell::Cell,
    cmp::Ordering,
    collections::{BTreeMap, BTreeSet},
    fmt,
    hash::{Hash, Hasher},
    sync::{Arc, LazyLock, OnceLock},
};

use k_rust_kore::kore::ast::KoreString;
use k_rust_kore::measure::{self, Counter};
use k_rust_kore::names::{BuiltinSort, WellKnownSymbol};
use num_bigint::{BigInt, BigUint};
use rustc_hash::FxHasher;

use crate::smt::SmtType;

// Every map, set and list term and every variable set is held in the tree (design K22). A few
// of its general operations (a split or a removal by key, some methods of the persistent
// variable set, two summary readers) have no caller outside its tests, which check them
// against models, so dead code is allowed outside test builds.
#[cfg_attr(not(test), allow(dead_code))]
pub(crate) mod chunked;
pub(crate) mod domain;
// Consumed by the term layer and the Float representation once their lanes land.
#[allow(dead_code)]
pub(crate) mod float_class;
pub mod head;
pub mod items;
pub mod names;
mod sort;
pub mod variables;

pub(crate) use items::Flag;
pub use items::Items;
#[cfg(test)]
pub(crate) use k_rust_domain::mint_text_parses;
pub use k_rust_domain::{DomainKind, MIntWidth};
pub(crate) use k_rust_domain::{mint_literal_open, mint_width, mint_width_digits};
pub use sort::{Sort, SortNode, Sorts};
pub use variables::{VariableLookup, Variables};

pub type Name = Arc<str>;

/// The `Name` a definition's sort table keys the sort `name` with: the one [`Sort::builtin`]
/// holds when `name` is a builtin sort's KORE name, a new one otherwise, so that comparing a
/// table name with a builtin sort's name takes the pointer shortcut of `Arc`'s equality.
pub(crate) fn sort_name(name: &str) -> Name {
    BuiltinSort::ALL
        .iter()
        .find(|sort| sort.kore_name() == name)
        .map_or_else(|| Name::from(name), |sort| builtin_name(*sort))
}

/// One `Name` per `BuiltinSort` variant, created on first use and indexed by the variant's
/// position in `BuiltinSort::ALL`.
fn builtin_name(sort: BuiltinSort) -> Name {
    let index = BuiltinSort::ALL
        .iter()
        .position(|candidate| *candidate == sort)
        .expect("every builtin sort is listed in BuiltinSort::ALL");
    builtin_names()[index].clone()
}

/// The `Name`s of [`builtin_name`], in the order of `BuiltinSort::ALL`.
fn builtin_names() -> &'static [Name] {
    static NAMES: OnceLock<Vec<Name>> = OnceLock::new();
    NAMES.get_or_init(|| {
        BuiltinSort::ALL
            .iter()
            .map(|sort| Name::from(sort.kore_name()))
            .collect()
    })
}

/// The kind of a variable. Element variables order before set variables, and a [`Variable`]
/// orders by kind first, so a set of variables holds a set variable exactly when its greatest
/// is one (`Variables::last`).
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum VariableKind {
    Element,
    Set,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct Variable {
    pub kind: VariableKind,
    pub sort: Sort,
    pub name: Name,
}

impl PartialOrd for Variable {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Variable {
    /// Lexicographic over (`kind`, `sort`, `name`), the order a derived `Ord` gives; two handles
    /// of one name allocation are equal names without reading them (`Arc`'s own order reads
    /// the text even then).
    fn cmp(&self, other: &Self) -> Ordering {
        self.kind
            .cmp(&other.kind)
            .then_with(|| self.sort.cmp(&other.sort))
            .then_with(|| {
                if Arc::ptr_eq(&self.name, &other.name) {
                    Ordering::Equal
                } else {
                    self.name.cmp(&other.name)
                }
            })
    }
}

impl Variable {
    pub fn new(name: impl Into<Name>, sort: Sort) -> Self {
        Self {
            kind: VariableKind::Element,
            sort,
            name: name.into(),
        }
    }

    pub fn set(name: impl Into<Name>, sort: Sort) -> Self {
        Self {
            kind: VariableKind::Set,
            sort,
            name: name.into(),
        }
    }

    pub fn with_name(&self, name: impl Into<Name>) -> Self {
        Self {
            kind: self.kind,
            sort: self.sort,
            name: name.into(),
        }
    }
}

/// How many values a step concludes every application of a symbol has wherever its arguments do
/// (`SymbolAttributes::has_one_value`).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OneValue {
    /// Exactly one: the application is defined, and owes no definedness.
    Exactly,
    /// At most one: the application denotes no more than one element.
    AtMost,
}

/// What fixes how many elements the applications a rewrite rule's right side writes of symbols
/// kk:t400-ctor-functional's reader's test selects denote ([`Term::written_selected_count`]):
/// the readings `open_point::value_count_reading` chooses at their symbols, each asked by the
/// step (`open_point::written_successor_count_stop`).
#[derive(Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct WrittenSelectedCount {
    /// Some application's count rests on kk:t397's `functional-axiom`.
    pub(crate) functional_axiom: bool,
    /// Some application's count rests on kk:t400's `one-value`.
    pub(crate) one_value: bool,
    /// Some application's count rests on kk:t400's `one-value` or kk:t397's `functional-axiom`,
    /// either sufficing: a selected symbol written `functional{}()` (ruling a8, 2026-12-02,
    /// from KRS's T400K survey). Under t400's `at-least-one` its F1 sentence, if written, states
    /// its at-least part alone, and the attribute, of which no sentence states anything more,
    /// is t397's, which under `functional-axiom` reads it as `∀x̄ ∃y. f(x̄) = y`, exactly one
    /// value. So the application denotes more than one element only where both readings fail,
    /// and the count rests on the pair (`open_point::written_successor_count_stop`). The point
    /// a strict stop names, the stop naming one point though the open set is both
    /// (`rewrite::IndeterminateReason::OpenPoint`), is the one
    /// `open_point::value_count_reading` chooses at the symbol: t400's where an F1 sentence is
    /// written ([`Self::either_at_one_value`]), t397's where none is
    /// ([`Self::either_at_functional_axiom`]).
    pub(crate) either_at_functional_axiom: bool,
    /// [`Self::either_at_functional_axiom`]'s pair at a symbol with a written F1 sentence.
    pub(crate) either_at_one_value: bool,
}

impl WrittenSelectedCount {
    /// The count of one application of `symbol`, `None` where the reader's test does not select
    /// it, or where a unit law the theory states makes it one element under both of
    /// kk:t400-ctor-functional's readings (`SymbolAttributes::one_element_by_unit_law`).
    fn of(symbol: &Symbol) -> Option<Self> {
        if !symbol.attributes.t400_selected || symbol.attributes.one_element_by_unit_law {
            return None;
        }
        let (reading, pair) = symbol.attributes.value_count_ask();
        Some(Self::of_reading(reading, pair))
    }

    /// The count one application rests on whose symbol's chosen reading is `reading`
    /// (`open_point::value_count_reading`), `pair` where it rests on the pair of t400's
    /// `one-value` and t397's `functional-axiom` instead (`open_point::value_count_pair`).
    #[must_use]
    pub(crate) fn of_reading(
        reading: Option<crate::open_point::ValueCountReading>,
        pair: bool,
    ) -> Self {
        use crate::open_point::ValueCountReading;
        Self {
            functional_axiom: !pair && reading == Some(ValueCountReading::FunctionalAxiom),
            one_value: !pair && reading == Some(ValueCountReading::ConstructorOneValue),
            either_at_functional_axiom: pair && reading == Some(ValueCountReading::FunctionalAxiom),
            either_at_one_value: pair && reading == Some(ValueCountReading::ConstructorOneValue),
        }
    }

    /// Each ask the count owes, as (the reading chosen at the symbols, whether they rest on the
    /// pair): the single readings first, then the pairs, `functional-axiom` first in each
    /// (`open_point::value_count_answer_at`).
    pub(crate) fn asks(self) -> impl Iterator<Item = (crate::open_point::ValueCountReading, bool)> {
        use crate::open_point::ValueCountReading;
        [
            (
                self.functional_axiom,
                ValueCountReading::FunctionalAxiom,
                false,
            ),
            (
                self.one_value,
                ValueCountReading::ConstructorOneValue,
                false,
            ),
            (
                self.either_at_functional_axiom,
                ValueCountReading::FunctionalAxiom,
                true,
            ),
            (
                self.either_at_one_value,
                ValueCountReading::ConstructorOneValue,
                true,
            ),
        ]
        .into_iter()
        .filter_map(|(owed, reading, pair)| owed.then_some((reading, pair)))
    }

    /// The count of the applications counted by `count` and by `found`.
    pub(crate) fn joined(count: Option<Self>, found: Option<Self>) -> Option<Self> {
        match (count, found) {
            (Some(count), Some(found)) => Some(count.or(found)),
            (count, None) => count,
            (None, found) => found,
        }
    }

    /// Each reading either count rests on.
    #[must_use]
    pub(crate) const fn or(self, other: Self) -> Self {
        Self {
            functional_axiom: self.functional_axiom || other.functional_axiom,
            one_value: self.one_value || other.one_value,
            either_at_functional_axiom: self.either_at_functional_axiom
                || other.either_at_functional_axiom,
            either_at_one_value: self.either_at_one_value || other.either_at_one_value,
        }
    }

    /// The readings of `self` that `other` rests on too.
    #[must_use]
    pub(crate) const fn and(self, other: Self) -> Self {
        Self {
            functional_axiom: self.functional_axiom && other.functional_axiom,
            one_value: self.one_value && other.one_value,
            either_at_functional_axiom: self.either_at_functional_axiom
                && other.either_at_functional_axiom,
            either_at_one_value: self.either_at_one_value && other.either_at_one_value,
        }
    }

    /// The readings of `self` that `other` does not rest on.
    #[must_use]
    pub(crate) const fn without(self, other: Self) -> Self {
        Self {
            functional_axiom: self.functional_axiom && !other.functional_axiom,
            one_value: self.one_value && !other.one_value,
            either_at_functional_axiom: self.either_at_functional_axiom
                && !other.either_at_functional_axiom,
            either_at_one_value: self.either_at_one_value && !other.either_at_one_value,
        }
    }
}

/// The readings a decision owes where it reads applications of constructors whose at most one
/// value rests on a reading ([`SymbolAttributes::one_value_rests_on_constructor_reading`]) as
/// denoting at most one element, gathered by a walk that asks nothing (ruling a8, which sites
/// ask t400 (3)). A walk that decides whether a term denotes at most one element may still
/// decline for a reason that rests on no reading: a node further on that is not functional, an
/// effect, a budget. A decline relies on nothing, so it records nothing and never stops a
/// strict run. The walk gathers what it owes here and the site asks it ([`Self::read`]) only
/// where it takes the answer that rests on one value.
///
/// A symbol written `functional{}()` in t400's reach owes the pair of t400's `one-value` and
/// t397's `functional-axiom`, either sufficing (`open_point::value_count_pair`; ruling a8,
/// 2026-12-02), asked after the single readings.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct ConstructorCountAsks {
    /// The readings owed, single and paired ([`WrittenSelectedCount::asks`]).
    owed: WrittenSelectedCount,
}

impl ConstructorCountAsks {
    /// What reading an application of `symbol` read as at most one element owes: nothing where
    /// its at most one value rests on no constructor reading.
    #[must_use]
    pub(crate) fn of_symbol(symbol: &SymbolAttributes) -> Self {
        let (_, pair) = symbol.value_count_ask();
        Self {
            owed: WrittenSelectedCount::of_reading(symbol.constructor_count_reading(), pair),
        }
    }

    /// Whether nothing is owed.
    #[must_use]
    pub(crate) fn owes_nothing(self) -> bool {
        self.owed_count().is_none()
    }

    /// Whether what is owed is kk:t400's `one-value` alone: no application owes kk:t397's
    /// `functional-axiom`, a reading of another parameter, alone or as one of a pair (a pair's
    /// count may rest on `functional-axiom`, which is not `one-value`'s).
    #[cfg(feature = "z3")]
    #[must_use]
    pub(crate) fn owes_one_value_alone(self) -> bool {
        let WrittenSelectedCount {
            functional_axiom,
            one_value,
            either_at_functional_axiom,
            either_at_one_value,
        } = self.owed;
        one_value && !functional_axiom && !either_at_functional_axiom && !either_at_one_value
    }

    /// What both owe.
    #[must_use]
    pub(crate) fn join(self, other: Self) -> Self {
        Self {
            owed: self.owed.or(other.owed),
        }
    }

    /// The readings owed, as the count a state carries to where a claim rests on it
    /// (`rewrite::OwedCount`); `None` where nothing is owed.
    #[must_use]
    pub(crate) fn owed_count(self) -> Option<WrittenSelectedCount> {
        (self.owed != WrittenSelectedCount::default()).then_some(self.owed)
    }

    /// Asks each reading owed, the single readings first, `functional-axiom` first, as
    /// [`SymbolAttributes::constructor_one_value_read`] asks it of one symbol: a default-mode
    /// run takes and records it, a strict run stops at the first it does not name, and work
    /// that must hold in every reading answers no. True, asking nothing, where nothing is owed.
    /// Called only where the site takes the answer that rests on one value.
    #[must_use]
    pub(crate) fn read(self) -> bool {
        use crate::open_point::{Answer, constructor_one_value_answer};
        self.owed
            .asks()
            .all(|(reading, pair)| constructor_one_value_answer(reading, pair) == Answer::Read)
    }

    /// [`Self::read`] at a site whose weaker statement holds in every reading of the count
    /// (`open_point::value_count_decides_symbolically_at`): a default-mode scope takes and
    /// records each reading owed, and anywhere else (strict, work no run answers with, a named
    /// `at-least-one` where it leaves no reading to decide) the answer is no without stopping,
    /// the site keeping its weaker statement. True, asking nothing, where nothing is owed.
    #[must_use]
    pub(crate) fn read_symbolically(self) -> bool {
        use crate::open_point::value_count_decides_symbolically_at;
        self.owed
            .asks()
            .all(|(reading, pair)| value_count_decides_symbolically_at(reading, pair))
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum FunctionType {
    Partial,
    Total,
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum SymbolType {
    Constructor,
    Function(FunctionType),
    /// No attribute gives the symbol a value, one value or freeness: `constructor`,
    /// `sortInjection`, `function`, `functional` and `macro`/`alias` are all absent (`total{}()`
    /// without `function{}()`, `anywhere{}()` and `injective{}()` state no fact of a symbol).
    /// The symbol denotes a relation: an application has a value, one value or a root apart
    /// from another only where a written sentence says so ([`StatedSymbolFacts`]).
    Plain,
}

/// Axioms that identify applications with different arguments.
/// Freeness is decided only by [`SymbolAttributes::head_role`].
#[derive(Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct AlgebraicAxioms {
    assoc: bool,
    comm: bool,
    idem: bool,
    unit: bool,
}

impl AlgebraicAxioms {
    #[must_use]
    pub const fn assoc() -> Self {
        Self {
            assoc: true,
            comm: false,
            idem: false,
            unit: false,
        }
    }
    #[must_use]
    pub const fn comm() -> Self {
        Self {
            assoc: false,
            comm: true,
            idem: false,
            unit: false,
        }
    }
    #[must_use]
    pub const fn idem() -> Self {
        Self {
            assoc: false,
            comm: false,
            idem: true,
            unit: false,
        }
    }
    #[must_use]
    pub const fn unit() -> Self {
        Self {
            assoc: false,
            comm: false,
            idem: false,
            unit: true,
        }
    }
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        !self.assoc && !self.comm && !self.idem && !self.unit
    }
    /// Whether every law these axioms state relates an application of the symbol only to
    /// applications of the symbol: `assoc{}()` (`f(f(x, y), z) = f(x, f(y, z))`) and
    /// `comm{}()` (`f(x, y) = f(y, x)`) do, `unit{}()` (`f(x, e) = x`) and `idem{}()`
    /// (`f(x, x) = x`) relate it to an argument, whose root may be any.
    #[must_use]
    pub const fn keeps_root(&self) -> bool {
        !self.idem && !self.unit
    }
    #[must_use]
    pub const fn union(self, other: Self) -> Self {
        Self {
            assoc: self.assoc || other.assoc,
            comm: self.comm || other.comm,
            idem: self.idem || other.idem,
            unit: self.unit || other.unit,
        }
    }
}

/// The facts the definition's written sentences state of one symbol, each read by its form
/// (`k_rust_kore::kore::stated_facts`): one value, one way, and the symbols it is apart from.
///
/// These are the text's theory, no reading of an attribute: a sentence states what it states
/// whatever attributes it or its symbols carry (kk:t396 reason (2)-(3), kk:t397 reason (2)).
/// Every symbol holds its own facts, attributed or not, so a consumer that holds two symbols
/// decides their pair without a handle on the definition. A missing fact is only the absence of
/// an entry, never a refusal.
#[derive(Clone, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct StatedSymbolFacts {
    one_value: bool,
    /// The instances of a sort-parametric symbol at which an F1 sentence written at less than
    /// every instance states one value, each as sort arguments whose sort variables are the
    /// axiom's and stand for any sort (`k_rust_kore::kore::stated_facts::StatedFact::OneValueAt`).
    one_value_instances: Arc<BTreeSet<Vec<Sort>>>,
    one_way: bool,
    apart_from: Arc<BTreeSet<Name>>,
}

impl StatedSymbolFacts {
    /// The facts `one_value` (form F1), `one_way` (form F3, or no argument) and the symbols a
    /// sentence states the symbol apart from (form F2, in either order).
    #[must_use]
    pub fn new(one_value: bool, one_way: bool, apart_from: BTreeSet<Name>) -> Self {
        Self {
            one_value,
            one_value_instances: Arc::default(),
            one_way,
            apart_from: Arc::new(apart_from),
        }
    }

    /// These facts with the instances at which an F1 sentence written at less than every
    /// instance states one value ([`Self::one_value_at`]).
    #[must_use]
    pub fn with_one_value_instances(mut self, instances: BTreeSet<Vec<Sort>>) -> Self {
        self.one_value_instances = Arc::new(instances);
        self
    }

    /// The instances written by [`Self::with_one_value_instances`], in order.
    #[must_use]
    pub fn one_value_instances(&self) -> &BTreeSet<Vec<Sort>> {
        &self.one_value_instances
    }

    /// A sentence states that every application of the symbol at its instance `sort_arguments`
    /// has exactly one value: one written at every instance ([`Self::one_value`]), or one
    /// written at an instance that gives `sort_arguments` with some sort for each of its
    /// axiom's sort variables (an axiom holds at every instance of its own sort variables;
    /// kk:t454 (3)). A sort variable of `sort_arguments` is a sort not known here, which only an
    /// axiom variable covers.
    #[must_use]
    pub fn one_value_at(&self, sort_arguments: &[Sort]) -> bool {
        self.one_value
            || self
                .one_value_instances
                .iter()
                .any(|written| instance_of(written, sort_arguments))
    }

    /// A sentence states that every application has exactly one value.
    #[must_use]
    pub fn one_value(&self) -> bool {
        self.one_value
    }

    /// Applications with the symbol at the root are equal only at equal arguments: a sentence
    /// states it, or the symbol takes no argument.
    #[must_use]
    pub fn one_way(&self) -> bool {
        self.one_way
    }

    /// A sentence states that no element is both an application of this symbol and one of the
    /// symbol named `other`.
    #[must_use]
    pub fn apart_from(&self, other: &str) -> bool {
        self.apart_from.contains(other)
    }

    /// A sentence states the symbol apart from some other symbol (form F2): kompile writes one
    /// for every pair of constructors of a sort, a hand-written text without them none.
    #[must_use]
    pub fn states_some_apartness(&self) -> bool {
        !self.apart_from.is_empty()
    }
}

/// Whether `instance` is an instance of `written`, sort arguments of an axiom whose sort
/// variables stand for any sort: some sort for each variable of `written`, the same at each of
/// its positions, makes the two equal. One-sided: a sort variable of `instance` is one sort not
/// known here, equal only to itself, so only a variable of `written` covers it.
fn instance_of(written: &[Sort], instance: &[Sort]) -> bool {
    fn bind(written: Sort, instance: Sort, bound: &mut BTreeMap<&'static Name, Sort>) -> bool {
        match written.as_variable() {
            Some(name) => *bound.entry(name).or_insert(instance) == instance,
            None => {
                instance.as_variable().is_none()
                    && written.name() == instance.name()
                    && written.arguments().len() == instance.arguments().len()
                    && written
                        .arguments()
                        .iter()
                        .zip(instance.arguments().iter())
                        .all(|(written, instance)| bind(*written, *instance, bound))
            }
        }
    }
    let mut bound = BTreeMap::new();
    written.len() == instance.len()
        && written
            .iter()
            .zip(instance)
            .all(|(written, instance)| bind(*written, *instance, &mut bound))
}

/// What the declaration and identifying axioms imply about applications, computed by [`SymbolAttributes::head_role`].
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum HeadRole {
    /// `constructor` or `sortInjection`, with no algebraic facts, neither `anywhere` without
    /// a declared `function` nor a macro or alias: applications with different roots or different arguments denote different
    /// values.
    FreeConstructor,
    /// `anywhere` and not a declared `function`: an application denotes the value of its normal
    /// form under the definition's equations, and its root is that value's root only when the
    /// application is a normal form. The equations identify applications with different
    /// arguments, so the role carries no injectivity. The role is operational (the equations
    /// fire, are paired and cached); a normal form's root and arguments are those of a value
    /// apart from the others only where [`SymbolAttributes::has_rigid_normal_forms`] holds, never
    /// for a plain symbol.
    EquationHead,
    /// A declared `function`. `declared` is the KORE `function` attribute, as distinct from a
    /// symbol that is total only because it is `functional`; [`SymbolAttributes::head_role`]
    /// gives this role only to declared functions, so it is `true` wherever the role arises.
    ///
    /// The role carries no injectivity. At a function written without `anywhere{}()` the
    /// registry row `injective-attribute-meaning` (kk:t493) does not reach `injective{}()`
    /// (`SymbolAttributes::injective_in_attribute_row_scope`), and krust reads nothing from it;
    /// beside `anywhere{}()` the row's decided unique-output states that each application has
    /// exactly one value, and that two applications with different arguments have different
    /// values is the alternative injectivity-axiom reading, which krust does not take. So no
    /// consumer decomposes, refutes or separates two applications of a function by their
    /// arguments on the attribute.
    Function {
        declared: bool,
        /// A failed as-written argument match can refute the application match only when no
        /// algebraic axiom identifies applications with different arguments.
        refutable_arguments: bool,
    },
    /// `macro` or `alias`: preprocessing replaces every application, so an application that is
    /// still present denotes a value the backend does not know.
    Residual,
    /// Neither free nor computed: no individuating declaration distinguishes its applications,
    /// or an algebraic axiom identifies applications with different arguments.
    /// Only syntactic identity decides.
    Uninterpreted,
    /// A plain symbol ([`SymbolType::Plain`]) with no `anywhere`, macro or alias attribute and
    /// no algebraic facts: no equation evaluates its applications, so they are normal forms,
    /// and nothing about their roots follows from that. Whether two roots are apart, whether
    /// applications are equal only at equal arguments, and whether one has exactly one value
    /// are the written sentences' facts ([`SymbolAttributes::stated_facts`]); a consumer that
    /// does not read them treats the role as [`HeadRole::Uninterpreted`]: no refutation, no
    /// decomposition, no value claim.
    Plain,
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct SymbolAttributes {
    /// Whether applications are constructed, computed or plain, and whether a computed one is
    /// total. Private: a comparison with `==` would read [`SymbolType::Plain`] silently as
    /// "owes nothing" or "at most one value", so algorithms read freeness from
    /// [`Self::head_role`] and the other properties from the accessors that name them
    /// ([`Self::owes_definedness`], [`Self::exactly_one_value`], [`Self::at_most_one_value`],
    /// [`Self::is_computed`], [`Self::is_total_function`], [`Self::is_partial_function`],
    /// [`Self::is_constructed`], [`Self::is_plain`]).
    symbol_type: SymbolType,
    /// The source symbol carries the KORE `constructor` attribute. `SymbolType::Constructor`
    /// also covers `sortInjection` declarations, which embed source-sort values rather than
    /// adding constructor roots.
    declared_constructor: bool,
    /// The source symbol carries the KORE `anywhere` attribute. Read through [`Self::head_role`].
    anywhere: bool,
    /// The source symbol carries the KORE `function` attribute, as distinct from a symbol that is
    /// total only because it is `functional`. Read through [`Self::head_role`].
    declared_function: bool,
    pub binder: bool,
    /// The source symbol carries the KORE `injective` attribute. No decomposition, clash or role
    /// reads it: where the registry row `injective-attribute-meaning` reaches it, its decided
    /// unique-output reading states exactly one value per application, which licenses neither,
    /// and at a `function{}()` without `anywhere{}()` the row does not reach it and krust reads
    /// nothing from it. It is kept as written for [`Self::declaration`] and for
    /// [`Self::injective_in_attribute_row_scope`], from which the load records
    /// `kk:t493-injective-attribute-alone#attribute-only`.
    injective: bool,
    algebraic: AlgebraicAxioms,
    pub macro_or_alias: bool,
    pub has_evaluators: bool,
    pub smt: Option<SmtType>,
    pub hook: Option<Name>,
    /// The collection this symbol is one of the unit, element and concatenation symbols of:
    /// `Term::application` folds its applications into that collection's term.
    pub collection: Option<CollectionMetadata>,
    /// For a hooked symbol whose result sort is a collection sort, that sort's collection: a
    /// value of the result sort is built from that collection's own symbols and holds elements
    /// of its element sorts, so a hook builds its value there (`builtin::ResultCollection`).
    pub result_collection: Option<CollectionMetadata>,
    /// The facts the written sentences state of this symbol, read through
    /// [`Self::stated_facts`].
    stated: StatedSymbolFacts,
    /// The `symbol'Kywd'` strings of a symbol whose two marks, its name and its keyword, make it
    /// different `BYTES` constants (`LE`, `BE`, `Signed`, `Unsigned`), or one by one mark and
    /// none by the other (`builtin::bytes::constant_marks_part`); `None` where they agree, as
    /// on every kompiled text, and on a symbol no load built. Read through
    /// [`Self::parted_constant_keywords`], where `BYTES.int2bytes` and `BYTES.bytes2int` take
    /// the registry row hook-constant-recognition's `by-id` and record it.
    parted_constant_keywords: Option<Arc<[Name]>>,
    /// The symbol's result sort is the instance sort `C` of a cell collection `Y` (the registry
    /// row `cell-below-its-collection`, `definition::attach_cell_collections`). Under that row
    /// `inj{C, T}(c)` for `T` at or above `Y` is `inj{Y, T}` of the one-instance collection of
    /// `c`, so an injection of an application of this symbol that the definition kept (it did
    /// not build that collection, `BackendDefinition::canonical_injection`) is not a normal
    /// form, and two different such terms may be one value: such an injection is not
    /// constructor-like (`synthesize_attributes`). Not part of the declaration
    /// ([`SymbolDeclaration`]): it is read from another sort's collection once every sort is
    /// known, so it is false until then.
    pub(crate) cell_collection_instance: bool,
    /// The closure of the overload family the symbol is a production of
    /// (`definition::OverloadGraph::family`), `None` where it overloads no symbol and none
    /// overloads it. Under kk:t407-overload-uncovered, separating an application of a production
    /// of a family of constructor productions from a term of another root, or decomposing two
    /// applications of it into their arguments, is `overload-equal`'s distinctness at uncovered
    /// arguments, which work makes only where the family's reading separates them
    /// (`open_point::separates_overloaded`). Not part of the declaration: it is read from the
    /// definition's overload axioms once every symbol and sort is known.
    pub(crate) overload_family: Option<crate::definition::FamilyClosure>,
    /// The overload family the symbol is a production of, by an index unique among the
    /// definition's families (`definition::OverloadGraph::family_index`), `None` where
    /// [`Self::overload_family`] is. Two productions of different families are related by no
    /// chain of overload equations (`term::head::ArgumentRoots::Overloaded`).
    pub(crate) overload_family_id: Option<OverloadFamilyKey>,
    /// Whether the overload family the symbol is a production of is clean: no sentence of the
    /// theory but the family's own overload axioms can state a member's term equal to, or a
    /// member of, another term, and no member carries an algebraic attribute
    /// (`definition::unclean_overload_families`). Only a clean family's terms are related by
    /// the overload equations alone, which every reading of kk:t407-overload-uncovered and
    /// every written decomposition of a production presumes
    /// (`open_point::OverloadSteps::clean`). `false` outside the overload relation. Not part
    /// of the declaration: it is read from the definition's axioms once every symbol is known.
    pub(crate) overload_family_clean: bool,
    /// The readings of kk:t400 [`Self::overload_family_clean`] rests on: a sentence's premise is
    /// exempt only where its claim's right side denotes one element (at most one, beside a head
    /// of at most one value), which rests on them (`definition::premise_exempt_heads`; a8's
    /// ruling (ii) and answer (b) of 2026-12-05, OVLTOP-4d). Asked
    /// where the clean verdict is used, beside kk:t407's reading
    /// (`open_point::separates_overload_family`); none where it rests on no reading.
    pub(crate) overload_family_clean_rests: WrittenSelectedCount,
    /// Which overload steps the symbol is a member of the text writes ([`OverloadStepsWritten`]),
    /// read from the definition's overload axioms; `All` outside the overload relation. No step
    /// reads it since OVLCLEAN-3 (k-rust-a8, 2026-12-04): a written step is an equation, which
    /// gives neither a separation nor a decomposition (`open_point::ruled_overload_family`).
    pub(crate) overload_steps: OverloadStepsWritten,
    /// The source sorts `S'` at which kk:t401-inj-ctor-distinct's convention ([ruling] (1),
    /// settled) holds of this symbol `c : S1 ... Sn -> S`: the theory holds
    /// `\not(\and(c(X̄), inj{S', S}(Y)))` ([ruling.kore] (6)), so no element is both among
    /// those an application of `c` denotes and an injected element of `S'`. Read from the
    /// written text alone by the scope test of [ruling.kore] (4) (`definition::t401_scope`):
    /// `c` is declared by a symbol sentence, not a hooked one, with no sort variable and a
    /// result sort `S` other than `SortK`, carries none of `function`, `sortInjection`,
    /// `anywhere`, `macro`, `macro-rec`, `alias`, `alias-rec`, `idem` and `unit`, and is named
    /// by no `symbol-overload{}()` attribute; `S'` is strictly below `S` in the closure of the
    /// written subsort axioms and `S` is not below or equal to `S'`. Empty for every other
    /// symbol. Not part of the declaration: it is read from the definition's subsort and
    /// overload axioms once every symbol and sort is known, so it is empty until then.
    pub(crate) apart_from_injections: Arc<BTreeSet<Sort>>,
    /// The symbol is declared `functional{}()` and nothing else gives it exactly one value at
    /// every argument (`definition::functional_attribute_alone`: no written one-value sentence,
    /// no constructed role, not `function{}()` beside `total{}()`), so that its one value is
    /// the reading `functional-axiom` of kk:t397-functional-attribute-alone and nothing else.
    /// Its attributes then state no one value ([`Self::exactly_one_value`] is false, so its
    /// applications owe definedness, the weaker statement, which holds in every reading), and
    /// the place that discharges an application's definedness asks the reading there
    /// (`definedness::apply_ceil_equation`, `open_point::rests_on_functional_axiom`): a
    /// default-mode run records it on the result that rests on it, a strict run stops there.
    /// Not a field of the declaration, but read from it alone (its attributes and the written
    /// sentences' stated facts): the load sets it where it builds the attributes
    /// (`definition::symbol_attributes`), so no reader sees a loaded symbol without it.
    pub(crate) functional_axiom_alone: bool,
    /// The symbol is declared `constructor{}()` beside `functional{}()` (the prelude's `kseq`
    /// and `dotk`): where no written sentence states its one value, its at most one value rests
    /// on kk:t400-ctor-functional's `one-value` and on kk:t397's `functional-axiom` both, and a
    /// step that uses it records both ([`Self::one_value_rests_on_constructor_reading`]). Read
    /// from the declaration and set where the attributes are built, as `functional_axiom_alone`
    /// is.
    pub(crate) functional_constructor: bool,
    /// The symbol is declared `function{}()` beside `total{}()`: its attributes state exactly
    /// one value at every argument (kk:t465-total-with-function), whatever else states it. It
    /// tells that fact apart from `functional{}()` and from a written one-value sentence, which
    /// give the same symbol type: a record of the one value contradicted names the facts that
    /// state it ([`Self::total_declared_with_function`]). Read from the declaration and set where
    /// the attributes are built, as `functional_axiom_alone` is.
    pub(crate) total_with_function: bool,
    /// The symbol carries `injective{}()` and heads the left side of no equation of the theory
    /// (`definition::equation_left_heads`). Read by
    /// [`Self::one_way_rests_on_injective_attribute`] (in the scope of kk:t493's row) and by
    /// [`Self::injectivity_stated_by_attribute`] (at any symbol). Not part of the declaration:
    /// it is read from the definition's axioms once every symbol is known, so it is false until
    /// then.
    pub(crate) injective_unequated: bool,
    /// The symbol is a constructor (declared `constructor{}()`, [`SymbolType::Constructor`])
    /// that heads the left side of an equation of the theory, by the test of
    /// `definition::equation_left_heads`. Read by [`Self::head_role`] through
    /// [`Self::constructor_equated`]. Read from the definition's axioms as
    /// `injective_unequated` is, false until then.
    pub(crate) constructor_equated: bool,
    /// The symbol is a constructor that a written sentence of the theory that is no claim
    /// equates with a variable of its sort, `X = c(...)`. Read by
    /// [`Self::equated_with_variable`]. Read from the definition's axioms as
    /// `injective_unequated` is, false until then.
    pub(crate) equated_with_variable: bool,
    /// The symbol is a constructor declared with `unit{}()`, whose unit law a convention adds.
    /// Read by [`Self::unit_law`]. Read from the definition's declarations once every symbol is
    /// known, false until then.
    pub(crate) unit_law: bool,
    /// kk:t400-ctor-functional's reader's test selects the symbol ([ruling.kore] (3),
    /// `definition::t400_scope`): it is declared by a symbol sentence, not a hooked-symbol
    /// sentence, with a result sort other than `SortK`, and carries none of `function{}()`,
    /// `sortInjection{}()`, `anywhere{}()`, `macro{}()`, `macro-rec{}()`, `alias{}()` and
    /// `alias-rec{}()`. Under `one-value`, the registry's default, each of its applications at
    /// arguments that each denote one element denotes exactly one element; under `at-least-one`
    /// at least one, a written one-value sentence of it then stating its at-least part alone
    /// ([ruling.kore] (1), (4)). So how many elements such an application denotes is the
    /// reading's, and a step whose right side writes one reaches all of them only under
    /// `one-value` (`Term::written_selected_count`), or, at a symbol also written
    /// `functional{}()` ([`Self::t400_functional`]), under kk:t397's `functional-axiom`. Not
    /// part of the declaration: it is read from the definition's sentences once every symbol is
    /// known, so it is false until then.
    pub(crate) t400_selected: bool,
    /// The symbol is [`Self::t400_selected`] and its symbol sentence writes `functional{}()`.
    /// Under kk:t397-functional-attribute-alone's `functional-axiom` the attribute states
    /// exactly one value at every argument, as though that sentence were written, so the count
    /// of its application is fixed whatever kk:t400 reads; under `stated-laws-only` it states
    /// nothing beyond the written laws, and the count is t400's again. Read with
    /// `t400_selected`, false until then.
    pub(crate) t400_functional: bool,
    /// The symbol, of no argument, is the unit `e` of a unit law the theory states at a symbol
    /// `c : S, S -> S` (kk:t100-ctor-unit [ruling.kore] (2): `c(K, e()) = K` and
    /// `c(e(), K) = K`, `k_rust_kore::kore::unit_law::unit_laws_in`) that kk:t400-ctor-functional's
    /// reader's test selects. Then `e()` denotes one element under both of t400's readings: it
    /// denotes at least one (reason (2)), and were `e1` and `e2` two of its elements, the left law
    /// at `K = e2` puts `c(e1, e2)` within `{e2}` and the right law at `K = e1` within `{e1}`,
    /// so `c(e1, e2)`, an application of a selected symbol at elements, would denote nothing,
    /// which reason (2) rules out. So the count of an application of it rests on no reading
    /// (`WrittenSelectedCount::of`). Read from the definition's sentences once every symbol is
    /// known, false until then.
    pub(crate) one_element_by_unit_law: bool,
    /// The symbol is the constructor of K's `Array` (kk:t764-array-sort; domains.md:166,
    /// `arr(List, Int, KItem)`), read from its declaration by `definition::attach_array_constructor`:
    /// `constructor{}()`, no hook, no sort variable, the result sort `SortArray{}`, the sort the
    /// entry rules by its whole name (its `[rules]`), and the argument sorts a `LIST.List` sort,
    /// an `INT.Int` sort and `SortKItem{}`. At two of its applications that are the entry's pair
    /// its no-confusion instance is held open (`term::array_pair`). Not part of the declaration:
    /// it is read from the sorts' hooks once every sort is known, so it is false until then.
    pub(crate) array_constructor: bool,
    /// The symbol heads the left side of an equation that carries the axiom attribute
    /// `anywhere{}()` (the test of `definition::equation_left_heads` on such an axiom), and
    /// every such equation it heads has no requires clause and its sides apply only symbols
    /// declared with no `function{}()` and with no algebraic or overload attribute (domain
    /// values allowed): the scope of kk:t818-kore-anywhere-apart's row
    /// `kore-anywhere-apart` (its (7); `definition::anywhere_equation_in_apart_scope`). Read by
    /// [`Self::anywhere_production`]. Read from the definition's axioms as
    /// `injective_unequated` is, false until then.
    pub(crate) anywhere_equated: bool,
    /// The source symbol writes the KORE `function` attribute, read as written:
    /// `value-production{}()` beside it or not (a8, 2026-12-03, which retired decision A once the
    /// frontend writes an anywhere base head's value by `functional{}()` and its functional
    /// axiom; docs/compatibility.md, "value-production"). Read by kk:t818-kore-anywhere-apart's
    /// scope ([`Self::anywhere_production`], [`Self::anywhere_roots_apart_from`] and the
    /// definition's root classes and equation scope). It differs from `declared_function`, which
    /// the role ([`Self::head_role`]) reads, exactly where the pair is written: the role reads a
    /// value production as no function (its applications are values, not stuck computations),
    /// the scope reads the written attribute. Not part of the declaration
    /// ([`SymbolDeclaration`]), so that a finding name's digest, which names the declaration's
    /// fields, is the same as before it: the internalizer sets it from the written attributes
    /// (`definition::symbol_attributes`), and every other builder from `declared_function`.
    pub(crate) written_function: bool,
    /// The class of root heads the definition's anywhere equations relate this symbol's terms
    /// to ([`AnywhereRoots`]). Read by [`Self::anywhere_roots_apart_from`]. Read from the
    /// definition's axioms as `anywhere_equated` is, [`AnywhereRoots::Unrelated`] until then.
    pub(crate) anywhere_roots: AnywhereRoots,
    /// Where [`Self::anywhere_roots`] is a bounded class, the source sorts `S'` at which an
    /// injection `inj{S', S}(x)` is apart from every term of the class under
    /// kk:t818-kore-anywhere-apart's `congruence-apart` (its (7), k-rust-a8's ruling of
    /// 2026-12-03, Q3): those at which kk:t401-inj-ctor-distinct's argument holds of every member
    /// of the class, the member's `anywhere{}()` set aside (`definition::anywhere_class_sources`).
    /// Empty for every other symbol, and until the definition's axioms are read.
    pub(crate) class_apart_from_injections: Arc<ClassApartness>,
}

/// Classification of the difference between two [`SymbolAttributes`] for agreement pruning.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum SymbolAttrPruneDiff {
    Identical,
    DefinednessClaimOnly,
    Other,
}

impl SymbolAttributes {
    /// Exhaustive comparison of two `SymbolAttributes` for agreement-pruning eligibility:
    /// - `Identical`: every attribute and load-time analysis field is equal.
    /// - `DefinednessClaimOnly`: `self` (baseline) and `other` (mutant) are both `Function`
    ///   symbols (`HeadRole::Function { .. }`) whose only attribute change is a **monotone
    ///   weakening** of definedness / one-value claims (`Total -> Partial`, `total_with_function:
    ///   true -> false`, `stated.one_value: true -> false`, `stated.one_value_instances` shrinking),
    ///   while `functional_axiom_alone` and every role, algebraic, hook, SMT, overload, apartness,
    ///   and unit-law field is equal. Strengthening is rejected because positive-only
    ///   `definedness_trusted` instrumentation does not record when baseline saw `Partial` / owed
    ///   definedness. `Plain` and `EquationHead` symbols are rejected because their one-value /
    ///   rigidity readers do not emit `definedness_trusted`.
    /// - `Other`: some non-definedness field differs, or a definedness claim was strengthened or
    ///   changed on a non-function symbol (fail closed).
    pub(crate) fn diff_for_prune(&self, other: &Self) -> SymbolAttrPruneDiff {
        if self == other {
            return SymbolAttrPruneDiff::Identical;
        }
        let Self {
            symbol_type: st_a,
            declared_constructor: dc_a,
            anywhere: any_a,
            declared_function: df_a,
            binder: b_a,
            injective: inj_a,
            algebraic: alg_a,
            macro_or_alias: moa_a,
            has_evaluators: he_a,
            smt: smt_a,
            hook: hook_a,
            collection: col_a,
            result_collection: rcol_a,
            stated: stated_a,
            parted_constant_keywords: pck_a,
            cell_collection_instance: cci_a,
            overload_family: of_a,
            overload_family_id: ofi_a,
            overload_family_clean: ofc_a,
            overload_family_clean_rests: ofcr_a,
            overload_steps: os_a,
            apart_from_injections: afi_a,
            functional_axiom_alone: faa_a,
            functional_constructor: fc_a,
            total_with_function: twf_a,
            injective_unequated: iu_a,
            constructor_equated: ce_a,
            equated_with_variable: ewv_a,
            unit_law: ul_a,
            t400_selected: t400s_a,
            t400_functional: t400f_a,
            one_element_by_unit_law: oebul_a,
            array_constructor: ac_a,
            anywhere_equated: ae_a,
            written_function: wf_a,
            anywhere_roots: ar_a,
            class_apart_from_injections: cafi_a,
        } = self;
        let Self {
            symbol_type: st_b,
            declared_constructor: dc_b,
            anywhere: any_b,
            declared_function: df_b,
            binder: b_b,
            injective: inj_b,
            algebraic: alg_b,
            macro_or_alias: moa_b,
            has_evaluators: he_b,
            smt: smt_b,
            hook: hook_b,
            collection: col_b,
            result_collection: rcol_b,
            stated: stated_b,
            parted_constant_keywords: pck_b,
            cell_collection_instance: cci_b,
            overload_family: of_b,
            overload_family_id: ofi_b,
            overload_family_clean: ofc_b,
            overload_family_clean_rests: ofcr_b,
            overload_steps: os_b,
            apart_from_injections: afi_b,
            functional_axiom_alone: faa_b,
            functional_constructor: fc_b,
            total_with_function: twf_b,
            injective_unequated: iu_b,
            constructor_equated: ce_b,
            equated_with_variable: ewv_b,
            unit_law: ul_b,
            t400_selected: t400s_b,
            t400_functional: t400f_b,
            one_element_by_unit_law: oebul_b,
            array_constructor: ac_b,
            anywhere_equated: ae_b,
            written_function: wf_b,
            anywhere_roots: ar_b,
            class_apart_from_injections: cafi_b,
        } = other;
        if !matches!(self.head_role(), HeadRole::Function { .. })
            || self.head_role() != other.head_role()
        {
            return SymbolAttrPruneDiff::Other;
        }
        let symbol_type_ok = st_a == st_b
            || matches!(
                (st_a, st_b),
                (
                    SymbolType::Function(FunctionType::Total),
                    SymbolType::Function(FunctionType::Partial)
                )
            );
        // Destructured without `..`, as the attributes are, so that a new stated fact fails to
        // compile here until it is classified.
        let StatedSymbolFacts {
            one_value: ov_a,
            one_value_instances: ovi_a,
            one_way: ow_a,
            apart_from: af_a,
        } = stated_a;
        let StatedSymbolFacts {
            one_value: ov_b,
            one_value_instances: ovi_b,
            one_way: ow_b,
            apart_from: af_b,
        } = stated_b;
        let stated_ok =
            ow_a == ow_b && af_a == af_b && (*ov_a || !*ov_b) && ovi_b.is_subset(ovi_a);
        let total_with_function_ok = *twf_a || !*twf_b;
        if symbol_type_ok
            && stated_ok
            && faa_a == faa_b
            && total_with_function_ok
            && dc_a == dc_b
            && any_a == any_b
            && df_a == df_b
            && b_a == b_b
            && inj_a == inj_b
            && alg_a == alg_b
            && moa_a == moa_b
            && he_a == he_b
            && smt_a == smt_b
            && hook_a == hook_b
            && col_a == col_b
            && rcol_a == rcol_b
            && pck_a == pck_b
            && cci_a == cci_b
            && of_a == of_b
            && ofi_a == ofi_b
            && ofc_a == ofc_b
            && ofcr_a == ofcr_b
            && os_a == os_b
            && afi_a == afi_b
            && fc_a == fc_b
            && iu_a == iu_b
            && ce_a == ce_b
            && ewv_a == ewv_b
            && ul_a == ul_b
            && t400s_a == t400s_b
            && t400f_a == t400f_b
            && oebul_a == oebul_b
            && ac_a == ac_b
            && ae_a == ae_b
            && wf_a == wf_b
            && ar_a == ar_b
            && cafi_a == cafi_b
        {
            SymbolAttrPruneDiff::DefinednessClaimOnly
        } else {
            SymbolAttrPruneDiff::Other
        }
    }
}

/// An overload family of the definition ([`SymbolAttributes::overload_family_id`]).
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct OverloadFamilyKey {
    /// The family's index, unique among the definition's families
    /// (`definition::OverloadGraph::family_index`).
    pub(crate) index: u32,
}

/// Which of the overload steps a production of an overload family is a member of the text
/// writes ([`SymbolAttributes::overload_steps`]). A step is one overload pair, a greater
/// production over a lesser, and it is written where the pair's axiom writes the overload
/// equation (`definition::written_overload_equation`): then it is a sentence of the text,
/// whatever the family's shape, and a lift through it reads nothing of K's text. Where only the
/// `symbol-overload` attribute names the pair, the step is kk:t197-overload-ctor's reading of
/// K's text, and so is the restriction under which kk:t407-overload-uncovered's readings speak
/// of the greater production's terms (k-rust-a8's rulings Q35, Q43c of 2026-12-04).
///
/// A decomposition of two applications of the production crosses the steps it is the greater
/// of alone: only those restrict its own terms. A separation of its terms from another root's
/// crosses every step of its family: its class is every term an overload equation equates with
/// one of its terms, which reaches, through each greater production's other lessers and each
/// lesser's own steps, every production connected to it, so every step of the connected
/// relation, chains included (k-rust-a8's ruling Q48 (a) of 2026-12-04). Only a decomposition
/// through written steps asks nothing: a written step is an equation, which states no
/// apartness, so a separation asks `overload-equal`'s distinctness however many of the steps it
/// crosses are written (k-rust-a8's ruling Q57 of 2026-12-04).
#[derive(Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) enum OverloadStepsWritten {
    /// Every step of the production's family is written; so for every symbol outside the
    /// overload relation.
    #[default]
    All,
    /// Every step the production is the greater of is written, and some step of its family is
    /// not: its own terms are restricted by written sentences alone, but its class reaches terms
    /// some step relates through K's text only.
    AsGreater,
    /// Some step the production is the greater of is not written: its terms at the arguments
    /// that step covers are the lesser's by K's text alone.
    NotAsGreater,
}

/// The source sorts at which an injection is apart from every term of a bounded class of
/// anywhere side roots under kk:t818-kore-anywhere-apart's `congruence-apart` (its (7),
/// k-rust-a8's ruling Q3 of 2026-12-03; [`SymbolAttributes::class_apart_from_injections`]),
/// and what the members' values rest on.
#[derive(Clone, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct ClassApartness {
    /// The sources at which kk:t401-inj-ctor-distinct's argument holds of every member, the
    /// member's `anywhere{}()` set aside.
    pub(crate) sources: BTreeSet<Sort>,
    /// t401's reason (2) asks that a member's term at arguments that have values have one. The
    /// readings that give some member that value where no written sentence states it
    /// ([`ValueReadings`]); the apartness rests on them beside `congruence-apart`.
    pub(crate) readings: ValueReadings,
}

/// The readings a value of an anywhere class member rests on where no written sentence states
/// it (no functional axiom, kk:t818 (4); no constructor; no total function), for t401's reason
/// (2) in [`ClassApartness`] (k-rust-a8's rulings of 2026-12-03, Q3 and Q2).
#[derive(Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct ValueReadings {
    /// A `value-production` head: kk:t491-anywhere-production-value's `is-value` gives the value.
    pub(crate) production_value: bool,
    /// A head whose one value rests on `functional{}()` alone
    /// ([`SymbolAttributes::one_value_rests_on_functional_axiom`]):
    /// kk:t397-functional-attribute-alone's `functional-axiom` gives the value.
    pub(crate) functional_axiom: bool,
    /// Two overloaded applications compared apart one level or more below the roots
    /// (`head::ArgumentRoots::Overloaded`): kk:t407-overload-uncovered's `overload-equal`, under
    /// which the overload equations are bounded steps (k-rust-a8's ruling Q29 of 2026-12-04).
    /// Never set on a class ([`ClassApartness`]), only by a comparison of forms.
    pub(crate) overload_equal: bool,
}

impl ValueReadings {
    /// No reading: every member's value is stated by a written sentence.
    #[must_use]
    pub(crate) fn is_empty(self) -> bool {
        !self.production_value && !self.functional_axiom && !self.overload_equal
    }

    /// The readings either rests on.
    #[must_use]
    pub(crate) fn union(self, other: Self) -> Self {
        Self {
            production_value: self.production_value || other.production_value,
            functional_axiom: self.functional_axiom || other.functional_axiom,
            overload_equal: self.overload_equal || other.overload_equal,
        }
    }
}

/// Where a symbol stands among the roots of the sides of the definition's equations that carry
/// the axiom attribute `anywhere{}()` (k-rust-a8's ruling of 2026-12-02 on
/// kk:t818-kore-anywhere-apart (7), scope by root-head closures). Each such equation relates a
/// term whose root is its left side's head to one whose root is its right side's root, and a
/// congruence keeps the root of a term whatever it relates below that root; so the terms those
/// equations relate to a term rooted at `h` are rooted in the class of `h` under the
/// equivalence the equations' pairs of side roots generate. The equivalence, not the roots
/// reachable from `h` in the written direction alone: equality is symmetric, so a term rooted
/// at `g` that one equation relates to an `h` term and another to a `c` term relates the two.
/// A side whose root is no symbol (a variable, a domain value), an injection, or a symbol whose
/// terms its own axioms relate to terms of other roots (a function, a symbol named by an
/// overload attribute, one with `unit{}()` or `idem{}()`, a macro or alias, one heading an
/// equation without `anywhere{}()` other than its own `assoc{}()` or `comm{}()` law) leaves the
/// class without bound: its terms may be any term, a term of every other root among them, so
/// its equation relates every root to its other side's, and then no class is bounded (the
/// collapse `p(X, Y) = X` relates `c` to `p(c, Y)`; beside `p(X, Y) = Y`, any two terms).
/// `assoc{}()` and `comm{}()` relate terms of one root to terms of that root, so a root
/// carrying them keeps its head; and what a symbol below a side's root is, an algebraic one
/// among them, bears on no root head (a8 2026-12-02 Q2). An equation's requires clause only narrows the instances it relates, so its side roots
/// join the class whatever the clause says: the class over-approximates the roots reachable,
/// which keeps an apartness drawn from it sound (a8 2026-12-02 Q2).
#[derive(Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) enum AnywhereRoots {
    /// The root of no side of an anywhere equation: its terms' class is its own root alone where
    /// every side bounds its class, and holds every root where one does not (then no symbol is
    /// [`Self::Class`]).
    #[default]
    Unrelated,
    /// A side's root in the class `class`, every side of every anywhere equation bounding its
    /// class. `head`: the symbol heads the left side of one of them.
    Class { class: u32, head: bool },
    /// A side's root where some side of some anywhere equation leaves its class without bound:
    /// that side may be any term, so its equation relates every root to its other side's, and
    /// no class is bounded.
    Unbounded,
}

/// Every field of [`SymbolAttributes`] but `cell_collection_instance` (which no declaration
/// states: it is read from another sort's cell collection), all visible inside the crate: the
/// one way to build
/// attributes from a declaration with each field named (the internalizer,
/// `definition::symbol_attributes`), and the declaration read back as written
/// (`SymbolAttributes::declaration`, for tests and for a finding name's digest, which names
/// every field without `..` too).
///
/// The conversion into [`SymbolAttributes`] and `SymbolAttributes::declaration` name every field
/// of both structs without `..`, so a new field of [`SymbolAttributes`] does not compile until it
/// is added here, or named in both as one no declaration states.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct SymbolDeclaration {
    pub(crate) symbol_type: SymbolType,
    pub(crate) declared_constructor: bool,
    pub(crate) anywhere: bool,
    pub(crate) declared_function: bool,
    pub(crate) binder: bool,
    pub(crate) injective: bool,
    pub(crate) algebraic: AlgebraicAxioms,
    pub(crate) macro_or_alias: bool,
    pub(crate) has_evaluators: bool,
    pub(crate) smt: Option<SmtType>,
    pub(crate) hook: Option<Name>,
    pub(crate) collection: Option<CollectionMetadata>,
    pub(crate) result_collection: Option<CollectionMetadata>,
    pub(crate) stated: StatedSymbolFacts,
    pub(crate) parted_constant_keywords: Option<Arc<[Name]>>,
}

impl From<SymbolDeclaration> for SymbolAttributes {
    fn from(declaration: SymbolDeclaration) -> Self {
        let SymbolDeclaration {
            symbol_type,
            declared_constructor,
            anywhere,
            declared_function,
            binder,
            injective,
            algebraic,
            macro_or_alias,
            has_evaluators,
            smt,
            hook,
            collection,
            result_collection,
            stated,
            parted_constant_keywords,
        } = declaration;
        Self {
            symbol_type,
            declared_constructor,
            anywhere,
            declared_function,
            binder,
            injective,
            algebraic,
            macro_or_alias,
            has_evaluators,
            smt,
            hook,
            collection,
            result_collection,
            stated,
            parted_constant_keywords,
            cell_collection_instance: false,
            overload_family: None,
            overload_family_id: None,
            overload_family_clean: false,
            overload_family_clean_rests: WrittenSelectedCount::default(),
            overload_steps: OverloadStepsWritten::All,
            apart_from_injections: Arc::default(),
            functional_axiom_alone: false,
            functional_constructor: false,
            total_with_function: false,
            injective_unequated: false,
            constructor_equated: false,
            equated_with_variable: false,
            unit_law: false,
            t400_selected: false,
            t400_functional: false,
            one_element_by_unit_law: false,
            array_constructor: false,
            anywhere_equated: false,
            written_function: declared_function,
            anywhere_roots: AnywhereRoots::Unrelated,
            class_apart_from_injections: Arc::default(),
        }
    }
}

impl SymbolAttributes {
    /// The instance-sort check applies to symbols declared with the KORE `constructor`
    /// attribute, including declarations that also carry `sortInjection`.
    pub(crate) fn declares_constructor(&self) -> bool {
        self.declared_constructor
    }

    pub fn constructor() -> Self {
        Self {
            symbol_type: SymbolType::Constructor,
            declared_constructor: true,
            anywhere: false,
            declared_function: false,
            binder: false,
            injective: false,
            algebraic: AlgebraicAxioms::default(),
            macro_or_alias: false,
            has_evaluators: true,
            smt: None,
            hook: None,
            collection: None,
            result_collection: None,
            stated: StatedSymbolFacts::default(),
            parted_constant_keywords: None,
            cell_collection_instance: false,
            overload_family: None,
            overload_family_id: None,
            overload_family_clean: false,
            overload_family_clean_rests: WrittenSelectedCount::default(),
            overload_steps: OverloadStepsWritten::All,
            apart_from_injections: Arc::default(),
            functional_axiom_alone: false,
            functional_constructor: false,
            total_with_function: false,
            injective_unequated: false,
            constructor_equated: false,
            equated_with_variable: false,
            unit_law: false,
            t400_selected: false,
            t400_functional: false,
            one_element_by_unit_law: false,
            array_constructor: false,
            anywhere_equated: false,
            written_function: false,
            anywhere_roots: AnywhereRoots::Unrelated,
            class_apart_from_injections: Arc::default(),
        }
    }

    /// The facts the definition's written sentences state of this symbol.
    #[must_use]
    pub fn stated_facts(&self) -> &StatedSymbolFacts {
        &self.stated
    }

    /// The `symbol'Kywd'` strings of a symbol whose name and keyword make it different `BYTES`
    /// constants (the field `parted_constant_keywords`), `None` where the two marks agree.
    #[must_use]
    pub(crate) fn parted_constant_keywords(&self) -> Option<&[Name]> {
        self.parted_constant_keywords.as_deref()
    }

    /// kk:t401-inj-ctor-distinct's convention holds of this symbol at the source sort `source`
    /// (the field `apart_from_injections`): no element is both an application of the symbol
    /// and `inj{source, S}(y)` for its result sort `S`.
    #[must_use]
    pub fn apart_from_injection(&self, source: &Sort) -> bool {
        self.apart_from_injections.contains(source)
    }

    /// The source sorts at which kk:t401-inj-ctor-distinct's convention holds of this symbol
    /// ([`Self::apart_from_injection`]), in order.
    #[must_use]
    pub fn injection_sources_apart(&self) -> &BTreeSet<Sort> {
        &self.apart_from_injections
    }

    /// kk:t400-ctor-functional's reader's test selects this symbol (the field
    /// `t400_selected`, [ruling.kore] (3), read from the written text alone). Under each of that
    /// entry's readings its application at elements denotes at least one element: `one-value`
    /// states `\exists Val. Val = c(K0, ..)` and `at-least-one` `\ceil(c(K0, ..))` at every
    /// argument ([ruling.kore] (4); the at-least part is [ruling] (2)'s, which both share).
    #[must_use]
    pub fn value_count_reader_selects(&self) -> bool {
        self.t400_selected
    }

    /// These attributes with the symbol's type set to `symbol_type`: for builders and tests.
    pub fn set_symbol_type(&mut self, symbol_type: SymbolType) {
        self.symbol_type = symbol_type;
    }

    /// Every application has exactly one value wherever its arguments do. A constructor's
    /// (kk:t400-ctor-functional: its application has a value in both readings, and its one
    /// value is the reading `one-value` where no written sentence states it, which a step that
    /// uses it asks through [`Self::has_one_value`]; this form serves definedness and
    /// classification, which hold in both readings) and a total function's (`function{}()` beside `total{}()`, or `functional{}()`
    /// beside a written one-value sentence) are attribute readings; a plain symbol's is a
    /// written sentence, form F1, and nothing else. A written F1 sentence states it of every
    /// symbol, whatever its attributes, a partial function's included: the sentence
    /// `∃V. V = f(X̄)` is in the theory and says that `f` has exactly one value at every argument
    /// (introduction-to-matching-logic.tex:960-964; kk:t397 reason (2); kk:t296), at every
    /// instance of a sort-parametric `f` where the sentence is written at the axiom's own sort
    /// variables ([`StatedSymbolFacts::one_value`]). Not a symbol whose one value rests on
    /// `functional{}()` alone ([`Self::one_value_rests_on_functional_axiom`]): that one value is
    /// a reading of kk:t397-functional-attribute-alone, asked where a step uses it.
    #[must_use]
    pub fn exactly_one_value(&self) -> bool {
        self.exactly_one_value_stated(self.stated.one_value)
    }

    /// [`Self::exactly_one_value`] of the symbol's instance at `sort_arguments`, the sort
    /// arguments of an application in hand: a written F1 sentence counts where it is written at
    /// every instance or at an instance that gives this one
    /// ([`StatedSymbolFacts::one_value_at`]; kk:t454 (3)). Every site that holds an application
    /// asks this form; the form without an instance answers for every instance at once.
    #[must_use]
    pub fn exactly_one_value_at(&self, sort_arguments: &[Sort]) -> bool {
        self.exactly_one_value_stated(self.stated.one_value_at(sort_arguments))
    }

    /// [`Self::exactly_one_value`] where a written F1 sentence states one value exactly when
    /// `stated` holds.
    fn exactly_one_value_stated(&self, stated: bool) -> bool {
        match self.symbol_type {
            SymbolType::Constructor => true,
            SymbolType::Function(FunctionType::Total) => stated || !self.functional_axiom_alone,
            SymbolType::Function(FunctionType::Partial) | SymbolType::Plain => stated,
        }
    }

    /// The symbol's one value at every argument is the reading `functional-axiom` of
    /// kk:t397-functional-attribute-alone and nothing else (the field `functional_axiom_alone`):
    /// a step that uses it asks the reading (`open_point::rests_on_functional_axiom`).
    #[must_use]
    pub fn one_value_rests_on_functional_axiom(&self) -> bool {
        self.functional_axiom_alone
    }

    /// [`Self::one_value_rests_on_functional_axiom`] at the symbol's instance `sort_arguments`:
    /// not at an instance where a written F1 sentence states the one value
    /// ([`StatedSymbolFacts::one_value_at`]).
    #[must_use]
    pub(crate) fn one_value_rests_on_functional_axiom_at(&self, sort_arguments: &[Sort]) -> bool {
        self.functional_axiom_alone && !self.stated.one_value_at(sort_arguments)
    }

    /// The symbol is declared `function{}()` beside `total{}()` (the field
    /// `total_with_function`): its attributes state exactly one value at every argument
    /// (kk:t465-total-with-function). It asks nothing; it names which fact states the one value,
    /// not whether a step may conclude it ([`Self::has_one_value`]).
    #[must_use]
    pub fn total_declared_with_function(&self) -> bool {
        self.total_with_function
    }

    /// Every instance of the symbol has exactly one value, and at most one, wherever its
    /// arguments do, with no reading asked and without any F1 sentence written at less than
    /// every instance ([`StatedSymbolFacts::one_value_instances`]): by its class (a sort
    /// injection, which embeds each element of its source sort as one element; a
    /// `function{}()` beside `total{}()`), or by an F1 written at every instance. Then such an
    /// instance F1 changes no answer of the readers that take an instance
    /// ([`Self::exactly_one_value_at`], [`Self::has_one_value_at`] at either count,
    /// [`Self::one_value_rests_on_functional_axiom_at`]): it states nothing the symbol does not
    /// have without it. Not a declared constructor whose at most one value rests on
    /// kk:t400-ctor-functional's reading, nor a symbol whose one value rests on `functional{}()`
    /// alone, nor a partial function or a plain symbol: at an instance an F1 is written at, that
    /// F1 gives the one value with no reading asked.
    #[must_use]
    pub(crate) fn one_value_without_instance_sentences(&self) -> bool {
        self.exactly_one_value()
            && self.at_most_one_value()
            && !self.one_value_rests_on_constructor_reading()
            && !self.functional_axiom_alone
    }

    /// The symbol is a declared constructor whose at most one value at every argument nothing
    /// but kk:t400-ctor-functional's reading states: no written sentence states it (form F1),
    /// or one does and the row's reader's test selects the symbol ([`Self::t400_selected`]).
    /// The row gives its application a value in both readings, and at most one only under the
    /// default `one-value` (under `at-least-one` a constructor term may denote several
    /// elements). At a selected symbol a written F1 sentence states its at-least part alone
    /// under `at-least-one` ([ruling.kore] (1), (4)), so its at most one value is the row's
    /// point whether the sentence is written or not (ruling a8 (ii)). In a kompiled text every
    /// constructor but the prelude's `kseq` and `dotk` has its F1 sentence written, and every
    /// one of a sort other than `SortK` is selected. A step that uses that at most one value
    /// asks the reading where it does ([`Self::has_one_value`] with [`OneValue::AtMost`],
    /// [`Self::constructor_one_value_answer`]). Which reading is the one choice of
    /// [`Self::value_count_reading`] (ruling a8, which entry governs): t400's `one-value` where
    /// a written F1 sentence speaks of a selected constructor or where `functional{}()` is not
    /// written, kk:t397's `functional-axiom` alone where the constructor is written
    /// `functional{}()` and no sentence speaks of it. Definedness is not
    /// asked here: both readings give the value ([`Self::exactly_one_value`]).
    #[must_use]
    pub(crate) fn one_value_rests_on_constructor_reading(&self) -> bool {
        self.constructor_count_reading().is_some()
    }

    /// The written facts of this symbol that decide which entry governs its application's
    /// count (`open_point::value_count_reading`).
    #[must_use]
    pub(crate) fn written_count_facts(&self) -> crate::open_point::WrittenCountFacts {
        crate::open_point::WrittenCountFacts {
            selected: self.t400_selected,
            constructor: self.symbol_type == SymbolType::Constructor && self.declared_constructor,
            one_value_written: self.stated.one_value,
            functional_written: self.functional_constructor || self.t400_functional,
        }
    }

    /// The reading a decision that uses this symbol's at most one value records, chosen from
    /// its written facts (`open_point::value_count_reading`); `None` where it rests on none.
    #[must_use]
    pub(crate) fn value_count_reading(&self) -> Option<crate::open_point::ValueCountReading> {
        crate::open_point::value_count_reading(self.written_count_facts())
    }

    /// [`Self::value_count_reading`] at a declared constructor, the symbols whose at most one
    /// value [`Self::has_one_value`] and the decisions by term identity ask
    /// ([`Self::one_value_rests_on_constructor_reading`]); `None` elsewhere. A symbol the reader's
    /// test selects without `constructor{}()` is asked by the rewrite step alone
    /// (`Term::written_selected_count`).
    #[must_use]
    fn constructor_count_reading(&self) -> Option<crate::open_point::ValueCountReading> {
        (self.symbol_type == SymbolType::Constructor && self.declared_constructor)
            .then(|| self.value_count_reading())
            .flatten()
    }

    /// Asks the reading [`Self::value_count_reading`] chooses where a step uses this
    /// constructor's at most one value ([`Self::one_value_rests_on_constructor_reading`]): a
    /// default-mode run takes it and records it, a strict run stops at its point, and work that
    /// must hold in every reading answers no. Elsewhere it answers yes, asking nothing.
    #[must_use]
    pub(crate) fn constructor_one_value_read(&self) -> bool {
        self.constructor_one_value_answer() == crate::open_point::Answer::Read
    }

    /// [`Self::constructor_one_value_read`]'s answer itself
    /// ([`crate::open_point::Answer::Read`] where nothing is
    /// asked), for a caller that reports a stop apart from a withheld decision.
    #[must_use]
    pub(crate) fn constructor_one_value_answer(&self) -> crate::open_point::Answer {
        let pair = self.value_count_ask().1;
        self.constructor_count_reading()
            .map_or(crate::open_point::Answer::Read, |reading| {
                crate::open_point::constructor_one_value_answer(reading, pair)
            })
    }

    /// The points a stop at [`Self::constructor_one_value_answer`] names: the chosen reading's,
    /// or at a pair the set the run's named readings leave open
    /// (`open_point::value_count_stop_point`); kk:t400's where none is chosen.
    #[must_use]
    pub(crate) fn constructor_count_point(&self) -> crate::open_point::OpenPoints {
        let pair = self.value_count_ask().1;
        self.constructor_count_reading().map_or(
            crate::open_point::OpenPoint::CONSTRUCTOR_TERM_VALUE_COUNT.into(),
            |reading| crate::open_point::value_count_stop_point(reading, pair),
        )
    }

    /// How a decision that uses this symbol's at most one value asks it: the reading
    /// [`Self::value_count_reading`] chooses, and whether it rests on the pair of t400's
    /// `one-value` and t397's `functional-axiom` instead (`open_point::value_count_pair`). Two
    /// symbols ask alike only where both agree.
    #[must_use]
    pub(crate) fn value_count_ask(&self) -> (Option<crate::open_point::ValueCountReading>, bool) {
        let facts = self.written_count_facts();
        (
            crate::open_point::value_count_reading(facts),
            crate::open_point::value_count_pair(facts),
        )
    }

    /// The symbol carries `injective{}()` where the registry row `injective-attribute-meaning`
    /// (kk:t493-injective-attribute-alone) reaches it: at a symbol written without
    /// `function{}()`, or written with `anywhere{}()` (the constructor-like and anywhere symbols;
    /// ruling a8, 2026-11-28). The key is the attributes as written, never where an attribute
    /// came from, so `functional{}()`, a macro or an alias does not count as `function{}()`
    /// here. There the row's default `injectivity-unless-equated` states the symbol's no
    /// confusion with itself, unless a sentence of the theory equates its terms
    /// ([`Self::one_way_rests_on_injective_attribute`]); it states no value count. At a symbol
    /// written with `function{}()` and without `anywhere{}()` the row does not reach the
    /// attribute: what it states there is that symbol's own catalogue entry's, krust reads
    /// nothing from it there, and nothing of this row is recorded for it.
    #[must_use]
    pub(crate) fn injective_in_attribute_row_scope(&self) -> bool {
        self.injective && (!self.declared_function || self.anywhere)
    }

    /// The symbol is declared `injective{}()`, whatever else it carries.
    #[must_use]
    pub(crate) fn declares_injective(&self) -> bool {
        self.injective
    }

    /// The default of the row that reaches the symbol's `injective{}()` states its no confusion
    /// with itself: kk:t493's `injectivity-unless-equated` in that row's scope, kk:t801's
    /// `injectivity-unless-equated` at a function written without `anywhere{}()` (registry row
    /// `injective-function-symbol-meaning`), both where no equation of the theory has the
    /// symbol's application as its left side. The row's other readings state no injectivity
    /// there, so a reader that takes no reading draws nothing from it in either direction: the
    /// confluence check's model reads such a symbol only by an interpretation valid whether or
    /// not it is injective (`confluence::symbols::Collapse::Undecided`). No step decomposes by
    /// it but where [`Self::one_way_rests_on_injective_attribute`] holds, so it asks no reading.
    #[must_use]
    pub(crate) fn injectivity_stated_by_attribute(&self) -> bool {
        self.injective && self.injective_unequated
    }

    /// Applications of the symbol are equal only at equal arguments by the registry row
    /// `injective-attribute-meaning`'s default `injectivity-unless-equated`
    /// (kk:t493-injective-attribute-alone) and by nothing else krust reads: the symbol carries
    /// `injective{}()` in the row's scope ([`Self::injective_in_attribute_row_scope`]) and the
    /// theory equates none of its terms, so the attribute states the no confusion of the symbol
    /// with itself, `f(x̄) ∧ f(ȳ) → f(x̄ ∧ ȳ)` (introduction-to-matching-logic.tex:1017-1027).
    /// Two applications at arguments of which some pair shares no element then share none, and
    /// where one of them denotes an element, `f(s̄) = f(t̄)` is `s̄ = t̄`. A step that concludes
    /// so asks the reading (`open_point::rests_on_injectivity_unless_equated`): a default-mode
    /// run records it, a strict run stops there, and work that must hold in every reading
    /// withholds.
    ///
    /// krust's test of "the theory equates none of its terms" is syntactic, and the row's own
    /// (ruling a8, 2026-11-29): no `\equals`, at any depth of any axiom that is no claim, has an
    /// application of the symbol as its left side (`definition::equation_left_heads`). Every
    /// equation counts, whatever its attribute: a function or anywhere rule's, an overload
    /// axiom's (`greater(inj(x̄)) = inj(lesser(x̄))` narrows `greater`), a simplification's, an
    /// algebraic law's. So t330's `plusExp(inj(I1), inj(I2)) = inj(I1 +Int I2)` and t491's
    /// `idx(E, .Exps) = E` narrow their symbols, as does an equation that identifies no two
    /// arguments. Counting simplifications is conservative where they are read as claims that
    /// equate nothing: a narrowed symbol is one krust reads nothing from. A written functional
    /// sentence `∃V. V = f(x̄)` has `f` on its right side and narrows nothing. Left out too,
    /// conservatively, so that only the written axioms' test decides: a symbol that a
    /// convention keyed on its attributes gives further laws (algebraic axioms, a hook, a
    /// collection), an overloaded production, a macro or alias; and those whose one way already
    /// rests on something else, a free constructor (kk:t396) and a symbol a written sentence
    /// states one way ([`StatedSymbolFacts::one_way`]).
    #[must_use]
    pub(crate) fn one_way_rests_on_injective_attribute(&self) -> bool {
        self.injective_unequated
            && self.injective_in_attribute_row_scope()
            && self.algebraic.is_empty()
            && self.hook.is_none()
            && self.collection.is_none()
            && self.overload_family.is_none()
            && !self.macro_or_alias
            && !self.stated.one_way()
            && self.head_role() != HeadRole::FreeConstructor
    }

    /// An application may denote no element where its arguments are defined, so its
    /// definedness is an obligation: the negation of [`Self::exactly_one_value`].
    #[must_use]
    pub fn owes_definedness(&self) -> bool {
        !self.exactly_one_value()
    }

    /// [`Self::owes_definedness`] of the symbol's instance at `sort_arguments`: the negation of
    /// [`Self::exactly_one_value_at`].
    #[must_use]
    pub fn owes_definedness_at(&self, sort_arguments: &[Sort]) -> bool {
        !self.exactly_one_value_at(sort_arguments)
    }

    /// Every application has at most one value. For a constructor or a function this is the
    /// convention of a `function{}()` symbol (kk:t244-eq-many-valued-no-functional), built in
    /// for every constructed or computed symbol; a plain symbol carries no `function{}()` to key
    /// it on, so it has at most one value only where a sentence states exactly one (F1). Not a
    /// symbol written `functional{}()` without `function{}()` whose one value rests on that
    /// attribute alone: its at most one value is the same reading of kk:t397 as its one value
    /// ([`Self::one_value_rests_on_functional_axiom`]), asked where a step uses it.
    #[must_use]
    pub fn at_most_one_value(&self) -> bool {
        match self.symbol_type {
            SymbolType::Constructor => true,
            SymbolType::Function(_) => !self.at_most_one_value_rests_on_functional_axiom(),
            SymbolType::Plain => self.stated.one_value,
        }
    }

    /// The symbol's at most one value at every argument is kk:t397's reading `functional-axiom`
    /// and nothing else: its one value rests on `functional{}()` alone, and no `function{}()`
    /// gives it at most one value by that attribute's convention.
    fn at_most_one_value_rests_on_functional_axiom(&self) -> bool {
        self.functional_axiom_alone && !self.declared_function
    }

    /// Whether a step may conclude that every application of the symbol has `count` values
    /// wherever its arguments do: the one accessor every step that concludes something from a
    /// symbol's value count asks (data heads and data terms, the critical-pair check,
    /// coverage, matching and unification, simplification, rewriting, SMT encoding).
    ///
    /// Where the attributes state the count ([`Self::exactly_one_value`],
    /// [`Self::at_most_one_value`]) it holds and nothing is recorded. Where it rests on
    /// `functional{}()` alone (kk:t397-functional-attribute-alone,
    /// [`Self::one_value_rests_on_functional_axiom`]; for at most one value, at a symbol written
    /// without `function{}()`), the reading `functional-axiom` is asked where the step uses it
    /// (`open_point::rests_on_functional_axiom`): a default-mode run takes it and records it on
    /// the result that rests on it, a strict run stops there (`open(functional-attribute-meaning)`),
    /// and work that must hold in every reading withholds, answering as if the count were
    /// unknown. Elsewhere it does not hold.
    ///
    /// The attribute forms ([`Self::exactly_one_value`], [`Self::owes_definedness`],
    /// [`Self::is_total_function`], ...) answer as the attributes state, asking nothing: they
    /// serve classification that concludes nothing, and attributes stored with a term or a rule
    /// (`ceil_free`, a rule's undefined symbols), whose obligation is discharged later by a step
    /// that asks here.
    ///
    /// At a constructor whose one value no written sentence states, exactly one value is asked
    /// nothing: its callers conclude definedness, which kk:t400-ctor-functional gives in both
    /// readings. At most one value rests on that row's `one-value` and is asked
    /// ([`Self::constructor_one_value_read`]).
    #[must_use]
    pub fn has_one_value(&self, count: OneValue) -> bool {
        if count == OneValue::AtMost && self.one_value_rests_on_constructor_reading() {
            return self.constructor_one_value_read();
        }
        let (stated, rests) = match count {
            OneValue::Exactly => (self.exactly_one_value(), self.functional_axiom_alone),
            OneValue::AtMost => (
                self.at_most_one_value(),
                self.at_most_one_value_rests_on_functional_axiom(),
            ),
        };
        stated || (rests && crate::open_point::rests_on_functional_axiom())
    }

    /// [`Self::has_one_value`] of the symbol's instance at `sort_arguments`, the sort arguments
    /// of an application in hand: a written F1 sentence that states exactly one value at this
    /// instance ([`StatedSymbolFacts::one_value_at`]; kk:t454 (3)) gives both counts and asks
    /// nothing; elsewhere the instance is asked as every instance is. Not the at most one value
    /// of a constructor kk:t400-ctor-functional's reader's test selects
    /// ([`Self::t400_selected`]): there a written F1 sentence states its at-least part alone
    /// under `at-least-one` ([ruling.kore] (1), (4); ruling a8 (ii)), so the instance's sentence
    /// gives no at most one value and the row's reading is asked as at every instance.
    #[must_use]
    pub fn has_one_value_at(&self, count: OneValue, sort_arguments: &[Sort]) -> bool {
        if count == OneValue::AtMost
            && self.t400_selected
            && self.one_value_rests_on_constructor_reading()
        {
            return self.constructor_one_value_read();
        }
        self.stated.one_value_at(sort_arguments) || self.has_one_value(count)
    }

    /// [`Self::has_one_value_at`] with [`OneValue::AtMost`] at a site whose answer no stays
    /// sound in every reading: where the at most one value rests on a reading (kk:t400's
    /// `one-value` at a constructor, kk:t397's `functional-axiom` at a symbol whose one value
    /// rests on `functional{}()` alone), a default-mode scope takes it and records it, and
    /// anywhere else (strict, work no run answers with) the answer is no without stopping
    /// (`open_point::value_count_decides_symbolically`). Where the attributes or a written
    /// sentence state it (a `function{}()` symbol by that attribute's convention,
    /// kk:t244-eq-many-valued-no-functional), it holds and nothing is asked.
    #[must_use]
    pub(crate) fn has_at_most_one_value_at_symbolically(&self, sort_arguments: &[Sort]) -> bool {
        let constructor = || ConstructorCountAsks::of_symbol(self).read_symbolically();
        if self.t400_selected && self.one_value_rests_on_constructor_reading() {
            return constructor();
        }
        if self.stated.one_value_at(sort_arguments) {
            return true;
        }
        if self.one_value_rests_on_constructor_reading() {
            return constructor();
        }
        self.at_most_one_value()
            || (self.at_most_one_value_rests_on_functional_axiom()
                && crate::open_point::value_count_decides_symbolically(
                    crate::open_point::ValueCountReading::FunctionalAxiom,
                ))
    }

    /// An equation may replace an application by another term: a function, a macro or alias,
    /// or an `anywhere{}()` symbol, whose anywhere rules are equations of it. This is a shape of
    /// the definition, no fact of the symbol: a plain `anywhere{}()` symbol is computed though
    /// its attribute states nothing of its values.
    #[must_use]
    pub fn is_computed(&self) -> bool {
        match self.symbol_type {
            SymbolType::Function(_) => true,
            SymbolType::Constructor => false,
            SymbolType::Plain => self.anywhere,
        }
    }

    /// A computed symbol ([`Self::is_computed`]) with exactly one value at every argument
    /// ([`Self::exactly_one_value`]).
    #[must_use]
    pub fn is_total_function(&self) -> bool {
        self.is_computed() && self.exactly_one_value()
    }

    /// A computed symbol ([`Self::is_computed`]) whose applications owe definedness
    /// ([`Self::owes_definedness`]).
    #[must_use]
    pub fn is_partial_function(&self) -> bool {
        self.is_computed() && self.owes_definedness()
    }

    /// The symbol is a constructor or a sort injection.
    #[must_use]
    pub fn is_constructed(&self) -> bool {
        self.symbol_type == SymbolType::Constructor
    }

    /// The symbol is plain ([`SymbolType::Plain`]).
    #[must_use]
    pub fn is_plain(&self) -> bool {
        self.symbol_type == SymbolType::Plain
    }

    /// These attributes with the facts the written sentences state set to `stated`.
    #[must_use]
    pub fn with_stated_facts(mut self, stated: StatedSymbolFacts) -> Self {
        self.stated = stated;
        self
    }

    /// These attributes with the source sorts at which kk:t401-inj-ctor-distinct's convention
    /// holds of the symbol set to `sources` ([`Self::apart_from_injection`]), for a symbol built
    /// without a text, as internalizing a text records them.
    #[must_use]
    pub fn with_injection_sources_apart(mut self, sources: BTreeSet<Sort>) -> Self {
        self.apart_from_injections = Arc::new(sources);
        self
    }

    /// These attributes with the KORE `anywhere` attribute set to `anywhere`.
    ///
    /// The flag is private, so a struct literal cannot set it; the builder is the way:
    ///
    /// ```compile_fail
    /// use k_rust_backend::term::SymbolAttributes;
    /// let _ = SymbolAttributes { anywhere: true, ..SymbolAttributes::constructor() };
    /// ```
    ///
    /// ```
    /// use k_rust_backend::term::SymbolAttributes;
    /// let _ = SymbolAttributes::constructor().with_anywhere(true);
    /// ```
    #[must_use]
    pub fn with_anywhere(mut self, anywhere: bool) -> Self {
        self.anywhere = anywhere;
        self
    }

    /// These attributes as a production declared `anywhere{}()` without `constructor{}()` or
    /// `function{}()`, heading the left side of unconditional equations that carry the axiom
    /// attribute `anywhere{}()` where `anywhere_equated`, as loading reads it from the axioms
    /// (`definition::BackendDefinition`): a unit-test fixture for kk:t818-kore-anywhere-apart's
    /// scope ([`Self::anywhere_production`]) in and out of it.
    #[cfg(test)]
    #[must_use]
    pub(crate) fn into_anywhere_production_for_test(mut self, anywhere_equated: bool) -> Self {
        self.declared_constructor = false;
        self.anywhere = true;
        self.anywhere_equated = anywhere_equated;
        self
    }

    /// These attributes with the identifying axioms supplied by the definition.
    #[must_use]
    pub fn with_algebraic_axioms(mut self, algebraic: AlgebraicAxioms) -> Self {
        self.algebraic = algebraic;
        self
    }

    /// The identifying axioms. Freeness is read only through [`Self::head_role`].
    #[must_use]
    pub fn algebraic_axioms(&self) -> AlgebraicAxioms {
        self.algebraic
    }

    /// These attributes with the KORE `function` attribute set to `declared`.
    #[must_use]
    pub fn with_declared_function(mut self, declared: bool) -> Self {
        self.declared_function = declared;
        self.written_function = declared;
        self
    }

    /// These attributes with the KORE `injective` attribute set to `injective`.
    #[must_use]
    pub fn with_injective(mut self, injective: bool) -> Self {
        self.injective = injective;
        self
    }

    /// The role of the symbol, decided from its declaration and identifying axioms:
    /// a `macro` or `alias` symbol is [`HeadRole::Residual`];
    /// otherwise a symbol with algebraic facts that is a constructor or lacks a declared
    /// function is [`HeadRole::Uninterpreted`];
    /// otherwise an `anywhere` symbol that is not a declared function is an
    /// [`HeadRole::EquationHead`], whatever its `constructor` attribute, because the definition's
    /// own equations identify its applications, which contradicts freeness (a plain one is an
    /// equation head without rigid normal forms, [`Self::has_rigid_normal_forms`]);
    /// otherwise a `constructor` or `sortInjection` symbol is a [`HeadRole::FreeConstructor`];
    /// otherwise a declared function or injective symbol is a [`HeadRole::Function`], whose
    /// injectivity counts only without `anywhere` or algebraic axioms;
    /// otherwise a plain symbol is [`HeadRole::Plain`];
    /// otherwise it is [`HeadRole::Uninterpreted`].
    ///
    /// No algorithm reads the `anywhere`, `declared_function` or `injective` flags but this role
    /// and the load's record of kk:t493 (`Self::injective_in_attribute_row_scope`); outside this
    /// module they are private:
    ///
    /// ```compile_fail
    /// use k_rust_backend::term::Symbol;
    /// fn read(symbol: &Symbol) {
    ///     let _ = symbol.attributes.injective;
    /// }
    /// ```
    ///
    /// ```
    /// use k_rust_backend::term::Symbol;
    /// fn read(symbol: &Symbol) {
    ///     let _ = symbol.attributes.head_role();
    /// }
    /// ```
    ///
    /// Freeness is read here and nowhere else. The `symbol_type` field is private; its other
    /// properties (definedness, one value, computed or constructed) are read through the
    /// accessors that name them, so no reader compares the type with `==` and reads
    /// [`SymbolType::Plain`] silently as one of the other types.
    #[inline]
    #[must_use]
    #[deny(clippy::wildcard_enum_match_arm)]
    pub fn head_role(&self) -> HeadRole {
        if self.macro_or_alias {
            return HeadRole::Residual;
        }
        // A constructor with an algebraic fact (a written law, or an `assoc{}()`, `comm{}()` or
        // `idem{}()` whose convention adds one, kk:t406-ctor-algebraic-attribute [ruling.kore]
        // (5)) heads an equation of the theory, so it is no free constructor
        // ([`Self::constructor_equated`]); loading refuses such a fact only at a sort injection.
        // Public builders may combine raw facts, so even a simultaneous function flag must not
        // make such a constructor free.
        if !self.algebraic.is_empty() && (!self.declared_function || self.is_constructed()) {
            return HeadRole::Uninterpreted;
        }
        if self.anywhere && !self.declared_function {
            return HeadRole::EquationHead;
        }
        match self.symbol_type {
            // A constructor that heads the left side of an equation of the theory has no no
            // confusion by kk:t396's default `constructors-unless-equated`
            // ([`Self::constructor_equated`]): read as an algebraic constructor is, by
            // syntactic identity alone.
            SymbolType::Constructor if self.constructor_equated() => HeadRole::Uninterpreted,
            SymbolType::Constructor => HeadRole::FreeConstructor,
            SymbolType::Function(_) => {
                // No role reads `injective{}()`. At a `function{}()` without `anywhere{}()` the
                // row kk:t493 does not reach it ([`Self::injective_in_attribute_row_scope`]) and
                // krust reads nothing from it; elsewhere the one way kk:t493's default states,
                // where no equation heads the symbol, is read beside the role, by the step that
                // uses it ([`Self::one_way_rests_on_injective_attribute`]).
                if self.declared_function {
                    HeadRole::Function {
                        declared: true,
                        refutable_arguments: self.algebraic.is_empty(),
                    }
                } else {
                    HeadRole::Uninterpreted
                }
            }
            // The role reads no one way: a written sentence's
            // ([`StatedSymbolFacts::one_way`]), or kk:t493's default's at an injective plain
            // symbol no equation heads ([`Self::one_way_rests_on_injective_attribute`]), is read
            // beside it.
            SymbolType::Plain => HeadRole::Plain,
        }
    }

    /// The symbol is declared `constructor{}()`, has the constructor type, and heads the left
    /// side of an equation of the theory that is no claim and no simplification
    /// (`definition::equation_left_heads`, ruling a8 2026-11-29), a law that a convention keyed
    /// on its `assoc{}()`, `comm{}()` or `idem{}()` adds included
    /// (kk:t406-ctor-algebraic-attribute [ruling.kore] (5)). By kk:t396-ctor-attribute-alone's
    /// default `constructors-unless-equated` the attribute then states neither the symbol's
    /// injectivity nor its distinctness from the other constructors of its sort: that explicit
    /// sentence is what the text says of its terms, and the label adds nothing
    /// (kore-syntax.md:223-228). So the symbol is no free constructor ([`Self::head_role`] gives
    /// it [`HeadRole::Uninterpreted`]): no consumer decomposes two of its applications, clashes
    /// one against another root, or reads one as built by it alone. Distinctness then holds
    /// between two constructors only where neither heads such an equation.
    ///
    /// What krust concludes without the no confusion holds in every reading of kk:t396. But the
    /// readings part at such a symbol (`no-confusion` states its no confusion anyway, ruling a8
    /// 2026-12-01), so where a free constructor's clash or decomposition involves it, the
    /// default's undecided answer rests on the reading it took
    /// (`head::ConstructorGround::DefaultStatesNothing`: a default run records it, a strict run
    /// stops). While the role is [`HeadRole::Uninterpreted`] a pair of such a symbol against a
    /// free constructor is not compared as a clash and asks nothing (open: e1, ruling a8 (1)).
    /// The no junk the default keeps is not read at such a symbol, which is weaker.
    #[must_use]
    pub(crate) fn constructor_equated(&self) -> bool {
        self.constructor_equated
    }

    /// The symbol is a constructor that a written sentence of the theory that is no claim
    /// equates with a variable of its sort, and so with terms of every constructor of its sort,
    /// itself included: `X = c(...)` (`definition::variable_side_heads`; the unit law is
    /// [`Self::unit_law`]'s). So too a constructor at the top of a side of an equality an
    /// equation's `ensures` states, `f(...) = R ensures c(...) = t`
    /// (`definition::ensures_side_heads`): where `f`'s application has a value the sentences
    /// state that equality, so they speak of `c` against `t`'s values, a function's as a
    /// variable's. By kk:t396-ctor-attribute-alone (4) ("the test
    /// is pairwise"; "a variable side speaks of c against every constructor of the sort") the
    /// readings of the row part at such a symbol: its injectivity and its distinctness from
    /// the sort's other constructors are no reading-free fact
    /// (`term::head::ConstructorGround::ReadingFree`), and a step that rests on them asks the
    /// row. Where the symbol heads no written equation's left side it stays a free constructor
    /// ([`Self::constructor_equated`] is false): the default `constructors-unless-equated` keeps
    /// its no confusion, so a default run records the reading and a strict run stops (ruling a8,
    /// 2026-12-01). A constructor declared with `unit{}()` none of whose argument sorts is at,
    /// above or below its result sort (an optional cell's symbol), or whose unit's sort is at or
    /// below none of its argument sorts, is marked so too: no unit law is well sorted there
    /// (kk:t100-ctor-unit [ruling.kore] (2)(i)), so it
    /// heads none (not [`Self::unit_law`]), and its written no-confusion
    /// sentences are errata (kk:t100-ctor-unit [ruling.kore] (4)), so only the row's default
    /// gives its no confusion.
    #[must_use]
    pub(crate) fn equated_with_variable(&self) -> bool {
        self.equated_with_variable
    }

    /// The symbol is a constructor declared with `unit{}(e())`, at which a convention adds the
    /// unit law `c(K, e()) = K`, `c(e(), K) = K` (kk:t100-ctor-unit [ruling.kore] (2); at a
    /// declaration of another shape the law's form is open, the same paragraph). The law's left
    /// side is headed by the symbol, so the default `constructors-unless-equated` of
    /// kk:t396-ctor-attribute-alone states no no confusion of it (t396 (11)), while
    /// `no-confusion` does: a step that separates by its injectivity or its distinctness
    /// separates nothing under the default and records the reading, and a strict run stops
    /// there (`head::ConstructorGround::DefaultStatesNothing`, ruling a8 2026-12-01). The
    /// symbol keeps the role [`HeadRole::FreeConstructor`], so that a written sentence of no
    /// confusion still decides its pairs (`head::ConstructorGround::WrittenAxiom`). So too where
    /// the operand and the unit reach the arguments only by injection, `c : U, U -> T` with
    /// `e : T` and `T < U` ((2)(ii), open under KK-UNIT-SHAPE). Not where no argument sort is
    /// at, above or below the result sort, nor where the unit's sort is at or below no argument
    /// sort ((2)(i); [`Self::equated_with_variable`] instead).
    #[must_use]
    pub(crate) fn unit_law(&self) -> bool {
        self.unit_law
    }

    /// The symbol is what kk:t818-kore-anywhere-apart's row `kore-anywhere-apart` speaks of:
    /// written with neither `function{}()` nor `constructor{}()`, an equation head
    /// ([`HeadRole::EquationHead`], so no algebraic attribute), heading the left side of
    /// equations that carry the axiom attribute `anywhere{}()`, none with a requires clause and
    /// none whose sides apply a function or a symbol with an algebraic or overload attribute,
    /// this one among them (`anywhere_equated`): the productions its (7) states the readings
    /// speak of. The row is read only against a free constructor named by no overload attribute
    /// (`term::head::anywhere_production_clash`). The declaration's `anywhere{}()` is not the
    /// key: it states nothing
    /// (kk:t490-anywhere-symbol-attribute). Under the row's default `congruence-apart` (K's
    /// sentence that such a production is a constructor modulo its anywhere rules' axioms,
    /// kk:t816-anywhere-production-apart, settled at the K level) a normal-form application
    /// shares no element with a free constructor's application of its sort; the matcher reads
    /// the row where a refutation rests on it. Not where some anywhere side leaves its class
    /// without bound ([`AnywhereRoots::Unbounded`]): the scope's sides are built from its symbols
    /// and variables, and a side that is a bare variable (`p(X, Y) = X`) relates the symbol's
    /// terms to terms of every root, which the reading then makes one element with them
    /// (`p(c, Y)` is `c`), as does any other side that may be any term.
    ///
    /// A written `function{}()` makes the symbol a function here, beside
    /// `value-production{}()` too (`written_function`): the pair is read as written, a function
    /// no row speaks of here, though the role reads it otherwise ([`Self::head_role`]).
    #[must_use]
    pub(crate) fn anywhere_production(&self) -> bool {
        self.anywhere_equated
            && self.anywhere_roots != AnywhereRoots::Unbounded
            && !self.written_function
            && !self.declared_constructor
            && self.head_role() == HeadRole::EquationHead
    }

    /// The symbol is a production kk:t818-kore-anywhere-apart's row speaks of against the free
    /// constructor `constructor` by their roots' classes (k-rust-a8's ruling of 2026-12-02 on its
    /// (7), scope by root-head closures): declared with neither `function{}()` nor
    /// `constructor{}()`, an equation head heading the left side of an equation that carries the
    /// axiom attribute `anywhere{}()`, in a class of side roots every side bounds
    /// ([`AnywhereRoots::Class`]), and `constructor` outside that class and in no class left
    /// without bound. The terms the anywhere equations relate to this symbol's terms are then
    /// rooted in its class and those they relate to the constructor's in the constructor's own:
    /// the two classes are disjoint, so the congruence those equations generate relates no term
    /// of the one to a term of the other, whatever functions or symbols named by an overload
    /// attribute compute below the roots, and under the row's default `congruence-apart` the
    /// two share no element. An equation's requires clause and the algebraic symbols below its
    /// sides' roots bear on no root head, and a root carrying `assoc{}()` or `comm{}()` keeps
    /// its head (a8 2026-12-02 Q2; `definition::anywhere_root_classes`). Where the classes meet,
    /// below-root functions decide which terms the congruence relates, and
    /// [`Self::anywhere_production`] alone says whether the row speaks of the pair.
    #[must_use]
    pub(crate) fn anywhere_roots_apart_from(&self, constructor: &SymbolAttributes) -> bool {
        let AnywhereRoots::Class { class, head: true } = self.anywhere_roots else {
            return false;
        };
        // A written `function{}()` makes the symbol a function, `value-production{}()` beside
        // it or not (`written_function`).
        !self.written_function
            && !self.declared_constructor
            && self.head_role() == HeadRole::EquationHead
            && match constructor.anywhere_roots {
                AnywhereRoots::Unrelated => true,
                AnywhereRoots::Class { class: other, .. } => other != class,
                AnywhereRoots::Unbounded => false,
            }
    }

    /// An [`HeadRole::EquationHead`] whose normal forms are rigid: a normal-form application
    /// denotes a value apart from every other normal form, so its root and arguments decide
    /// equality. The role is operational (the head's equations fire, the critical-pair check
    /// pairs them, a normal form is cached); rigidity is semantic, and the role alone does not
    /// give it.
    ///
    /// A plain symbol ([`SymbolType::Plain`]) with `anywhere` (alone, with `total`, or with
    /// `injective`) is an equation head that is never rigid: `anywhere{}()` adds no sentence
    /// (`kk:t490`), and a symbol under no axiom is any relation, so two of its applications to
    /// which no equation applies may still denote one value, or the value of another root. That
    /// no equation applies is an absence, from which no distinctness follows. Outside firing its
    /// equations, pairing them and caching, such an application is read as a plain application
    /// is ([`HeadRole::Plain`]): no refutation, no decomposition, no value claim. The root
    /// classifier (`term::head::classify`) consults this, as does every other reader of the
    /// role as rigidity.
    ///
    /// Rigidity derives from a one-value fact: a normal form is a value apart from the others
    /// only where every application denotes exactly one element. At a head whose one value rests
    /// on `functional{}()` alone ([`Self::one_value_rests_on_functional_axiom`]) it is read
    /// through the same accessor as that one value ([`Self::has_one_value`]): a default run
    /// takes kk:t397's reading `functional-axiom` and records it on the step that rests on it, a
    /// strict run halts there, and work that must hold in every reading (no scope, or a
    /// withholding one) withholds, reading the head as not rigid. A fact stored with a term (the
    /// value bit, `may_be_rigid`) keeps the form under that reading
    /// ([`Self::rigid_normal_forms_under_functional_axiom`]), and its reader asks
    /// ([`TermAttributes::value_claimed`]).
    #[inline]
    #[must_use]
    pub fn has_rigid_normal_forms(&self) -> bool {
        self.rigid_normal_forms_under_functional_axiom()
            && (!self.functional_axiom_alone || self.has_one_value(OneValue::Exactly))
    }

    /// [`Self::has_rigid_normal_forms`] under kk:t397's reading `functional-axiom`, asking
    /// nothing: an equation head that is not plain. For a fact stored with a term whose reader
    /// asks the reading ([`Self::rigidity_rests_on_functional_axiom`]), and for a prefilter whose
    /// `true` claims nothing (`may_be_rigid`).
    #[inline]
    #[must_use]
    pub(crate) fn rigid_normal_forms_under_functional_axiom(&self) -> bool {
        self.head_role() == HeadRole::EquationHead && !self.is_plain()
    }

    /// Whether this head's rigid normal forms rest on kk:t397's reading `functional-axiom` and
    /// nothing else: under that reading it has them, and its one value rests on `functional{}()`
    /// alone ([`Self::one_value_rests_on_functional_axiom`]).
    #[inline]
    #[must_use]
    pub(crate) fn rigidity_rests_on_functional_axiom(&self) -> bool {
        self.rigid_normal_forms_under_functional_axiom() && self.functional_axiom_alone
    }

    /// The declaration as written, every field including the flags [`Self::head_role`] folds:
    /// for tests, and for a finding name's digest (`data_term::names::digest`), which hashes
    /// every field as the identity of the declaration and decides nothing from it. No algorithm
    /// reads the flags from it.
    pub(crate) fn declaration(&self) -> SymbolDeclaration {
        let Self {
            symbol_type,
            declared_constructor,
            anywhere,
            declared_function,
            binder,
            injective,
            algebraic,
            macro_or_alias,
            has_evaluators,
            smt,
            hook,
            collection,
            result_collection,
            stated,
            parted_constant_keywords,
            // Read from another sort's cell collection, not declared by this symbol.
            cell_collection_instance: _,
            // Read from the definition's overload axioms, not declared by this symbol.
            overload_family: _,
            // Read from the definition's overload axioms, not declared by this symbol.
            overload_family_id: _,
            // Read from the definition's axioms, not declared by this symbol.
            overload_family_clean: _,
            // Read with `overload_family_clean`.
            overload_family_clean_rests: _,
            // Read from the definition's overload axioms, not declared by this symbol.
            overload_steps: _,
            // Read from the definition's subsort and overload axioms by kk:t401's scope test,
            // not declared by this symbol.
            apart_from_injections: _,
            // Read from the definition's sentences, not declared by this symbol.
            functional_axiom_alone: _,
            // Read from the definition's sentences, not declared by this symbol.
            functional_constructor: _,
            // Read from the declarations once every symbol is known; kept out of the digest.
            total_with_function: _,
            // Read from the definition's axioms, not declared by this symbol.
            injective_unequated: _,
            // Read from the definition's axioms, not declared by this symbol.
            constructor_equated: _,
            // Read from the definition's sentences by kk:t400's reader's test, not declared by
            // this symbol.
            t400_selected: _,
            // Read with `t400_selected`.
            t400_functional: _,
            // Read from the definition's sentences, not declared by this symbol.
            one_element_by_unit_law: _,
            // Read from the sorts' hooks once every sort is known, not declared by this symbol.
            array_constructor: _,
            // Read from the definition's axioms, not declared by this symbol.
            equated_with_variable: _,
            // Read from the definition's `unit{}()` attributes once every symbol is known.
            unit_law: _,
            // Read from the definition's axioms, not declared by this symbol.
            anywhere_equated: _,
            // Restates `declared_function`, which the declaration holds; kept out of the digest.
            written_function: _,
            // Read from the definition's axioms, not declared by this symbol.
            anywhere_roots: _,
            // Read with `anywhere_roots` and kk:t401's scope test, not declared by this symbol.
            class_apart_from_injections: _,
        } = self.clone();
        SymbolDeclaration {
            symbol_type,
            declared_constructor,
            anywhere,
            declared_function,
            binder,
            injective,
            algebraic,
            macro_or_alias,
            has_evaluators,
            smt,
            hook,
            collection,
            result_collection,
            stated,
            parted_constant_keywords,
        }
    }
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Symbol {
    pub name: Name,
    pub sort_variables: Vec<Name>,
    pub argument_sorts: Vec<Sort>,
    pub result_sort: Sort,
    pub attributes: SymbolAttributes,
}

/// A symbol hashes as its name. Equal symbols have equal names, so this agrees with `Eq`; a
/// definition declares one symbol per name, so the name already tells its symbols apart, and
/// every term construction (`Term::new` hashes the application's symbol) is spared hashing
/// the signature and attributes.
impl Hash for Symbol {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.name.hash(state);
    }
}

impl Symbol {
    /// Record that the current run relied on this non-constructor symbol's definedness or
    /// one-value claim (`total` / `functional`). No-op for constructors or outside coverage.
    #[inline]
    pub(crate) fn note_definedness_trusted(&self) {
        if !self.attributes.is_constructed() && crate::coverage::collecting_telemetry() {
            crate::coverage::note_definedness_trusted(self.name.as_ref());
        }
    }

    /// True when the symbol's name is the well-known symbol's spelling.
    pub fn is(&self, symbol: WellKnownSymbol) -> bool {
        self.name.as_ref() == symbol.as_str()
    }

    pub fn constructor(
        name: impl Into<Name>,
        argument_sorts: Vec<Sort>,
        result_sort: Sort,
    ) -> Self {
        Self {
            name: name.into(),
            sort_variables: Vec::new(),
            argument_sorts,
            result_sort,
            attributes: SymbolAttributes::constructor(),
        }
    }
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct CollectionSymbols {
    pub unit: Name,
    pub element: Name,
    pub concat: Name,
}

#[derive(Clone, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct MapDefinition {
    pub symbols: CollectionSymbols,
    pub key_sort: Sort,
    pub value_sort: Sort,
    pub map_sort: Name,
    /// What K's text states about the `MAP.Map` sort ([`CollectionSortKind`]), told by the same
    /// test as a set's (`ListDefinition::set_kind`).
    pub map_kind: CollectionSortKind,
}

/// The fields as written, `map_kind` only where it is `Other`: the library's Map and a cell
/// collection's print as they did before the field, so a name that digests a printed definition
/// (`data_term::names`) is the same for them (the kind is the sort's, which `map_sort` names).
impl std::fmt::Debug for MapDefinition {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut debug = formatter.debug_struct("MapDefinition");
        debug
            .field("symbols", &self.symbols)
            .field("key_sort", &self.key_sort)
            .field("value_sort", &self.value_sort)
            .field("map_sort", &self.map_sort);
        if matches!(self.map_kind, CollectionSortKind::Other { .. }) {
            debug.field("map_kind", &self.map_kind);
        }
        debug.finish()
    }
}

#[derive(Clone, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ListDefinition {
    pub symbols: CollectionSymbols,
    pub element_sort: Sort,
    pub list_sort: Name,
    /// For a `SET.Set` or a `LIST.List` sort, what K's text states about it
    /// ([`CollectionSortKind`]), told by the test a map's is (`MapDefinition::map_kind`).
    pub set_kind: SetSortKind,
}

/// Which sort of its collection hook (`SET.Set`, `MAP.Map`) a collection's sort is, by the
/// written text, and so what K's text states of its unit, element and concatenation symbols.
/// A set's (`ListDefinition::set_kind`) and a map's (`MapDefinition::map_kind`) are told by one
/// test ([`Self::of`]) and asked one question ([`Self::element_open_point`]).
///
/// - `Library`: the library's sort (kk:t405-hook-attribute [ruling.kore] (2): hooked `SET.Set`,
///   its element declared at `KItem`; hooked `MAP.Map`, its element at `KItem, KItem`). K's own
///   `SET.element` and `MAP.element` have a value at every argument; the concatenation of two
///   sets with an element in common has no value (`domains.md` 705-709,
///   kk:t35-set-concat-overlap), so a set holding an element twice is `\bottom`.
/// - `CellCollection`: a Set or a Map cell collection's sort, by the reader's test of
///   kk:t405-hook-attribute [ruling.kore] (5) over the written cell declarations. There K's text
///   states the hooks of the sort's own domain (t405 [ruling] A; [ruling.kore] (2) "passes by
///   (5)", and (5)'s convention): the unit is the collection of no instance, the element the
///   collection of one instance (Set) or the binding of the key cell's content to the instance
///   (Map), one element, and the concatenation of two collections with no instance (Set) or no
///   key (Map) in common the collection of the instances of both. So the element symbol has a
///   value at every instance, written F1 sentence or not, and nothing here is a reading. Only
///   the concatenation of two Set collections with an instance in common is not stated (t405
///   (5)'s last item): whether it has no value or de-duplicates is open
///   (kk:t207-hook-result-sort (5)).
/// - `Other`: any other sort hooked `SET.Set`, `MAP.Map` or `LIST.List`, a text's own sort that
///   passes neither t405 (2)'s test nor (5)'s (kk:t207-hook-result-sort (7)), and a List cell
///   collection's sort (t207 (6); t405 [ruling.kore] (5): "what the LIST hooks state at a List
///   collection's sort is not ruled here"). K's text does not state the collection hooks
///   there, and its readings disagree: not the element's value (below), and not the
///   concatenation's, of distinct elements as of a repeated one ([`Self::concat_open_point`]).
///
/// At `CellCollection` (Set) and `Other` a repeated element is the open point
/// [`OpenPoint::HOOK_AT_DECLARED_SORT`](crate::open_point::OpenPoint::HOOK_AT_DECLARED_SORT)
/// ([`Self::repeat_open_point`]), answered as every point is: a default-mode run takes the
/// parameter's reading `hook-carries`, under which the set is `\bottom` as at the library's
/// sort, and records it; a strict run stops there, naming the point; work that takes no reading
/// leaves it undecided.
///
/// At `Other` the element symbol (the sort's `SET.element` or `MAP.element` counterpart) has a
/// value at an argument only where the hook carries to that sort, or where the text writes a
/// sentence that says so: without either it is a declared symbol, and an application of it may
/// have no value. `element_value_written` records whether the text writes form F1,
/// `∃V. V = elem(K)`, for that symbol (the sentence a kompiled text writes for a `functional` or
/// `total` declaration; introduction-to-matching-logic.tex:960-964, kk:t397 reason (2)); where it
/// does not, a collection with an element is defined only under the reading `hook-carries`
/// ([`Self::element_open_point`]). The attribute alone is no such sentence (kk:t397's own
/// reading), nor is `total{}()` beside `function{}()` (kk:t465).
#[derive(Clone, Copy, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum CollectionSortKind {
    #[default]
    Library,
    CellCollection,
    Other {
        element_value_written: bool,
    },
}

/// The name the set and list definitions' `set_kind` field and its readers use for
/// [`CollectionSortKind`].
pub type SetSortKind = CollectionSortKind;

/// The variant's name, and the field only where no F1 sentence is written for the element
/// symbol, so a name that digests a printed definition (`data_term::names`) of a text that
/// writes it is the same as before the field.
impl std::fmt::Debug for CollectionSortKind {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Library => formatter.write_str("Library"),
            Self::CellCollection => formatter.write_str("CellCollection"),
            Self::Other {
                element_value_written: true,
            } => formatter.write_str("Other"),
            Self::Other {
                element_value_written: false,
            } => formatter
                .debug_struct("Other")
                .field("element_value_written", &false)
                .finish(),
        }
    }
}

impl CollectionSortKind {
    /// The kind of the sort `name` declared with `hook{}("<hook>")` (`SET.Set`, `MAP.Map` or
    /// `LIST.List`), read from the written `definition`; `element_value_written` is whether the
    /// text writes an F1 sentence for the sort's element symbol (read only at `Other`). A List
    /// cell collection's sort fails `cell_collection_sort` (t405 [ruling.kore] (5) states the
    /// SET and MAP hooks only) and is no library sort, so it is `Other`.
    #[must_use]
    pub fn of(
        definition: &k_rust_kore::kore::ast::Definition,
        name: &str,
        hook: &str,
        element_value_written: bool,
    ) -> Self {
        use k_rust_kore::kore::query::{cell_collection_sort, library_collection_sort};
        if cell_collection_sort(definition, name) {
            Self::CellCollection
        } else if library_collection_sort(definition, name).is_some_and(|sort| sort.hook == hook) {
            Self::Library
        } else {
            Self::Other {
                element_value_written,
            }
        }
    }

    /// The open point a set of this sort holding an element twice reaches, or `None` where
    /// such a set is `\bottom`. Read only at a set's sort.
    #[must_use]
    pub fn repeat_open_point(self) -> Option<crate::open_point::OpenPoint> {
        match self {
            Self::Library => None,
            Self::CellCollection | Self::Other { .. } => {
                Some(crate::open_point::OpenPoint::HOOK_AT_DECLARED_SORT)
            }
        }
    }

    /// The open point the value of a collection of this sort holding an element reaches,
    /// whatever its other elements: `None` at the library's sort (K's own `SET.element` and
    /// `MAP.element`, a value at every argument, kk:t35-set-concat-overlap,
    /// kk:t36-map-concat), at a cell collection's sort (the element stated one element,
    /// kk:t405-hook-attribute [ruling] A and [ruling.kore] (2), (5)), and where the text writes
    /// the element symbol's F1 sentence; otherwise the element's value is the reading
    /// `hook-carries` of hook-at-declared-sort (kk:t207-hook-result-sort (7)).
    #[must_use]
    pub fn element_open_point(self) -> Option<crate::open_point::OpenPoint> {
        match self {
            Self::Library
            | Self::CellCollection
            | Self::Other {
                element_value_written: true,
            } => None,
            Self::Other {
                element_value_written: false,
            } => Some(crate::open_point::OpenPoint::HOOK_AT_DECLARED_SORT),
        }
    }

    /// The open point the value of a concatenation of collections of this sort reaches, its
    /// operands' values aside: `None` at the library's sort (kk:t35-set-concat-overlap,
    /// kk:t36-map-concat; `LIST.concat` has a value at every two lists) and at a Set or Map cell
    /// collection's sort, where K's text states the concatenation of two collections with no
    /// instance or key in common (kk:t405-hook-attribute [ruling] A, [ruling.kore] (5); a
    /// repeated Set instance is [`Self::repeat_open_point`], a shared Map key no value). At
    /// `Other` K's text states no concatenation, of distinct elements as of a repeated one
    /// (kk:t207-hook-result-sort (6), (7)): the value is the reading `hook-carries` of
    /// hook-at-declared-sort, under which it is the library operation's.
    #[must_use]
    pub fn concat_open_point(self) -> Option<crate::open_point::OpenPoint> {
        match self {
            Self::Library | Self::CellCollection => None,
            Self::Other { .. } => Some(crate::open_point::OpenPoint::HOOK_AT_DECLARED_SORT),
        }
    }
}

/// The open point the value of a collection term of this `kind` reaches, its items' values
/// aside, or `None` where K's text states it: the point of its element symbol where it holds
/// an item ([`CollectionSortKind::element_open_point`]), else of its concatenation where it is
/// one of two parts or more, items and rest together
/// ([`CollectionSortKind::concat_open_point`]). Every other term, and a collection with no
/// item and no concatenation, reaches none. A repeated element at a cell Set collection's sort
/// is not read here: it is a point only where the items are not shown apart
/// ([`CollectionSortKind::repeat_open_point`]).
pub(crate) fn element_open_point(kind: &TermKind) -> Option<crate::open_point::OpenPoint> {
    let (collection_kind, items, parts) = match kind {
        TermKind::Set {
            definition,
            elements,
            rest,
        } => (
            definition.set_kind,
            elements.len(),
            elements.len() + usize::from(rest.is_some()),
        ),
        TermKind::Map {
            definition,
            entries,
            rest,
        } => (
            definition.map_kind,
            entries.len(),
            entries.len() + usize::from(rest.is_some()),
        ),
        TermKind::List {
            definition,
            heads,
            rest,
        } => {
            let tails = rest.as_ref().map_or(0, |(_, tails)| tails.len());
            let items = heads.len() + tails;
            (
                definition.set_kind,
                items,
                items + usize::from(rest.is_some()),
            )
        }
        _ => return None,
    };
    let element = if items > 0 {
        collection_kind.element_open_point()
    } else {
        None
    };
    element.or_else(|| {
        if parts > 1 {
            collection_kind.concat_open_point()
        } else {
            None
        }
    })
}

/// The fields as written, `set_kind` only where it is not [`SetSortKind::Library`]: the library's
/// Set and List print as they did before the field, so a name that digests a printed definition
/// (`data_term::names`) is the same for them.
impl std::fmt::Debug for ListDefinition {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut debug = formatter.debug_struct("ListDefinition");
        debug
            .field("symbols", &self.symbols)
            .field("element_sort", &self.element_sort)
            .field("list_sort", &self.list_sort);
        if self.set_kind != SetSortKind::Library {
            debug.field("set_kind", &self.set_kind);
        }
        debug.finish()
    }
}

pub type SetDefinition = ListDefinition;

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum CollectionMetadata {
    Map(Arc<MapDefinition>),
    List(Arc<ListDefinition>),
    Set(Arc<SetDefinition>),
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum TermKind {
    And(Term, Term),
    Application {
        symbol: Arc<Symbol>,
        sort_arguments: Sorts,
        arguments: Vec<Term>,
    },
    DomainValue {
        sort: Sort,
        value: KoreString,
    },
    Variable(Variable),
    Injection {
        source: Sort,
        target: Sort,
        term: Term,
    },
    /// A map of the collection sort `definition` describes: the concatenation of one binding per
    /// entry and of `rest`, defined only when the keys are pairwise distinct and none is a key of
    /// `rest`. A key bound twice is kept, never merged, and makes the term `\bottom`
    /// ([`Term::map`]). Each key and value is held at exactly the definition's key and value sort,
    /// an item of a strict subsort as its injection in normal form. `rest`, when present, is not
    /// a map of the same definition; it may be a raw application of the concat symbol holding two
    /// opaque parts. A rest-free map with pairwise distinct keys whose keys and values are
    /// constructor-like (domain values, free constructor applications, their normal-form
    /// injections, and collections of them) denotes exactly the finite map of its entries. The
    /// entries are in k-rust's term order (`order_collection`), a structural order that is a
    /// function of the entries alone and not part of what the map denotes.
    ///
    /// A term of a collection sort may also be such a raw concat application itself; it is never
    /// rest-free and never a ground value. What a collection denotes holds for a definition whose
    /// collection role symbols have their roles' signatures, which the loader requires
    /// ([`crate::definition::DefinitionError::CollectionRoleMisfit`]), and that has no axiom
    /// rooted at a role symbol (a function or anywhere equation, `concrete`, `symbolic` or
    /// neither, or a `simplification`); the load reports the executable equations among them
    /// without `symbolic` as [`crate::confluence::ViolationKind::IndexedAt`] of a collection index.
    /// A map read back from the state of an execution leaf whose state was normalised binds no
    /// key twice; a leaf whose state was taken before it was normalised (work-bound,
    /// breadth-bound, stopped, or one whose normalisation failed) keeps the state as given or
    /// built, repeated key included (`docs/compatibility.md`, "Collections in results").
    Map {
        definition: Arc<MapDefinition>,
        entries: Items<(Term, Term)>,
        rest: Option<Term>,
    },
    /// A list of the collection sort `definition` describes: `heads`, then the middle, then the
    /// tails of `rest`, in order. Each element is held at exactly the definition's element sort,
    /// an element of a strict subsort as its injection in normal form. The middle is never a list
    /// of the same definition; it may be a raw application of the concat symbol holding two opaque
    /// parts. A list may hold equal elements: it is a sequence, and `ListItem(1) ListItem(1)` has
    /// two. A list without a middle whose elements are constructor-like denotes exactly the
    /// sequence of its elements, under the conditions stated on [`TermKind::Map`].
    List {
        definition: Arc<ListDefinition>,
        heads: Items<Term>,
        rest: Option<(Term, Items<Term>)>,
    },
    /// A set of the collection sort `definition` describes: the concatenation of one element
    /// application per element and of `rest`, defined only when the elements are pairwise distinct
    /// and none is an element of `rest`; an element held twice is kept, never merged, and makes the
    /// term `\bottom`. Elements are held at exactly the element sort, in injection normal form, and
    /// `rest` is as for [`TermKind::Map`]. A rest-free set with pairwise distinct elements that are
    /// constructor-like denotes exactly the finite set of its elements, under the conditions
    /// stated on [`TermKind::Map`]; its order is k-rust's term order, not part of what it denotes.
    Set {
        definition: Arc<SetDefinition>,
        elements: Items<Term>,
        rest: Option<Term>,
    },
}

#[derive(Clone, Eq, PartialEq)]
pub struct TermAttributes {
    pub variables: Variables,
    pub evaluated: bool,
    /// See [`TermAttributes::value_claimed`]; set only by `Term::allocate`.
    value_claimed: bool,
    /// The term is a normal form built of normal forms, so two different constructor-like
    /// terms denote different values. Hereditary; an injection of a cell collection's instance
    /// (`SymbolAttributes::cell_collection_instance`) is never one, nor any term above it.
    /// Readers choose [`TermAttributes::constructor_shape`] or
    /// [`TermAttributes::constructor_claimed`]; the remaining direct reads of this field are
    /// being moved onto one of them (claimreaders audit, a8 Q54).
    pub constructor_like: bool,
    pub concrete_after_normalization: bool,
    pub can_be_evaluated: bool,
    /// See [`TermAttributes::ceil_free`]; set only by `Term::allocate`, from the kind.
    ceil_free: bool,
    /// Whether this `ceil_free` term (or some subterm of it) relies on a non-constructor symbol's
    /// `!owes_definedness_at` claim (`total` / `functional`). Set only by `Term::allocate`.
    pub(crate) ceil_free_uses_computed: bool,
    /// See [`TermAttributes::has_macro_or_alias`]; set only by `Term::allocate`, from the kind.
    has_macro_or_alias: bool,
    /// See [`TermAttributes::holds_hookless_literal`]; set only by `Term::allocate`: from the
    /// kind for every node but a domain value, whose builder gives it.
    hookless_literal: bool,
    /// See [`TermAttributes::holds_reading_float`]; set only by `Term::allocate`, as
    /// `hookless_literal` is.
    reading_float: bool,
    /// Some application in this term has a head whose rigid normal forms rest on kk:t397's
    /// reading `functional-axiom` ([`SymbolAttributes::rigidity_rests_on_functional_axiom`]), so
    /// that a value claim the term carries rests on it too ([`TermAttributes::value_claimed`]).
    /// Set only by `Term::allocate`, from the kind (`rigidity_reading`).
    rigidity_reading: bool,
    /// Some set in this term holds an element at a `SET.Set` sort whose element symbol has a
    /// value at an element only under the reading `hook-carries` of hook-at-declared-sort
    /// ([`SetSortKind::element_open_point`]), so that a value claim the term carries rests on
    /// that reading too ([`TermAttributes::value_claimed`]). Set only by `Term::allocate`, from
    /// the kind (`element_value_reading`).
    element_value_reading: bool,
    /// See [`TermAttributes::k_cells`]; set only by `Term::allocate`, from the kind.
    k_cells: u8,
    /// See [`TermAttributes::may_be_rigid`]; set only by `Term::allocate`, from the kind.
    may_be_rigid: bool,
    /// See [`Term::shape`]; set only by `Term::allocate`, from the kind ([`head::Shape::of`]).
    shape: head::Shape,
    /// The first conjunct of a conjunction, `None` for any other kind: see
    /// [`Term::first_conjunct`]; set only by `Term::allocate`, from the kind. A second handle to
    /// a subterm of the kind, which [`Term`]'s `Drop` releases before it reads the kind's
    /// subterms' counts.
    first_conjunct: Option<Term>,
    /// See [`TermAttributes::text_separation`]; set only by `Term::allocate`, from the kind
    /// ([`items::TextSeparation::of_kind`]).
    text_separation: items::TextSeparation,
    /// See [`may_hold_ruled_overload`]; set only by `Term::allocate`, from the kind.
    may_hold_ruled_overload: bool,
    /// What fixes the count of the applications in this term of symbols
    /// kk:t400-ctor-functional's reader's test selects ([`Term::written_selected_count`]): the
    /// join of [`WrittenSelectedCount::of`] over every application node of the term, `None`
    /// where none is selected. Set only by `Term::allocate`, from the kind
    /// ([`selected_count`]).
    selected_count: Option<WrittenSelectedCount>,
    hash: u64,
}

impl Default for TermAttributes {
    fn default() -> Self {
        Self {
            variables: Variables::new(),
            evaluated: true,
            value_claimed: true,
            constructor_like: false,
            concrete_after_normalization: false,
            can_be_evaluated: true,
            ceil_free: false,
            ceil_free_uses_computed: false,
            has_macro_or_alias: false,
            hookless_literal: false,
            reading_float: false,
            rigidity_reading: false,
            element_value_reading: false,
            k_cells: 0,
            may_be_rigid: false,
            shape: head::Shape::Variable,
            first_conjunct: None,
            text_separation: items::TextSeparation::OPAQUE,
            may_hold_ruled_overload: true,
            selected_count: None,
            hash: 0,
        }
    }
}

/// Every field but `first_conjunct`, which is a subterm the kind printed beside the attributes
/// already holds (a chain of conjunctions would print it again at every level),
/// `text_separation`, bits of sort hashes that the kind gives, and `may_hold_ruled_overload`, a
/// bound the kind's symbols give. `element_value_reading` is
/// printed only where it holds, so a term holding no such set prints as before the field.
impl fmt::Debug for TermAttributes {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut debug = formatter.debug_struct("TermAttributes");
        debug
            .field("variables", &self.variables)
            .field("evaluated", &self.evaluated)
            .field("value_claimed", &self.value_claimed)
            .field("constructor_like", &self.constructor_like)
            .field(
                "concrete_after_normalization",
                &self.concrete_after_normalization,
            )
            .field("can_be_evaluated", &self.can_be_evaluated)
            .field("ceil_free", &self.ceil_free)
            .field("has_macro_or_alias", &self.has_macro_or_alias)
            .field("hookless_literal", &self.hookless_literal)
            .field("reading_float", &self.reading_float)
            .field("rigidity_reading", &self.rigidity_reading);
        if self.element_value_reading {
            debug.field("element_value_reading", &self.element_value_reading);
        }
        debug
            .field("k_cells", &self.k_cells)
            .field("may_be_rigid", &self.may_be_rigid)
            .field("shape", &self.shape)
            .field("hash", &self.hash)
            .finish()
    }
}

impl TermAttributes {
    /// See [`Term::shape`].
    #[inline]
    #[must_use]
    pub(crate) fn shape(&self) -> head::Shape {
        self.shape
    }

    /// The sorts at which this term holds domain values and built nodes, or opaque where some
    /// node is of another kind ([`items::TextSeparation`]): a collection hook separates two
    /// different constructor-like terms by their texts only where theirs combine to one that
    /// [`items::TextSeparation::separates`].
    #[inline]
    #[must_use]
    pub(crate) fn text_separation(&self) -> items::TextSeparation {
        self.text_separation
    }

    /// Whether the backend makes a value claim about this term: whether the `evaluated` mark of
    /// this term and of each of its subterms is evidence about the value the term denotes (a
    /// normal form distinct from every other normal form), not only that no equation matches
    /// it. That holds for a free-constructor application, injection, domain value or collection
    /// over such subterms, and for an equation-head application the simplifier marked with a
    /// certificate whose index the load-time critical-pair check leaves untainted
    /// (`head::NormalFormCertificate`, `confluence::ValueClaims::admit`). A failed match is a
    /// fact about terms; it is a fact about the value the term denotes only where the
    /// definition's normal-form model is a model of it, which the check establishes per index.
    /// The `evaluated` mark alone is the simplifier's cache, valid for every head. Implies
    /// `evaluated`; the readers of the mark as a value (`head::NormalEvidence::certified`,
    /// `head::certified_ground_normal_form`) read this instead.
    ///
    /// The stored bit is the claim under kk:t397's reading `functional-axiom`: a mark at a head
    /// whose rigid normal forms rest on that reading certifies the value under it
    /// (`Term::with_evaluated_cache`). Where some application of the term has such a head, the
    /// claim rests on the reading, and this asks it in the reader's scope
    /// (`SymbolAttributes::has_rigid_normal_forms`): a default run takes and records it, a
    /// strict run halts, and work that must hold in every reading withholds the claim.
    ///
    /// Likewise a collection whose element symbol has no written one-value sentence (F1), or
    /// that is a concatenation, at a sort where K's text does not state the hook has a value
    /// only under the reading `hook-carries` of hook-at-declared-sort ([`element_open_point`]):
    /// where the term holds one,
    /// the claim rests on that reading, asked as the definedness walk asks it at the same set
    /// (`definedness::element_value_stated`): a default run takes and records it, and strict
    /// work and work that takes no reading withhold the claim, leaving the set's definedness to
    /// the walk's one opaque `\ceil`.
    pub fn value_claimed(&self) -> bool {
        self.value_claimed
            && (!self.rigidity_reading || crate::open_point::rests_on_functional_axiom())
            && (!self.element_value_reading || crate::definedness::element_value_stated())
    }

    /// Whether the term holds a set whose value rests on the reading `hook-carries` of
    /// hook-at-declared-sort (`element_value_reading`), so that [`Self::value_claimed`] and
    /// [`Self::constructor_claimed`] ask that reading.
    pub(crate) fn rests_on_element_value_reading(&self) -> bool {
        self.element_value_reading
    }

    /// Whether the term is built as a constructor-like term is (the stored `constructor_like`
    /// mark), read as a fact about its writing only: a normal form built of normal forms, with
    /// no claim that it denotes one value. A reader takes this only where its answer is the same
    /// whether or not each element application in the term is defined and has one value (a
    /// guard that a claim read after it decides, a syntactic side condition, a root's being a
    /// constructor of its own sort). A reader that concludes a definedness, a disequality, or
    /// a decomposition by a constructor's injectivity or distinctness from the mark concludes
    /// something of the value, and reads [`Self::constructor_claimed`].
    pub fn constructor_shape(&self) -> bool {
        self.constructor_like
    }

    /// Whether `constructor_like` holds as a claim about the value the term denotes: that it is
    /// defined and apart from every other constructor-like term's. The stored mark is that
    /// claim under the reading `hook-carries` of hook-at-declared-sort where the term holds a
    /// set whose value rests on it (`element_value_reading`); there the reading is asked in the
    /// reader's scope as [`Self::value_claimed`] asks it: a default run takes and records it,
    /// strict work and work that takes no reading withhold the claim. A reader that concludes
    /// a definedness or a disequality from the mark reads this; one whose answer the withheld
    /// claim leaves undecided carries that undecided answer, or a step that depends on it asks
    /// the point (`definedness::element_value_at_step`), never a bare "no".
    pub fn constructor_claimed(&self) -> bool {
        self.constructor_like
            && (!self.element_value_reading || crate::definedness::element_value_stated())
    }

    /// Whether `definedness::ceil_term` of this term is empty for every definition, by
    /// construction: see `ceil_free`, which `Term::allocate` stores here.
    pub fn ceil_free(&self) -> bool {
        self.ceil_free
    }

    /// Whether some application in this term has a symbol with `macro_or_alias`: exactly when
    /// `Term::first_macro_or_alias_symbol` finds one. See `has_macro_or_alias`, which `Term::allocate`
    /// stores here.
    pub fn has_macro_or_alias(&self) -> bool {
        self.has_macro_or_alias
    }

    /// Whether some node of this term is a hookless literal: a domain value built at the kind
    /// [`DomainKind::Token`], of a sort declared with domain values, no hook and no sort argument.
    /// What such a value denotes is kk:t440-hookless-token-dv's open point
    /// (`OpenPoint::HOOKLESS_TOKEN_LITERAL`). Within one definition it is a function of the
    /// sort, so two equal terms agree on it; it is a shape fact, and a step that concludes
    /// something from a hookless literal reads the point itself (`crate::hookless`).
    ///
    /// Term equality and hashing do not read it: a sort hooked in one definition and unhooked
    /// in another gives domain values of one text that are equal terms with different marks.
    /// So no cache keyed on terms may serve one definition's work to another's; the term-keyed
    /// caches are each scoped to work on one definition (`simplify`'s condition memo and normal
    /// forms, which also key on the definition, `deferred`'s hook values, `instance_normal`'s
    /// scan).
    pub fn holds_hookless_literal(&self) -> bool {
        self.hookless_literal
    }

    /// Whether some node of this term is a Float domain value whose identity with another
    /// value rests on a reading: one whose class ([`float_class::FloatLiteralClass`]) has a
    /// point, a zero token or an above-range literal. A pair of such values of different texts
    /// is decided through the pair-level route ([`head::ReadingPair`]), so a step that would
    /// separate two terms by their spelling alone does not where either holds one. Only the
    /// separation of different texts rests on the reading: equal texts are one term in every
    /// reading, which two copies of a hookless literal are not (`crate::hookless`, sentence (b)).
    ///
    /// Like [`Self::holds_hookless_literal`], set at the domain value's build from its kind,
    /// which its sort and text do not give, and read by neither term equality nor hashing.
    pub fn holds_reading_float(&self) -> bool {
        self.reading_float
    }

    /// The number of `<k>` cells of this term that are not nested in a `<k>` cell, saturated at
    /// 2. See `k_cells`, which `Term::allocate` stores here.
    pub fn k_cells(&self) -> u8 {
        self.k_cells
    }

    /// False when some node of this term is a variable, a conjunction, a map, list or set, or an
    /// application of a symbol whose role is neither [`HeadRole::FreeConstructor`] nor an
    /// equation head with rigid normal forms ([`SymbolAttributes::has_rigid_normal_forms`]): such a term is not rigid ([`rigid_apart_skeleton_hash`]
    /// gives `None`) and has no key header (`has_key_header`). True says only that no node has
    /// one of those kinds. See `may_be_rigid`, which `Term::allocate` stores here.
    pub(crate) fn may_be_rigid(&self) -> bool {
        self.may_be_rigid
    }
}

struct TermData {
    attributes: TermAttributes,
    kind: TermKind,
    /// For a map or a set: the definedness walk's cached key pairs
    /// (`definedness::pair_cache`), made on the first walk that caches them. A cache only: no
    /// attribute, hash, equality, order or `Debug` reads it, so two equal terms compare, hash
    /// and print alike whatever their cells hold.
    pair_memo: std::sync::OnceLock<Box<crate::definedness::pair_cache::PairMemo>>,
    /// Debug builds only: whether `definedness::check_ceil_free` found this node and every node
    /// below it without a definedness obligation of their own. Set only by
    /// [`Term::mark_ceil_free_checked`] and read only by that check; no attribute, hash, equality
    /// or order reads it.
    #[cfg(debug_assertions)]
    ceil_free_checked: std::sync::atomic::AtomicBool,
}

/// The fields every build has, so that a term prints the same in every build.
// stack-accepted(backend-term-debug): `Debug` is for diagnostics; it goes one level per term level, alone or inside a derived `Debug` such as `externalize::External`'s. See docs/backend-port.md#stack-bounds.
impl fmt::Debug for TermData {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("TermData")
            .field("attributes", &self.attributes)
            .field("kind", &self.kind)
            .finish()
    }
}

/// A term of the backend: an immutable, shared node and its synthesized attributes.
///
/// A domain value's text is its identity, so it is built with its sort's kind and stored in that
/// kind's canonical text (`term::domain`). A library caller builds one with
/// [`crate::definition::BackendDefinition::domain_value`], which reads the kind from the sort's
/// hook, or with [`Term::int`], [`Term::bool`], [`Term::string`] or [`Term::bytes`]; no public
/// function builds one from a sort and a text alone:
///
/// ```compile_fail,E0599
/// use k_rust_backend::term::{Sort, Term};
/// let _ = Term::domain_value(Sort::simple("SortMyInt"), "07");
/// ```
///
/// ```compile_fail,E0624
/// use k_rust_backend::term::{DomainKind, Sort, Term};
/// let _ = Term::domain_value_of(DomainKind::Token, Sort::simple("SortMyInt"), "07");
/// ```
///
/// ```
/// use k_rust_backend::term::Term;
/// let _ = (Term::int(7), Term::bool(true), Term::string("s"), Term::bytes(vec![0_u8]));
/// ```
#[derive(Clone, Debug)]
pub struct Term(Arc<TermData>);

/// The identity of one term node ([`Term::identity`]). It holds a weak handle, so the node's
/// allocation, and with it its address, is not reused while the identity exists, but the term
/// itself is freed when its last handle goes: a node is never mistaken for another, and nothing
/// is kept alive.
pub(crate) struct NodeIdentity(std::sync::Weak<TermData>);

impl NodeIdentity {
    /// Whether `term` is the node this identity names.
    pub(crate) fn is(&self, term: &Term) -> bool {
        std::ptr::eq(self.0.as_ptr(), Arc::as_ptr(&term.0))
    }
}

/// Frees a term one node at a time, with the same stack whatever its depth.
///
/// The drop glue of a node drops its subterms, whose glue drops theirs: one group of frames per
/// level, so dropping a term deeper than the stack aborts the process. A term is deeper than the
/// stack it is dropped on when execution built it level by level (each step wrapping the state
/// once more), or when an operation stopped for want of stack while holding it.
///
/// Here, when this is the node's last handle and some subterm is the last handle of a node with
/// subterms of its own, the node is moved into a work list. Each node taken from the list is
/// freed after the nodes of its own such subterms were moved to the list, so every free goes one
/// level down: a subterm left behind is a shared node, which is only released, or a node without
/// subterms. Every other drop is left to the glue, which by the same argument goes at most one
/// level down.
///
/// A conjunction's attributes hold a second handle to its first conjunct
/// ([`Term::first_conjunct`]), a subterm its kind reaches through its left side, so that
/// subterm's count is not its owners' alone. A node taken from the list therefore releases its
/// attributes before its subterms are read: the subterm is still reached through the kind, so
/// that only lowers its count, and the counts read next are exact. The last handle of a
/// conjunction always takes the work list, since its left side's count includes its own
/// attribute's handle: left to the glue, the attributes would release that handle and the kind
/// would then drop the subterm's last handle, one nested drop per conjunction of a deep term.
///
/// The handle counts read here are hints: a node another thread releases at the same
/// moment may be left to the glue, which then frees it through this same `Drop` one level down.
///
/// Cost: a drop of a shared handle reads its count once more; a drop of a last handle also reads
/// the count and kind of each of its subterms. Measured on function-heavy `krun` workloads (30,000
/// rewrite steps; 300 recursive functions over 300 levels each), that is about 3% more
/// instructions and 2-4% more time in a release build, and about 2% on a workload that wraps its
/// state each step; a stack check before the subterm scan, or a drop of `TermData` alone, removes
/// little of it. It is the price of a process that does not abort on a term execution made deeper
/// than its stack.
impl Drop for Term {
    fn drop(&mut self) {
        if Arc::strong_count(&self.0) != 1
            || !(self.0.attributes.first_conjunct.is_some() || self.0.kind.owns_deep_subterm())
        {
            return;
        }
        let leaf = DETACHED
            .try_with(|leaf| Arc::clone(&leaf.0))
            .unwrap_or_else(|_| Arc::clone(&DETACHED_AT_EXIT.0));
        let mut work = Detached {
            next: Some(self.take_node(&leaf)),
            rest: Vec::new(),
            leaf,
        };
        while let Some(node) = work.next.take().or_else(|| work.rest.pop()) {
            if let Some(TermData {
                attributes, kind, ..
            }) = Arc::into_inner(node)
            {
                // A first conjunct the kind still reaches: only its count goes down.
                drop(attributes);
                kind.into_deep_subterms(&mut work);
            }
        }
    }
}

/// The nodes [`Term`]'s `Drop` has taken out and not yet freed: the next one, and the rest. A
/// node with one such subterm, the usual case, passes it on through `next` without allocating.
/// `leaf` is this thread's [`DETACHED`], read once per drop.
struct Detached {
    next: Option<Arc<TermData>>,
    rest: Vec<Arc<TermData>>,
    leaf: Arc<TermData>,
}

std::thread_local! {
    /// The node [`Term::take_node`] leaves in a handle it takes the node out of: a leaf, which the
    /// handle's drop then releases without descending. Each thread has its own, so that every
    /// node a drop frees through its work list counts a reference on a node of its own thread:
    /// with one leaf for the process, concurrent deep drops contended on its count and ran 4-5
    /// times slower at 16 threads. A drop reads it once and clones it for each node it takes.
    static DETACHED: Term = detached_leaf();
}

/// The leaf a thread whose [`DETACHED`] is already destroyed uses: a term dropped by another
/// thread-local's destructor at the thread's exit.
static DETACHED_AT_EXIT: LazyLock<Term> = LazyLock::new(detached_leaf);

fn detached_leaf() -> Term {
    Term::sentinel()
}

impl Term {
    /// Whether this is the last handle of a node with subterms (a hint, as in [`Term`]'s `Drop`).
    fn is_last_deep_handle(&self) -> bool {
        Arc::strong_count(&self.0) == 1 && self.0.kind.has_subterms()
    }

    /// This handle's node, the handle left on `leaf`.
    fn take_node(&mut self, leaf: &Arc<TermData>) -> Arc<TermData> {
        std::mem::replace(&mut self.0, Arc::clone(leaf))
    }
}

impl TermKind {
    /// Whether the node holds subterms.
    fn has_subterms(&self) -> bool {
        match self {
            Self::And(..) | Self::Injection { .. } => true,
            Self::Application { arguments, .. } => !arguments.is_empty(),
            Self::Map { entries, rest, .. } => !entries.is_empty() || rest.is_some(),
            Self::List { heads, rest, .. } => !heads.is_empty() || rest.is_some(),
            Self::Set { elements, rest, .. } => !elements.is_empty() || rest.is_some(),
            Self::DomainValue { .. } | Self::Variable(_) => false,
        }
    }

    /// Whether some subterm is the last handle of a node with subterms: the only case in which
    /// the glue, dropping this node's subterms, would go on to drop a node below them.
    fn owns_deep_subterm(&self) -> bool {
        let deep = Term::is_last_deep_handle;
        match self {
            Self::And(left, right) => deep(left) || deep(right),
            Self::Injection { term, .. } => deep(term),
            Self::Application { arguments, .. } => arguments.iter().any(deep),
            // Whether the entries (elements, items) hold a deep subterm is not stored; when their
            // tree's root is shared, dropping the node only releases it, and otherwise the work
            // list frees the nodes it owns.
            Self::Map { entries, rest, .. } => {
                entries.may_free_items() || rest.as_ref().is_some_and(deep)
            }
            Self::List { heads, rest, .. } => {
                heads.may_free_items()
                    || rest
                        .as_ref()
                        .is_some_and(|(middle, tails)| deep(middle) || tails.may_free_items())
            }
            Self::Set { elements, rest, .. } => {
                elements.may_free_items() || rest.as_ref().is_some_and(deep)
            }
            Self::DomainValue { .. } | Self::Variable(_) => false,
        }
    }

    /// Take the node's subterms apart: the node of each subterm that is the last handle of a
    /// node with subterms is moved to `work`, and every other subterm is dropped here, which
    /// releases a shared node or frees a node without subterms.
    fn into_deep_subterms(self, work: &mut Detached) {
        let mut take = |mut term: Term| {
            if term.is_last_deep_handle() {
                let node = term.take_node(&work.leaf);
                if work.next.is_none() {
                    work.next = Some(node);
                } else {
                    work.rest.push(node);
                }
            }
        };
        match self {
            Self::And(left, right) => {
                take(left);
                take(right);
            }
            Self::Injection { term, .. } => take(term),
            Self::Application { arguments, .. } => arguments.into_iter().for_each(&mut take),
            Self::Map { entries, rest, .. } => {
                entries.dismantle(|(key, value)| {
                    take(key);
                    take(value);
                });
                rest.into_iter().for_each(&mut take);
            }
            Self::List { heads, rest, .. } => {
                heads.dismantle(&mut take);
                if let Some((middle, tails)) = rest {
                    take(middle);
                    tails.dismantle(&mut take);
                }
            }
            Self::Set { elements, rest, .. } => {
                elements.dismantle(&mut take);
                rest.into_iter().for_each(&mut take);
            }
            Self::DomainValue { .. } | Self::Variable(_) => {}
        }
    }
}

/// The most items of a run that [`order_collection`] places by binary search rather than by a
/// general sort: few enough that the rotations stay a small multiple of one pass over the items,
/// and enough for the runs a single insertion, concatenation or update of a collection produces.
const SHORT_RUN: usize = 8;

/// Put the entries of a map or the elements of a set in nondecreasing order, as `slice::sort`
/// does, with the comparisons that order requires.
///
/// A constructor cannot trust its caller's order, so it compares each adjacent pair once
/// (`n - 1` comparisons) to find the longest ordered prefix and check the rest. Ordered items
/// stop there. Two ordered runs one of which has at most [`SHORT_RUN`] items, the shape that a
/// hook inserting or updating one binding hands over, take one binary search per item of the
/// short run and a rotation of the items it passes. Any other shape is sorted. The order is total
/// and items that compare equal are equal, so the result is the vector a sort gives.
///
/// Cost: `n - 1` comparisons for ordered items; for two runs with a short one, at most `n - 1 +
/// SHORT_RUN x (log2 n + 1)` comparisons and `SHORT_RUN x n` moves, where a general sort detects
/// the runs over all items again and merges them; otherwise those of the sort.
fn order_collection<T: Ord>(items: &mut [T]) {
    let Some(descent) = items.windows(2).position(|pair| pair[0] > pair[1]) else {
        return;
    };
    let split = descent + 1;
    let length = items.len();
    let short_prefix = split <= SHORT_RUN;
    if (short_prefix || length - split <= SHORT_RUN)
        && items[split..].windows(2).all(|pair| pair[0] <= pair[1])
    {
        if short_prefix {
            // Invariant: `items[index + 1..]` is ordered; each item of the prefix, last first,
            // moves in front of the first item it precedes there.
            for index in (0..split).rev() {
                let position = items[index + 1..].partition_point(|item| item < &items[index]);
                items[index..=index + position].rotate_left(1);
            }
        } else {
            // Invariant: `items[..index]` is ordered; each item of the suffix moves behind the
            // last item it does not precede there.
            for index in split..length {
                let position = items[..index].partition_point(|item| item <= &items[index]);
                items[position..=index].rotate_right(1);
            }
        }
        return;
    }
    items.sort();
}

impl Term {
    pub fn and(left: Self, right: Self) -> Self {
        Self::new(TermKind::And(left, right))
    }

    pub fn application(
        symbol: Arc<Symbol>,
        sort_arguments: impl Into<Sorts> + AsRef<[Sort]>,
        arguments: Vec<Self>,
    ) -> Self {
        if symbol.is(WellKnownSymbol::Inj)
            && let ([source, target], [argument]) = (sort_arguments.as_ref(), arguments.as_slice())
        {
            return Self::injection(*source, *target, argument.clone());
        }
        let sort_arguments = sort_arguments.into();

        if let Some(collection) = &symbol.attributes.collection {
            return Self::collection_application(
                symbol.clone(),
                sort_arguments,
                arguments,
                collection.clone(),
            );
        }

        Self::application_raw(symbol, sort_arguments, arguments)
    }

    fn application_raw(symbol: Arc<Symbol>, sort_arguments: Sorts, arguments: Vec<Self>) -> Self {
        Self::new(TermKind::Application {
            symbol,
            sort_arguments,
            arguments,
        })
    }

    fn collection_application(
        symbol: Arc<Symbol>,
        sort_arguments: Sorts,
        arguments: Vec<Self>,
        collection: CollectionMetadata,
    ) -> Self {
        match collection {
            CollectionMetadata::Map(definition) => {
                if symbol.name == definition.symbols.unit && arguments.is_empty() {
                    return Self::map(definition, Vec::new(), None);
                }
                if symbol.name == definition.symbols.element
                    && let [key, value] = arguments.as_slice()
                {
                    return Self::map(definition, vec![(key.clone(), value.clone())], None);
                }
                if symbol.name == definition.symbols.concat
                    && let [left, right] = arguments.as_slice()
                {
                    let (left_entries, left_rest) = map_parts(&definition, left);
                    let (right_entries, right_rest) = map_parts(&definition, right);
                    let entries = left_entries.union(&right_entries);
                    let rest = match (left_rest, right_rest) {
                        (None, rest) | (rest, None) => rest,
                        (Some(left), Some(right)) => Some(Self::application_raw(
                            symbol,
                            sort_arguments,
                            vec![left, right],
                        )),
                    };
                    return Self::map_of_items(definition, entries, rest);
                }
            }
            CollectionMetadata::List(definition) => {
                if symbol.name == definition.symbols.unit && arguments.is_empty() {
                    return Self::list(definition, Vec::new(), None);
                }
                if symbol.name == definition.symbols.element
                    && let [element] = arguments.as_slice()
                {
                    return Self::list(definition, vec![element.clone()], None);
                }
                if symbol.name == definition.symbols.concat
                    && let [left, right] = arguments.as_slice()
                {
                    return combine_lists(
                        definition,
                        symbol,
                        sort_arguments,
                        left.clone(),
                        right.clone(),
                    );
                }
            }
            CollectionMetadata::Set(definition) => {
                if symbol.name == definition.symbols.unit && arguments.is_empty() {
                    return Self::set(definition, Vec::new(), None);
                }
                if symbol.name == definition.symbols.element
                    && let [element] = arguments.as_slice()
                {
                    return Self::set(definition, vec![element.clone()], None);
                }
                if symbol.name == definition.symbols.concat
                    && let [left, right] = arguments.as_slice()
                {
                    return combine_sets(
                        definition,
                        symbol,
                        sort_arguments,
                        left.clone(),
                        right.clone(),
                    );
                }
            }
        }
        Self::application_raw(symbol, sort_arguments, arguments)
    }

    /// The domain value of `sort` that `value` names, stored in the canonical text of `kind`,
    /// so that two domain values of one sort are the same term exactly when they denote the
    /// same element. `kind` alone decides the canonicalization; the sort's name is not read
    /// again. This is the one function that builds a domain value (`shared_domain_value_contract`
    /// C3): a caller with a definition passes the kind of the sort's hook
    /// ([`crate::definition::BackendDefinition::domain_kind`]), and a hook that returns a value
    /// of its own builtin passes that builtin's kind. Each caller is a row of the route table that
    /// `domain::tests::every_domain_value_is_built_by_a_listed_route` checks.
    ///
    /// The construction is noted for the checks of [`domain`]: while a hook evaluation records
    /// its constructions, the evaluation entry compares each kind with the one the definition
    /// gives the value's sort, and under a definition scope a debug build asserts it.
    pub(crate) fn domain_value_of(
        kind: DomainKind,
        sort: Sort,
        value: impl Into<KoreString>,
    ) -> Self {
        let value = canonical_text(kind, &sort, value.into());
        let marks = DomainMarks::of(kind, &value);
        let term = Self::new_domain_value(sort, value, marks);
        domain::note_construction(&term, kind);
        term
    }

    /// [`Self::domain_value_of`] for a text that is already the canonical text of `kind`, as a
    /// hook writes its own builtin's values (the Float hooks' `canonical_f32`/`canonical_f64`):
    /// the canonicalizer is not run again. A debug build asserts that the text is its fixed point.
    pub(crate) fn domain_value_of_canonical(
        kind: DomainKind,
        sort: Sort,
        value: impl Into<KoreString>,
    ) -> Self {
        let value = value.into();
        debug_assert!(
            canonical_text(kind, &sort, value.clone()) == value,
            "{value:?} is not in the canonical text of {kind:?}"
        );
        let marks = DomainMarks::of(kind, &value);
        let term = Self::new_domain_value(sort, value, marks);
        domain::note_construction(&term, kind);
        term
    }

    /// The domain value of the machine-integer sort `sort` whose unsigned residue is `residue`,
    /// in `[0, 2^W)` for the width `W` the sort names, as the `MINT` hooks write their results.
    /// Its text is written from the integer in the canonical form `<residue>p<D>`, `D` the digits
    /// of the sort's width argument as written, so the canonicalizer, which would parse that
    /// decimal back (a cost quadratic in its length), is not run.
    pub(crate) fn mint_of_residue(sort: Sort, residue: &BigUint) -> Self {
        let width = mint_width(&sort).expect("a machine-integer sort of a numeral width");
        let digits = mint_width_digits(&sort).expect("a machine-integer sort of a numeral width");
        debug_assert!(
            match width {
                MIntWidth::Bits(bits) => residue.bits() <= bits,
                MIntWidth::Unrepresentable => true,
                MIntWidth::NoWidth => false,
            },
            "{residue} is no residue of {sort:?}"
        );
        let value = format!("{residue}p{digits}").into();
        let term = Self::new_domain_value(sort, value, DomainMarks::NONE);
        domain::note_construction(&term, DomainKind::MInt(width));
        term
    }

    /// The `Int` domain value of `value`, at the sort `SortInt` (`shared_domain_value_contract`
    /// C2). It is a value of that sort only where the definition hooks `SortInt` `INT.Int`
    /// (`BackendDefinition::reads_as`): the kind is the hook's, never the name's, and an
    /// unhooked `SortInt` holds hookless literals, not integers (kk:t405-hook-attribute D), so a
    /// caller building a term for a definition asks that first.
    pub fn int(value: impl Into<BigInt>) -> Self {
        Self::domain_value_of(
            DomainKind::Int,
            Sort::builtin(BuiltinSort::Int),
            value.into().to_string(),
        )
    }

    /// [`Self::int`] of a machine integer, written without a `BigInt`: the decimal digits of its
    /// magnitude, after a `-` when it is negative, which is the canonical `Int` text (no sign
    /// for zero or a positive value, no leading zero), so the canonicalizer is not run again.
    pub(crate) fn small_int(value: i64) -> Self {
        // `i64::MIN` has 19 digits; with its sign, 20 bytes.
        let mut text = [0_u8; 20];
        let mut start = text.len();
        let mut magnitude = value.unsigned_abs();
        loop {
            start -= 1;
            text[start] = b'0' + (magnitude % 10) as u8;
            magnitude /= 10;
            if magnitude == 0 {
                break;
            }
        }
        if value < 0 {
            start -= 1;
            text[start] = b'-';
        }
        Self::domain_value_of_canonical(
            DomainKind::Int,
            Sort::builtin(BuiltinSort::Int),
            KoreString::from_bytes(&text[start..]),
        )
    }

    /// The `Bool` domain value `true` or `false`, at the sort `SortBool`. It is a Boolean of that
    /// sort only where the definition hooks `SortBool` `BOOL.Bool` (`BackendDefinition::reads_as`):
    /// at an unhooked `SortBool` the texts `true` and `false` are hookless literals, not Booleans
    /// (kk:t405-hook-attribute D), and this value, built with the kind `Bool`, is none of them.
    pub fn bool(value: bool) -> Self {
        Self::domain_value_of(
            DomainKind::Bool,
            Sort::builtin(BuiltinSort::Bool),
            if value { "true" } else { "false" },
        )
    }

    /// The `String` domain value of the code points of `value`, at the sort `SortString`, stored
    /// as their UTF-8 (`LiteralEncoding::Utf8`). It is a value of a definition whose `SortString`
    /// is hooked `STRING.String`.
    pub fn string(value: impl AsRef<str>) -> Self {
        Self::domain_value_of(
            DomainKind::String,
            Sort::builtin(BuiltinSort::String),
            value.as_ref(),
        )
    }

    /// The `Bytes` domain value of `value`, at the sort `SortBytes`, stored one byte per code
    /// point (`LiteralEncoding::Bytes`). It is a value of a definition whose `SortBytes` is
    /// hooked `BYTES.Bytes`.
    pub fn bytes(value: impl Into<Arc<[u8]>>) -> Self {
        Self::domain_value_of(
            DomainKind::Bytes,
            Sort::builtin(BuiltinSort::Bytes),
            KoreString::from_bytes(value),
        )
    }

    /// The domain value of `sort` that `value` names under the declarations `facts` states: built
    /// with the kind they give the sort ([`DomainKind::of_declared_sort`]), validated for it and
    /// stored in its canonical text, as a definition reads a literal `\dv{sort}(value)` at load.
    /// So `07` at a sort hooked `INT.Int` is `7`, and a text at a token sort (`Id`) is itself.
    ///
    /// `None` when the sort has no kind there (it has no domain values, or it is hooked
    /// `MINT.MInt` and names no width), when `value` names no element of the sort, and when the
    /// element's canonical text is beyond a bound of k-rust: no domain value of `sort` is that
    /// text. `value` is the payload a KORE literal of the sort carries, in the encoding of the
    /// sort's name (`LiteralEncoding::of_domain_value`).
    ///
    /// This is how a caller without a loaded definition, such as the frontend's constant fold,
    /// builds the arguments of an application it evaluates with
    /// [`crate::builtin::evaluate_declared`].
    pub fn domain_value_in(
        facts: &dyn crate::builtin::DeclarationFacts<Sort = Sort>,
        sort: Sort,
        value: impl Into<KoreString>,
    ) -> Option<Self> {
        let value = value.into();
        let kind = facts.domain_kind(&sort)?;
        domain::validate_text(kind, &sort, &value).ok()?;
        Some(Self::domain_value_of(kind, sort, value))
    }

    /// The domain value of `sort` holding `value` as given, without a kind: not validated and
    /// not canonicalized. For tests that build values without a definition (the backend's and
    /// the k-rust crate's test suites, the term generators, the hook-model harness);
    /// it exists only in test builds and with the test-only feature `raw-domain-values`, which
    /// no normal build enables. A library caller builds a domain value with
    /// [`crate::definition::BackendDefinition::domain_value`] or a fixed-sort constructor
    /// ([`Term::int`], [`Term::bool`], [`Term::string`], [`Term::bytes`]).
    #[cfg(any(test, feature = "raw-domain-values"))]
    pub fn raw_domain_value(sort: Sort, value: impl Into<KoreString>) -> Self {
        Self::new_domain_value(sort, value.into(), DomainMarks::NONE)
    }

    /// Whether some node of this term is a hookless literal
    /// ([`TermAttributes::holds_hookless_literal`]).
    #[inline]
    pub fn holds_hookless_literal(&self) -> bool {
        self.attributes().holds_hookless_literal()
    }

    /// Whether some node of this term is a Float value whose identity rests on a reading
    /// ([`TermAttributes::holds_reading_float`]).
    #[inline]
    pub fn holds_reading_float(&self) -> bool {
        self.attributes().holds_reading_float()
    }

    /// Whether some node of this term is a domain value whose separation from another of a
    /// different text rests on a reading: a hookless literal or a reading-dependent Float value
    /// ([`head::ReadingPair`]). A step that separates two terms by their spelling alone holds in
    /// every reading only where neither does.
    #[inline]
    pub fn holds_reading_pair_value(&self) -> bool {
        let attributes = self.attributes();
        attributes.hookless_literal || attributes.reading_float
    }

    /// The leaf a dropped handle is left on ([`DETACHED`]): no value of any sort.
    fn sentinel() -> Self {
        Self::new_domain_value(
            Sort::variable(Name::from("")),
            KoreString::from(""),
            DomainMarks::NONE,
        )
    }

    pub fn variable(variable: Variable) -> Self {
        Self::new(TermKind::Variable(variable))
    }

    pub fn injection(source: Sort, target: Sort, term: Self) -> Self {
        if let TermKind::Injection {
            source: inner_source,
            target: inner_target,
            term: inner,
        } = term.kind()
            && &source == inner_target
        {
            return Self::injection(*inner_source, target, inner.clone());
        }
        Self::new(TermKind::Injection {
            source,
            target,
            term,
        })
    }

    /// The map binding the keys of `entries` and of `rest`, its entries sorted by `(key, value)`.
    ///
    /// Map concatenation is nilpotent on keys: `(K |-> V1) (K |-> V2)` is `\bottom` whether or
    /// not `V1` and `V2` are equal, because a map binds each key once (the update is `M[K <- V]`).
    /// So this constructor keeps a key bound twice, with the same value or not, and the repeat
    /// stays visible to definedness (`ceil_term` emits `\not(K = K)`), to matching
    /// (`FailReason::DuplicateKeys`), to the hooks, and to the simplifier, which reports the map
    /// as `\bottom`. A caller that builds a map from bindings that may repeat a key with intent
    /// to overwrite (`MAP.updateAll`) resolves the repeats itself.
    ///
    /// A map term holds its entries in a persistent tree ([`Items`]). The `k` entries given are
    /// ordered (`order_collection`); when `rest` is a map of the same definition, they are
    /// united with its tree, which copies only the nodes whose range receives one of them
    /// (`O(k log(n/k + 1))` nodes for an `n`-entry rest) and shares the others, and otherwise
    /// they are loaded into a new tree. The map's attributes are read from the root's summary,
    /// not from the entries, so adding one binding to an `n`-entry map costs `O(log n)` nodes.
    pub fn map(
        definition: Arc<MapDefinition>,
        mut entries: Vec<(Self, Self)>,
        rest: Option<Self>,
    ) -> Self {
        order_collection(&mut entries);
        Self::map_of_items(definition, Items::from_vec(entries), rest)
    }

    /// [`Term::map`] of entries already in its order, as a tree: the tree is kept, or united
    /// with a map rest's, without reading its entries.
    pub(crate) fn map_of_items(
        definition: Arc<MapDefinition>,
        entries: Items<(Self, Self)>,
        rest: Option<Self>,
    ) -> Self {
        let (entries, rest) = match rest {
            Some(rest) => match rest.kind() {
                TermKind::Map {
                    definition: nested,
                    entries: nested_entries,
                    rest: nested_rest,
                } if nested == &definition => (nested_entries.union(&entries), nested_rest.clone()),
                _ => (entries, Some(rest)),
            },
            None => (entries, None),
        };
        if entries.is_empty()
            && let Some(rest) = rest
        {
            return rest;
        }
        Self::new(TermKind::Map {
            definition,
            entries,
            rest,
        })
    }

    /// The list of `heads`, then `rest`'s middle term and its `tails`, flattened: a middle that
    /// is a list of the same definition contributes its own heads, middle and tails, and a list
    /// that is only a middle term is that term.
    ///
    /// A list term holds its heads and tails in persistent trees ([`Items`]), ordered by
    /// position: flattening a list middle joins its trees with the ones given
    /// (`Term::list_of_items`), so appending one item to an `n`-item list costs `O(log n)`
    /// nodes, and the list's attributes are read from the trees' root summaries.
    pub fn list(
        definition: Arc<ListDefinition>,
        heads: Vec<Self>,
        rest: Option<(Self, Vec<Self>)>,
    ) -> Self {
        Self::list_of_items(
            definition,
            Items::from_vec(heads),
            rest.map(|(middle, tails)| (middle, Items::from_vec(tails))),
        )
    }

    /// [`Term::list`] of trees of items: a list middle of the same definition is flattened by
    /// joining its heads after `heads` and its tails before `tails` (or, without a middle of its
    /// own, all of them into one sequence), `O(log n)` nodes per join, without reading the
    /// items.
    pub(crate) fn list_of_items(
        definition: Arc<ListDefinition>,
        heads: Items<Self>,
        rest: Option<(Self, Items<Self>)>,
    ) -> Self {
        let (heads, rest) = match rest {
            Some((middle, tails)) => match middle.kind() {
                TermKind::List {
                    definition: nested,
                    heads: nested_heads,
                    rest: nested_rest,
                } if nested == &definition => {
                    let heads = heads.join(nested_heads);
                    match nested_rest {
                        Some((nested_middle, nested_tails)) => (
                            heads,
                            Some((nested_middle.clone(), nested_tails.join(&tails))),
                        ),
                        None => (heads.join(&tails), None),
                    }
                }
                _ => (heads, Some((middle, tails))),
            },
            None => (heads, None),
        };
        if heads.is_empty()
            && let Some((middle, tails)) = &rest
            && tails.is_empty()
        {
            return middle.clone();
        }
        Self::new(TermKind::List {
            definition,
            heads,
            rest,
        })
    }

    /// The set holding `elements` and the elements of `rest`, sorted.
    ///
    /// Set concatenation is nilpotent: `SetItem(X) SetItem(X)` is `\bottom`, not `SetItem(X)`;
    /// the union is `|Set`. So this constructor keeps an element that occurs twice, as
    /// `Term::map` keeps a repeated key, and the repeat stays visible to definedness
    /// (`ceil_term` emits `\not(X = X)` for it), to matching (`FailReason::DuplicateKeys`) and
    /// to the hooks (a hooked application with such an argument is `\bottom`), and to the
    /// simplifier, which reports the set as `\bottom` where it is built. A caller that
    /// builds a set from a collection that may repeat an element (`SET.list2set`) removes the
    /// repeats itself.
    ///
    /// A set term holds its elements in a persistent tree ([`Items`]), as a map its entries: the
    /// `k` elements given are ordered (`order_collection`) and united with the tree of a rest
    /// that is a set of the same definition, or loaded into a new tree otherwise
    /// (`Term::set_of_items`), and the set's attributes are read from the root's
    /// summary.
    pub fn set(
        definition: Arc<SetDefinition>,
        mut elements: Vec<Self>,
        rest: Option<Self>,
    ) -> Self {
        order_collection(&mut elements);
        Self::set_of_items(definition, Items::from_vec(elements), rest)
    }

    /// [`Term::set`] of elements already in its order, as a tree: the tree is kept, or united
    /// with a set rest's, without reading its elements. United with an `n`-element rest, `k`
    /// elements copy the `O(k log(n/k + 1))` nodes whose range receives one of them and share
    /// the others, so adding one element to a set costs `O(log n)` nodes.
    pub(crate) fn set_of_items(
        definition: Arc<SetDefinition>,
        elements: Items<Self>,
        rest: Option<Self>,
    ) -> Self {
        let (elements, rest) = match rest {
            Some(rest) => match rest.kind() {
                TermKind::Set {
                    definition: nested,
                    elements: nested_elements,
                    rest: nested_rest,
                } if nested == &definition => {
                    (nested_elements.union(&elements), nested_rest.clone())
                }
                _ => (elements, Some(rest)),
            },
            None => (elements, None),
        };
        if elements.is_empty()
            && let Some(rest) = rest
        {
            return rest;
        }
        Self::new(TermKind::Set {
            definition,
            elements,
            rest,
        })
    }

    /// The least element this internal set holds twice, if any. Such a set is `\bottom`
    /// (`Term::set`); the elements are sorted, so a repeat is adjacent, and the summary of the
    /// elements says whether there is one.
    pub(crate) fn repeated_set_element(&self) -> Option<&Self> {
        let TermKind::Set { elements, .. } = self.kind() else {
            return None;
        };
        if !elements.summary().collision {
            return None;
        }
        elements
            .iter()
            .zip(elements.iter().skip(1))
            .find(|(left, right)| left == right)
            .map(|(left, _)| left)
    }

    /// The least key this internal map binds twice, with the same or a different value, if
    /// any. Such a map is `\bottom` (`Term::map`); the entries are sorted, so a repeat is
    /// adjacent, and the summary of the entries says whether there is one.
    pub(crate) fn repeated_map_key(&self) -> Option<&Self> {
        let TermKind::Map { entries, .. } = self.kind() else {
            return None;
        };
        if !entries.summary().collision {
            return None;
        }
        entries
            .iter()
            .zip(entries.iter().skip(1))
            .find(|(left, right)| left.0 == right.0)
            .map(|(left, _)| &left.0)
    }

    /// The least element (set) or key (map) this internal collection holds twice, if any: the
    /// syntactic repeat that makes it `\bottom` (`Term::set`, `Term::map`).
    pub(crate) fn repeated_collection_key(&self) -> Option<&Self> {
        self.repeated_set_element()
            .or_else(|| self.repeated_map_key())
    }

    pub fn kind(&self) -> &TermKind {
        &self.0.kind
    }

    pub fn attributes(&self) -> &TermAttributes {
        &self.0.attributes
    }

    /// The first conjunct of this term: the term itself unless it is a conjunction `l /\ r`,
    /// and the first conjunct of `l` if it is, so never a conjunction. Stored per node
    /// (`Term::allocate`), so reading it takes O(1) whatever the shape of a chain of
    /// conjunctions.
    ///
    /// Where `⌈self⌉` holds and `self` holds no set variable, `self` and its first conjunct
    /// denote one element: each conjunct of `l /\ r` denotes at most one element, and `l /\ r`
    /// denotes the element both share. So a conjunction's definedness need only relate its sides'
    /// first conjuncts (`definedness::and_side`), as `simplify::without_term_conjunctions`
    /// does when it replaces a conjunction by its first conjunct.
    pub fn first_conjunct(&self) -> &Term {
        self.0.attributes.first_conjunct.as_ref().unwrap_or(self)
    }

    /// Return this term with the simplifier's fixed-point cache set.
    ///
    /// Construction deliberately leaves equation-headed applications unevaluated. The only
    /// caller is `simplify::simplify_root`, and the bit it sets on an application carries this
    /// invariant: the application is ground, its arguments carry the bit, and no equation of the
    /// definition applies to it, on any path. The [`head::NormalFormCertificate`] it must pass
    /// states the last part. It is built from complete equation selection
    /// (`BackendDefinition::equation_selection_complete`) and from the function and
    /// simplification scans (`simplify::scan::scan_term_theory`), each of which ended
    /// `NotApplicable`: every equation selection offers the head, or a bare variable, was
    /// tried, and each attempt was one of:
    ///
    /// - a failed equation match (`MatchResult::refutation`); or
    /// - a collection match that has no solution (`CollectionMatches::NoSolution`).
    ///
    /// Both are failed matches of the left-hand side against a ground term. They read no path
    /// condition, and a ground term is its only instance, so the equation applies to no instance.
    /// An attempt that would weaken this carries no failed match, so it cannot be
    /// `NotApplicable` in a term-theory scan, and it withholds the certificate:
    ///
    /// - an undecided `requires` blocks the scan;
    /// - a `requires` refuted under the path condition is context dependent;
    /// - an equation that matched but that the evaluator does not use is `Unused`. That covers a
    ///   `concrete` or `symbolic` rejection, a binding outside the left-hand side, and a
    ///   predicate right-hand side. The equation still holds, so the term may equal its
    ///   right-hand side.
    ///
    /// Equations the selection does not offer fail to match the application, with two
    /// exceptions: a simplification axiom whose left-hand side is an `\and` of term patterns
    /// (filed in the predicate theory, so the term simplifier never tries it), and a term-theory
    /// entry indexed `TermIndex::And`. A definition holding either gives no `SelectionComplete`
    /// and so no certificate. So "no offered equation matched" means "no equation of the
    /// definition matched". A budget stop or an unsupported hook leaves a child or the root
    /// unmarked. The mark also certifies the value ([`TermAttributes::value_claimed`]) when
    /// the certificate says every failure was about the value too and the arguments' values are
    /// certified; structural distinctness, apartness and definedness read that, not the mark.
    ///
    /// The structural conditions (the term is a ground application of an equation head or an
    /// overloaded symbol whose arguments carry the bit) are the caller's
    /// (`simplify::cacheable_equation_head`) and are checked here in debug builds. Under
    /// `check-normal-forms` the term is checked against every term equation of the definition
    /// (`term::head::check`), which panics when one surely matches it at its root.
    pub(crate) fn with_evaluated_cache(
        &self,
        definition: &crate::definition::BackendDefinition,
        certificate: head::NormalFormCertificate,
    ) -> Self {
        #[cfg(feature = "check-normal-forms")]
        head::check::assert_no_equation_matches(
            definition,
            self,
            head::check::Claim::EvaluatedMark,
        );
        debug_assert!(
            self.attributes().variables.is_empty(),
            "the evaluated mark is certified only on a ground term"
        );
        debug_assert!(
            matches!(
                self.kind(),
                TermKind::Application { symbol, arguments, .. }
                    if (symbol.attributes.head_role() == HeadRole::EquationHead
                        || definition.overloads().is_overloaded(&symbol.name))
                        && arguments.iter().all(|argument| argument.attributes().evaluated)
            ),
            "the evaluated mark is certified only on an equation-head or overloaded application \
             whose arguments carry the mark"
        );
        // The mark caches that no equation applies, which is operational. It certifies a value
        // only at a head whose normal forms are rigid: a plain `anywhere` application to which
        // no equation applies may still denote another normal form's value (`kk:t490`). The bit
        // is stored under kk:t397's reading `functional-axiom` and asked where it is read
        // (`TermAttributes::value_claimed`, the attribute `rigidity_reading`), so a term marked in
        // one scope claims nothing in another that does not take the reading.
        let rigid = match self.kind() {
            TermKind::Application { symbol, .. } => {
                symbol.attributes.head_role() != HeadRole::EquationHead
                    || symbol
                        .attributes
                        .rigid_normal_forms_under_functional_axiom()
            }
            _ => true,
        };
        self.marked_evaluated(certificate.certifies_values() && rigid)
    }

    /// Return this term with the `evaluated` bit set, without the simplifier's certificate: a
    /// unit-test fixture, including marks the simplifier never sets, for the mark's readers.
    #[cfg(test)]
    pub(crate) fn with_evaluated_mark_for_test(&self) -> Self {
        self.marked_evaluated(true)
    }

    /// `value`: whether the mark certifies the value too ([`TermAttributes::value_claimed`]).
    fn marked_evaluated(&self, value: bool) -> Self {
        if self.attributes().evaluated {
            return self.clone();
        }
        Self::allocate(TermAllocation::Marked(self, value))
    }

    /// Whether two handles share the same immutable term allocation.
    pub(crate) fn ptr_eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }

    /// This node's identity, which keeps its address reserved without keeping the term alive.
    pub(crate) fn identity(&self) -> NodeIdentity {
        NodeIdentity(Arc::downgrade(&self.0))
    }

    #[cfg(feature = "measure")]
    pub fn allocation_identity(&self) -> usize {
        Arc::as_ptr(&self.0) as usize
    }

    /// Identity while a borrowed graph is alive; unlike `identity`, retains no weak handle.
    pub(crate) fn node_address(&self) -> usize {
        Arc::as_ptr(&self.0) as usize
    }

    /// Transform the immediate children and preserve this term when every child is unchanged.
    ///
    /// Constructors recompute their synthetic attributes when a child changes. Keeping the
    /// original allocation otherwise avoids both that work and structural equality walks in
    /// callers that descend to a fixed point.
    pub(crate) fn try_map_children<E>(
        &self,
        mut transform: impl FnMut(&Self) -> Result<Self, E>,
    ) -> Result<Self, E> {
        let mapped = match self.kind() {
            TermKind::And(left, right) => {
                let new_left = transform(left)?;
                let new_right = transform(right)?;
                if left.ptr_eq(&new_left) && right.ptr_eq(&new_right) {
                    return Ok(self.clone());
                }
                Self::and(new_left, new_right)
            }
            TermKind::Application {
                symbol,
                sort_arguments,
                arguments,
            } => {
                let new_arguments = arguments
                    .iter()
                    .map(&mut transform)
                    .collect::<Result<Vec<_>, _>>()?;
                if arguments
                    .iter()
                    .zip(&new_arguments)
                    .all(|(old, new)| old.ptr_eq(new))
                {
                    return Ok(self.clone());
                }
                Self::application(symbol.clone(), *sort_arguments, new_arguments)
            }
            TermKind::Injection {
                source,
                target,
                term,
            } => {
                let new_term = transform(term)?;
                if term.ptr_eq(&new_term) {
                    return Ok(self.clone());
                }
                Self::injection(*source, *target, new_term)
            }
            TermKind::Map {
                definition,
                entries,
                rest,
            } => {
                let new_entries = entries
                    .iter()
                    .map(|(key, value)| Ok((transform(key)?, transform(value)?)))
                    .collect::<Result<Vec<_>, E>>()?;
                let new_rest = rest.as_ref().map(&mut transform).transpose()?;
                if entries.iter().zip(&new_entries).all(
                    |((old_key, old_value), (new_key, new_value))| {
                        old_key.ptr_eq(new_key) && old_value.ptr_eq(new_value)
                    },
                ) && options_ptr_eq(rest.as_ref(), new_rest.as_ref())
                {
                    return Ok(self.clone());
                }
                Self::map(definition.clone(), new_entries, new_rest)
            }
            TermKind::List {
                definition,
                heads,
                rest,
            } => {
                let new_heads = heads
                    .iter()
                    .map(&mut transform)
                    .collect::<Result<Vec<_>, _>>()?;
                let new_rest = rest
                    .as_ref()
                    .map(|(middle, tails)| {
                        Ok((
                            transform(middle)?,
                            tails
                                .iter()
                                .map(&mut transform)
                                .collect::<Result<Vec<_>, E>>()?,
                        ))
                    })
                    .transpose()?;
                let rest_unchanged = match (rest, &new_rest) {
                    (None, None) => true,
                    (Some((old_middle, old_tails)), Some((new_middle, new_tails))) => {
                        old_middle.ptr_eq(new_middle)
                            && old_tails
                                .iter()
                                .zip(new_tails)
                                .all(|(old, new)| old.ptr_eq(new))
                    }
                    _ => false,
                };
                if heads
                    .iter()
                    .zip(&new_heads)
                    .all(|(old, new)| old.ptr_eq(new))
                    && rest_unchanged
                {
                    return Ok(self.clone());
                }
                Self::list(definition.clone(), new_heads, new_rest)
            }
            TermKind::Set {
                definition,
                elements,
                rest,
            } => {
                let new_elements = elements
                    .iter()
                    .map(&mut transform)
                    .collect::<Result<Vec<_>, _>>()?;
                let new_rest = rest.as_ref().map(&mut transform).transpose()?;
                if elements
                    .iter()
                    .zip(&new_elements)
                    .all(|(old, new)| old.ptr_eq(new))
                    && options_ptr_eq(rest.as_ref(), new_rest.as_ref())
                {
                    return Ok(self.clone());
                }
                Self::set(definition.clone(), new_elements, new_rest)
            }
            TermKind::DomainValue { .. } | TermKind::Variable(_) => return Ok(self.clone()),
        };
        Ok(mapped)
    }

    /// Visit application symbols in preorder, including applications nested in collections.
    ///
    /// The walk keeps its pending terms on the heap, not the native stack: its callers include
    /// the coverage watch on every state a run visits (`k_rust::whole_text::state_watch`), which
    /// runs outside the stack the run measures, so a recursion here as deep as the state would
    /// overflow the calling thread's stack instead of meeting the run's stack stop.
    pub fn visit_symbols(&self, visitor: &mut impl FnMut(&Symbol)) {
        let mut pending = vec![self];
        while let Some(term) = pending.pop() {
            match term.kind() {
                TermKind::Application {
                    symbol, arguments, ..
                } => {
                    visitor(symbol);
                    pending.extend(arguments.iter().rev());
                }
                TermKind::And(left, right) => pending.extend([right, left]),
                TermKind::Injection { term, .. } => pending.push(term),
                TermKind::DomainValue { .. } | TermKind::Variable(_) => {}
                kind @ (TermKind::Map { .. } | TermKind::List { .. } | TermKind::Set { .. }) => {
                    pending.extend(immediate_children(kind).into_iter().rev());
                }
            }
        }
    }

    /// Return the first preprocessing symbol that survived into an internal executable term.
    ///
    /// The stored `has_macro_or_alias` attribute is false exactly when the walk would find
    /// nothing (`tests::walk_flags` checks it), so the walk runs only when it will report a
    /// symbol, and the symbol it reports is unchanged.
    pub fn macro_or_alias_symbol(&self) -> Option<Name> {
        if !self.attributes().has_macro_or_alias() {
            return None;
        }
        self.first_macro_or_alias_symbol()
    }

    /// The first symbol with `macro_or_alias` in the preorder of `visit_symbols`: the walk that
    /// `macro_or_alias_symbol` guards.
    pub(crate) fn first_macro_or_alias_symbol(&self) -> Option<Name> {
        let mut found = None;
        self.visit_symbols(&mut |symbol| {
            if found.is_none() && symbol.attributes.macro_or_alias {
                found = Some(symbol.name.clone());
            }
        });
        found
    }

    /// Whether this term is concrete once equation normalization has reached a fixed point.
    ///
    /// K emits overloaded productions and productions with anywhere equations without the
    /// `constructor` attribute.  Once equation normalization has reached a fixed point, a
    /// variable-free application of one of those symbols is nevertheless a concrete program
    /// fragment: it must not make an otherwise ground configuration eligible for narrowing.
    /// Ordinary function applications remain symbolic even when they are ground.
    pub fn concrete_after_normalization(&self) -> bool {
        self.attributes().concrete_after_normalization
    }

    /// Whether two ground terms are structurally distinct: `true` is a proof that they denote
    /// different values, for any ground terms, however they were built.
    ///
    /// Only heads whose application is known to be a normal form decide: a domain value, a
    /// free-constructor application ([`HeadRole::FreeConstructor`]: its declaration admits no
    /// equation that identifies its applications), a sort injection, and
    /// an application of an `anywhere` production that the simplifier certified as a normal form
    /// by setting its `evaluated` bit (`Self::with_evaluated_cache`: every equation that may
    /// apply to it was scanned and found inapplicable independently of the path condition, and
    /// its arguments are certified too). Distinct normal forms are distinct values, so two
    /// such heads that differ refute the equality, and equal heads of a free symbol refute it
    /// when some pair of arguments is distinct. The argument does not depend on the `injective`
    /// attribute.
    ///
    /// An `anywhere` application without the certificate decides nothing, even when it is
    /// ground: [`Self::concrete_after_normalization`] is a shape, not evidence that no equation
    /// applies, and an anywhere equation `wrap(s(z)) = wrap(z)` makes the ground `wrap(s(z))`
    /// equal to `wrap(z)` and possibly to a term with another head. Terms containing ordinary
    /// function applications, variables, or collections are never decided here, nor are
    /// applications of a macro or alias, whose value is an expansion the definition does not
    /// describe.
    ///
    /// Two injections from different source sorts decide nothing here; see
    /// `Self::structurally_distinct_with` for a caller that can compare the sorts.
    ///
    /// Different values are asked of two terms one of which has a value: a pair neither side of
    /// which is `ceil_free`, such as `c(g)` and `d(g)` with `g` a plain constant whose value no
    /// sentence states, decides nothing, since both are `\bottom` where `g` is
    /// (`Self::structurally_distinct_with`).
    pub fn structurally_distinct_after_normalization(&self, other: &Self) -> bool {
        self.structurally_distinct_with(other, &|_, _| InjectionComparison::Undecided)
            .is_some()
    }

    /// Whether two different constructor-like terms ([`TermAttributes::constructor_like`]) may
    /// be read as different values. Their difference is read through the positions where they
    /// differ: an ordinary root clash or a different literal separates them in every reading
    /// of kk:t407-overload-uncovered, while a difference only at or below an application of a
    /// production of a ruled overload family separates them by `overload-equal`'s
    /// distinctness, or its injectivity, at uncovered arguments, which is made only where the
    /// family's reading separates ([`crate::open_point::separates_overload_family`], which
    /// records the reading or names the point). A collection that differs is read as one
    /// position, the row's where either holds such an application.
    ///
    /// A position's separation may also rest on a free constructor's no confusion, its
    /// distinctness at a clash or its injectivity at a decomposition the walk went through to
    /// reach the position. Where only `constructor{}()` states it, no written sentence
    /// ([`head::ConstructorGround::AttributeOnly`]), the position separates the terms only under
    /// kk:t396-ctor-attribute-alone's `constructors-unless-equated` (ruling a8), asked only where
    /// no position separates them reading nothing
    /// ([`crate::open_point::rests_on_constructors_unless_equated`]: recorded in default mode, a
    /// stop in strict mode, withheld outside a run); not read, the terms are not separated here,
    /// which holds in every reading. A position whose route the default states nothing of
    /// ([`head::ConstructorGround::DefaultStatesNothing`]) separates nothing and asks nothing:
    /// where no other does, the answer is undecided, and an undecided answer records no
    /// reading and stops nowhere (k-rust-a8's ruling Q-O4 of 2026-12-04), as the matcher's
    /// written lift route leaves such a pair (`Matcher::written_lifts_apart`).
    ///
    /// A position that is kk:t764-array-sort's pair ([`array_pair`]) is apart only under
    /// `representations`; where no other position separates the terms its point is asked
    /// ([`head::ReadingPair::ArrayRepresentations`]), which separates nothing under the
    /// registry's `rest`.
    pub(crate) fn constructor_like_terms_separate(&self, other: &Self) -> bool {
        let Some(difference) = constructor_like_difference(self, other) else {
            return true;
        };
        Self::constructor_like_difference_separates(&difference)
            || (difference.array_pair
                && head::ReadingPair::ArrayRepresentations
                    .separates()
                    .is_some())
    }

    /// The ground on which two different constructor-like terms are apart, for a reader that
    /// holds a refutation resting on their difference back and asks its reading when it
    /// concludes (the matcher's absent key or element, and its variable bound twice). One
    /// position that separates them suffices, so the strongest ground a position gives is kept
    /// ([`constructor_like_difference`]):
    /// - `None` where some position separates them in every reading of
    ///   kk:t396-ctor-attribute-alone and kk:t407-overload-uncovered, and where they differ
    ///   through an overload family's row that separates them, asked here as
    ///   [`Self::constructor_like_terms_separate`] asks it;
    /// - [`head::ConstructorGround::AttributeOnly`] where some position separates them under
    ///   `constructors-unless-equated` alone;
    /// - [`head::ConstructorGround::DefaultStatesNothing`] where some position would separate
    ///   them under `no-confusion` alone (t396 (11));
    /// - [`head::ConstructorGround::Unstated`] where no position does in any reading: a free
    ///   constructor against a domain value (t396 (13)) or across sorts (t396 (6)). Two equal
    ///   terms, which no position separates, are given this too, and so are two apart only at
    ///   values whose separation rests on a reading (`0.0` against `-0.0`, two hookless
    ///   literals), which a reader taking that reading meets by its own route.
    pub(crate) fn constructor_like_ground(&self, other: &Self) -> Option<head::ConstructorGround> {
        use head::ConstructorGround;
        let difference = constructor_like_difference(self, other)?;
        if difference.on_attribute {
            return Some(ConstructorGround::AttributeOnly);
        }
        if difference.overload.is_some() && Self::constructor_like_difference_separates(&difference)
        {
            return None;
        }
        Some(if difference.default_silent {
            ConstructorGround::DefaultStatesNothing
        } else {
            ConstructorGround::Unstated
        })
    }

    /// [`Self::constructor_like_terms_separate`] at a difference no position separates reading
    /// nothing, by its positions that rest on the attribute or on an overload family's row.
    fn constructor_like_difference_separates(difference: &ConstructorLikeDifference) -> bool {
        // The overload family's route, where the reading of kk:t396 it may rest on was taken
        // (`attribute_read`) or it rests on none.
        let overload = |attribute_read: bool| {
            difference.overload.is_some_and(|(steps, on_attribute)| {
                (attribute_read || !on_attribute)
                    && crate::open_point::separates_overload_family(steps)
            })
        };
        if difference.on_attribute {
            // One ask of kk:t396: read, every route that rests on it is taken.
            return if crate::open_point::rests_on_constructors_unless_equated() {
                true
            } else {
                overload(false)
            };
        }
        if difference
            .overload
            .is_some_and(|(_, on_attribute)| on_attribute)
            && !crate::open_point::rests_on_constructors_unless_equated()
        {
            return false;
        }
        overload(true)
    }

    /// R-ground: restrict symbolic apartness to two concrete terms before minting [`head::Distinct`].
    /// Every subterm of a concrete term is concrete, so this preserves the ground decider's answers.
    ///
    /// R-eq: an [`head::Apart`] pair has disjoint denotations, and two disjoint denotations are
    /// `\equals` exactly where both are empty, so the witness refutes their equality only where
    /// one side is defined on every valuation. A concrete term need not be: a plain application
    /// is a normal form whose value nothing states, so `c(g)` and `d(g)`, or `c(a, g)` and
    /// `c(b, g)` with `a` and `b` stated apart, both denote `\bottom` where `g` does, and are
    /// equal there. Application is pointwise, so an argument with no value leaves the whole term
    /// with none, and the definedness of the pair the search finds apart says nothing about the
    /// enclosing terms; the definedness is asked of the two terms compared. With no definition
    /// at hand it is the stored `ceil_free`, which the definedness walk owes nothing for, or,
    /// where the only obligations are one values resting on `functional{}()` alone, kk:t397's
    /// reading `functional-axiom`, asked in the reader's scope ([`with_one_side_defined`]).
    ///
    /// A route that rests on a free constructor's no confusion that only `constructor{}()`
    /// states, no written sentence ([`head::ConstructorGround::AttributeOnly`]), separates the
    /// pair only under kk:t396-ctor-attribute-alone's `constructors-unless-equated` (ruling a8),
    /// asked once the search found it ([`head::ConstructorGround::separates`]: recorded in
    /// default mode, a stop in strict mode, withheld outside a run); one the default states
    /// nothing of ([`head::ConstructorGround::DefaultStatesNothing`]) separates nothing, after
    /// the same ask.
    #[must_use]
    pub(crate) fn structurally_distinct_with(
        &self,
        other: &Self,
        injections: &dyn Fn(&Self, &Self) -> InjectionComparison,
    ) -> Option<head::Distinct> {
        if !self.concrete_after_normalization() || !other.concrete_after_normalization() {
            return None;
        }
        with_one_side_defined(self, other, || {
            self.apart_with(other, injections)
                .filter(|apart| head::ConstructorGround::separates(apart.constructor_ground()))
        })
        .map(head::Distinct::of_concrete)
    }

    /// The first application in this term, in pre-order, of a constructor whose at most one
    /// value rests on kk:t400-ctor-functional's `one-value`
    /// ([`SymbolAttributes::one_value_rests_on_constructor_reading`]), asking nothing: a step
    /// that reads two occurrences of this term as one element asks the reading of that symbol
    /// ([`SymbolAttributes::constructor_one_value_read`]). A term with no variable-free part to
    /// walk is not skipped: the fact is of the symbols, not of the variables.
    #[must_use]
    pub(crate) fn constructor_resting_on_one_value(&self) -> Option<&Arc<Symbol>> {
        let mut pending = vec![self];
        while let Some(term) = pending.pop() {
            if let TermKind::Application { symbol, .. } = term.kind()
                && symbol.attributes.one_value_rests_on_constructor_reading()
            {
                return Some(symbol);
            }
            let children = immediate_children(term.kind());
            pending.extend(children.into_iter().rev());
        }
        None
    }

    /// What fixes the count of the applications in this term of symbols kk:t400-ctor-functional's
    /// reader's test selects (`SymbolAttributes::t400_selected`), asking nothing: `None` where it
    /// holds none, else the readings `open_point::value_count_reading` chooses at their symbols
    /// ([`WrittenSelectedCount`]). Read of a rewrite rule's right side as written, not of its
    /// instance: a variable there denotes one element at each match, whatever the term the match
    /// bound it to, so only an application the rule writes adds a count of its own to the
    /// successor. Every application is read, not the first: each one's count rests on its own
    /// symbol's reading.
    ///
    /// The join is stored on every node at its build ([`TermAttributes::selected_count`]), so
    /// this reads it without a walk.
    #[must_use]
    pub(crate) fn written_selected_count(&self) -> Option<WrittenSelectedCount> {
        self.attributes().selected_count
    }

    /// [`Self::written_selected_count`] of the applications in this term whose symbol `kept`
    /// holds of: the join of [`WrittenSelectedCount::of`] over them, which the join is
    /// independent of the order of.
    ///
    /// Each subterm's applications that `kept` holds of are among all of its applications, so
    /// what they add is within its stored join ([`TermAttributes::selected_count`]). The walk
    /// passes over a subterm whose stored join is `None` (it holds no selected application) or
    /// adds nothing to the count found so far (each reading it rests on is already counted),
    /// and stops descending a node once its own join adds nothing, its remaining children's
    /// being within it: the count is the one the walk of every node finds. A collection's
    /// children are taken one at a time ([`children_iter`]), so a collection
    /// whose join is reached by its first items is not listed whole.
    fn selected_count_where(&self, kept: &dyn Fn(&Symbol) -> bool) -> Option<WrittenSelectedCount> {
        let within = |count: Option<WrittenSelectedCount>, term: &Term| match (
            count,
            term.attributes().selected_count,
        ) {
            (_, None) => true,
            (Some(count), Some(held)) => count.or(held) == count,
            (None, Some(_)) => false,
        };
        let mut count = None;
        let mut frames: Vec<(&Term, Box<dyn Iterator<Item = &Term> + '_>)> = Vec::new();
        let enter = |term: &Term, count: &mut Option<WrittenSelectedCount>| {
            if let TermKind::Application { symbol, .. } = term.kind()
                && kept(symbol)
            {
                *count = WrittenSelectedCount::joined(*count, WrittenSelectedCount::of(symbol));
            }
        };
        if within(count, self) {
            return count;
        }
        enter(self, &mut count);
        frames.push((self, children_iter(self.kind())));
        while let Some((node, children)) = frames.last_mut() {
            if within(count, node) {
                frames.pop();
                continue;
            }
            let next = children.next();
            match next {
                Some(child) if within(count, child) => {}
                Some(child) => {
                    enter(child, &mut count);
                    frames.push((child, children_iter(child.kind())));
                }
                None => {
                    frames.pop();
                }
            }
        }
        count
    }

    /// The names of the symbols of the selected applications this term, a rewrite rule's right
    /// side as written, holds, where the normalization of its instance keeps each such
    /// application's head: every node of it is a variable, a domain value, an application of a
    /// declared `function{}()`, or an application or injection `followed` says the
    /// normalization rewrites only by rebuilding it from its arguments
    /// ([`Self::introduced_selected_count`]). `None` where some node is none of these.
    fn written_selected_heads(&self, followed: &dyn Fn(&Term) -> bool) -> Option<BTreeSet<Name>> {
        let mut heads = BTreeSet::new();
        let mut pending = vec![self];
        while let Some(term) = pending.pop() {
            match term.kind() {
                TermKind::Variable(_) | TermKind::DomainValue { .. } => {}
                TermKind::Application { symbol, .. } if followed(term) => {
                    if WrittenSelectedCount::of(symbol).is_some() {
                        heads.insert(symbol.name.clone());
                    }
                }
                TermKind::Application { symbol, .. } if symbol.attributes.declared_function => {}
                TermKind::Injection { .. } if followed(term) => {}
                _ => return None,
            }
            pending.extend(immediate_children(term.kind()));
        }
        Some(heads)
    }

    /// [`Self::written_selected_count`] of the applications in this term, a rewrite step's
    /// normalized successor, that the step introduced, asking nothing. Read by position: this
    /// term is walked beside `written`, the rule's right side as written, from the root, and
    /// each position is told by what the right side writes there.
    ///
    /// - A position the walk follows is one where `written` and this term apply the same symbol
    ///   to as many arguments, at the same sort arguments, and `followed` says the normalization
    ///   rewrites no application of that head at its root (an injection: the same sorts on both
    ///   sides, and `followed` holds of it). The normalization is a chain of equalities that
    ///   rewrites a node at its root or rebuilds it from its rewritten arguments, so at a
    ///   followed position this term's node is the written node rebuilt, and its arguments stand
    ///   where the written arguments stood. Its application is the step's own, and its count is
    ///   asked where its symbol is selected, an application equal to one the match bound
    ///   included: it is another occurrence.
    /// - A position where `written` holds a variable that `bound`, the step's match, binds, and
    ///   this term holds the term bound to it, adds no count: below followed positions only, it
    ///   is the bound term as the state held it, and the variable denotes one element of it at
    ///   each match. Where the normalization rewrote it there, it is read as below.
    /// - A position where `written` applies a declared `function{}()` `f` to arguments whose
    ///   every node the normalization keeps the head of ([`Self::written_selected_heads`]) counts
    ///   only the selected applications in this term there whose symbol the arguments write. Its
    ///   value is `f`'s at the arguments' instances, which the normalization reached by
    ///   equalities alone. An equation of a declared function states, at each element of what
    ///   its variables are bound to, that the application is what its right side denotes there,
    ///   and the convention keyed on `function{}()` bounds that application to at most one
    ///   element (kk:t244-eq-many-valued-no-functional [ruling.kore] (5)): so the nodes an
    ///   equation's right side writes add no count of their own, the right side denoting at most
    ///   one element at each element of its bindings (`d => f(a)`, `f(X) = b` where `X` is in
    ///   `a`, ends at `b`, one element in every reading). What may hold more is what the
    ///   bindings carry: the arguments' own applications, which keep their heads, so an
    ///   application of such a head is counted (`f(X) = w(X)` ends at `w(a)`, which holds `a`,
    ///   `f(a1)` and `f(a2)` where `a` denotes two). An application of another head is the
    ///   equations' or the state's, the latter carried by [`crate::rewrite::OwedCount`]. A node
    ///   whose head the normalization may rewrite (a constructor an equation is indexed at, an
    ///   `anywhere{}()` symbol, whose equations state no bound) leaves the position read whole.
    /// - Every other position (a head `followed` leaves out, a function's application above all,
    ///   whose equations may give the bound term or a written one; a collection; a head the
    ///   normalization changed; a variable the match does not bind) is read whole: every selected
    ///   application in this term there is taken as introduced, the bound ones included. That is
    ///   an over-ask, where the normalization took apart what the right side wrote: nothing in
    ///   the normalized term says which of its nodes came from the bound terms, and a node
    ///   identical to a bound one may still be the step's (an equation's ground right side is
    ///   its own node at every evaluation, and a recorded normal form is served as recorded).
    #[must_use]
    pub(crate) fn introduced_selected_count(
        &self,
        written: &Term,
        bound: &crate::substitution::Substitution,
        followed: &dyn Fn(&Term) -> bool,
    ) -> Option<WrittenSelectedCount> {
        let mut count = None;
        let mut pending = vec![(written, self)];
        while let Some((written, term)) = pending.pop() {
            let found = match (written.kind(), term.kind()) {
                (TermKind::Variable(variable), _)
                    if bound.get(variable).is_some_and(|value| value == term) =>
                {
                    None
                }
                (
                    TermKind::Application {
                        symbol: written_symbol,
                        sort_arguments: written_sorts,
                        arguments: written_arguments,
                    },
                    TermKind::Application {
                        symbol,
                        sort_arguments,
                        arguments,
                    },
                ) if symbol.name == written_symbol.name
                    && sort_arguments == written_sorts
                    && arguments.len() == written_arguments.len()
                    && followed(written) =>
                {
                    pending.extend(written_arguments.iter().zip(arguments));
                    WrittenSelectedCount::of(symbol)
                }
                (
                    TermKind::Injection {
                        source: written_source,
                        target: written_target,
                        term: written_inner,
                    },
                    TermKind::Injection {
                        source,
                        target,
                        term: inner,
                    },
                ) if source == written_source && target == written_target && followed(written) => {
                    pending.push((written_inner, inner));
                    None
                }
                (
                    TermKind::Application {
                        symbol: written_symbol,
                        arguments: written_arguments,
                        ..
                    },
                    _,
                ) if written_symbol.attributes.declared_function => {
                    let heads = written_arguments.iter().try_fold(
                        BTreeSet::new(),
                        |mut heads, argument| {
                            heads.extend(argument.written_selected_heads(followed)?);
                            Some(heads)
                        },
                    );
                    match heads {
                        // No application is of a head of none: the count is that of no
                        // application, without reading the term.
                        Some(heads) if heads.is_empty() => None,
                        Some(heads) => {
                            term.selected_count_where(&|symbol| heads.contains(&symbol.name))
                        }
                        None => term.written_selected_count(),
                    }
                }
                _ => term.written_selected_count(),
            };
            count = WrittenSelectedCount::joined(count, found);
        }
        count
    }

    /// Whether work that reads this term as at most one element (a key seen twice, a binding
    /// replaced or removed in place, `KEQUAL`'s `true` on equal operands) takes the readings that
    /// state it, asking each where the term needs it: kk:t440-hookless-token-dv's sentence (b)
    /// at a hookless literal (`hookless::decides`), and kk:t400-ctor-functional's `one-value`
    /// at a constructor no written sentence states one value of
    /// ([`Self::constructor_resting_on_one_value`],
    /// [`SymbolAttributes::constructor_one_value_read`]). False where one is not taken: the work
    /// stopped there or withholds it, and the caller leaves its decision undecided, which holds
    /// in every reading.
    #[must_use]
    pub(crate) fn at_most_one_element_read(&self) -> bool {
        (!self.holds_hookless_literal() || crate::hookless::decides().is_some())
            && self.constructor_one_value_read()
    }

    /// Whether work that reads two occurrences of this term as one element takes
    /// kk:t400-ctor-functional's `one-value` where the term holds a constructor no written
    /// sentence states one value of ([`Self::constructor_resting_on_one_value`],
    /// [`SymbolAttributes::constructor_one_value_read`]), asking it there; true, asking nothing,
    /// where it holds none. The collection hooks that decide by term identity ask it where their
    /// answer rests on the identity (`SET.in`'s `true`, a shared element kept once, ...): under
    /// `at-least-one` the two occurrences may denote different elements. False where it is not
    /// taken, and the caller leaves its decision undecided, which holds in every reading.
    #[must_use]
    pub(crate) fn constructor_one_value_read(&self) -> bool {
        self.constructor_resting_on_one_value()
            .is_none_or(|symbol| symbol.attributes.constructor_one_value_read())
    }

    /// [`TermAttributes::ceil_free`] under kk:t397's reading `functional-axiom`, asking nothing:
    /// the term is ceil-free, or every obligation in it is the one value of a symbol whose one
    /// value rests on `functional{}()` alone
    /// ([`SymbolAttributes::one_value_rests_on_functional_axiom`]), which that reading states,
    /// and every node above such an application is defined once its parts are. Under the
    /// reading each such application denotes exactly one element where its arguments do, so:
    /// - an application of a symbol that owes nothing else, and an injection, is defined where
    ///   its arguments are (application is pointwise);
    /// - a list is defined where its items and its rest are: concatenation of lists owes
    ///   nothing of its own;
    /// - a map (a set) without a rest is defined where its keys and values (its elements) are
    ///   and no two keys (elements) denote one element. That distinctness is not read from the
    ///   reading: it is claimed only where the collection has fewer than two keys, or where its
    ///   keys share one header and repeat none, without a hookless literal among them, the
    ///   test `ceil_free` takes. A key with a header is built of free constructors, injections
    ///   and domain values, so it is ceil-free itself, and the reading reaches only the values
    ///   there. Any other map or set with two keys or more, and one with a rest, is not claimed;
    /// - a conjunction of two sides each defined under the reading denotes the one element
    ///   both denote, if they share one, so it is defined where their first conjuncts are one
    ///   term ([`Self::first_conjunct`]; `definedness::and_side`). A set variable may denote
    ///   several elements and is never claimed, so neither side holds one.
    ///
    /// What is not claimed holds in every reading. Only subterms that are not ceil-free are
    /// walked, a collection's through its items' summaries (`Items::lacking`). Its `true` claims
    /// nothing by itself: the reader asks the reading where it uses it
    /// ([`with_one_side_defined`]).
    /// Whether `definedness::ceil_term` of this term is empty, recording any non-constructor
    /// symbols whose `!owes_definedness_at` claim justified that verdict into coverage telemetry.
    #[inline]
    pub(crate) fn ceil_free(&self) -> bool {
        let attributes = self.attributes();
        if attributes.ceil_free
            && attributes.ceil_free_uses_computed
            && crate::coverage::collecting_telemetry()
        {
            self.note_ceil_free_trusted();
        }
        attributes.ceil_free
    }

    /// Structural equality between terms from two different loaded definitions (ignoring
    /// `Symbol.attributes`, which `BackendDefinition::load_analysis_diff` verifies globally).
    #[must_use]
    pub fn eq_ignoring_symbol_attrs(&self, other: &Self) -> bool {
        let mut stack = vec![(self, other)];
        while let Some((a, b)) = stack.pop() {
            if Arc::ptr_eq(&a.0, &b.0) {
                continue;
            }
            if a.sort() != b.sort() {
                return false;
            }
            match (a.kind(), b.kind()) {
                (TermKind::And(al, ar), TermKind::And(bl, br)) => {
                    stack.push((al, bl));
                    stack.push((ar, br));
                }
                (
                    TermKind::Application {
                        symbol: sa,
                        sort_arguments: sargs_a,
                        arguments: args_a,
                    },
                    TermKind::Application {
                        symbol: sb,
                        sort_arguments: sargs_b,
                        arguments: args_b,
                    },
                ) => {
                    if sa.name != sb.name
                        || sa.sort_variables != sb.sort_variables
                        || sa.argument_sorts != sb.argument_sorts
                        || sa.result_sort != sb.result_sort
                        || sargs_a != sargs_b
                        || args_a.len() != args_b.len()
                    {
                        return false;
                    }
                    stack.extend(args_a.iter().zip(args_b.iter()));
                }
                (
                    TermKind::DomainValue {
                        sort: sa,
                        value: va,
                    },
                    TermKind::DomainValue {
                        sort: sb,
                        value: vb,
                    },
                ) => {
                    if sa != sb || va != vb {
                        return false;
                    }
                }
                (TermKind::Variable(va), TermKind::Variable(vb)) => {
                    if va != vb {
                        return false;
                    }
                }
                (
                    TermKind::Injection {
                        source: sa,
                        target: ta,
                        term: inner_a,
                    },
                    TermKind::Injection {
                        source: sb,
                        target: tb,
                        term: inner_b,
                    },
                ) => {
                    if sa != sb || ta != tb {
                        return false;
                    }
                    stack.push((inner_a, inner_b));
                }
                (
                    TermKind::Map {
                        definition: da,
                        entries: ea,
                        rest: ra,
                    },
                    TermKind::Map {
                        definition: db,
                        entries: eb,
                        rest: rb,
                    },
                ) => {
                    if da != db || ea.len() != eb.len() || ra.is_some() != rb.is_some() {
                        return false;
                    }
                    for ((ka, va), (kb, vb)) in ea.iter().zip(eb.iter()) {
                        stack.push((ka, kb));
                        stack.push((va, vb));
                    }
                    if let (Some(ra), Some(rb)) = (ra, rb) {
                        stack.push((ra, rb));
                    }
                }
                (
                    TermKind::List {
                        definition: da,
                        heads: ha,
                        rest: ra,
                    },
                    TermKind::List {
                        definition: db,
                        heads: hb,
                        rest: rb,
                    },
                ) => {
                    if da != db || ha.len() != hb.len() || ra.is_some() != rb.is_some() {
                        return false;
                    }
                    stack.extend(ha.iter().zip(hb.iter()));
                    if let (Some((ma, ta)), Some((mb, tb))) = (ra, rb) {
                        if ta.len() != tb.len() {
                            return false;
                        }
                        stack.push((ma, mb));
                        stack.extend(ta.iter().zip(tb.iter()));
                    }
                }
                (
                    TermKind::Set {
                        definition: da,
                        elements: ea,
                        rest: ra,
                    },
                    TermKind::Set {
                        definition: db,
                        elements: eb,
                        rest: rb,
                    },
                ) => {
                    if da != db || ea.len() != eb.len() || ra.is_some() != rb.is_some() {
                        return false;
                    }
                    stack.extend(ea.iter().zip(eb.iter()));
                    if let (Some(ra), Some(rb)) = (ra, rb) {
                        stack.push((ra, rb));
                    }
                }
                _ => return false,
            }
        }
        true
    }

    /// Walk subterms marked `ceil_free_uses_computed` iteratively (with DAG node deduplication)
    /// and record every non-constructor symbol whose `!owes_definedness_at` claim contributed to
    /// `ceil_free`.
    #[inline(never)]
    pub(crate) fn note_ceil_free_trusted(&self) {
        if !self.attributes().ceil_free_uses_computed {
            return;
        }
        let mut stack = vec![self];
        let mut visited = rustc_hash::FxHashSet::default();
        while let Some(term) = stack.pop() {
            if !term.attributes().ceil_free_uses_computed
                || !visited.insert(term.node_address())
            {
                continue;
            }
            match term.kind() {
                TermKind::Application {
                    symbol,
                    sort_arguments,
                    arguments,
                } => {
                    if !symbol.attributes.is_constructed()
                        && !symbol.attributes.owes_definedness_at(sort_arguments)
                    {
                        crate::coverage::note_definedness_trusted(symbol.name.as_ref());
                    }
                    stack.extend(arguments.iter());
                }
                TermKind::And(left, right) => {
                    stack.push(left);
                    stack.push(right);
                }
                TermKind::Injection { term, .. } => stack.push(term),
                TermKind::Map { entries, rest, .. } => {
                    if entries.summary().extra.has_ceil_free_uses_computed() {
                        for (key, value) in entries.iter() {
                            stack.push(key);
                            stack.push(value);
                        }
                    }
                    if let Some(rest) = rest {
                        stack.push(rest);
                    }
                }
                TermKind::List { heads, rest, .. } => {
                    if heads.summary().extra.has_ceil_free_uses_computed() {
                        stack.extend(heads.iter());
                    }
                    if let Some((middle, tails)) = rest {
                        stack.push(middle);
                        if tails.summary().extra.has_ceil_free_uses_computed() {
                            stack.extend(tails.iter());
                        }
                    }
                }
                TermKind::Set { elements, rest, .. } => {
                    if elements.summary().extra.has_ceil_free_uses_computed() {
                        stack.extend(elements.iter());
                    }
                    if let Some(rest) = rest {
                        stack.push(rest);
                    }
                }
                TermKind::DomainValue { .. } | TermKind::Variable(_) => {}
            }
        }
    }

    #[must_use]
    pub(crate) fn ceil_free_under_functional_axiom(&self) -> bool {
        let defined = Self::ceil_free_under_functional_axiom;
        self.ceil_free()
            || match self.kind() {
                TermKind::Application {
                    symbol,
                    sort_arguments,
                    arguments,
                } => {
                    let ok = (!symbol.attributes.owes_definedness_at(sort_arguments)
                        || symbol
                            .attributes
                            .one_value_rests_on_functional_axiom_at(sort_arguments))
                        && arguments.iter().all(defined);
                    if ok {
                        symbol.note_definedness_trusted();
                    }
                    ok
                }
                TermKind::Injection { term, .. } => defined(term),
                TermKind::List { heads, rest, .. } => {
                    let ok = element_open_point(self.kind()).is_none()
                        && heads.lacking(Flag::CeilFree).all(defined)
                        && rest.as_ref().is_none_or(|(middle, tails)| {
                            defined(middle) && tails.lacking(Flag::CeilFree).all(defined)
                        });
                    if ok && crate::coverage::collecting_telemetry() {
                        if heads.summary().extra.has_ceil_free_uses_computed() {
                            for item in heads.iter() {
                                item.note_ceil_free_trusted();
                            }
                        }
                        if let Some((_, tails)) = rest
                            && tails.summary().extra.has_ceil_free_uses_computed()
                        {
                            for item in tails.iter() {
                                item.note_ceil_free_trusted();
                            }
                        }
                    }
                    ok
                }
                TermKind::Map { entries, rest, .. } => {
                    let summary = entries.summary();
                    let ok = rest.is_none()
                        && element_open_point(self.kind()).is_none()
                        && (entries.len() < 2
                            || (summary.extra.keys_share_one_header()
                                && !summary.collision
                                && !summary.extra.holds_hookless_key()))
                        && entries
                            .lacking(Flag::CeilFree)
                            .all(|(key, value)| defined(key) && defined(value));
                    if ok
                        && crate::coverage::collecting_telemetry()
                        && summary.extra.has_ceil_free_uses_computed()
                    {
                        for (key, value) in entries.iter() {
                            key.note_ceil_free_trusted();
                            value.note_ceil_free_trusted();
                        }
                    }
                    ok
                }
                TermKind::Set { elements, rest, .. } => {
                    let summary = elements.summary();
                    let ok = rest.is_none()
                        && element_open_point(self.kind()).is_none()
                        && (elements.len() < 2
                            || (summary.extra.keys_share_one_header()
                                && !summary.collision
                                && !summary.extra.holds_hookless_key()))
                        && elements.lacking(Flag::CeilFree).all(defined);
                    if ok
                        && crate::coverage::collecting_telemetry()
                        && summary.extra.has_ceil_free_uses_computed()
                    {
                        for item in elements.iter() {
                            item.note_ceil_free_trusted();
                        }
                    }
                    ok
                }
                TermKind::And(left, right) => {
                    defined(left)
                        && defined(right)
                        && left.first_conjunct() == right.first_conjunct()
                }
                TermKind::DomainValue { .. } | TermKind::Variable(_) => false,
            }
    }

    /// [`TermAttributes::ceil_free`] under kk:t207-hook-result-sort's reading `hook-carries` of
    /// hook-at-declared-sort, asking nothing: the term is ceil-free, or every obligation in it
    /// is the value of a collection at a sort where K's text does not state the hook
    /// ([`element_open_point`]: its element symbol's, or its concatenation's), and every node
    /// above such a collection is defined once its parts are. Under the reading the hook is the
    /// library operation at that sort, so such a collection is defined exactly where it would be
    /// at the library's sort: a list where its items and its rest are; a map (a set) without a
    /// rest where its keys and values (its elements) are and no two keys (elements) denote one
    /// element, claimed by the test `ceil_free` takes (fewer than two keys, or keys sharing one
    /// header and repeating none, with no key whose separation rests on a reading). Any other
    /// map or set, one with a rest included, is not claimed.
    ///
    /// What is not claimed holds in every reading. Only terms that hold such a collection
    /// (`element_value_reading`) are walked. Its `true` claims nothing by itself: the reader
    /// asks the reading where it uses it (`definedness::element_value_stated`).
    #[must_use]
    pub(crate) fn ceil_free_under_hook_carries(&self) -> bool {
        let defined = Self::ceil_free_under_hook_carries;
        let attributes = self.attributes();
        self.ceil_free()
            || attributes.element_value_reading
                && match self.kind() {
                    TermKind::Application {
                        symbol,
                        sort_arguments,
                        arguments,
                    } => {
                        let ok = !symbol.attributes.owes_definedness_at(sort_arguments)
                            && arguments.iter().all(defined);
                        if ok {
                            symbol.note_definedness_trusted();
                        }
                        ok
                    }
                    TermKind::Injection { term, .. } => defined(term),
                    TermKind::List { heads, rest, .. } => {
                        let ok = heads.lacking(Flag::CeilFree).all(defined)
                            && rest.as_ref().is_none_or(|(middle, tails)| {
                                defined(middle) && tails.lacking(Flag::CeilFree).all(defined)
                            });
                        if ok && crate::coverage::collecting_telemetry() {
                            if heads.summary().extra.has_ceil_free_uses_computed() {
                                for item in heads.iter() {
                                    item.note_ceil_free_trusted();
                                }
                            }
                            if let Some((_, tails)) = rest
                                && tails.summary().extra.has_ceil_free_uses_computed()
                            {
                                for item in tails.iter() {
                                    item.note_ceil_free_trusted();
                                }
                            }
                        }
                        ok
                    }
                    TermKind::Map { entries, rest, .. } => {
                        let summary = entries.summary();
                        let ok = rest.is_none()
                            && (entries.len() < 2
                                || (summary.extra.keys_share_one_header()
                                    && !summary.collision
                                    && !summary.extra.holds_reading_pair_key()))
                            && entries
                                .lacking(Flag::CeilFree)
                                .all(|(key, value)| defined(key) && defined(value));
                        if ok
                            && crate::coverage::collecting_telemetry()
                            && summary.extra.has_ceil_free_uses_computed()
                        {
                            for (key, value) in entries.iter() {
                                key.note_ceil_free_trusted();
                                value.note_ceil_free_trusted();
                            }
                        }
                        ok
                    }
                    TermKind::Set { elements, rest, .. } => {
                        let summary = elements.summary();
                        let ok = rest.is_none()
                            && (elements.len() < 2
                                || (summary.extra.keys_share_one_header()
                                    && !summary.collision
                                    && !summary.extra.holds_reading_pair_key()))
                            && elements.lacking(Flag::CeilFree).all(defined);
                        if ok
                            && crate::coverage::collecting_telemetry()
                            && summary.extra.has_ceil_free_uses_computed()
                        {
                            for item in elements.iter() {
                                item.note_ceil_free_trusted();
                            }
                        }
                        ok
                    }
                    TermKind::And(left, right) => {
                        defined(left)
                            && defined(right)
                            && left.first_conjunct() == right.first_conjunct()
                    }
                    TermKind::DomainValue { .. } | TermKind::Variable(_) => false,
                }
    }

    /// A: no value of one term is a value of the other on any valuation.
    /// Only fixed roots classified with [`head::CertifiedOnly`] decide: different application roots accepted by `distinct_roots_decide`, different domain values, separated injection sorts, or an apart argument pair of one free symbol.
    /// Besides them, two applications whose symbols a written sentence states apart decide where a root is not fixed and one side is defined by construction (`stated_apart_step`).
    /// Variables, functions, conjunctions, residual macros and uncertified equation heads decide nothing at their position; another argument pair may still decide.
    /// Maps and sets are not separated by this comparison table; two written ground lists of a
    /// library List sort ([`head::WrittenLists`]) are apart where their lengths differ, or where
    /// they have one length and the items at some position are apart, those found by this same
    /// search (kk:t34-collection-values [ruling.kore] (2)(c)).
    /// Symbolic equation heads have no certificate, because [`Self::with_evaluated_cache`] requires groundness.
    /// The injection callback receives two injections and may separate their denotations or supply operands whose equality is equivalent to theirs.
    ///
    /// The search is depth-first over argument pairs, the first apart pair deciding. It runs
    /// between two stack checks of the simplifier (the definedness of a map's keys, `KEQUAL`) on
    /// terms of any height, so its native stack must not grow with them: the first
    /// [`RECURSIVE_APART_LEVELS`] levels of pairs are searched by recursion over borrowed
    /// subterms, and a pair below them by [`apart_on_work_list`], which keeps the pairs above
    /// the one being tried on the heap.
    ///
    /// A pair of domain values whose separation rests on a reading ([`head::ReadingPair`]: two
    /// hookless literals of different texts, the two zero tokens of a Float format, a Float pair
    /// with an above-range side) decides only where the search finds no other apart pair, and
    /// then only where the work takes the reading that separates it
    /// ([`head::ReadingPair::separates`]): `f(1, k1)` and `f(2, k2)` are apart by their first
    /// arguments, with no reading, and so are `f(1, 0.0)` and `f(2, -0.0)`. Where the search met
    /// several, the one a reading may separate is asked.
    ///
    /// A pair separated by the reading taken is lifted to the terms as any other apart pair
    /// is, by the search run again with that reading taken ([`TAKEN_READING`]): through each
    /// application pair above it, which may ask its own reading (`lifts_apart_argument`), and
    /// with the ground of each free constructor decomposition it passes
    /// ([`head::Apart::through_argument`]). `c(0.0)` and `c(-0.0)` are apart only where the
    /// work takes `written-sign` and, where `c`'s injectivity rests on `constructor{}()` alone,
    /// kk:t396's reading too: the route the second search returns carries that ground, which
    /// its reader asks ([`head::ConstructorGround::separates`]).
    #[must_use]
    pub(crate) fn apart_with(
        &self,
        other: &Self,
        injections: &dyn Fn(&Self, &Self) -> InjectionComparison,
    ) -> Option<head::Apart> {
        let pair = match self.apart_reading_free_or_pair(other, injections) {
            Ok(apart) => return Some(apart),
            Err(pair) => pair?,
        };
        let read = pair.separates()?;
        self.apart_with_reading_taken(other, injections, pair, read)
    }

    /// The route on which `self` and `other` are apart once the work took the reading `read`
    /// separating `pair`, the pair [`Self::apart_reading_free_or_pair`] met: the search run
    /// again with that reading taken ([`TAKEN_READING`]), so that a pair of that route is lifted
    /// to the terms as any other apart pair is, with the ground of every free constructor
    /// decomposition above it ([`head::Apart::through_argument`]). A caller that took the
    /// reading itself, later than the search (a matcher that answers a reading after every other
    /// pair had its chance), lifts the pair here, so that its decision rests on that ground as
    /// well as on the reading: a pair below a decomposition is never apart on more than the
    /// decomposition's own ground gives.
    #[must_use]
    pub(crate) fn apart_with_reading_taken(
        &self,
        other: &Self,
        injections: &dyn Fn(&Self, &Self) -> InjectionComparison,
        pair: head::ReadingPair,
        read: head::PairRead,
    ) -> Option<head::Apart> {
        let outer_pair = READING_PAIR.replace(None);
        let outer_taken = TAKEN_READING.replace(Some((pair, read)));
        let lifted = apart_by_recursion(self, other, injections, RECURSIVE_APART_LEVELS);
        TAKEN_READING.set(outer_taken);
        READING_PAIR.set(outer_pair);
        lifted
    }

    /// [`Self::apart_with`] without a reading: a pair whose separation rests on one
    /// ([`head::ReadingPair`]) decides nothing, so the answer holds in every reading of its
    /// parameter and no point is answered.
    #[must_use]
    pub(crate) fn apart_reading_free(
        &self,
        other: &Self,
        injections: &dyn Fn(&Self, &Self) -> InjectionComparison,
    ) -> Option<head::Apart> {
        self.apart_reading_free_or_pair(other, injections).ok()
    }

    /// [`Self::apart_reading_free`], and where it finds no apart pair, the route of the pair
    /// whose separation rests on a reading that [`Self::apart_with`] would ask (`Err(Some(_))`):
    /// the terms are then apart exactly where the work takes that pair's reading. `Err(None)`
    /// where the search met no such pair.
    pub(crate) fn apart_reading_free_or_pair(
        &self,
        other: &Self,
        injections: &dyn Fn(&Self, &Self) -> InjectionComparison,
    ) -> Result<head::Apart, Option<head::ReadingPair>> {
        // A search nested in another's (through its injection callback) takes no reading the
        // outer one took, and leaves the outer one's pair as it was.
        let outer = READING_PAIR.replace(None);
        let outer_taken = TAKEN_READING.replace(None);
        let found = apart_by_recursion(self, other, injections, RECURSIVE_APART_LEVELS);
        TAKEN_READING.set(outer_taken);
        let pair = READING_PAIR.replace(outer);
        found.ok_or(pair)
    }

    pub fn sort(&self) -> Sort {
        match self.kind() {
            TermKind::And(_, right) => right.sort(),
            TermKind::Application {
                symbol,
                sort_arguments,
                ..
            } => instantiate_result_sort(symbol, sort_arguments),
            TermKind::DomainValue { sort, .. } | TermKind::Variable(Variable { sort, .. }) => *sort,
            TermKind::Injection { target, .. } => *target,
            TermKind::Map { definition, .. } => Sort::simple(definition.map_sort.clone()),
            TermKind::List { definition, .. } | TermKind::Set { definition, .. } => {
                Sort::simple(definition.list_sort.clone())
            }
        }
    }

    /// A node of any kind but a domain value, which only [`Self::new_domain_value`] builds.
    fn new(kind: TermKind) -> Self {
        debug_assert!(
            !matches!(kind, TermKind::DomainValue { .. }),
            "a domain value is built only by Term::new_domain_value (term::domain)"
        );
        Self::allocate(TermAllocation::Structural(kind))
    }

    /// The node of a domain value, for its three builders only: [`Self::domain_value_of`] (every
    /// value, with its kind), `raw_domain_value` (test builds) and the drop sentinel. The source
    /// scan of `term::domain` counts its callers.
    fn new_domain_value(sort: Sort, value: KoreString, marks: DomainMarks) -> Self {
        Self::allocate(TermAllocation::DomainValue(
            TermKind::DomainValue { sort, value },
            marks,
        ))
    }

    #[deny(clippy::wildcard_enum_match_arm)]
    fn allocate(allocation: TermAllocation<'_>) -> Self {
        let (kind, attributes) = match allocation {
            TermAllocation::Structural(kind) => {
                let (mut attributes, _) = synthesize_attributes(&kind);
                set_kind_attributes(&kind, &mut attributes);
                #[cfg(debug_assertions)]
                validate_attributes(&kind, &attributes, EvaluatedCache::Structural);
                (kind, attributes)
            }
            TermAllocation::DomainValue(kind, marks) => {
                let (mut attributes, _) = synthesize_attributes(&kind);
                set_kind_attributes(&kind, &mut attributes);
                attributes.hookless_literal = marks.hookless;
                attributes.reading_float = marks.reading_float;
                #[cfg(debug_assertions)]
                validate_attributes(&kind, &attributes, EvaluatedCache::Structural);
                (kind, attributes)
            }
            TermAllocation::Marked(source, value) => {
                let kind = source.kind().clone();
                let mut attributes = marked_attributes(source, &kind, value);
                attributes.hookless_literal = source.attributes().hookless_literal;
                attributes.reading_float = source.attributes().reading_float;
                #[cfg(debug_assertions)]
                validate_attributes(&kind, &attributes, EvaluatedCache::Marked);
                (kind, attributes)
            }
        };
        measure::bump(Counter::TermConstructed);
        Self(Arc::new(TermData {
            attributes,
            kind,
            pair_memo: std::sync::OnceLock::new(),
            #[cfg(debug_assertions)]
            ceil_free_checked: std::sync::atomic::AtomicBool::new(false),
        }))
    }

    /// This term with its stored `ceil_free` attribute set, whatever its kind: a unit-test
    /// fixture of a wrong attribute, for the debug check of the definedness walk's shortcut.
    #[cfg(all(test, debug_assertions))]
    pub(crate) fn with_ceil_free_for_test(&self) -> Self {
        let mut attributes = self.attributes().clone();
        attributes.ceil_free = true;
        Self(Arc::new(TermData {
            attributes,
            kind: self.kind().clone(),
            pair_memo: std::sync::OnceLock::new(),
            #[cfg(debug_assertions)]
            ceil_free_checked: std::sync::atomic::AtomicBool::new(false),
        }))
    }

    /// The cell of this node's cached key pairs (`definedness::pair_cache`), made on first use.
    pub(crate) fn pair_memo(&self) -> &crate::definedness::pair_cache::PairMemo {
        self.0.pair_memo.get_or_init(Box::default)
    }

    /// Debug builds only: whether `definedness::check_ceil_free` has checked this node and every
    /// node below it.
    #[cfg(debug_assertions)]
    pub(crate) fn ceil_free_checked(&self) -> bool {
        self.0
            .ceil_free_checked
            .load(std::sync::atomic::Ordering::Relaxed)
    }

    /// Debug builds only: record that `definedness::check_ceil_free` found this node and every
    /// node below it without a definedness obligation of their own. The mark only spares a later
    /// check the walk, so a thread that does not see it yet checks the node again.
    #[cfg(debug_assertions)]
    pub(crate) fn mark_ceil_free_checked(&self) {
        self.0
            .ceil_free_checked
            .store(true, std::sync::atomic::Ordering::Relaxed);
    }
}

/// Every attribute other than shape is a function of the kind alone: it reads the kind and the
/// immediate children's stored attributes.
fn set_kind_attributes(kind: &TermKind, attributes: &mut TermAttributes) {
    attributes.ceil_free = ceil_free(kind);
    attributes.ceil_free_uses_computed = attributes.ceil_free && ceil_free_uses_computed(kind);
    attributes.has_macro_or_alias = has_macro_or_alias(kind);
    attributes.hookless_literal = holds_hookless_literal(kind);
    attributes.reading_float = holds_reading_float(kind);
    attributes.rigidity_reading = rigidity_reading(kind);
    attributes.element_value_reading = element_value_reading(kind);
    attributes.k_cells = k_cells(kind);
    attributes.may_be_rigid = may_be_rigid(kind);
    attributes.shape = head::Shape::of(kind);
    attributes.text_separation = items::TextSeparation::of_kind(kind);
    attributes.may_hold_ruled_overload = may_hold_ruled_overload(kind);
    attributes.selected_count = selected_count(kind);
    attributes.first_conjunct = match kind {
        TermKind::And(left, _) => Some(left.first_conjunct().clone()),
        _ => None,
    };
    attributes.hash = calculate_hash(kind);
}

/// The attributes of `source`'s kind (a copy of `kind`) with the evaluated cache set.
///
/// A source reaching this point was allocated from the identical kind, either structurally or
/// by an earlier mark, which changes only `evaluated`; so its stored attributes other than
/// `evaluated` are the structural ones of `kind`. An application is never a collection-collision
/// root (only a map or set is), and its inherited exclusions are already in those attributes,
/// so it keeps them and only gains the mark. Other kinds resynthesize their shape, and a
/// collision root keeps `evaluated` false whatever the mark.
///
/// `value` says whether the mark certifies the value as well; the term's
/// [`TermAttributes::value_claimed`] is then that of its children, which the mark extends to
/// the root.
fn marked_attributes(source: &Term, kind: &TermKind, value: bool) -> TermAttributes {
    let children_certified = children_value_claimed(kind);
    if matches!(kind, TermKind::Application { .. }) {
        let mut attributes = source.attributes().clone();
        #[cfg(debug_assertions)]
        {
            let (mut structural, collision_root) = synthesize_attributes(kind);
            set_kind_attributes(kind, &mut structural);
            assert!(!collision_root);
            assert_eq!(
                attributes, structural,
                "a marked source carries its kind's attributes"
            );
        }
        attributes.evaluated = true;
        attributes.value_claimed = value && children_certified;
        attributes
    } else {
        let (mut attributes, collision_root) = synthesize_attributes(kind);
        attributes.evaluated = !collision_root;
        attributes.value_claimed = value && children_certified && !collision_root;
        set_kind_attributes(kind, &mut attributes);
        attributes
    }
}

/// Whether every immediate child of a node of kind `kind` has
/// [`TermAttributes::value_claimed`]; a map's entries, a list's items and a set's elements
/// answer from their summary.
fn children_value_claimed(kind: &TermKind) -> bool {
    match kind {
        TermKind::List { heads, rest, .. } => {
            list_items_hold(heads, rest, Flag::ValueClaimed)
                && rest
                    .as_ref()
                    .is_none_or(|(middle, _)| middle.attributes().value_claimed)
        }
        TermKind::Map { entries, rest, .. } => {
            entries.summary().extra.holds(Flag::ValueClaimed)
                && rest
                    .as_ref()
                    .is_none_or(|rest| rest.attributes().value_claimed)
        }
        TermKind::Set { elements, rest, .. } => {
            elements.summary().extra.holds(Flag::ValueClaimed)
                && rest
                    .as_ref()
                    .is_none_or(|rest| rest.attributes().value_claimed)
        }
        _ => combine_attributes(immediate_children(kind)).value_claimed,
    }
}

/// Whether every item of a list, its heads and its tails, has `flag`, from the root summaries
/// of their trees.
fn list_items_hold(heads: &Items<Term>, rest: &Option<(Term, Items<Term>)>, flag: Flag) -> bool {
    heads.summary().extra.holds(flag)
        && rest
            .as_ref()
            .is_none_or(|(_, tails)| tails.summary().extra.holds(flag))
}

/// The immediate children of a node of kind `kind`: the terms whose stored attributes
/// `synthesize_attributes` combines (a map's keys and values through their tree's summary).
pub(crate) fn immediate_children(kind: &TermKind) -> Vec<&Term> {
    match kind {
        TermKind::And(left, right) => vec![left, right],
        TermKind::Application { arguments, .. } => arguments.iter().collect(),
        TermKind::DomainValue { .. } | TermKind::Variable(_) => Vec::new(),
        TermKind::Injection { term, .. } => vec![term],
        TermKind::Map { entries, rest, .. } => entries
            .iter()
            .flat_map(|(key, value)| [key, value])
            .chain(rest)
            .collect(),
        TermKind::List { heads, rest, .. } => heads
            .iter()
            .chain(
                rest.iter()
                    .flat_map(|(middle, tails)| std::iter::once(middle).chain(tails)),
            )
            .collect(),
        TermKind::Set { elements, rest, .. } => elements.iter().chain(rest).collect(),
    }
}

/// [`immediate_children`], in its order, taken one at a time rather than listed: a walk that
/// stops early in a collection reads only the items before it stops.
fn children_iter(kind: &TermKind) -> Box<dyn Iterator<Item = &Term> + '_> {
    match kind {
        TermKind::And(left, right) => Box::new([left, right].into_iter()),
        TermKind::Application { arguments, .. } => Box::new(arguments.iter()),
        TermKind::DomainValue { .. } | TermKind::Variable(_) => Box::new(std::iter::empty()),
        TermKind::Injection { term, .. } => Box::new(std::iter::once(term)),
        TermKind::Map { entries, rest, .. } => Box::new(
            entries
                .iter()
                .flat_map(|(key, value)| [key, value])
                .chain(rest),
        ),
        TermKind::List { heads, rest, .. } => Box::new(
            heads.iter().chain(
                rest.iter()
                    .flat_map(|(middle, tails)| std::iter::once(middle).chain(tails)),
            ),
        ),
        TermKind::Set { elements, rest, .. } => Box::new(elements.iter().chain(rest)),
    }
}

/// The immediate children of a node of kind `kind` whose stored attributes lack `flag`, in the
/// order of [`immediate_children`]. A collection's items are reached through the trees'
/// summaries ([`Items::lacking`]), so the children that have the flag cost nothing: `O(f log n)`
/// for `f` of `n` items lacking it, where `immediate_children` lists all `n`.
pub(crate) fn children_lacking(kind: &TermKind, flag: Flag) -> Vec<&Term> {
    let lacks = |term: &&Term| {
        if flag.holds_of(term) {
            if flag == Flag::CeilFree
                && term.attributes().ceil_free_uses_computed
                && crate::coverage::collecting_telemetry()
            {
                term.note_ceil_free_trusted();
            }
            false
        } else {
            true
        }
    };
    match kind {
        TermKind::Map { entries, rest, .. } => entries
            .lacking(flag)
            .flat_map(|(key, value)| [key, value])
            .chain(rest)
            .filter(lacks)
            .collect(),
        TermKind::List { heads, rest, .. } => heads
            .lacking(flag)
            .chain(
                rest.iter()
                    .flat_map(|(middle, tails)| std::iter::once(middle).chain(tails.lacking(flag))),
            )
            .filter(lacks)
            .collect(),
        TermKind::Set { elements, rest, .. } => {
            elements.lacking(flag).chain(rest).filter(lacks).collect()
        }
        TermKind::And(..)
        | TermKind::Application { .. }
        | TermKind::DomainValue { .. }
        | TermKind::Variable(_)
        | TermKind::Injection { .. } => {
            immediate_children(kind).into_iter().filter(lacks).collect()
        }
    }
}

/// The `ceil_free` attribute of a node with this kind, from its children's stored attributes, in
/// time linear in the number of children; for a map, from its entries' summary, which holds the
/// same conjunction, key header and repeated-key test over them; for an `And`, from a comparison
/// of its sides' stored first conjuncts (`Eq for Term`), linear in their size only when their
/// hashes agree and they are not one `Arc`.
///
/// Meaning: when it is true, the definedness walk (`definedness::ceil_term_walk`) returns no
/// predicate for the term, whatever the definition. Each arm follows from what the walk emits
/// at a node of the same kind (`definedness::ceil_term_node`), a predicate of its own only in
/// these cases:
/// - an application of a `Partial` function emits its ceil (or a ceil equation's predicates);
///   any other application only collects its arguments' predicates;
/// - `And` emits the equality of its two sides' first conjuncts ([`Term::first_conjunct`])
///   unless they are equal, or its own ceil when it holds a set variable and its sides differ
///   (`definedness::and_side`). A `ceil_free` term holds no set variable: no arm holds for a
///   set variable, and every arm requires each child `ceil_free`;
/// - an injection and a list only collect their children's predicates;
/// - a domain value and an element variable emit nothing; a set variable emits its ceil;
/// - a map or a set emits a not-in predicate per key or element when it has a rest, and a
///   disequality for each pair of keys (elements) that `elements_are_apart`
///   does not separate.
///
/// For the pairs, the attribute accepts only keys that share one header (`has_key_header`): keys
/// rigid through free roots alone (domain values, injections, applications of free
/// constructors, such as `inj{Int, KItem}(1)` or a key cell `<id>(1)`) with one apartness
/// skeleton (`same_apart_skeleton`). Two distinct such keys are apart for every definition
/// (`rigid_apart_skeleton_hash`), so the matcher that `elements_are_apart` falls back on is never
/// needed. Keys with different headers, such as `inj{Int, KItem}(1)` and `inj{String,
/// KItem}("a")`, may need the sort graph's injection comparison, which the attribute does not
/// consult; a key under an equation head is apart from another only through the certificate of
/// a normal form, not through its shape. The attribute is false for them. Distinctness of the
/// keys themselves comes from the sorted order the constructors keep and a check here:
/// `Term::set` sorts its elements and keeps a repeated one (concatenation is nilpotent, so the
/// repeat makes the set `\bottom`); `Term::map` sorts its entries by `(key, value)` and keeps a
/// repeated key, with the same value or not (the map is `\bottom` then too). Repeats are adjacent in both, and the attribute checks that
/// adjacent elements (keys) differ.
/// Those constructor invariants and the order they rely on are checked by
/// `tests/backend/term_order.rs` (`constructed_collections_are_sorted`,
/// `ord_for_term_is_transitive`, `ord_for_term_equal_is_eq`).
///
/// `tests::definedness` checks the meaning above on generated terms, and in debug builds
/// `definedness::check_ceil_free` walks every node of a term the walk skips for it.
fn ceil_free(kind: &TermKind) -> bool {
    let free = |term: &Term| term.attributes().ceil_free;
    match kind {
        TermKind::Application {
            symbol,
            sort_arguments,
            arguments,
        } => !symbol.attributes.owes_definedness_at(sort_arguments) && arguments.iter().all(free),
        // Sides without obligations hold no set variable and each denote one element, the one
        // their first conjuncts denote; the conjunction owes nothing more exactly when those
        // are equal (`definedness::and_side`). Stored, so this is O(1) for a chain of any shape,
        // and the comparison is O(1) when the hashes differ or the conjuncts are one `Arc`.
        TermKind::And(left, right) => {
            free(left) && free(right) && left.first_conjunct() == right.first_conjunct()
        }
        TermKind::Injection { term, .. } => free(term),
        TermKind::DomainValue { .. } => true,
        TermKind::Variable(variable) => variable.kind == VariableKind::Element,
        // The entries' summary: each key and value `ceil_free`, the keys' one header, and no
        // repeated key (adjacent keys differ). Two keys that differ at a domain value whose
        // separation rests on a reading (`head::ReadingPair`: a hookless literal, under sentence
        // (a) of kk:t440-hookless-token-dv; a Float zero token, under `written-sign`) are apart
        // only under it, so a map with two keys or more one of which holds one owes its
        // definedness, which the definedness walk decides pair by pair, reading the point
        // there (`definedness::keys_apart`).
        //
        // A collection whose value rests on a reading (`element_open_point`: an element symbol
        // with no written F1 sentence, or a concatenation, at a sort where K's text does not
        // state the hook, kk:t207-hook-result-sort (6), (7)) owes its definedness, which the
        // walk asks there (`definedness::ceil_term_node`).
        TermKind::Map { entries, rest, .. } => {
            let summary = entries.summary();
            rest.is_none()
                && element_open_point(kind).is_none()
                && summary.extra.holds(Flag::CeilFree)
                && summary.extra.keys_share_one_header()
                && !summary.collision
                && (entries.len() < 2 || !summary.extra.holds_reading_pair_key())
        }
        // The items' summaries; a list has no obligation of its own but the reading above.
        TermKind::List { heads, rest, .. } => {
            element_open_point(kind).is_none()
                && list_items_hold(heads, rest, Flag::CeilFree)
                && rest.as_ref().is_none_or(|(middle, _)| free(middle))
        }
        // The elements' summary, as for a map's keys.
        TermKind::Set { elements, rest, .. } => {
            let summary = elements.summary();
            rest.is_none()
                && element_open_point(kind).is_none()
                && summary.extra.holds(Flag::CeilFree)
                && summary.extra.keys_share_one_header()
                && !summary.collision
                && (elements.len() < 2 || !summary.extra.holds_reading_pair_key())
        }
    }
}

/// Whether a `ceil_free` node of this kind relies on any non-constructor symbol's
/// `!owes_definedness_at` claim (`total` / `functional`).
fn ceil_free_uses_computed(kind: &TermKind) -> bool {
    if let TermKind::List { heads, rest, .. } = kind {
        return heads.summary().extra.has_ceil_free_uses_computed()
            || rest.as_ref().is_some_and(|(middle, tails)| {
                middle.attributes().ceil_free_uses_computed
                    || tails.summary().extra.has_ceil_free_uses_computed()
            });
    }
    let items = match kind {
        TermKind::Map { entries, rest, .. } => {
            Some((entries.summary().extra.has_ceil_free_uses_computed(), rest))
        }
        TermKind::Set { elements, rest, .. } => {
            Some((elements.summary().extra.has_ceil_free_uses_computed(), rest))
        }
        _ => None,
    };
    if let Some((items, rest)) = items {
        return items
            || rest
                .as_ref()
                .is_some_and(|rest| rest.attributes().ceil_free_uses_computed);
    }
    let own = matches!(
        kind,
        TermKind::Application {
            symbol,
            sort_arguments,
            ..
        } if !symbol.attributes.is_constructed()
            && !symbol.attributes.owes_definedness_at(sort_arguments)
    );
    fold_children(kind, own, |found, child| {
        found || child.attributes().ceil_free_uses_computed
    })
}

/// Fold `step` over the immediate subterms of a node with this kind, in the order
/// `Term::visit_symbols` and `rule::find_k_cells` visit them: the arguments; left then right; the
/// injected term; each key then its value, then the rest; the heads, then the middle and the
/// tails; the elements, then the rest.
fn fold_children<B>(kind: &TermKind, init: B, mut step: impl FnMut(B, &Term) -> B) -> B {
    match kind {
        TermKind::Application { arguments, .. } => arguments.iter().fold(init, step),
        TermKind::And(left, right) => {
            let init = step(init, left);
            step(init, right)
        }
        TermKind::Injection { term, .. } => step(init, term),
        TermKind::Map { entries, rest, .. } => {
            let init = entries.iter().fold(init, |acc, (key, value)| {
                let acc = step(acc, key);
                step(acc, value)
            });
            rest.iter().fold(init, step)
        }
        TermKind::List { heads, rest, .. } => {
            let init = heads.iter().fold(init, &mut step);
            match rest {
                Some((middle, tails)) => {
                    let init = step(init, middle);
                    tails.iter().fold(init, step)
                }
                None => init,
            }
        }
        TermKind::Set { elements, rest, .. } => {
            let init = elements.iter().fold(init, &mut step);
            rest.iter().fold(init, step)
        }
        TermKind::DomainValue { .. } | TermKind::Variable(_) => init,
    }
}

/// The `has_macro_or_alias` attribute of a node with this kind: the symbol's `macro_or_alias` at
/// an application, or any child's stored attribute. `tests::walk_flags` compares the stored
/// attribute with the walk `Term::first_macro_or_alias_symbol`.
fn has_macro_or_alias(kind: &TermKind) -> bool {
    // A map's entries, a list's items and a set's elements answer from their summary.
    if let TermKind::List { heads, rest, .. } = kind {
        return heads.summary().extra.has_macro_or_alias()
            || rest.as_ref().is_some_and(|(middle, tails)| {
                middle.attributes().has_macro_or_alias || tails.summary().extra.has_macro_or_alias()
            });
    }
    let items = match kind {
        TermKind::Map { entries, rest, .. } => {
            Some((entries.summary().extra.has_macro_or_alias(), rest))
        }
        TermKind::Set { elements, rest, .. } => {
            Some((elements.summary().extra.has_macro_or_alias(), rest))
        }
        _ => None,
    };
    if let Some((items, rest)) = items {
        return items
            || rest
                .as_ref()
                .is_some_and(|rest| rest.attributes().has_macro_or_alias);
    }
    let own =
        matches!(kind, TermKind::Application { symbol, .. } if symbol.attributes.macro_or_alias);
    fold_children(kind, own, |found, child| {
        found || child.attributes().has_macro_or_alias
    })
}

/// The `rigidity_reading` attribute of a node with this kind: whether the node is an application
/// of a head whose rigid normal forms rest on kk:t397's reading `functional-axiom`
/// ([`SymbolAttributes::rigidity_rests_on_functional_axiom`]), or some child's, or some item's of
/// a collection, holds.
fn rigidity_reading(kind: &TermKind) -> bool {
    if let TermKind::List { heads, rest, .. } = kind {
        return heads.summary().extra.has_rigidity_reading()
            || rest.as_ref().is_some_and(|(middle, tails)| {
                middle.attributes().rigidity_reading || tails.summary().extra.has_rigidity_reading()
            });
    }
    let items = match kind {
        TermKind::Map { entries, rest, .. } => {
            Some((entries.summary().extra.has_rigidity_reading(), rest))
        }
        TermKind::Set { elements, rest, .. } => {
            Some((elements.summary().extra.has_rigidity_reading(), rest))
        }
        _ => None,
    };
    if let Some((items, rest)) = items {
        return items
            || rest
                .as_ref()
                .is_some_and(|rest| rest.attributes().rigidity_reading);
    }
    let own = matches!(kind, TermKind::Application { symbol, .. }
        if symbol.attributes.rigidity_rests_on_functional_axiom());
    fold_children(kind, own, |found, child| {
        found || child.attributes().rigidity_reading
    })
}

/// The `element_value_reading` attribute of a node with this kind: whether the node is a
/// collection whose value rests on the reading `hook-carries` ([`element_open_point`]: its
/// element symbol's value, or its concatenation's, at a sort where K's text does not state the
/// hook; the condition under which the definedness walk declines such a collection,
/// `definedness::ceil_term_node`), or some child's, or some item's of a collection, holds.
fn element_value_reading(kind: &TermKind) -> bool {
    let own = element_open_point(kind).is_some();
    own || held_below(
        kind,
        |attributes| attributes.element_value_reading,
        items::ItemSummary::has_element_value_reading,
    )
}

/// The `selected_count` attribute of a node with this kind ([`TermAttributes::selected_count`]):
/// [`WrittenSelectedCount::of`] of its symbol where it is an application, joined with every
/// child's stored attribute, a collection's items' read from their summaries
/// ([`items::ItemSummary::selected_count`]). The children are those [`immediate_children`]
/// lists, so by induction over the term the attribute is the join over every application node
/// a walk through [`immediate_children`] reaches. [`WrittenSelectedCount::of`] reads only the
/// symbol's attributes, which are fixed before any term is built from it (the definition marks
/// `t400_selected` and its unit laws first), and the term holds its symbol, so the join stored at
/// the build is the one a later walk would find.
fn selected_count(kind: &TermKind) -> Option<WrittenSelectedCount> {
    let joined = WrittenSelectedCount::joined;
    match kind {
        TermKind::List { heads, rest, .. } => joined(
            heads.summary().extra.selected_count(),
            rest.as_ref().and_then(|(middle, tails)| {
                joined(
                    middle.attributes().selected_count,
                    tails.summary().extra.selected_count(),
                )
            }),
        ),
        TermKind::Map { entries, rest, .. } => joined(
            entries.summary().extra.selected_count(),
            rest.as_ref()
                .and_then(|rest| rest.attributes().selected_count),
        ),
        TermKind::Set { elements, rest, .. } => joined(
            elements.summary().extra.selected_count(),
            rest.as_ref()
                .and_then(|rest| rest.attributes().selected_count),
        ),
        _ => {
            let own = match kind {
                TermKind::Application { symbol, .. } => WrittenSelectedCount::of(symbol),
                _ => None,
            };
            fold_children(kind, own, |count, child| {
                joined(count, child.attributes().selected_count)
            })
        }
    }
}

/// The `hookless_literal` attribute of a node with this kind, a domain value aside (its builder
/// gives it): whether some child's, or some item's of a collection, holds.
fn holds_hookless_literal(kind: &TermKind) -> bool {
    held_below(
        kind,
        |attributes| attributes.hookless_literal,
        items::ItemSummary::holds_hookless_literal,
    )
}

/// The `reading_float` attribute of a node with this kind, a domain value aside (its builder
/// gives it), as [`holds_hookless_literal`] gives `hookless_literal`.
fn holds_reading_float(kind: &TermKind) -> bool {
    held_below(
        kind,
        |attributes| attributes.reading_float,
        items::ItemSummary::holds_reading_float,
    )
}

/// Whether `node` holds of some child of a node with this kind, or `items` of some item of a
/// collection, read from the items' summaries.
fn held_below(
    kind: &TermKind,
    node: impl Fn(&TermAttributes) -> bool,
    items: impl Fn(&items::ItemSummary) -> bool,
) -> bool {
    if let TermKind::List { heads, rest, .. } = kind {
        return items(&heads.summary().extra)
            || rest.as_ref().is_some_and(|(middle, tails)| {
                node(middle.attributes()) || items(&tails.summary().extra)
            });
    }
    let held = match kind {
        TermKind::Map { entries, rest, .. } => Some((items(&entries.summary().extra), rest)),
        TermKind::Set { elements, rest, .. } => Some((items(&elements.summary().extra), rest)),
        _ => None,
    };
    if let Some((held, rest)) = held {
        return held || rest.as_ref().is_some_and(|rest| node(rest.attributes()));
    }
    fold_children(kind, false, |found, child| {
        found || node(child.attributes())
    })
}

/// The `may_be_rigid` attribute of a node with this kind: whether the node is a domain value, an
/// injection, or an application of a symbol whose role is [`HeadRole::FreeConstructor`] or
/// that is an equation head with rigid normal forms under kk:t397's reading `functional-axiom`
/// ([`SymbolAttributes::rigid_normal_forms_under_functional_axiom`]), and every child's stored
/// attribute holds. By induction over the term, the stored attribute is false exactly when some
/// node of the term has another kind or role: a variable, a conjunction, a collection, or an
/// application of a function, residual, uninterpreted or plain symbol, a plain `anywhere` one
/// included, whose root the classifier never fixes as a value. It asks no reading: a head whose
/// rigidity rests on one is rigid in some scope, and `true` claims nothing; the walks ask the
/// reader's scope where they classify the root (`head::NormalEvidence::fixes`).
///
/// Those are the nodes at which the walks of [`rigid_apart_skeleton_hash`] and `has_key_header`
/// stop with `None` and `false`: the root classification (`head::classify`) gives a variable
/// and a conjunction an open head, a collection the `Collection` root, which neither walk
/// accepts, and an application of those roles an open or residual head; `has_key_header` accepts
/// only domain values, injections and free-constructor applications. Both walks reach every node
/// of a term before they answer `Some` or `true`, so they answer `None` and `false` on a term
/// whose attribute is false, and may return at once there.
#[deny(clippy::wildcard_enum_match_arm)]
fn may_be_rigid(kind: &TermKind) -> bool {
    match kind {
        TermKind::DomainValue { .. } => true,
        TermKind::Injection { term, .. } => term.attributes().may_be_rigid,
        TermKind::Application {
            symbol, arguments, ..
        } => {
            (symbol.attributes.head_role() == HeadRole::FreeConstructor
                || symbol
                    .attributes
                    .rigid_normal_forms_under_functional_axiom())
                && arguments
                    .iter()
                    .all(|argument| argument.attributes().may_be_rigid)
        }
        TermKind::Variable(_)
        | TermKind::And(..)
        | TermKind::Map { .. }
        | TermKind::List { .. }
        | TermKind::Set { .. } => false,
    }
}

/// The `may_hold_ruled_overload` attribute of a node with this kind: whether the node is an
/// application of a production of a ruled overload family
/// ([`crate::open_point::OverloadSteps::of_member`] answers), a collection, or a node some
/// child's stored attribute holds of. By induction over the term, the stored attribute is false
/// only where no node of the term outside a collection applies such a production and the term
/// holds no collection, so [`holds_ruled_overload`], which asks `of_member` of every node, finds
/// none there and may answer `None` at once. It reads the term's own symbols, whose attributes
/// no one changes once a term holds them. A collection's items have no summary of it, so a
/// collection is `true`, which claims nothing.
#[deny(clippy::wildcard_enum_match_arm)]
fn may_hold_ruled_overload(kind: &TermKind) -> bool {
    match kind {
        TermKind::DomainValue { .. } | TermKind::Variable(_) => false,
        TermKind::Injection { term, .. } => term.attributes().may_hold_ruled_overload,
        TermKind::And(left, right) => {
            left.attributes().may_hold_ruled_overload || right.attributes().may_hold_ruled_overload
        }
        TermKind::Application {
            symbol, arguments, ..
        } => {
            crate::open_point::OverloadSteps::of_member(symbol).is_some()
                || arguments
                    .iter()
                    .any(|argument| argument.attributes().may_hold_ruled_overload)
        }
        TermKind::Map { .. } | TermKind::List { .. } | TermKind::Set { .. } => true,
    }
}

/// The `k_cells` attribute of a node with this kind: 1 at a `<k>` cell whatever its arguments
/// hold, because `rule::find_k_cells` does not descend below a `<k>` cell; otherwise the sum of
/// the children's stored counts, saturated at 2; so the number of `<k>` cells not nested in one,
/// saturated at 2. `tests::walk_flags` compares the stored attribute with the cells
/// `rule::find_k_cells` collects.
fn k_cells(kind: &TermKind) -> u8 {
    if let TermKind::Application { symbol, .. } = kind
        && symbol.is(WellKnownSymbol::KCell)
    {
        return 1;
    }
    // Saturating at 2 after each child is saturating the sum, so the entries' saturated sum
    // stands for theirs.
    if let TermKind::List { heads, rest, .. } = kind {
        let heads = heads.summary().extra.k_cells();
        return rest.as_ref().map_or(heads, |(middle, tails)| {
            (heads + middle.attributes().k_cells + tails.summary().extra.k_cells()).min(2)
        });
    }
    let items = match kind {
        TermKind::Map { entries, rest, .. } => Some((entries.summary().extra.k_cells(), rest)),
        TermKind::Set { elements, rest, .. } => Some((elements.summary().extra.k_cells(), rest)),
        _ => None,
    };
    if let Some((items, rest)) = items {
        return rest.iter().fold(items, |count, rest| {
            (count + rest.attributes().k_cells).min(2)
        });
    }
    fold_children(kind, 0, |count, child| {
        (count + child.attributes().k_cells).min(2)
    })
}

/// What [`constructor_like_difference`] finds of two different constructor-like terms whose
/// difference no position separates reading nothing.
struct ConstructorLikeDifference {
    /// Some position separates them in every reading of kk:t407-overload-uncovered, but only
    /// through a free constructor's no confusion that `constructor{}()` alone states
    /// ([`head::ConstructorGround::AttributeOnly`]): at the position's clash, or at a
    /// decomposition the walk went through to reach it.
    on_attribute: bool,
    /// Some position's route rests on a no confusion the default `constructors-unless-equated`
    /// states nothing of ([`head::ConstructorGround::DefaultStatesNothing`]): it separates
    /// nothing under the default, while `no-confusion` would separate there.
    default_silent: bool,
    /// Where they differ through the row kk:t407-overload-uncovered: whether every family their
    /// difference passes through is closed under meets ([`crate::open_point::OverloadSteps`];
    /// a position is a separation, never a decomposition through written steps, which the walk
    /// passes through to the pairs below), and whether some route to such a position rests on a
    /// no confusion that only `constructor{}()` states.
    overload: Option<(crate::open_point::OverloadSteps, bool)>,
    /// Some position is kk:t764-array-sort's pair ([`array_pair`]), apart only under
    /// `representations`: it separates nothing here, and its point is asked where no other
    /// position separates the terms ([`head::ReadingPair::ArrayRepresentations`]).
    array_pair: bool,
}

/// Whether `left` and `right` are kk:t764-array-sort's pair, `makeArray(2, 0)` and
/// `makeArray(2, 0) [ 0 <- 0 ]` as the library's equations give them (domains.md:168, 174, 177):
/// `arr(.List, 2, 0)` and `arr(ListItem(0), 2, 0)`, in either order, arr the constructor of
/// `Array` ([`SymbolAttributes::array_constructor`]). The list is read by its items, as the term
/// layer holds a list (an evaluated update's `.List ListItem(0)` is the one-item list), the
/// length is the `Int` literal 2, and the default and the one item are the `KItem` injection of
/// the `Int` literal 0, at arr's own `Int` sort. arr's no-confusion instance at that pair is held
/// open under the registry's `rest` (t764 [ruling.kore] (3)); at every other pair of arr terms it
/// stands. Only the pair, not the class of arrays of one length, one default and one value at
/// every index below it (k-rust-a8's ruling T764VAL, 2026-11-30).
pub(crate) fn array_pair(left: &Term, right: &Term) -> bool {
    matches!(
        (array_pair_side(left), array_pair_side(right)),
        (Some(true), Some(false)) | (Some(false), Some(true))
    )
}

/// Which side of kk:t764-array-sort's pair `term` is ([`array_pair`]): `Some(true)` at
/// `arr(.List, 2, 0)`, `Some(false)` at `arr(ListItem(0), 2, 0)`, `None` at any other term.
fn array_pair_side(term: &Term) -> Option<bool> {
    let TermKind::Application {
        symbol,
        sort_arguments,
        arguments,
    } = term.kind()
    else {
        return None;
    };
    if !symbol.attributes.array_constructor || !sort_arguments.as_slice().is_empty() {
        return None;
    }
    let [list, length, default] = arguments.as_slice() else {
        return None;
    };
    let int_sort = symbol.argument_sorts.get(1)?;
    let int_literal = |term: &Term, text: &str| {
        matches!(term.kind(), TermKind::DomainValue { sort, value }
            if sort == int_sort && value.as_utf8().is_ok_and(|value| value == text))
    };
    let zero_item = |term: &Term| {
        matches!(term.kind(), TermKind::Injection { source, target, term }
            if source == int_sort && *target == Sort::simple("SortKItem") && int_literal(term, "0"))
    };
    if !int_literal(length, "2") || !zero_item(default) {
        return None;
    }
    let TermKind::List {
        heads, rest: None, ..
    } = list.kind()
    else {
        return None;
    };
    match heads.len() {
        0 => Some(true),
        1 if heads.first().is_some_and(zero_item) => Some(false),
        _ => None,
    }
}

/// How two different constructor-like terms differ ([`Term::constructor_like_terms_separate`]):
/// `None` where some position separates them in every reading of kk:t407-overload-uncovered and
/// of kk:t396-ctor-attribute-alone, so that nothing is read. Walks the differing argument and
/// operand pairs from the roots: two applications of one symbol outside every ruled family, or
/// two injections of one source and target, differ where some pair below does; a root of a ruled
/// family on either side (directly or under one injection) is the row's position, save a
/// decomposition through written steps ([`crate::open_point::OverloadSteps::written_decomposition`]),
/// which takes no reading and is walked into like any other one-symbol pair; two domain
/// values apart only by a reading ([`head::ReadingPair`]) separate nothing and are passed over,
/// so that they mask no other position; any other differing pair (two symbols outside every
/// family, two literals, two injections of different sorts, a collection) is separated in every
/// reading of kk:t407, unless it is a collection holding an application of a ruled family.
///
/// Each position's route carries the weakest ground of the free constructors' no confusion it
/// rests on ([`head::ConstructorGround`]): the injectivity of every free constructor decomposed
/// on the way down ([`head::ConstructorGround::of_decomposition`]) and, at the position, the
/// clash of its two roots ([`head::ConstructorGround::of_differing_roots`]). Two written lists of
/// one length, and two maps of one key set whose keys are apart reading nothing, differ where
/// some item or value pair does. Any other collection that differs is one position whose
/// ground its collection's theory gives ([`collection_ground`]): lists of different lengths rest
/// on no constructor, sets and maps whose members are apart reading nothing on none either, and
/// otherwise the bound of the no confusion of the free constructors the two collections hold
/// ([`collection_constructor_ground`]), so that its separation is never taken without a reading
/// it may rest on (ruling a8).
#[deny(clippy::wildcard_enum_match_arm)]
fn constructor_like_difference(left: &Term, right: &Term) -> Option<ConstructorLikeDifference> {
    use head::ConstructorGround;
    let mut on_attribute = false;
    let mut default_silent = false;
    let mut array = false;
    let mut overload: Option<(crate::open_point::OverloadSteps, bool)> = None;
    let mut pending: Vec<(&Term, &Term, Option<ConstructorGround>)> = vec![(left, right, None)];
    while let Some((left, right, path)) = pending.pop() {
        if left == right {
            continue;
        }
        let route_on_attribute = |leaf: Option<ConstructorGround>| {
            leaf.max(path) == Some(ConstructorGround::AttributeOnly)
        };
        // A route the default states nothing of separates nothing under it, whatever its leaf.
        let route_silent = |leaf: Option<ConstructorGround>| {
            leaf.max(path) == Some(ConstructorGround::DefaultStatesNothing)
        };
        // A position no reading of kk:t396 reaches (a constructor against a domain value or a
        // collection, or across sorts) separates nothing, and asks nothing; nor is kk:t818's
        // row asked here (no constructor-like term holds an anywhere production's normal form).
        // A clash with a member root of a ruled overload family is taken up by kk:t407's row
        // below (`ruled_overload_family`) before its roots are grounded; were one grounded
        // here, it would separate nothing and ask nothing, which holds in every reading.
        let route_unstated = |leaf: Option<ConstructorGround>| {
            matches!(
                ConstructorGround::weakest(leaf, path),
                Some(
                    ConstructorGround::AnywhereCongruence
                        | ConstructorGround::Unstated
                        | ConstructorGround::OverloadMember { .. }
                )
            )
        };
        if route_silent(None) {
            default_silent = true;
            continue;
        }
        // kk:t764-array-sort's pair: apart only under `representations`, so it separates
        // nothing here and is passed over, as a pair of domain values apart only by a reading
        // is (below); the caller asks its point where no other position separates the terms.
        if array_pair(left, right) {
            array = true;
            continue;
        }
        if let Some(mut steps) = crate::open_point::ruled_overload_family(&[left, right]) {
            // A decomposition of a production separates nothing by itself: the two terms
            // differ where some pair below does, and the route down carries the production's
            // injectivity as its ground (`ConstructorGround::of_decomposition`: a written form
            // F3, else `Unstated`, which withholds in every scope), so the walk asks no row
            // for it here (k-rust-a8's ruling OVLCLEAN-3 of 2026-12-04: no overload step
            // states it). The walk goes on
            // to compare, and a separation there asks the row (k-rust-a8's ruling Q57 of
            // 2026-12-04). Two applications of the production directly, or two injections of
            // it from one source, are walked into below; any other pair is a position.
            let decomposes = match (left.kind(), right.kind()) {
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
                ) => {
                    left_symbol.name == right_symbol.name
                        && left_sorts == right_sorts
                        && left_arguments.len() == right_arguments.len()
                }
                (
                    TermKind::Injection {
                        source: left_source,
                        target: left_target,
                        ..
                    },
                    TermKind::Injection {
                        source: right_source,
                        target: right_target,
                        ..
                    },
                ) => left_source == right_source && left_target == right_target,
                _ => false,
            };
            if !decomposes {
                steps.written_decomposition = false;
                overload = Some(match overload {
                    Some((earlier, through_attribute)) => (
                        earlier & steps,
                        through_attribute || route_on_attribute(None),
                    ),
                    None => (steps, route_on_attribute(None)),
                });
                continue;
            }
        }
        match (left.kind(), right.kind()) {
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
            ) if left_symbol.name == right_symbol.name
                && left_sorts == right_sorts
                && left_arguments.len() == right_arguments.len() =>
            {
                let path = if !left_arguments.is_empty()
                    && left_symbol.attributes.head_role() == HeadRole::FreeConstructor
                {
                    path.max(Some(ConstructorGround::of_decomposition(left_symbol)))
                } else {
                    path
                };
                pending.extend(
                    left_arguments
                        .iter()
                        .zip(right_arguments.iter())
                        .map(|(left, right)| (left, right, path)),
                );
            }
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
            ) if left_source == right_source && left_target == right_target => {
                pending.push((left_operand, right_operand, path));
            }
            // Two written lists of one length are one list exactly where the items at each
            // position are equal (kk:t34-collection-values [ruling.kore] (2)(c)): they differ
            // where some item pair does, through LIST's theory, no constructor.
            (TermKind::List { .. }, TermKind::List { .. })
                if head::WrittenLists::of(left, right)
                    .is_some_and(head::WrittenLists::same_length) =>
            {
                if let Some(lists) = head::WrittenLists::of(left, right) {
                    pending.extend(lists.pairs().map(|(left, right)| (left, right, path)));
                }
            }
            // Two maps of one key set whose keys are pairwise apart reading nothing
            // ([`established_map_values`]) are one map exactly where the values at each key are
            // equal: they differ where some value pair does.
            (TermKind::Map { .. }, TermKind::Map { .. })
                if established_map_values(left, right).is_some() =>
            {
                pending.extend(
                    established_map_values(left, right)
                        .into_iter()
                        .flatten()
                        .map(|(left, right)| (left, right, path)),
                );
            }
            (TermKind::Map { .. } | TermKind::List { .. } | TermKind::Set { .. }, _)
            | (_, TermKind::Map { .. } | TermKind::List { .. } | TermKind::Set { .. }) => {
                let ground = collection_ground(left, right);
                if route_unstated(ground) {
                    continue;
                }
                if route_silent(ground) {
                    default_silent = true;
                    continue;
                }
                let through_attribute = route_on_attribute(ground);
                match [left, right]
                    .into_iter()
                    .filter_map(holds_ruled_overload)
                    .reduce(|left, right| left & right)
                {
                    Some(steps) => {
                        overload = Some(match overload {
                            Some((earlier, through)) => {
                                (earlier & steps, through || through_attribute)
                            }
                            None => (steps, through_attribute),
                        });
                    }
                    None if through_attribute => on_attribute = true,
                    None => return None,
                }
            }
            // Two domain values of one sort whose separation rests on a reading
            // ([`head::ReadingPair`]: `0.0` against `-0.0` only under `written-sign`, two hookless
            // literals only under sentence (a) of kk:t440-hookless-token-dv) are apart in no
            // reading this walk may take, so the position separates nothing here and is passed
            // over: another position may separate the terms on a stronger ground, which one
            // that read them apart in every reading would mask. A reader that takes the pair's
            // reading meets it by its own route
            // (`definedness::terms_apart_reading_free_or_pair`).
            (
                TermKind::DomainValue {
                    sort: left_sort, ..
                },
                TermKind::DomainValue {
                    sort: right_sort, ..
                },
            ) if crate::matching::sort_relation(left_sort, right_sort)
                != crate::matching::SortRelation::Distinct
                && head::ReadingPair::of_domain_values(left, right).is_some() => {}
            _ if route_unstated(ConstructorGround::of_differing_roots(left, right)) => {}
            _ if route_silent(ConstructorGround::of_differing_roots(left, right)) => {
                default_silent = true;
            }
            _ if route_on_attribute(ConstructorGround::of_differing_roots(left, right)) => {
                on_attribute = true;
            }
            _ => return None,
        }
    }
    Some(ConstructorLikeDifference {
        on_attribute,
        default_silent,
        overload,
        array_pair: array,
    })
}

/// The weakest ground of the no confusion of the free constructors two collections hold, for a
/// difference between them whose element comparisons [`constructor_like_difference`] does not
/// see: the injectivity of each applied at one argument or more
/// ([`head::ConstructorGround::of_decompositions_within`]) and the distinctness of each two of
/// one sort and different names or sort arguments
/// ([`head::ConstructorGround::of_differing_root_symbols`]: one parametric name at two sort
/// arguments names two symbols, ruling a8); two applications of different sorts are never
/// compared as one value's two spellings. `None` where they hold no free constructor.
fn collection_constructor_ground(left: &Term, right: &Term) -> Option<head::ConstructorGround> {
    use head::ConstructorGround;
    let mut applied: Vec<(&Arc<Symbol>, &Sorts, Sort)> = Vec::new();
    let mut pending = vec![left, right];
    while let Some(term) = pending.pop() {
        if let TermKind::Application {
            symbol,
            sort_arguments,
            ..
        } = term.kind()
            && symbol.attributes.head_role() == HeadRole::FreeConstructor
        {
            let sort = term.sort();
            if !applied.iter().any(|(known, known_sorts, known_sort)| {
                known.name == symbol.name && *known_sorts == sort_arguments && *known_sort == sort
            }) {
                applied.push((symbol, sort_arguments, sort));
            }
        }
        pending.extend(immediate_children(term.kind()));
    }
    let mut weakest = ConstructorGround::of_decompositions_within(left)
        .max(ConstructorGround::of_decompositions_within(right));
    for (index, (first, _, first_sort)) in applied.iter().enumerate() {
        for (second, _, second_sort) in &applied[index + 1..] {
            if first_sort == second_sort {
                weakest = ConstructorGround::weakest(
                    weakest,
                    ConstructorGround::of_differing_root_symbols(Some(first), Some(second)),
                );
            }
        }
    }
    weakest
}

/// The ground a difference between two different collections (or a collection and another
/// root) rests on, read by each collection's own theory (ruling a8), for
/// [`constructor_like_difference`]. The bound of the free constructors they hold
/// ([`collection_constructor_ground`], with the clash of the roots where one is a constructor's
/// application) is refined wherever it is not one every reading of kk:t396 gives
/// ([`head::ConstructorGround::every_reading`]), whichever reading it rests on, as these
/// separations read none of the constructors they hold:
/// - two written lists of different lengths ([`head::WrittenLists`]) are apart by LIST's theory
///   alone: equal lists have equal lengths (kk:t34-collection-values [ruling.kore] (2)(c)), so
///   nothing of kk:t396 is read (`None`), even where an item holds a constructor the default
///   states nothing of;
/// - two sets, or two maps, of one collection sort and no rest are apart reading nothing where
///   every two of their elements, or of their keys, that differ are apart reading nothing
///   ([`members_apart_reading_nothing`]): the sets, or the maps' key sets, are then of different
///   members or sizes on that ground alone.
///
/// Anywhere else the bound stands, so that a separation resting on a clash only a reading of
/// kk:t396 gives asks it, and one no reading gives separates nothing.
fn collection_ground(left: &Term, right: &Term) -> Option<head::ConstructorGround> {
    let bound = head::ConstructorGround::weakest(
        head::ConstructorGround::of_differing_roots(left, right),
        collection_constructor_ground(left, right),
    );
    // The bound is of the constructors alone: where either holds a value whose separation rests
    // on a reading ([`Term::holds_reading_pair_value`]), the two may differ only there, so the
    // bound stands for nothing unless their theory separates them reading nothing (below).
    let reading_values = left.holds_reading_pair_value() || right.holds_reading_pair_value();
    if head::ConstructorGround::every_reading(bound) && !reading_values {
        return bound;
    }
    if head::WrittenLists::of(left, right).is_some_and(|lists| !lists.same_length()) {
        return None;
    }
    let members = |term: &Term| -> Option<Vec<Term>> {
        match term.kind() {
            TermKind::Set {
                elements,
                rest: None,
                ..
            } => Some(elements.iter().cloned().collect()),
            TermKind::Map {
                entries,
                rest: None,
                ..
            } => Some(entries.iter().map(|(key, _)| key.clone()).collect()),
            _ => None,
        }
    };
    let same_sort = match (left.kind(), right.kind()) {
        (
            TermKind::Set {
                definition: left_definition,
                ..
            },
            TermKind::Set {
                definition: right_definition,
                ..
            },
        ) => left_definition == right_definition,
        (
            TermKind::Map {
                definition: left_definition,
                ..
            },
            TermKind::Map {
                definition: right_definition,
                ..
            },
        ) => left_definition == right_definition,
        _ => false,
    };
    if same_sort
        && let (Some(left_members), Some(right_members)) = (members(left), members(right))
        && left_members != right_members
        && members_apart_reading_nothing(left_members.iter().chain(&right_members))
    {
        return None;
    }
    if reading_values {
        // Apart, if at all, only where a reading of such a value is taken, which this walk
        // does not take: the position separates nothing here.
        return Some(head::ConstructorGround::Unstated);
    }
    bound
}

/// Whether every two different terms of `members` are apart reading nothing of
/// kk:t396-ctor-attribute-alone or kk:t407-overload-uncovered: [`constructor_like_difference`]
/// finds a position that separates them in every reading. A member holding a collection is not
/// compared here, so that the walk does not recurse into itself: such members leave the answer
/// `false`.
///
/// Two different reading-free literals ([`reading_free_literal`]) are apart reading nothing, so
/// only the pairs with another member are compared: `O(n + k n)` comparisons for `k` other
/// members of `n`, where every pair was compared before. Each pair is compared as before, first
/// member first in the order given, and [`constructor_like_difference`] reads nothing but the two
/// terms, so skipping a pair whose answer is known leaves the answer as it was.
pub(crate) fn members_apart_reading_nothing<'t>(members: impl Iterator<Item = &'t Term>) -> bool {
    let mut seen: rustc_hash::FxHashSet<&Term> = rustc_hash::FxHashSet::default();
    let mut distinct: Vec<&Term> = Vec::new();
    for member in members {
        if seen.insert(member) {
            distinct.push(member);
        }
    }
    let holds_collection = |term: &Term| {
        let mut pending = vec![term];
        while let Some(term) = pending.pop() {
            if matches!(
                term.kind(),
                TermKind::Map { .. } | TermKind::List { .. } | TermKind::Set { .. }
            ) {
                return true;
            }
            pending.extend(immediate_children(term.kind()));
        }
        false
    };
    let literal: Vec<bool> = distinct
        .iter()
        .map(|member| reading_free_literal(member))
        .collect();
    // A reading-free literal holds no collection.
    if distinct
        .iter()
        .zip(&literal)
        .any(|(member, literal)| !literal && holds_collection(member))
    {
        return false;
    }
    let others: Vec<usize> = (0..distinct.len())
        .filter(|&index| !literal[index])
        .collect();
    distinct.iter().enumerate().all(|(index, first)| {
        let apart = |second: &&Term| constructor_like_difference(first, second).is_none();
        if literal[index] {
            // Only the other members after it: two literals are apart.
            others
                .iter()
                .filter(|&&other| other > index)
                .all(|&other| apart(&distinct[other]))
        } else {
            distinct[index + 1..].iter().all(apart)
        }
    })
}

/// Whether `term` is a reading-free literal: a domain value under zero or more injections, that
/// holds no value whose separation from another of a different text rests on a reading
/// ([`Term::holds_reading_pair_value`]: neither a hookless literal nor a reading-dependent Float).
///
/// Any two different such terms are apart reading nothing ([`constructor_like_difference`] is
/// `None`). The walk from the pair of roots descends one pair at a time, as each side has at most
/// one child, and starts with no ground on its path. At a pair that differs, neither array pair
/// ([`array_pair`] needs applications) nor overload family
/// ([`crate::open_point::ruled_overload_family`] needs an application at the root or under one
/// injection) is met; two injections of one source and target are walked into, the path
/// unchanged; any other pair (two injections of other sorts, an injection against a domain
/// value, or two domain values) is a position: two domain values are passed over only where
/// [`head::ReadingPair::of_domain_values`] names a route, which it does only where one of them
/// holds a hookless literal or a reading-dependent Float, and the ground of the position,
/// [`head::ConstructorGround::of_differing_roots`], is `None` for two roots neither of which is
/// an application. So the position is none of unstated, silent or on the attribute, and the
/// walk returns `None`. The two terms differ somewhere, so it meets such a position before it
/// runs out of pairs.
pub(crate) fn reading_free_literal(term: &Term) -> bool {
    if term.holds_reading_pair_value() {
        return false;
    }
    let mut node = term;
    loop {
        match node.kind() {
            TermKind::DomainValue { .. } => return true,
            TermKind::Injection { term, .. } => node = term,
            _ => return false,
        }
    }
}

/// The value pairs of two maps of one collection sort and no rest with one key set, whose keys
/// are pairwise apart reading nothing ([`members_apart_reading_nothing`]), in key order: such
/// maps are one map exactly where the values at each key are equal. `None` for every other pair.
fn established_map_values<'t>(
    left: &'t Term,
    right: &'t Term,
) -> Option<Vec<(&'t Term, &'t Term)>> {
    let (
        TermKind::Map {
            definition: left_definition,
            entries: left_entries,
            rest: None,
        },
        TermKind::Map {
            definition: right_definition,
            entries: right_entries,
            rest: None,
        },
    ) = (left.kind(), right.kind())
    else {
        return None;
    };
    (left_definition == right_definition
        && left_entries.len() == right_entries.len()
        && left_entries
            .iter()
            .zip(right_entries.iter())
            .all(|((left_key, _), (right_key, _))| left_key == right_key)
        && members_apart_reading_nothing(left_entries.iter().map(|(key, _)| key)))
    .then(|| {
        left_entries
            .iter()
            .zip(right_entries.iter())
            .map(|((_, left_value), (_, right_value))| (left_value, right_value))
            .collect()
    })
}

/// Whether `term` holds an application of a production of a ruled overload family
/// (`open_point::ruled_overload_family`) at any depth, and if so whether every such family is
/// closed under meets ([`crate::open_point::OverloadSteps`]; a single term is never a
/// decomposition, so its steps are never [`crate::open_point::OverloadSteps::written_decomposition`]).
pub(crate) fn holds_ruled_overload(term: &Term) -> Option<crate::open_point::OverloadSteps> {
    // A term with no such application outside a collection, and no collection, holds none,
    // without the walk (`may_hold_ruled_overload`).
    if !term.attributes().may_hold_ruled_overload {
        return None;
    }
    holds_ruled_overload_walk(term)
}

/// [`holds_ruled_overload`] by its walk alone, whatever the stored `may_hold_ruled_overload`: the
/// reference the shortcut is checked against (`tests::definedness`).
pub(crate) fn holds_ruled_overload_walk(term: &Term) -> Option<crate::open_point::OverloadSteps> {
    let mut held: Option<crate::open_point::OverloadSteps> = None;
    let mut pending = vec![term];
    while let Some(term) = pending.pop() {
        if let Some(steps) = crate::open_point::ruled_overload_family(&[term]) {
            held = Some(held.map_or(steps, |held| held & steps));
        }
        pending.extend(immediate_children(term.kind()));
    }
    held
}

/// Whether two distinct fixed roots decide apartness by their kinds alone. A pair whose roots
/// are not fixed is still apart where a written sentence states its two symbols apart
/// (`stated_apart_step`).
fn distinct_roots_decide(left: head::FixedRoot, right: head::FixedRoot) -> bool {
    /// `Some(true)` for an application, `Some(false)` for an injection, `None` otherwise.
    #[deny(clippy::wildcard_enum_match_arm)]
    fn application(root: head::FixedRoot) -> Option<bool> {
        match root {
            head::FixedRoot::FreeConstructor | head::FixedRoot::EquationHead(_) => Some(true),
            head::FixedRoot::Injection => Some(false),
            head::FixedRoot::DomainValue | head::FixedRoot::Collection(_) => None,
        }
    }
    match (application(left), application(right)) {
        (Some(left), Some(right)) => left || right,
        (None, _) | (_, None) => false,
    }
}

/// The hash of the apartness skeleton of a rigid term, or `None` when `term` is not rigid.
///
/// A term is *rigid* when every node of it is a root [`Term::apart_with`] reads as fixed and
/// decomposes or decides: a domain value, an injection, or an application whose root is a free
/// constructor or a certified equation head ([`apart_root`]). Its *skeleton* is the term with the
/// value text of its domain values erased: its symbols, sort arguments and arities, the source
/// and target sorts of its injections, and the sorts of its domain values.
///
/// Two rigid terms with one skeleton ([`same_apart_skeleton`]) are apart, for every injection
/// callback, exactly when they differ: equal terms are not (the search's first test), and two
/// that differ can differ only in the texts of two domain values of one sort at one position,
/// every pair of nodes above which is two applications of one symbol with the same sort
/// arguments and arity, whose search tries every argument pair, or two injections with one
/// source and one target, whose operands decide them; the pair at that position is apart
/// ([`head::Apart::of_domain_values`]).
///
/// One walk over the term, with its pending nodes on `pending` (left empty), so that a key of any
/// height takes a bounded native stack; none when the stored `may_be_rigid` attribute is false,
/// which says the walk would stop at some node.
pub(crate) fn rigid_apart_skeleton_hash<'t>(
    term: &'t Term,
    pending: &mut Vec<&'t Term>,
) -> Option<u64> {
    pending.clear();
    // A term with a node the walk stops at answers `None` without the walk (`may_be_rigid`).
    if !term.attributes().may_be_rigid() {
        return None;
    }
    rigid_apart_skeleton_walk(term, pending)
}

/// [`rigid_apart_skeleton_hash`] by its walk alone, whatever the stored `may_be_rigid`: the
/// reference the shortcut is checked against (`tests::definedness`).
pub(crate) fn rigid_apart_skeleton_walk<'t>(
    term: &'t Term,
    pending: &mut Vec<&'t Term>,
) -> Option<u64> {
    let mut hasher = FxHasher::default();
    pending.clear();
    pending.push(term);
    while let Some(node) = pending.pop() {
        let rigid = match apart_root(node).map(head::Fixed::root) {
            Some(head::FixedRoot::DomainValue) => {
                let TermKind::DomainValue { sort, .. } = node.kind() else {
                    unreachable!("a domain-value root is a domain value");
                };
                0_u8.hash(&mut hasher);
                sort.hash(&mut hasher);
                true
            }
            Some(head::FixedRoot::Injection) => {
                let TermKind::Injection {
                    source,
                    target,
                    term,
                } = node.kind()
                else {
                    unreachable!("an injection root is an injection");
                };
                1_u8.hash(&mut hasher);
                source.hash(&mut hasher);
                target.hash(&mut hasher);
                pending.push(term);
                true
            }
            Some(head::FixedRoot::FreeConstructor | head::FixedRoot::EquationHead(_)) => {
                let TermKind::Application {
                    symbol,
                    sort_arguments,
                    arguments,
                } = node.kind()
                else {
                    unreachable!("an application root is an application");
                };
                // Two keys of one skeleton are apart without a call only where no decomposition
                // on the way rests on `constructor{}()` alone; such a key is decided pairwise,
                // where the reading is asked
                // (`head::ConstructorGround::decomposes_short_of_every_reading`).
                if head::ConstructorGround::decomposes_short_of_every_reading(symbol, arguments) {
                    pending.clear();
                    return None;
                }
                2_u8.hash(&mut hasher);
                symbol.name.hash(&mut hasher);
                sort_arguments.hash(&mut hasher);
                arguments.len().hash(&mut hasher);
                // Reversed, so that the walk is in preorder.
                pending.extend(arguments.iter().rev());
                true
            }
            Some(head::FixedRoot::Collection(_)) | None => false,
        };
        if !rigid {
            pending.clear();
            return None;
        }
    }
    Some(hasher.finish())
}

/// Whether two rigid terms (see [`rigid_apart_skeleton_hash`]) have one apartness skeleton:
/// equal symbols, sort arguments and arities, equal injection sorts and equal domain-value sorts
/// at every position. Compares the pairs of nodes on a work list.
pub(crate) fn same_apart_skeleton(left: &Term, right: &Term) -> bool {
    // The first argument pair of each application pair, and an injection pair's operands, are
    // compared in place, so that keys whose nodes have at most one argument each are compared
    // without allocating.
    let mut pending = Vec::new();
    let (mut left, mut right) = (left, right);
    loop {
        let next = if left.ptr_eq(right) {
            None
        } else {
            match (left.kind(), right.kind()) {
                (
                    TermKind::DomainValue { sort: left, .. },
                    TermKind::DomainValue { sort: right, .. },
                ) => {
                    if left != right {
                        return false;
                    }
                    None
                }
                (
                    TermKind::Injection {
                        source: left_source,
                        target: left_target,
                        term: left,
                    },
                    TermKind::Injection {
                        source: right_source,
                        target: right_target,
                        term: right,
                    },
                ) => {
                    if left_source != right_source || left_target != right_target {
                        return false;
                    }
                    Some((left, right))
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
                ) => {
                    if !(Arc::ptr_eq(left_symbol, right_symbol) || left_symbol == right_symbol)
                        || left_sorts != right_sorts
                        || left_arguments.len() != right_arguments.len()
                    {
                        return false;
                    }
                    let mut pairs = left_arguments.iter().zip(right_arguments);
                    let first = pairs.next();
                    pending.extend(pairs);
                    first
                }
                _ => return false,
            }
        };
        match next.or_else(|| pending.pop()) {
            Some((next_left, next_right)) => (left, right) = (next_left, next_right),
            None => return true,
        }
    }
}

/// Levels of argument and operand pairs [`Term::apart_with`] searches by recursion before it
/// hands a pair to [`apart_on_work_list`]: enough for the keys and operands it is mostly asked
/// about (a domain value below an injection, a constructor over a few levels of them), which
/// then need neither an allocation nor a reference count, and few enough that the recursion is
/// a small part of the stack red zone.
const RECURSIVE_APART_LEVELS: usize = 8;

/// [`Term::apart_with`] by recursion for `levels` more levels of pairs, then on the work list.
fn apart_by_recursion(
    left: &Term,
    right: &Term,
    injections: &dyn Fn(&Term, &Term) -> InjectionComparison,
    levels: usize,
) -> Option<head::Apart> {
    match apart_step(left, right, injections) {
        ApartStep::Apart(witness) => Some(witness),
        ApartStep::Undecided => None,
        // Two applications of one overloaded production are apart through an argument pair only
        // by the production's injectivity at uncovered arguments (kk:t407-overload-uncovered),
        // and two whose one way rests on `injective{}()` alone by kk:t493's default: each is
        // asked once a pair is found apart, so nothing is read where none is
        // (`lifts_apart_argument`).
        ApartStep::Arguments(same) if levels > 0 => same
            .pairs()
            .find_map(|(left, right)| apart_by_recursion(left, right, injections, levels - 1))
            .filter(|_| lifts_apart_argument(left, right))
            .map(|argument| head::Apart::through_argument(same, argument)),
        ApartStep::Operands(left, right) if levels > 0 => {
            apart_by_recursion(left, right, injections, levels - 1)
        }
        ApartStep::ComparedOperands(left, right) if levels > 0 => {
            apart_by_recursion(&left, &right, injections, levels - 1)
        }
        ApartStep::Items(lists) if levels > 0 => lists
            .pairs()
            .find_map(|(left, right)| apart_by_recursion(left, right, injections, levels - 1))
            .and_then(|item| head::Apart::through_list_item(lists, item)),
        ApartStep::Arguments(_)
        | ApartStep::Items(_)
        | ApartStep::Operands(..)
        | ApartStep::ComparedOperands(..) => {
            apart_on_work_list(left.clone(), right.clone(), injections)
        }
    }
}

/// [`Term::apart_with`] with the application pairs above the pair being tried kept on a work
/// list, so that the search takes the same native stack whatever the height of the terms.
///
/// It tries the pairs in the order of the recursion and answers the same: the first apart pair
/// decides, an application pair whose argument pairs are all undecided is undecided, and an
/// injection pair is replaced by its operands, which decide it. The witness found at the
/// innermost pair is lifted through every application pair above it.
fn apart_on_work_list(
    left: Term,
    right: Term,
    injections: &dyn Fn(&Term, &Term) -> InjectionComparison,
) -> Option<head::Apart> {
    let mut frames = Vec::<ApartFrame>::new();
    let mut next = Some((left, right));
    loop {
        if let Some((left, right)) = next.take() {
            let operands = match apart_step(&left, &right, injections) {
                // Lifted through an application pair of an overloaded production only by its
                // injectivity at uncovered arguments (kk:t407-overload-uncovered), and through
                // one whose one way rests on `injective{}()` alone only by kk:t493's default
                // (`lifts_apart_argument`): where the reading does not separate, that pair and
                // every pair inside it is undecided, and its parent tries its next argument pair.
                ApartStep::Apart(witness) => {
                    match frames.iter().position(|frame| !frame.lifts_apart_item()) {
                        None => return Some(lift_apart(&frames, witness)),
                        Some(refused) => frames.truncate(refused),
                    }
                    None
                }
                ApartStep::Undecided => None,
                ApartStep::Arguments(_) | ApartStep::Items(_) => {
                    frames.push(ApartFrame {
                        left,
                        right,
                        tried: 0,
                    });
                    None
                }
                ApartStep::Operands(left, right) => Some((left.clone(), right.clone())),
                ApartStep::ComparedOperands(left, right) => Some((left, right)),
            };
            if operands.is_some() {
                next = operands;
                continue;
            }
        }
        // The next argument pair of the innermost application pair that has one left.
        while next.is_none() {
            let frame = frames.last_mut()?;
            next = frame
                .arguments()
                .get(frame.tried)
                .map(|(left, right)| (left.clone(), right.clone()));
            frame.tried += 1;
            if next.is_none() {
                frames.pop();
            }
        }
    }
}

/// An application pair of one free symbol, or a pair of written lists of one length
/// ([`head::WrittenLists`]), above the pair [`apart_on_work_list`] is trying, apart when a pair
/// of its arguments (items) is; `tried` argument (item) pairs were undecided.
struct ApartFrame {
    left: Term,
    right: Term,
    tried: usize,
}

impl ApartFrame {
    /// The argument pairs of the frame's applications, read from their kinds: the pairs of the
    /// [`head::SameApplication`] that [`apart_step`] found for them, without classifying both
    /// roots again for every argument. The witness is still lifted through that
    /// `SameApplication` ([`lift_apart`]). For two lists, their item pairs.
    fn arguments(&self) -> ArgumentPairs<'_> {
        match (self.left.kind(), self.right.kind()) {
            (
                TermKind::Application {
                    arguments: left, ..
                },
                TermKind::Application {
                    arguments: right, ..
                },
            ) => ArgumentPairs::Arguments { left, right },
            _ => ArgumentPairs::Items(
                self.lists()
                    .expect("a frame is a pair of applications or of written lists of one length"),
            ),
        }
    }

    /// The frame's two lists, where it is a pair of written lists.
    fn lists(&self) -> Option<head::WrittenLists<'_>> {
        head::WrittenLists::of(&self.left, &self.right)
    }

    /// Whether an argument (item) pair found apart makes the frame's pair apart: for two
    /// applications, [`lifts_apart_argument`]; two written lists of one length need no reading.
    fn lifts_apart_item(&self) -> bool {
        self.lists().is_some() || lifts_apart_argument(&self.left, &self.right)
    }
}

/// The argument lists of an [`ApartFrame`]'s applications, of one length, or its two lists.
enum ArgumentPairs<'t> {
    Arguments { left: &'t [Term], right: &'t [Term] },
    Items(head::WrittenLists<'t>),
}

impl<'t> ArgumentPairs<'t> {
    fn get(&self, index: usize) -> Option<(&'t Term, &'t Term)> {
        match self {
            Self::Arguments { left, right } => left.get(index).zip(right.get(index)),
            Self::Items(lists) => lists.get(index),
        }
    }
}

std::thread_local! {
    /// The first, in [`head::ReadingPair`]'s order, of the pairs whose separation rests on a
    /// reading that the innermost [`Term::apart_with`] search on this thread met, which it
    /// leaves to the end of the search.
    static READING_PAIR: std::cell::Cell<Option<head::ReadingPair>> =
        const { std::cell::Cell::new(None) };
    /// The route whose reading the innermost [`Term::apart_with`] on this thread took, with the
    /// evidence, while it searches again to lift a pair of that route to its terms: such a pair
    /// is then apart ([`head::Apart::of_reading_pair`]).
    static TAKEN_READING: std::cell::Cell<Option<(head::ReadingPair, head::PairRead)>> =
        const { std::cell::Cell::new(None) };
}

/// What one pair of [`Term::apart_with`]'s search decides at its roots.
enum ApartStep<'t> {
    Apart(head::Apart),
    Undecided,
    /// Two applications of one free symbol, or of one symbol a written sentence or
    /// `injective{}()` states one way: their argument pairs decide, through the reading the pair
    /// asks once one of them is found apart ([`lifts_apart_argument`]).
    Arguments(head::SameApplication<'t>),
    /// Two written lists of one length ([`head::WrittenLists`]): their item pairs decide, each
    /// in order, by this same search.
    Items(head::WrittenLists<'t>),
    /// Two injections with one source and one target sort: their operands decide.
    Operands(&'t Term, &'t Term),
    /// Two other injections, equal exactly when these terms are, which decide them.
    ComparedOperands(Term, Term),
}

/// The root of a term whose value has that root, with the simplifier's certificate as the only
/// evidence for an equation head.
fn apart_root(term: &Term) -> Option<head::Fixed<'_>> {
    match head::classify_value(term, &mut head::CertifiedOnly) {
        head::Head::Fixed(fixed) => Some(fixed),
        // A variable, a conjunction, a function, an equation head without the certificate,
        // or a macro or alias: its value's root is not the term's.
        head::Head::Open(_) | head::Head::Residual => None,
    }
}

/// Whether an argument pair found apart makes `left` and `right`, two applications that
/// [`apart_step`] found to be of one symbol, apart, asking a reading only where one decides it.
///
/// Where both roots are fixed (a free constructor, a certified equation head) or a written
/// sentence states the symbol one way, the pair is apart by that alone, which asks nothing. Two
/// applications of an overloaded production are apart only by its injectivity at uncovered
/// arguments (kk:t407-overload-uncovered, `open_point::separates_overloaded`). Two whose one way
/// rests on `injective{}()` alone ([`head::SameApplication::of_injective_attribute`], read by
/// `stated_apart_step` once no reading-free fact decides them) are apart by kk:t493's default
/// `injectivity-unless-equated`, asked here, where it decides
/// (`open_point::rests_on_injectivity_unless_equated`): a search that finds no apart argument
/// pair takes no reading of the row.
fn lifts_apart_argument(left: &Term, right: &Term) -> bool {
    crate::open_point::separates_overloaded(left, right)
        && (!one_way_by_injective_attribute_alone(left, right)
            || crate::open_point::rests_on_injectivity_unless_equated())
}

/// Whether `left` and `right` are two applications of one symbol that only
/// [`head::SameApplication::of_injective_attribute`] reads as one way: their roots are not both
/// fixed, which would compare them first (`same_application`'s order). A symbol a written
/// sentence states one way is no such symbol
/// (`SymbolAttributes::one_way_rests_on_injective_attribute`).
fn one_way_by_injective_attribute_alone(left: &Term, right: &Term) -> bool {
    head::SameApplication::of_injective_attribute(left, right).is_some()
        && (apart_root(left).is_none() || apart_root(right).is_none())
}

/// The argument pairs of two applications that [`apart_step`] found to be of one free symbol,
/// or of one symbol a written sentence or `injective{}()` states one way (`stated_apart_step`),
/// each read in that order, so that a fact that asks no reading decides first.
fn same_application<'t>(left: &'t Term, right: &'t Term) -> head::SameApplication<'t> {
    if let (Some(left_root), Some(right_root)) = (apart_root(left), apart_root(right)) {
        let head::RootComparison::SameApplication(same) =
            head::compare_roots(left_root, right_root)
        else {
            unreachable!("an application pair of fixed roots has one free symbol");
        };
        return same;
    }
    head::SameApplication::of_stated_one_way(left, right)
        .or_else(|| head::SameApplication::of_injective_attribute(left, right))
        .expect("an application pair without fixed roots has one symbol stated one way")
}

/// A pair whose roots [`apart_step`] does not separate by their shape, apart where a written
/// sentence states its two symbols apart ([`head::Apart::of_stated_symbols`]) and one side is
/// defined by construction (`ceil_free`: for a plain application, its one value is stated too,
/// and so are its arguments').
///
/// The sentence alone makes the two denotations disjoint. The defined side asked here does not
/// make the enclosing terms defined: `c(a, g)` and `c(b, g)` are apart through `a` and `b` and
/// still both `\bottom` where `g` is, so a reading of apartness as different values asks the
/// definedness of the terms it compares (`Term::structurally_distinct_with`). The gate here keeps
/// every other reader of [`Term::apart_with`] (the simplifier's `Apart::equality`, `KEQUAL`, key
/// apartness) where it was before the stated sentence was read: two constants stated apart with
/// no one value stay undecided. A side whose only obligations are one values resting on
/// `functional{}()` alone is defined under kk:t397's reading `functional-axiom`, asked in the
/// reader's scope ([`with_one_side_defined`]).
///
/// Two applications of one symbol a written sentence states one way
/// ([`head::SameApplication::of_stated_one_way`]) are decided by their argument pairs, each
/// pair under its own gate here: the sentence makes the two disjoint wherever a pair of
/// arguments is, which asks nothing of the applications' own definedness.
///
/// An application and an injection into its result sort are apart where
/// kk:t401-inj-ctor-distinct's convention holds of the symbol at the injection's source sort
/// ([`head::Apart::of_convention_injection`]), under the same gate as a stated pair: the
/// convention's sentence is of the stated form F2's shape, and makes the two disjoint, not
/// different values where both may be empty. A free constructor's application and an
/// injection have fixed roots, which [`apart_step`] compares before this is asked, by the same
/// convention ([`head::Apart::of_roots`]).
#[inline]
fn stated_apart_step<'t>(left: &'t Term, right: &'t Term) -> ApartStep<'t> {
    if let Some(same) = head::SameApplication::of_stated_one_way(left, right) {
        return ApartStep::Arguments(same);
    }
    // The same where the one way rests on `injective{}()` alone, kk:t493's default. The reading
    // is asked only once an argument pair is found apart, where it decides the pair
    // ([`lifts_apart_argument`]); no other test here decides two applications of one symbol.
    if let Some(same) = head::SameApplication::of_injective_attribute(left, right) {
        return ApartStep::Arguments(same);
    }
    with_one_side_defined(left, right, || {
        head::Apart::of_stated_symbols(left, right)
            .or_else(|| head::Apart::of_convention_injection(left, right))
    })
    .map_or(ApartStep::Undecided, ApartStep::Apart)
}

/// `decide`'s answer where one of `left` and `right` is defined on every valuation, and `None`
/// elsewhere: R-eq's gate, which two apart denotations need before they refute their equality,
/// since both are `\bottom` where neither side is defined.
///
/// A side is defined by construction where it is `ceil_free`, which asks nothing. Where neither
/// is, but one is defined under kk:t397's reading `functional-axiom`
/// ([`Term::ceil_free_under_functional_axiom`]), the reading is asked once `decide` has
/// answered, so a run records it only on an answer that rests on it
/// (`open_point::rests_on_functional_axiom`, as `SymbolAttributes::has_one_value` asks it): a
/// default run takes and records it, a strict run halts, and work that must hold in every
/// reading withholds.
#[inline]
pub(crate) fn with_one_side_defined<T>(
    left: &Term,
    right: &Term,
    decide: impl FnOnce() -> Option<T>,
) -> Option<T> {
    if left.ceil_free() || right.ceil_free() {
        return decide();
    }
    if !left.ceil_free_under_functional_axiom() && !right.ceil_free_under_functional_axiom() {
        return None;
    }
    let decided = decide()?;
    crate::open_point::rests_on_functional_axiom().then_some(decided)
}

/// One pair of [`Term::apart_with`]'s search, decided at its roots where they decide.
///
/// Inlined into both searches: on all pairs of 400 map keys `inj{Int, KItem}(\dv{Int}(…))`, the
/// search took 26 % more instructions than a plain recursion with a call per pair here, and 4 %
/// more inlined.
#[deny(clippy::wildcard_enum_match_arm)]
#[inline(always)]
fn apart_step<'t>(
    left: &'t Term,
    right: &'t Term,
    injections: &dyn Fn(&Term, &Term) -> InjectionComparison,
) -> ApartStep<'t> {
    if left == right {
        return ApartStep::Undecided;
    }
    let (Some(left_root), Some(right_root)) = (apart_root(left), apart_root(right)) else {
        return stated_apart_step(left, right);
    };
    match head::compare_roots(left_root, right_root) {
        head::RootComparison::Distinct(witness) => {
            // Distinct roots one of which is an overloaded production are apart only by
            // `overload-equal`'s distinctness at uncovered arguments (kk:t407-overload-uncovered).
            if distinct_roots_decide(left_root.root(), right_root.root())
                && crate::open_point::separates_overloaded(left, right)
            {
                // A pair no reading of kk:t396 speaks of (a free constructor against a domain
                // value, a collection, a symbol without `constructor{}()` outside kk:t818's
                // scope, or one of another sort, t396 (6) and (13)), and an application against
                // an injection kk:t401-inj-ctor-distinct's convention does not part, is not apart
                // by its roots: the search goes on to the next pair, which may decide.
                let apart = head::Apart::of_roots(witness, left_root, right_root);
                if apart.constructor_ground() == Some(head::ConstructorGround::Unstated) {
                    ApartStep::Undecided
                } else {
                    ApartStep::Apart(apart)
                }
            } else {
                // Two applications reach here only where the overload family's reading of
                // kk:t407-overload-uncovered does not separate them, which that row names; a
                // stated sentence does not answer the row here.
                ApartStep::Undecided
            }
        }
        // kk:t764-array-sort's pair is apart only under `representations`, which the decided
        // `rest` is not (`open_point::separates_array_pair`): routed as a pair of domain values
        // apart only by a reading is, so that the point is asked where no other pair decides,
        // and decomposed as any other pair once the work took the reading that separates it.
        head::RootComparison::SameApplication(_)
            if array_pair(left, right)
                && !TAKEN_READING
                    .get()
                    .is_some_and(|(taken, _)| taken == head::ReadingPair::ArrayRepresentations) =>
        {
            let pair = head::ReadingPair::ArrayRepresentations;
            READING_PAIR.set(Some(READING_PAIR.get().map_or(pair, |met| met.min(pair))));
            ApartStep::Undecided
        }
        head::RootComparison::SameApplication(same) => ApartStep::Arguments(same),
        // Applications of one symbol with different arities are ill-formed.
        head::RootComparison::ArityMismatch => ApartStep::Undecided,
        // One symbol whose sort arguments are one on some instances of their sort variables:
        // the two terms are one term there.
        head::RootComparison::OpenSortArguments => ApartStep::Undecided,
        head::RootComparison::DomainValues => head::Apart::of_domain_values(left_root, right_root)
            .map_or_else(
                || {
                    if let Some(pair) = head::Apart::reading_pair(left_root, right_root) {
                        if let Some((taken, read)) = TAKEN_READING.get()
                            && taken == pair
                        {
                            return ApartStep::Apart(head::Apart::of_reading_pair(read));
                        }
                        READING_PAIR
                            .set(Some(READING_PAIR.get().map_or(pair, |met| met.min(pair))));
                    }
                    ApartStep::Undecided
                },
                ApartStep::Apart,
            ),
        head::RootComparison::Injections => {
            let (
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
            ) = (left.kind(), right.kind())
            else {
                unreachable!("two injection roots are injections");
            };
            if left_source == right_source && left_target == right_target {
                // One injection is injective, so disjoint operands have disjoint images.
                return ApartStep::Operands(left_operand, right_operand);
            }
            let comparison = injections(left, right);
            match comparison {
                InjectionComparison::Distinct => head::Apart::of_injection_sorts(&comparison)
                    .map_or(ApartStep::Undecided, ApartStep::Apart),
                // The injections are equal exactly when these terms are, so a witness for
                // the terms is one for the injections.
                InjectionComparison::Compare(left, right) => {
                    ApartStep::ComparedOperands(left, right)
                }
                InjectionComparison::Undecided => ApartStep::Undecided,
            }
        }
        head::RootComparison::Collections(head::CollectionKind::List) => {
            list_apart_step(left, right)
        }
        head::RootComparison::Collections(
            head::CollectionKind::Map | head::CollectionKind::Set,
        ) => ApartStep::Undecided,
    }
}

/// Two lists' pair of [`Term::apart_with`]'s search, out of line from the inlined [`apart_step`]:
/// two written lists ([`head::WrittenLists`]) of different lengths are apart, and two of one
/// length are decided by their item pairs; any other two lists stay undecided.
#[inline(never)]
fn list_apart_step<'t>(left: &'t Term, right: &'t Term) -> ApartStep<'t> {
    let Some(lists) = head::WrittenLists::of(left, right) else {
        return ApartStep::Undecided;
    };
    match head::Apart::of_list_lengths(lists) {
        Some(witness) => ApartStep::Apart(witness),
        None => ApartStep::Items(lists),
    }
}

/// The witness for the outermost pair of [`apart_on_work_list`]'s search from the witness for
/// the innermost one, lifted through every application pair above it (an argument pair apart
/// makes the applications apart); an injection pair passes a witness for its operands through
/// unchanged, so it needs no frame.
fn lift_apart(frames: &[ApartFrame], witness: head::Apart) -> head::Apart {
    frames
        .iter()
        .rev()
        .fold(witness, |witness, frame| match frame.lists() {
            Some(lists) => head::Apart::through_list_item(lists, witness)
                .expect("a list frame holds two written lists of one length"),
            None => {
                head::Apart::through_argument(same_application(&frame.left, &frame.right), witness)
            }
        })
}

/// How two injections with different source sorts into one position compare; see
/// [`Term::apart_with`].
pub(crate) enum InjectionComparison {
    /// No value of one injection is a value of the other.
    Distinct,
    /// The injections are equal exactly when these two terms are.
    Compare(Term, Term),
    /// Nothing is known.
    Undecided,
}

/// Whether `key` has a key header: whether it is rigid through
/// free roots alone, every node of it a domain value, an injection, or an application of a
/// symbol whose role is [`HeadRole::FreeConstructor`]. Its header is then its apartness skeleton
/// ([`same_apart_skeleton`]), and two distinct keys of one header are apart for every definition
/// and every injection callback (see [`rigid_apart_skeleton_hash`]: such a key is rigid, and a
/// free root needs no certificate, so the class depends on the key alone).
///
/// One walk, the first argument of each application taken in place and the others kept on a
/// work list, so that a key whose nodes have at most one argument each, such as a key cell
/// `<id>(\dv{Int}("1"))`, is walked without allocating, and a key of any height takes a
/// bounded native stack.
pub(crate) fn has_key_header(key: &Term) -> bool {
    // A key with a node the walk stops at has no header, without the walk (`may_be_rigid`).
    key.attributes().may_be_rigid() && key_header_walk(key)
}

/// [`has_key_header`] by its walk alone, whatever the stored `may_be_rigid`: the reference the
/// shortcut is checked against (`tests::definedness`).
pub(crate) fn key_header_walk(key: &Term) -> bool {
    let mut pending = Vec::new();
    let mut node = key;
    loop {
        match node.kind() {
            TermKind::DomainValue { .. } => match pending.pop() {
                Some(next) => node = next,
                None => return true,
            },
            TermKind::Injection { term, .. } => node = term,
            TermKind::Application {
                symbol, arguments, ..
            } if symbol.attributes.head_role() == HeadRole::FreeConstructor
                // A decomposition that rests on `constructor{}()` alone separates two keys of
                // one skeleton only under a reading the header cannot record
                // (`head::ConstructorGround::decomposes_short_of_every_reading`).
                && !head::ConstructorGround::decomposes_short_of_every_reading(symbol, arguments) =>
            {
                match arguments.split_first() {
                    Some((first, others)) => {
                        pending.extend(others);
                        node = first;
                    }
                    None => match pending.pop() {
                        Some(next) => node = next,
                        None => return true,
                    },
                }
            }
            _ => return false,
        }
    }
}

fn options_ptr_eq(left: Option<&Term>, right: Option<&Term>) -> bool {
    match (left, right) {
        (None, None) => true,
        (Some(left), Some(right)) => left.ptr_eq(right),
        _ => false,
    }
}

/// `value` in the canonical text of `kind` at `sort` ([`k_rust_domain::canonical_text`]),
/// keeping its allocation when it is already canonical or names no element.
fn canonical_text(kind: DomainKind, sort: &Sort, value: KoreString) -> KoreString {
    k_rust_domain::canonical_text(kind, sort, value.as_bytes()).map_or(value, KoreString::from)
}

/// The entries and the rest of `term` as an operand of a concatenation of maps of `definition`:
/// those of a map of the definition (its tree, shared), and no entries otherwise.
fn map_parts(definition: &Arc<MapDefinition>, term: &Term) -> (Items<(Term, Term)>, Option<Term>) {
    match term.kind() {
        TermKind::Map {
            definition: found,
            entries,
            rest,
        } if found == definition => (entries.clone(), rest.clone()),
        _ => (Items::new(), Some(term.clone())),
    }
}

/// `_List_` of `left` and `right`: when both are lists of `definition` and at most one has a
/// middle, the list of their items in order, the trees joined (`O(log n)` nodes, no item read);
/// a list without a middle and another term, the list with that term as its middle; otherwise
/// the application itself.
fn combine_lists(
    definition: Arc<ListDefinition>,
    symbol: Arc<Symbol>,
    sort_arguments: Sorts,
    left: Term,
    right: Term,
) -> Term {
    match (left.kind(), right.kind()) {
        (
            TermKind::List {
                definition: left_definition,
                heads: left_heads,
                rest: left_rest,
            },
            TermKind::List {
                definition: right_definition,
                heads: right_heads,
                rest: right_rest,
            },
        ) if left_definition == &definition && right_definition == &definition => {
            match (left_rest, right_rest) {
                (None, rest) => {
                    Term::list_of_items(definition, left_heads.join(right_heads), rest.clone())
                }
                (Some((middle, tails)), None) => Term::list_of_items(
                    definition,
                    left_heads.clone(),
                    Some((middle.clone(), tails.join(right_heads))),
                ),
                (Some(_), Some(_)) => {
                    Term::application_raw(symbol, sort_arguments, vec![left, right])
                }
            }
        }
        (
            TermKind::List {
                definition: found,
                heads,
                rest: None,
            },
            _,
        ) if found == &definition => {
            Term::list_of_items(definition, heads.clone(), Some((right, Items::new())))
        }
        (
            _,
            TermKind::List {
                definition: found,
                heads,
                rest: None,
            },
        ) if found == &definition => {
            Term::list_of_items(definition, Items::new(), Some((left, heads.clone())))
        }
        _ => Term::application_raw(symbol, sort_arguments, vec![left, right]),
    }
}

fn combine_sets(
    definition: Arc<SetDefinition>,
    symbol: Arc<Symbol>,
    sort_arguments: Sorts,
    left: Term,
    right: Term,
) -> Term {
    let (left_elements, left_rest) = set_parts(&definition, &left);
    let (right_elements, right_rest) = set_parts(&definition, &right);
    let elements = left_elements.union(&right_elements);
    let rest = match (left_rest, right_rest) {
        (None, rest) | (rest, None) => rest,
        (Some(left), Some(right)) => Some(Term::application_raw(
            symbol,
            sort_arguments,
            vec![left, right],
        )),
    };
    Term::set_of_items(definition, elements, rest)
}

/// The elements and the rest of `term` as an operand of a concatenation of sets of `definition`:
/// those of a set of the definition (its tree, shared), and no elements otherwise.
fn set_parts(definition: &Arc<SetDefinition>, term: &Term) -> (Items<Term>, Option<Term>) {
    match term.kind() {
        TermKind::Set {
            definition: found,
            elements,
            rest,
        } if found == definition => (elements.clone(), rest.clone()),
        _ => (Items::from_vec(Vec::new()), Some(term.clone())),
    }
}

/// The result sort of an application of `symbol` at `sort_arguments`: its declared result sort
/// with each of its sort variables replaced by the argument at that variable's position. A
/// symbol's result sort mentions only the symbol's own sort variables (checked at load), so a
/// symbol without sort variables has its declared result sort. A variable without an argument
/// at its position stays; of two positions of one name (load refuses them), the last one with
/// an argument counts.
fn instantiate_result_sort(symbol: &Symbol, sort_arguments: &[Sort]) -> Sort {
    fn instantiate(sort: Sort, variables: &[Name], arguments: &[Sort]) -> Sort {
        match sort.node() {
            SortNode::Variable(name) => variables
                .iter()
                .zip(arguments)
                .rev()
                .find_map(|(variable, argument)| (variable == name).then_some(*argument))
                .unwrap_or(sort),
            SortNode::Application {
                name,
                arguments: inner,
            } if sort.has_variable() => Sort::application_of(
                name.clone(),
                inner
                    .iter()
                    .map(|argument| instantiate(*argument, variables, arguments))
                    .collect(),
            ),
            SortNode::Application { .. } => sort,
        }
    }
    if symbol.sort_variables.is_empty() {
        return symbol.result_sort;
    }
    instantiate(symbol.result_sort, &symbol.sort_variables, sort_arguments)
}

fn combine_attributes<'a>(terms: impl IntoIterator<Item = &'a Term>) -> TermAttributes {
    let mut shape = ChildShape::new();
    for term in terms {
        shape.add(term);
    }
    shape.finish()
}

/// The conjunctive shape of a node's immediate children, accumulated once per child, and the
/// union of their variables, which shares the largest child set's handle.
struct ChildShape<'a> {
    attributes: TermAttributes,
    variables: variables::Union<'a>,
}

impl<'a> ChildShape<'a> {
    /// The flags are conjunctions over child terms. Their identity is true, which is essential
    /// for nullary constructors and empty builtin collections to be recognized as concrete
    /// constructor-like values.
    fn new() -> Self {
        Self::of(TermAttributes {
            constructor_like: true,
            concrete_after_normalization: true,
            ..TermAttributes::default()
        })
    }

    /// The shape starting from `attributes`, whose variables are ignored: the variables are
    /// those given to [`add_variables`](Self::add_variables) and [`add`](Self::add).
    fn of(attributes: TermAttributes) -> Self {
        Self {
            attributes,
            variables: variables::Union::new(),
        }
    }

    fn add_variables(&mut self, variables: &'a Variables) {
        self.variables.add(variables);
    }

    /// Add the variables of a list's or a set's items: `large`, the keys of their summary's
    /// multiset ([`large_items_variables`]), or, when there is none, each item's own variable
    /// set.
    fn add_items_variables(&mut self, items: &'a Items<Term>, large: Option<&'a Variables>) {
        match large {
            Some(variables) => self.add_variables(variables),
            None => {
                for item in items {
                    self.add_variables(&item.attributes().variables);
                }
            }
        }
    }

    #[inline]
    fn add(&mut self, child: &'a Term) {
        let attributes = child.attributes();
        self.variables.add(&attributes.variables);
        self.attributes.evaluated &= attributes.evaluated;
        self.attributes.value_claimed &= attributes.value_claimed;
        self.attributes.constructor_like &= attributes.constructor_like;
        self.attributes.concrete_after_normalization &= attributes.concrete_after_normalization;
        self.attributes.can_be_evaluated &= attributes.can_be_evaluated;
    }

    fn finish(self) -> TermAttributes {
        TermAttributes {
            variables: self.variables.finish(),
            ..self.attributes
        }
    }
}

/// The variables of a list's or a set's items as the keys of their summary's multiset, or
/// `None` for at most `B` items. Those are one leaf, whose items' own variable sets are united
/// as any node's children's are, sharing the largest one's handle
/// ([`ChildShape::add_items_variables`]), instead of being copied out of the leaf's multiset.
fn large_items_variables(items: &Items<Term>) -> Option<Variables> {
    (items.len() > chunked::DEFAULT_BRANCHING)
        .then(|| Variables::of_multiset(&items.summary().group))
}

#[cfg(debug_assertions)]
#[derive(Clone, Copy)]
enum EvaluatedCache {
    Structural,
    Marked,
}

/// What a domain value's domain kind says of it that its sort and text do not: whether it is a
/// hookless literal ([`TermAttributes::holds_hookless_literal`]), and whether it is a Float value
/// whose identity rests on a reading ([`TermAttributes::holds_reading_float`]).
#[derive(Clone, Copy)]
struct DomainMarks {
    hookless: bool,
    reading_float: bool,
}

impl DomainMarks {
    /// A value built without a kind (a test build, the drop sentinel) or of a kind that marks
    /// nothing.
    const NONE: Self = Self {
        hookless: false,
        reading_float: false,
    };

    /// The marks of the value of `kind` whose canonical text is `value`.
    fn of(kind: DomainKind, value: &KoreString) -> Self {
        Self {
            hookless: kind == DomainKind::Token,
            reading_float: kind == DomainKind::Float
                && value.as_utf8().is_ok_and(|text| {
                    float_class::FloatLiteralClass::of_canonical(text)
                        .point()
                        .is_some()
                }),
        }
    }
}

/// Ordinary construction supplies only a kind. Cache reconstruction supplies an immutable
/// source, never caller-selected attributes or a kind that could disagree with that source.
enum TermAllocation<'a> {
    Structural(TermKind),
    /// A domain value's kind, and what its domain kind says of it that its term kind does not.
    DomainValue(TermKind, DomainMarks),
    /// The source, and whether the mark certifies its value ([`TermAttributes::value_claimed`]).
    Marked(&'a Term, bool),
}

/// Derive shape from the completed kind. Strict children contribute conjunctively; a local
/// disjoint-collection collision excludes every value shape and requires root simplification.
/// The second result records that root outcome so a cache mark cannot override it.
#[deny(clippy::wildcard_enum_match_arm)]
fn synthesize_attributes(kind: &TermKind) -> (TermAttributes, bool) {
    let mut collision_root = false;
    let mut attributes = match kind {
        TermKind::And(left, right) => {
            let mut attributes = combine_attributes([left, right]);
            // Preserve the authored syntax, but leave idempotent intersections for
            // the simplifier even when both operands are already evaluated.
            attributes.evaluated &= left != right;
            attributes.value_claimed &= attributes.evaluated;
            attributes.constructor_like = false;
            attributes.concrete_after_normalization = false;
            attributes
        }
        TermKind::Application {
            symbol, arguments, ..
        } => {
            let mut attributes = combine_attributes(arguments.iter());
            // Only a free constructor root supplies a structural normal form and freeness.
            let role = symbol.attributes.head_role();
            let free = role == HeadRole::FreeConstructor;
            attributes.evaluated &= free;
            attributes.value_claimed &= free;
            attributes.constructor_like &= free;
            // Concreteness describes a possible normalized shape, not a definedness claim.
            // A plain application is a normal form: no equation evaluates it.
            attributes.concrete_after_normalization &= (matches!(
                symbol.attributes.symbol_type,
                SymbolType::Constructor | SymbolType::Plain
            ) || (symbol.attributes.anywhere
                && !symbol.attributes.declared_function))
                && role != HeadRole::Uninterpreted;
            attributes.can_be_evaluated &= symbol.attributes.has_evaluators;
            attributes
        }
        TermKind::DomainValue { .. } => TermAttributes {
            constructor_like: true,
            concrete_after_normalization: true,
            ..TermAttributes::default()
        },
        TermKind::Variable(variable) => TermAttributes {
            variables: Variables::singleton(variable.clone()),
            ..TermAttributes::default()
        },
        TermKind::Injection { term, .. } => {
            let mut attributes = term.attributes().clone();
            // A kept injection of a cell collection's instance is not a normal form: under the
            // registry row `cell-below-its-collection` it is the one-instance collection the
            // definition did not build, so it and that collection are two different terms of one
            // value ([`SymbolAttributes::cell_collection_instance`]).
            if let TermKind::Application { symbol, .. } = term.kind()
                && symbol.attributes.cell_collection_instance
            {
                attributes.constructor_like = false;
            }
            attributes
        }
        TermKind::Map { entries, rest, .. } => {
            // The entries' summary: the conjunctions over their keys and values, the variables
            // they mention, and whether two adjacent keys (entries are sorted by key, so a
            // repeated key follows its first binding) are equal.
            let summary = entries.summary();
            collision_root = summary.collision;
            let entry_variables = Variables::of_multiset(&summary.group);
            let mut shape = ChildShape::of(TermAttributes {
                evaluated: summary.extra.holds(Flag::Evaluated),
                value_claimed: summary.extra.holds(Flag::ValueClaimed),
                constructor_like: summary.extra.holds(Flag::ConstructorLike),
                concrete_after_normalization: summary.extra.holds(Flag::ConcreteAfterNormalization),
                can_be_evaluated: summary.extra.holds(Flag::CanBeEvaluated),
                ..TermAttributes::default()
            });
            shape.add_variables(&entry_variables);
            if let Some(rest) = rest {
                shape.add(rest);
            }
            shape.finish()
        }
        TermKind::List { heads, rest, .. } => {
            // The items' summaries, heads and tails. Items in a list may repeat: a list has no
            // collision.
            let holds = |flag| list_items_hold(heads, rest, flag);
            let head_variables = large_items_variables(heads);
            let tail_variables = rest
                .as_ref()
                .and_then(|(_, tails)| large_items_variables(tails));
            let mut shape = ChildShape::of(TermAttributes {
                evaluated: holds(Flag::Evaluated),
                value_claimed: holds(Flag::ValueClaimed),
                constructor_like: holds(Flag::ConstructorLike),
                concrete_after_normalization: holds(Flag::ConcreteAfterNormalization),
                can_be_evaluated: holds(Flag::CanBeEvaluated),
                ..TermAttributes::default()
            });
            shape.add_items_variables(heads, head_variables.as_ref());
            if let Some((middle, tails)) = rest {
                shape.add(middle);
                shape.add_items_variables(tails, tail_variables.as_ref());
            }
            shape.finish()
        }
        TermKind::Set { elements, rest, .. } => {
            // The elements' summary, as for a map's entries: elements are sorted, so a repeated
            // element follows its first occurrence.
            let summary = elements.summary();
            collision_root = summary.collision;
            let element_variables = large_items_variables(elements);
            let mut shape = ChildShape::of(TermAttributes {
                evaluated: summary.extra.holds(Flag::Evaluated),
                value_claimed: summary.extra.holds(Flag::ValueClaimed),
                constructor_like: summary.extra.holds(Flag::ConstructorLike),
                concrete_after_normalization: summary.extra.holds(Flag::ConcreteAfterNormalization),
                can_be_evaluated: summary.extra.holds(Flag::CanBeEvaluated),
                ..TermAttributes::default()
            });
            shape.add_items_variables(elements, element_variables.as_ref());
            if let Some(rest) = rest {
                shape.add(rest);
            }
            shape.finish()
        }
    };
    if collision_root {
        attributes.evaluated = false;
        attributes.value_claimed = false;
        attributes.constructor_like = false;
        attributes.concrete_after_normalization = false;
    }
    (attributes, collision_root)
}

/// Immediate children already passed allocation validation. Local checks therefore establish
/// the hereditary exclusion without walking descendants or consulting semantic definedness.
#[cfg(debug_assertions)]
#[deny(clippy::wildcard_enum_match_arm)]
fn validate_attributes(kind: &TermKind, attributes: &TermAttributes, cache: EvaluatedCache) {
    assert_eq!(attributes.shape, head::Shape::of(kind));
    assert!(!attributes.constructor_like || attributes.concrete_after_normalization);
    assert!(!attributes.concrete_after_normalization || attributes.variables.is_empty());
    assert!(!attributes.value_claimed || attributes.evaluated);
    let mut child_evaluated = true;
    let mut child_certified = true;
    let mut check_child = |child: &Term| {
        assert!(!attributes.constructor_like || child.attributes().constructor_like);
        assert!(!attributes.concrete_after_normalization || child.concrete_after_normalization());
        child_evaluated &= child.attributes().evaluated;
        child_certified &= child.attributes().value_claimed;
    };
    let (root_evaluated, collision_root) = match kind {
        TermKind::And(left, right) => {
            check_child(left);
            check_child(right);
            assert!(!attributes.constructor_like && !attributes.concrete_after_normalization);
            (left != right, false)
        }
        TermKind::Application {
            symbol, arguments, ..
        } => {
            for child in arguments {
                check_child(child);
            }
            (
                symbol.attributes.head_role() == HeadRole::FreeConstructor,
                false,
            )
        }
        TermKind::DomainValue { .. } => (true, false),
        TermKind::Variable(_) => {
            assert!(!attributes.constructor_like && !attributes.concrete_after_normalization);
            (true, false)
        }
        TermKind::Injection { term, .. } => {
            check_child(term);
            (true, false)
        }
        // The entries (items, elements) through their summary, which `chunked` keeps equal to the
        // fold of the items' own: reading them here would make every collection allocation
        // linear in debug builds.
        TermKind::Map { entries, rest, .. } => {
            let summary = entries.summary();
            assert!(!attributes.constructor_like || summary.extra.holds(Flag::ConstructorLike));
            assert!(
                !attributes.concrete_after_normalization
                    || summary.extra.holds(Flag::ConcreteAfterNormalization)
            );
            if let Some(child) = rest {
                check_child(child);
            }
            child_evaluated &= summary.extra.holds(Flag::Evaluated);
            child_certified &= summary.extra.holds(Flag::ValueClaimed);
            (!summary.collision, summary.collision)
        }
        // The items through their summaries, as for a map.
        TermKind::List { heads, rest, .. } => {
            let holds = |flag| list_items_hold(heads, rest, flag);
            assert!(!attributes.constructor_like || holds(Flag::ConstructorLike));
            assert!(
                !attributes.concrete_after_normalization || holds(Flag::ConcreteAfterNormalization)
            );
            if let Some((middle, _)) = rest {
                check_child(middle);
            }
            child_evaluated &= holds(Flag::Evaluated);
            child_certified &= holds(Flag::ValueClaimed);
            (true, false)
        }
        TermKind::Set { elements, rest, .. } => {
            let summary = elements.summary();
            assert!(!attributes.constructor_like || summary.extra.holds(Flag::ConstructorLike));
            assert!(
                !attributes.concrete_after_normalization
                    || summary.extra.holds(Flag::ConcreteAfterNormalization)
            );
            if let Some(child) = rest {
                check_child(child);
            }
            child_evaluated &= summary.extra.holds(Flag::Evaluated);
            child_certified &= summary.extra.holds(Flag::ValueClaimed);
            (!summary.collision, summary.collision)
        }
    };
    if collision_root {
        assert!(
            !attributes.evaluated
                && !attributes.constructor_like
                && !attributes.concrete_after_normalization
        );
    }
    match cache {
        EvaluatedCache::Structural => {
            assert_eq!(attributes.evaluated, root_evaluated && child_evaluated);
            assert_eq!(
                attributes.value_claimed,
                root_evaluated && child_certified && !collision_root
            );
        }
        EvaluatedCache::Marked => {
            assert_eq!(attributes.evaluated, !collision_root);
            assert!(!attributes.value_claimed || child_certified);
        }
    }
}

fn calculate_hash(kind: &TermKind) -> u64 {
    let mut hasher = FxHasher::default();
    kind.hash(&mut hasher);
    hasher.finish()
}

/// Levels of two terms that equality and order compare by recursion, through the derived
/// comparison of `TermKind`, before they keep the comparisons still owed on a work list: enough
/// for the terms most comparisons decide within, which then run the derived code alone, and few
/// enough that the recursion is a small part of the stack red zone. Ordering two chains of binary
/// applications took at most 18 KiB of stack unoptimized at any depth with eight levels (29 KiB
/// with sixteen) and under 4 KiB in optimized builds; sorting generated terms took 18 % more
/// instructions than the derived recursion alone, the same with eight or sixteen levels, against
/// 98 % with the work list at every level.
const RECURSIVE_COMPARISON_LEVELS: u8 = 8;

thread_local! {
    /// The levels of `Term` comparisons in progress on this thread by recursion.
    static COMPARISON_LEVEL: Cell<u8> = const { Cell::new(0) };
}

/// Run `compare` one level deeper in the recursion of `Term` comparisons, or `on_work_list` when
/// the recursion is `RECURSIVE_COMPARISON_LEVELS` deep already.
#[inline]
fn compare_one_level_deeper<R>(compare: impl FnOnce() -> R, on_work_list: impl FnOnce() -> R) -> R {
    /// Restores the level when the comparison returns or unwinds.
    struct Level(u8);
    impl Drop for Level {
        fn drop(&mut self) {
            COMPARISON_LEVEL.set(self.0);
        }
    }
    let level = COMPARISON_LEVEL.get();
    if level >= RECURSIVE_COMPARISON_LEVELS {
        return on_work_list();
    }
    COMPARISON_LEVEL.set(level + 1);
    let _restore = Level(level);
    compare()
}

/// Structural equality of the kinds, `TermKind`'s derived equality.
///
/// Two handles of one allocation are equal, and two terms whose stored hashes differ are not
/// (the hash is a function of the kind). Otherwise the kinds are compared by their derived
/// equality, which compares children with this one, for the first `RECURSIVE_COMPARISON_LEVELS`
/// levels; below them by `equal_terms_on_work_list`, so the comparison takes a bounded native
/// stack whatever the height of the terms. It is called between two stack checks of the
/// simplifier (matching, `KEQUAL`, apartness, deduplication) on terms of any height, and a
/// recursion over two equal, unshared deep terms overran the red zone there.
impl PartialEq for Term {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
            || (self.0.attributes.hash == other.0.attributes.hash
                && compare_one_level_deeper(
                    || self.0.kind == other.0.kind,
                    || equal_terms_on_work_list(self, other),
                ))
    }
}

impl Eq for Term {}

/// `TermKind`'s derived equality of two terms, with the pairs of children still owed on a work
/// list rather than the native stack. The first pair of children of a node is compared at once
/// rather than queued, so a chain of unary nodes queues nothing.
pub(crate) fn equal_terms_on_work_list(left: &Term, right: &Term) -> bool {
    let mut pending = Vec::new();
    let mut next = Some((left, right));
    loop {
        if let Some((left, right)) = next.take()
            && !Arc::ptr_eq(&left.0, &right.0)
        {
            if left.0.attributes.hash != right.0.attributes.hash {
                return false;
            }
            let children = equal_nodes(&left.0.kind, &right.0.kind, &mut |pairs| {
                let first = pairs.next();
                pending.extend(pairs);
                first
            });
            match children {
                None => return false,
                Some(None) => {}
                Some(Some(PendingEqual::Terms(left, right))) => {
                    next = Some((left, right));
                    continue;
                }
                Some(Some(items @ (PendingEqual::Entries(_) | PendingEqual::Elements(_)))) => {
                    pending.push(items);
                }
            }
        }
        match pending.pop() {
            None => return true,
            Some(PendingEqual::Terms(left, right)) => next = Some((left, right)),
            // The next pair of entries: the keys now, the values and the rest of the entries
            // later.
            Some(PendingEqual::Entries(mut entries)) => {
                if let Some(((key, value), (other_key, other_value))) = entries.next() {
                    pending.push(PendingEqual::Entries(entries));
                    pending.push(PendingEqual::Terms(value, other_value));
                    next = Some((key, other_key));
                }
            }
            // The next pair of elements now, the rest of the elements later.
            Some(PendingEqual::Elements(mut elements)) => {
                if let Some((element, other_element)) = elements.next() {
                    pending.push(PendingEqual::Elements(elements));
                    next = Some((element, other_element));
                }
            }
        }
    }
}

/// ```toml algorithm-site
/// id = "backend.smt.cache"
/// role = "part"
/// sites = ["equal_terms_bounded", "Term::node_address"]
/// ```
/// Structural equality for bounded memo lookups, visiting shared pairs once.
/// Exhausting the caller's work allowance declines reuse; it never establishes inequality.
#[cfg(feature = "z3")]
pub(crate) fn equal_terms_bounded(left: &Term, right: &Term, work: &mut usize) -> Option<bool> {
    let mut pending = vec![PendingEqual::Terms(left, right)];
    let mut seen = rustc_hash::FxHashSet::default();
    while let Some(pair) = pending.pop() {
        *work = work.checked_sub(1)?;
        match pair {
            PendingEqual::Terms(left, right) => {
                if left.ptr_eq(right) {
                    continue;
                }
                if left.0.attributes.hash != right.0.attributes.hash {
                    return Some(false);
                }
                if !seen.insert((left.node_address(), right.node_address())) {
                    continue;
                }
                let mut exhausted = false;
                let same = equal_nodes(left.kind(), right.kind(), &mut |children| {
                    for child in children {
                        if pending.len() >= *work {
                            exhausted = true;
                            break;
                        }
                        pending.push(child);
                    }
                });
                if same.is_none() {
                    return Some(false);
                }
                if exhausted {
                    return None;
                }
            }
            PendingEqual::Entries(mut entries) => {
                if let Some(((key, value), (other_key, other_value))) = entries.next() {
                    pending.push(PendingEqual::Entries(entries));
                    pending.push(PendingEqual::Terms(value, other_value));
                    pending.push(PendingEqual::Terms(key, other_key));
                }
            }
            PendingEqual::Elements(mut elements) => {
                if let Some((left, right)) = elements.next() {
                    pending.push(PendingEqual::Elements(elements));
                    pending.push(PendingEqual::Terms(left, right));
                }
            }
        }
    }
    Some(true)
}

/// A comparison [`equal_terms_on_work_list`] owes: of two children, or of the entries two maps
/// (the elements two sets, the heads or tails two lists) hold at the same positions, which it takes one pair at a time from a
/// walk that skips the tree nodes the collections share (`Items::aligned`), so two versions of a
/// collection cost the paths where they differ. The walk is boxed, so that the other comparisons
/// owed stay two references wide.
enum PendingEqual<'a> {
    Terms(&'a Term, &'a Term),
    Entries(Box<items::Aligned<'a, (Term, Term)>>),
    Elements(Box<items::Aligned<'a, Term>>),
}

/// What [`equal_nodes`] hands the pairs of children of two nodes to.
type ChildPairs<'c, 'a, R> = dyn FnMut(&mut dyn Iterator<Item = PendingEqual<'a>>) -> R + 'c;

/// The fields of two kinds other than their children, compared as `TermKind`'s derived equality
/// compares them: `None` when they differ, otherwise what `children` makes of the pairs of
/// children, in field order.
fn equal_nodes<'a, R>(
    left: &'a TermKind,
    right: &'a TermKind,
    children: &mut ChildPairs<'_, 'a, R>,
) -> Option<R> {
    fn sequence<'a, L, R>(left: L, right: R) -> Option<impl Iterator<Item = (&'a Term, &'a Term)>>
    where
        L: IntoIterator<Item = &'a Term, IntoIter: ExactSizeIterator>,
        R: IntoIterator<Item = &'a Term, IntoIter: ExactSizeIterator>,
    {
        let (left, right) = (left.into_iter(), right.into_iter());
        (left.len() == right.len()).then(|| left.zip(right))
    }
    fn optional<'a>(
        left: Option<&'a Term>,
        right: Option<&'a Term>,
    ) -> Option<Option<(&'a Term, &'a Term)>> {
        match (left, right) {
            (None, None) => Some(None),
            (Some(left), Some(right)) => Some(Some((left, right))),
            (None, Some(_)) | (Some(_), None) => None,
        }
    }
    fn terms<'a>(
        pairs: impl Iterator<Item = (&'a Term, &'a Term)>,
    ) -> impl Iterator<Item = PendingEqual<'a>> {
        pairs.map(|(left, right)| PendingEqual::Terms(left, right))
    }
    let mut queue = |owed: &mut dyn Iterator<Item = PendingEqual<'a>>| Some(children(owed));
    match (left, right) {
        (TermKind::And(left_first, left_second), TermKind::And(right_first, right_second)) => {
            queue(&mut terms(
                [(left_first, right_first), (left_second, right_second)].into_iter(),
            ))
        }
        (
            TermKind::Application {
                symbol,
                sort_arguments,
                arguments,
            },
            TermKind::Application {
                symbol: other_symbol,
                sort_arguments: other_sort_arguments,
                arguments: other_arguments,
            },
        ) => match sequence(arguments, other_arguments) {
            Some(pairs) if symbol == other_symbol && sort_arguments == other_sort_arguments => {
                queue(&mut terms(pairs))
            }
            Some(_) | None => None,
        },
        (
            TermKind::DomainValue { sort, value },
            TermKind::DomainValue {
                sort: other_sort,
                value: other_value,
            },
        ) => {
            (sort == other_sort && value == other_value).then(|| queue(&mut std::iter::empty()))?
        }
        (TermKind::Variable(variable), TermKind::Variable(other)) => {
            (variable == other).then(|| queue(&mut std::iter::empty()))?
        }
        (
            TermKind::Injection {
                source,
                target,
                term,
            },
            TermKind::Injection {
                source: other_source,
                target: other_target,
                term: other_term,
            },
        ) => (source == other_source && target == other_target)
            .then(|| queue(&mut terms(std::iter::once((term, other_term)))))?,
        (
            TermKind::Map {
                definition,
                entries,
                rest,
            },
            TermKind::Map {
                definition: other_definition,
                entries: other_entries,
                rest: other_rest,
            },
        ) => match optional(rest.as_ref(), other_rest.as_ref()) {
            Some(rest)
                if definition == other_definition && entries.len() == other_entries.len() =>
            {
                queue(
                    &mut std::iter::once(PendingEqual::Entries(Box::new(
                        entries.aligned(other_entries),
                    )))
                    .chain(terms(rest.into_iter())),
                )
            }
            Some(_) | None => None,
        },
        (
            TermKind::List {
                definition,
                heads,
                rest,
            },
            TermKind::List {
                definition: other_definition,
                heads: other_heads,
                rest: other_rest,
            },
        ) => {
            // The heads, then the middle and the tails, each sequence of items walked as a set's
            // elements are.
            let items = |left: &'a Items<Term>, right: &'a Items<Term>| {
                (left.len() == right.len())
                    .then(|| PendingEqual::Elements(Box::new(left.aligned(right))))
            };
            let rest = match (rest, other_rest) {
                (None, None) => Some(None),
                (Some((middle, tails)), Some((other_middle, other_tails))) => {
                    items(tails, other_tails).map(|tails| {
                        Some([PendingEqual::Terms(middle, other_middle), tails].into_iter())
                    })
                }
                (None, Some(_)) | (Some(_), None) => None,
            };
            match (items(heads, other_heads), rest) {
                (Some(heads), Some(rest)) if definition == other_definition => {
                    queue(&mut std::iter::once(heads).chain(rest.into_iter().flatten()))
                }
                _ => None,
            }
        }
        (
            TermKind::Set {
                definition,
                elements,
                rest,
            },
            TermKind::Set {
                definition: other_definition,
                elements: other_elements,
                rest: other_rest,
            },
        ) => match optional(rest.as_ref(), other_rest.as_ref()) {
            Some(rest)
                if definition == other_definition && elements.len() == other_elements.len() =>
            {
                queue(
                    &mut std::iter::once(PendingEqual::Elements(Box::new(
                        elements.aligned(other_elements),
                    )))
                    .chain(terms(rest.into_iter())),
                )
            }
            Some(_) | None => None,
        },
        // Different variants; a pair of one variant has its arm above.
        (left, right) => {
            debug_assert_ne!(variant_rank(left), variant_rank(right));
            None
        }
    }
}

impl PartialOrd for Term {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// `TermKind`'s derived order: the variants in declaration order, then the fields in declaration
/// order, a sequence lexicographically, `None` before `Some`.
///
/// A shared term equals itself; without this, comparing two handles of one large term (a
/// substitution binding copied into several solutions) walks it in full. Otherwise the kinds are
/// compared by their derived order, which compares children with this one, for the first
/// `RECURSIVE_COMPARISON_LEVELS` levels; below them by `order_terms_on_work_list`, so the
/// comparison takes a bounded native stack whatever the height of the terms: it runs between two
/// stack checks of the simplifier (sorting the entries of a map it rebuilds), and a recursion over
/// two deep terms with a long common part overran the red zone there.
impl Ord for Term {
    fn cmp(&self, other: &Self) -> Ordering {
        if Arc::ptr_eq(&self.0, &other.0) {
            return Ordering::Equal;
        }
        compare_one_level_deeper(
            || self.0.kind.cmp(&other.0.kind),
            || order_terms_on_work_list(self, other),
        )
    }
}

/// `TermKind`'s derived order of two terms, with the comparisons still owed on a work list rather
/// than the native stack: those `order_nodes` gives for a pair of nodes, in order. The first pair
/// of children of a node is compared at once rather than queued, so a chain of unary nodes queues
/// nothing.
pub(crate) fn order_terms_on_work_list(left: &Term, right: &Term) -> Ordering {
    let mut pending = Vec::new();
    let mut next = Some((left, right));
    loop {
        if let Some((left, right)) = next.take()
            && !Arc::ptr_eq(&left.0, &right.0)
        {
            let node = order_nodes(&left.0.kind, &right.0.kind, &mut |comparisons| {
                let mut comparisons = comparisons.filter(|comparison| {
                    !matches!(comparison, PendingOrder::Decided(Ordering::Equal))
                });
                match comparisons.next() {
                    None => PendingOrder::Decided(Ordering::Equal),
                    Some(PendingOrder::Decided(decided)) => PendingOrder::Decided(decided),
                    Some(PendingOrder::Terms(left, right)) => {
                        pending.extend(comparisons.rev());
                        PendingOrder::Terms(left, right)
                    }
                    // Owed first, before what follows it; nothing is decided yet.
                    Some(items @ (PendingOrder::Entries(_) | PendingOrder::Elements(_))) => {
                        pending.extend(comparisons.rev());
                        pending.push(items);
                        PendingOrder::Decided(Ordering::Equal)
                    }
                }
            });
            match node {
                PendingOrder::Decided(Ordering::Equal) => {}
                PendingOrder::Decided(decided) => return decided,
                PendingOrder::Terms(left, right) => {
                    next = Some((left, right));
                    continue;
                }
                PendingOrder::Entries(_) | PendingOrder::Elements(_) => {
                    unreachable!("items are owed, not compared at once")
                }
            }
        }
        match pending.pop() {
            None => return Ordering::Equal,
            Some(PendingOrder::Terms(left, right)) => next = Some((left, right)),
            Some(PendingOrder::Decided(Ordering::Equal)) => {}
            Some(PendingOrder::Decided(decided)) => return decided,
            // The next pair of entries: the keys now, then the values, then the rest of the
            // entries.
            Some(PendingOrder::Entries(mut entries)) => {
                if let Some(((key, value), (other_key, other_value))) = entries.next() {
                    pending.push(PendingOrder::Entries(entries));
                    pending.push(PendingOrder::Terms(value, other_value));
                    next = Some((key, other_key));
                }
            }
            // The next pair of elements now, then the rest of the elements.
            Some(PendingOrder::Elements(mut elements)) => {
                if let Some((element, other_element)) = elements.next() {
                    pending.push(PendingOrder::Elements(elements));
                    next = Some((element, other_element));
                }
            }
        }
    }
}

/// A comparison the derived order of two nodes makes: of two children, one already made, or of
/// the entries two maps (the elements two sets, the heads or tails two lists) hold at the same
/// positions, up to the end of the shorter one, which the work list takes one pair at a time from
/// a walk that skips the tree nodes the collections share (`Items::aligned`), so two versions of
/// a collection cost the paths where they differ. The walk is boxed, so that the other comparisons owed stay two references
/// wide.
enum PendingOrder<'a> {
    Terms(&'a Term, &'a Term),
    Decided(Ordering),
    Entries(Box<items::Aligned<'a, (Term, Term)>>),
    Elements(Box<items::Aligned<'a, Term>>),
}

/// The position of a kind's variant in `TermKind`'s declaration, which the derived order
/// compares first.
fn variant_rank(kind: &TermKind) -> u8 {
    match kind {
        TermKind::And(..) => 0,
        TermKind::Application { .. } => 1,
        TermKind::DomainValue { .. } => 2,
        TermKind::Variable(_) => 3,
        TermKind::Injection { .. } => 4,
        TermKind::Map { .. } => 5,
        TermKind::List { .. } => 6,
        TermKind::Set { .. } => 7,
    }
}

/// What `comparisons` makes of the comparisons `TermKind`'s derived order makes for two kinds,
/// in order: those of fields other than children already made, those of children to be made.
fn order_nodes<'a, R>(
    left: &'a TermKind,
    right: &'a TermKind,
    comparisons: &mut dyn FnMut(&mut dyn DoubleEndedIterator<Item = PendingOrder<'a>>) -> R,
) -> R {
    /// A sequence compared lexicographically: the pairs, then the lengths.
    fn sequence<'a, L, R>(left: L, right: R) -> impl DoubleEndedIterator<Item = PendingOrder<'a>>
    where
        L: IntoIterator<Item = &'a Term, IntoIter: ExactSizeIterator + DoubleEndedIterator>,
        R: IntoIterator<Item = &'a Term, IntoIter: ExactSizeIterator + DoubleEndedIterator>,
    {
        let (left, right) = (left.into_iter(), right.into_iter());
        let lengths = left.len().cmp(&right.len());
        left.zip(right)
            .map(|(left, right)| PendingOrder::Terms(left, right))
            .chain(std::iter::once(PendingOrder::Decided(lengths)))
    }
    /// An `Option` compared as the derived order compares it: `None` first.
    fn optional<'a>(left: Option<&'a Term>, right: Option<&'a Term>) -> Option<PendingOrder<'a>> {
        match (left, right) {
            (None, None) => None,
            (None, Some(_)) => Some(PendingOrder::Decided(Ordering::Less)),
            (Some(_), None) => Some(PendingOrder::Decided(Ordering::Greater)),
            (Some(left), Some(right)) => Some(PendingOrder::Terms(left, right)),
        }
    }
    let decided = |ordering| std::iter::once(PendingOrder::Decided(ordering));
    let mut queue =
        |items: &mut dyn DoubleEndedIterator<Item = PendingOrder<'a>>| comparisons(items);
    match (left, right) {
        (TermKind::And(left_first, left_second), TermKind::And(right_first, right_second)) => {
            queue(
                &mut [
                    PendingOrder::Terms(left_first, right_first),
                    PendingOrder::Terms(left_second, right_second),
                ]
                .into_iter(),
            )
        }
        (
            TermKind::Application {
                symbol,
                sort_arguments,
                arguments,
            },
            TermKind::Application {
                symbol: other_symbol,
                sort_arguments: other_sort_arguments,
                arguments: other_arguments,
            },
        ) => queue(
            &mut decided(symbol.cmp(other_symbol))
                .chain(decided(sort_arguments.cmp(other_sort_arguments)))
                .chain(sequence(arguments, other_arguments)),
        ),
        (
            TermKind::DomainValue { sort, value },
            TermKind::DomainValue {
                sort: other_sort,
                value: other_value,
            },
        ) => queue(&mut decided(
            sort.cmp(other_sort).then_with(|| value.cmp(other_value)),
        )),
        (TermKind::Variable(variable), TermKind::Variable(other)) => {
            queue(&mut decided(variable.cmp(other)))
        }
        (
            TermKind::Injection {
                source,
                target,
                term,
            },
            TermKind::Injection {
                source: other_source,
                target: other_target,
                term: other_term,
            },
        ) => queue(
            &mut decided(source.cmp(other_source))
                .chain(decided(target.cmp(other_target)))
                .chain(std::iter::once(PendingOrder::Terms(term, other_term))),
        ),
        (
            TermKind::Map {
                definition,
                entries,
                rest,
            },
            TermKind::Map {
                definition: other_definition,
                entries: other_entries,
                rest: other_rest,
            },
        ) => queue(
            &mut decided(definition.cmp(other_definition))
                .chain(std::iter::once(PendingOrder::Entries(Box::new(
                    entries.aligned(other_entries),
                ))))
                .chain(decided(entries.len().cmp(&other_entries.len())))
                .chain(optional(rest.as_ref(), other_rest.as_ref())),
        ),
        (
            TermKind::List {
                definition,
                heads,
                rest,
            },
            TermKind::List {
                definition: other_definition,
                heads: other_heads,
                rest: other_rest,
            },
        ) => {
            // A sequence of items compared as a set's elements are: the aligned pairs, then the
            // lengths.
            let items = |left: &'a Items<Term>, right: &'a Items<Term>| {
                [
                    PendingOrder::Elements(Box::new(left.aligned(right))),
                    PendingOrder::Decided(left.len().cmp(&right.len())),
                ]
            };
            let (middle, tails) = match (rest, other_rest) {
                (None, None) => (None, None),
                (None, Some(_)) => (Some(PendingOrder::Decided(Ordering::Less)), None),
                (Some(_), None) => (Some(PendingOrder::Decided(Ordering::Greater)), None),
                (Some((middle, tails)), Some((other_middle, other_tails))) => (
                    Some(PendingOrder::Terms(middle, other_middle)),
                    Some(items(tails, other_tails)),
                ),
            };
            queue(
                &mut decided(definition.cmp(other_definition))
                    .chain(items(heads, other_heads))
                    .chain(middle)
                    .chain(tails.into_iter().flatten()),
            )
        }
        (
            TermKind::Set {
                definition,
                elements,
                rest,
            },
            TermKind::Set {
                definition: other_definition,
                elements: other_elements,
                rest: other_rest,
            },
        ) => queue(
            &mut decided(definition.cmp(other_definition))
                .chain(std::iter::once(PendingOrder::Elements(Box::new(
                    elements.aligned(other_elements),
                ))))
                .chain(decided(elements.len().cmp(&other_elements.len())))
                .chain(optional(rest.as_ref(), other_rest.as_ref())),
        ),
        // Different variants; a pair of one variant has its arm above.
        (left, right) => {
            let ranks = variant_rank(left).cmp(&variant_rank(right));
            debug_assert_ne!(ranks, Ordering::Equal);
            queue(&mut decided(ranks))
        }
    }
}

impl Hash for Term {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u64(self.0.attributes.hash);
    }
}

impl Term {
    /// A term equal to this one that shares no node with it, built bottom-up by `Term::new`.
    #[cfg(test)]
    pub(crate) fn unshared_copy(&self) -> Self {
        let copy = |term: &Self| term.unshared_copy();
        if let TermKind::DomainValue { sort, value } = self.kind() {
            return Self::new_domain_value(
                *sort,
                value.clone(),
                DomainMarks {
                    hookless: self.holds_hookless_literal(),
                    reading_float: self.holds_reading_float(),
                },
            );
        }
        Self::new(match self.kind() {
            TermKind::And(left, right) => TermKind::And(copy(left), copy(right)),
            TermKind::Application {
                symbol,
                sort_arguments,
                arguments,
            } => TermKind::Application {
                symbol: symbol.clone(),
                sort_arguments: *sort_arguments,
                arguments: arguments.iter().map(copy).collect(),
            },
            TermKind::Variable(_) => self.kind().clone(),
            TermKind::DomainValue { .. } => unreachable!("copied above"),
            TermKind::Injection {
                source,
                target,
                term,
            } => TermKind::Injection {
                source: *source,
                target: *target,
                term: copy(term),
            },
            TermKind::Map {
                definition,
                entries,
                rest,
            } => TermKind::Map {
                definition: definition.clone(),
                entries: entries
                    .iter()
                    .map(|(key, value)| (copy(key), copy(value)))
                    .collect(),
                rest: rest.as_ref().map(copy),
            },
            TermKind::List {
                definition,
                heads,
                rest,
            } => TermKind::List {
                definition: definition.clone(),
                heads: heads.iter().map(copy).collect(),
                rest: rest
                    .as_ref()
                    .map(|(middle, tails)| (copy(middle), tails.iter().map(copy).collect())),
            },
            TermKind::Set {
                definition,
                elements,
                rest,
            } => TermKind::Set {
                definition: definition.clone(),
                elements: elements.iter().map(copy).collect(),
                rest: rest.as_ref().map(copy),
            },
        })
    }
}

/// The mixed member set the set-side tests of `matching::collections` share.
#[cfg(test)]
pub(crate) use tests::apartness_members;

#[cfg(test)]
mod tests {
    use std::collections::BTreeMap;

    use super::*;
    use crate::counted::Counted;

    /// The substitution `Term::sort` applied before `instantiate_result_sort`, as the reference.
    fn substitute_sort(sort: &Sort, substitution: &BTreeMap<Name, Sort>) -> Sort {
        match sort.node() {
            SortNode::Variable(name) => substitution.get(name).copied().unwrap_or(*sort),
            SortNode::Application { name, arguments } => Sort::application(
                name.clone(),
                arguments
                    .iter()
                    .map(|argument| substitute_sort(argument, substitution))
                    .collect(),
            ),
        }
    }

    /// `instantiate_result_sort` is the substitution of the symbol's sort variables, zipped with
    /// the sort arguments into a map, applied to its result sort: over result sorts mentioning
    /// variables of the symbol and others, nested in applications, and over variable lists with
    /// repeated names and argument lists of every length up to one more than the variables.
    #[test]
    fn instantiated_result_sort_is_the_substitution_of_the_sort_variables() {
        let variable = |name: &str| Sort::variable(Name::from(name));
        let results = [
            Sort::simple("SortA"),
            variable("S"),
            variable("U"),
            Sort::application("SortPair", vec![variable("S"), variable("T")]),
            Sort::application(
                "SortBox",
                vec![Sort::application(
                    "SortPair",
                    vec![variable("T"), Sort::simple("SortA")],
                )],
            ),
        ];
        let variable_lists: [&[&str]; 5] = [&[], &["S"], &["S", "T"], &["T", "S"], &["S", "S"]];
        let pool = [
            Sort::simple("SortInt"),
            Sort::simple("SortBool"),
            variable("R"),
        ];
        for result_sort in &results {
            for variables in variable_lists {
                for count in 0..=variables.len() + 1 {
                    let arguments = pool[..count.min(pool.len())].to_vec();
                    let mut symbol = Symbol::constructor("s", Vec::new(), *result_sort);
                    symbol.sort_variables =
                        variables.iter().map(|name| Name::from(*name)).collect();
                    let substitution = symbol
                        .sort_variables
                        .iter()
                        .cloned()
                        .zip(arguments.iter().cloned())
                        .collect::<BTreeMap<_, _>>();
                    assert_eq!(
                        instantiate_result_sort(&symbol, &arguments),
                        substitute_sort(result_sort, &substitution),
                        "{result_sort:?} {variables:?} {arguments:?}"
                    );
                }
            }
        }
    }

    fn sort() -> Sort {
        Sort::simple("SomeSort")
    }

    /// One item inserted before or after `n` ordered ones, the entries a hook that adds one
    /// binding to a map hands to `Term::map`, is ordered with the `n` comparisons that check the
    /// order and a binary search, not with a general sort's run detection and merge. The item
    /// belongs at the far end, where a merge passes every other item.
    #[test]
    fn order_collection_places_one_inserted_item_by_binary_search() {
        const ITEMS: u32 = 4096;
        let comparisons = Cell::new(0);
        let counted = |value| Counted {
            value,
            comparisons: &comparisons,
        };
        let bound = ITEMS as usize + ITEMS.ilog2() as usize + 1;
        for inserted_first in [true, false] {
            let mut items = (1..=ITEMS)
                .map(|value| counted(2 * value))
                .collect::<Vec<_>>();
            if inserted_first {
                items.insert(0, counted(2 * ITEMS + 1));
            } else {
                items.push(counted(1));
            }
            comparisons.set(0);
            order_collection(&mut items);
            let made = comparisons.get();
            let values = items.iter().map(|item| item.value).collect::<Vec<_>>();
            assert!(values.is_sorted(), "inserted first: {inserted_first}");
            assert_eq!(values.len(), ITEMS as usize + 1);
            assert!(
                made <= bound,
                "inserted first: {inserted_first}: {made} comparisons, bound {bound}"
            );
        }
    }

    proptest::proptest! {
        /// `order_collection` leaves the vector a sort leaves: on arbitrary items, and on an
        /// ordered run with a short run (shorter or longer than `SHORT_RUN`) before or after it,
        /// with repeated items.
        #[test]
        fn order_collection_agrees_with_sort(
            arbitrary in proptest::collection::vec(0u8..16, 0..40),
            mut run in proptest::collection::vec(0u8..64, 0..64),
            short in proptest::collection::vec(0u8..64, 0..12),
            short_first in proptest::prelude::any::<bool>(),
        ) {
            let mut items = arbitrary.clone();
            order_collection(&mut items);
            let mut expected = arbitrary;
            expected.sort();
            proptest::prop_assert_eq!(items, expected);

            run.sort();
            let mut items = if short_first {
                short.iter().chain(&run).copied().collect::<Vec<_>>()
            } else {
                run.iter().chain(&short).copied().collect::<Vec<_>>()
            };
            let mut expected = items.clone();
            expected.sort();
            order_collection(&mut items);
            proptest::prop_assert_eq!(items, expected);
        }
    }

    /// Runs `compare` on a 256 KiB thread over three chains of 20,000 free-constructor
    /// applications, `wrap^N(a)`, an unshared copy of it, and `wrap^N(b)`: the copy shares no
    /// node with the first, so the pointer test decides nothing below the roots, and the third
    /// differs from it only in the innermost constant. The chains are built and dropped on a
    /// larger thread, since dropping a term recurses.
    fn on_deep_chains<R: Send>(compare: impl Fn(&Term, &Term, &Term) -> R + Send + Sync) -> R {
        const LEVELS: usize = 20_000;
        std::thread::scope(|outer| {
            std::thread::Builder::new()
                .stack_size(64 << 20)
                .spawn_scoped(outer, || {
                    let wrap = Arc::new(Symbol::constructor("wrap", vec![sort()], sort()));
                    let chain = |leaf: &str| {
                        let leaf = Arc::new(Symbol::constructor(leaf, Vec::new(), sort()));
                        (0..LEVELS).fold(
                            Term::application(leaf, Vec::new(), Vec::new()),
                            |term, _| Term::application(wrap.clone(), Vec::new(), vec![term]),
                        )
                    };
                    let (a, a_copy, b) = (chain("a"), chain("a"), chain("b"));
                    std::thread::scope(|inner| {
                        std::thread::Builder::new()
                            .stack_size(256 * 1024)
                            .spawn_scoped(inner, || compare(&a, &a_copy, &b))
                            .unwrap()
                            .join()
                            .unwrap()
                    })
                })
                .unwrap()
                .join()
                .unwrap()
        })
    }

    /// Equality and order of deep terms take the same native stack whatever their height (a
    /// recursion per level overflowed the small thread in every build).
    #[test]
    fn deep_terms_are_compared_on_a_small_stack() {
        let compared = on_deep_chains(|a, a_copy, b| {
            ((a == a_copy, a.cmp(a_copy)), (a == b, a.cmp(b), b.cmp(a)))
        });
        assert_eq!(
            compared,
            (
                (true, Ordering::Equal),
                (false, Ordering::Less, Ordering::Greater)
            )
        );
    }

    /// Apartness of deep terms takes the same native stack whatever their height (a recursion per
    /// level overflowed the small thread in every build): two equal chains are not apart, and two
    /// that differ in their innermost free constant are.
    #[test]
    fn deep_terms_are_found_apart_on_a_small_stack() {
        let apart = on_deep_chains(|a, a_copy, b| {
            let undecided = |_: &Term, _: &Term| InjectionComparison::Undecided;
            (
                a.apart_with(a_copy, &undecided).is_some(),
                a.apart_with(b, &undecided).is_some(),
            )
        });
        assert_eq!(apart, (false, true));
    }

    /// Two written ground lists of a library List sort (`head::WrittenLists`) are apart where
    /// their lengths differ, or where the items at one position are apart, and two equal ones
    /// are not; below more levels than `RECURSIVE_APART_LEVELS`, the work list decides them as
    /// the recursion does (kk:t34-collection-values [ruling.kore] (2)(c)). A list of another
    /// element sort, and a list with a middle, stay undecided.
    #[test]
    fn written_lists_are_apart_by_length_or_an_item_on_both_searches() {
        let kitem = Sort::builtin(BuiltinSort::KItem);
        let library = Arc::new(ListDefinition {
            symbols: collection_symbols(),
            element_sort: kitem,
            list_sort: "List".into(),
            set_kind: crate::term::SetSortKind::Library,
        });
        let other = Arc::new(ListDefinition {
            element_sort: sort(),
            ..(*library).clone()
        });
        let item =
            |value: &str| Term::injection(sort(), kitem, Term::raw_domain_value(sort(), value));
        let list = |definition: &Arc<ListDefinition>, values: &[&str]| {
            let items = values
                .iter()
                .map(|value| {
                    if definition.element_sort == kitem {
                        item(value)
                    } else {
                        Term::raw_domain_value(sort(), *value)
                    }
                })
                .collect();
            Term::list(definition.clone(), items, None)
        };
        let wrap = Arc::new(Symbol::constructor("wrap", vec![sort()], sort()));
        let pair = Arc::new(Symbol::constructor(
            "pair",
            vec![sort(), Sort::simple("List")],
            sort(),
        ));
        let under = |levels: usize, list: Term| {
            (0..levels).fold(
                Term::application(
                    pair.clone(),
                    Vec::new(),
                    vec![Term::raw_domain_value(sort(), "0"), list],
                ),
                |term, _| Term::application(wrap.clone(), Vec::new(), vec![term]),
            )
        };
        let undecided = |_: &Term, _: &Term| InjectionComparison::Undecided;
        for levels in [0, RECURSIVE_APART_LEVELS + 1] {
            let apart = |left: Term, right: Term| {
                under(levels, left)
                    .apart_with(&under(levels, right), &undecided)
                    .is_some()
            };
            assert!(
                apart(list(&library, &[]), list(&library, &["1"])),
                "{levels}"
            );
            assert!(
                apart(list(&library, &["1", "2"]), list(&library, &["1"])),
                "{levels}"
            );
            assert!(
                apart(list(&library, &["1", "2"]), list(&library, &["2", "1"])),
                "{levels}"
            );
            assert!(
                !apart(list(&library, &["1", "2"]), list(&library, &["1", "2"])),
                "{levels}"
            );
            assert!(
                !apart(list(&other, &["1", "2"]), list(&other, &["1"])),
                "{levels}"
            );
            let open = Term::list(
                library.clone(),
                vec![item("1")],
                Some((
                    Term::variable(Variable::new("L", Sort::simple("List"))),
                    Vec::new(),
                )),
            );
            assert!(!apart(open, list(&library, &[])), "{levels}");
        }
    }

    /// The search of `Term::apart_with` (recursion over the first `RECURSIVE_APART_LEVELS`
    /// levels, then the work list) and `apart_on_work_list` alone answer what a recursion over
    /// every level of `apart_step` answers: for generated pairs below a shared spine of 0 to 12
    /// levels of a free constructor whose first argument is shared, so that the decision falls on
    /// either side of the recursion's bound, and with an injection callback that separates some
    /// pairs and compares the operands of the others.
    #[test]
    fn apartness_by_recursion_and_on_the_work_list_agree() {
        use proptest::{
            strategy::{Strategy, ValueTree},
            test_runner::{Config, RngAlgorithm, TestRng, TestRunner},
        };
        fn recursive(
            left: &Term,
            right: &Term,
            injections: &dyn Fn(&Term, &Term) -> InjectionComparison,
        ) -> bool {
            match apart_step(left, right, injections) {
                ApartStep::Apart(_) => true,
                ApartStep::Undecided => false,
                ApartStep::Arguments(same) => same
                    .pairs()
                    .any(|(left, right)| recursive(left, right, injections)),
                ApartStep::Items(lists) => lists
                    .pairs()
                    .any(|(left, right)| recursive(left, right, injections)),
                ApartStep::Operands(left, right) => recursive(left, right, injections),
                ApartStep::ComparedOperands(left, right) => recursive(&left, &right, injections),
            }
        }
        let injections = |left: &Term, right: &Term| match (left.kind(), right.kind()) {
            (
                TermKind::Injection {
                    source: left_source,
                    term: left,
                    ..
                },
                TermKind::Injection {
                    source: right_source,
                    term: right,
                    ..
                },
            ) => {
                if left_source.is_builtin(BuiltinSort::Int)
                    != right_source.is_builtin(BuiltinSort::Int)
                {
                    InjectionComparison::Distinct
                } else {
                    InjectionComparison::Compare(left.clone(), right.clone())
                }
            }
            _ => InjectionComparison::Undecided,
        };
        let spine = Arc::new(Symbol::constructor("spine", vec![sort(), sort()], sort()));
        // Free-constructor trees over domain values and injections of them, which the search
        // decomposes at every node, beside the generator's terms of every kind.
        let rigid = {
            use proptest::prelude::*;
            let int = Sort::builtin(BuiltinSort::Int);
            let leaf =
                (any::<bool>(), any::<bool>(), 0..2u8).prop_map(move |(inject, kitem, value)| {
                    let value = Term::raw_domain_value(int, value.to_string());
                    if inject {
                        let source = if kitem {
                            Sort::simple("SortKItem")
                        } else {
                            int
                        };
                        Term::injection(source, sort(), value)
                    } else {
                        value
                    }
                });
            let one = Arc::new(Symbol::constructor("one", vec![sort()], sort()));
            let two = Arc::new(Symbol::constructor("two", vec![sort(), sort()], sort()));
            leaf.prop_recursive(4, 16, 2, move |inner| {
                let (one, two) = (one.clone(), two.clone());
                prop_oneof![
                    inner.clone().prop_map(move |term| Term::application(
                        one.clone(),
                        vec![],
                        vec![term]
                    )),
                    (inner.clone(), inner).prop_map(move |(left, right)| {
                        Term::application(two.clone(), vec![], vec![left, right])
                    }),
                ]
            })
        };
        let side = || {
            proptest::prop_oneof![
                crate::tests::generators::term().boxed(),
                rigid.clone().boxed(),
            ]
        };
        let strategy = (side(), side(), side(), 0..13usize);
        let mut runner = TestRunner::new_with_rng(
            Config::default(),
            TestRng::deterministic_rng(RngAlgorithm::ChaCha),
        );
        let mut answers = [0usize; 2];
        for case in 0..4096 {
            let (shared, left, right, levels) =
                strategy.new_tree(&mut runner).expect("a case").current();
            let below = |term: &Term| {
                (0..levels).fold(term.clone(), |term, _| {
                    Term::application(spine.clone(), vec![], vec![shared.clone(), term])
                })
            };
            for (left, right) in [
                (below(&left), below(&right)),
                (below(&left), below(&left)),
                (left.clone(), right.clone()),
            ] {
                let expected = recursive(&left, &right, &injections);
                assert_eq!(
                    left.apart_with(&right, &injections).is_some(),
                    expected,
                    "case {case}: apart_with of {left:?} and {right:?}"
                );
                assert_eq!(
                    apart_on_work_list(left.clone(), right.clone(), &injections).is_some(),
                    expected,
                    "case {case}: apart_on_work_list of {left:?} and {right:?}"
                );
                answers[usize::from(expected)] += 1;
            }
        }
        assert!(answers.iter().all(|&count| count > 1000), "{answers:?}");
    }

    fn constructor() -> Arc<Symbol> {
        Arc::new(Symbol::constructor("con1", vec![sort()], sort()))
    }

    fn collection_symbols() -> CollectionSymbols {
        CollectionSymbols {
            unit: "unit".into(),
            element: "element".into(),
            concat: "concat".into(),
        }
    }

    #[test]
    fn collision_roots_exclude_concrete_shape_at_creation() {
        let one = Term::raw_domain_value(sort(), "1");
        let two = Term::raw_domain_value(sort(), "2");
        let set = Arc::new(SetDefinition {
            symbols: collection_symbols(),
            element_sort: Sort::simple("Element"),
            list_sort: "Set".into(),
            set_kind: crate::term::SetSortKind::Library,
        });
        let map = Arc::new(MapDefinition {
            symbols: collection_symbols(),
            key_sort: Sort::simple("Key"),
            value_sort: Sort::simple("Value"),
            map_sort: "Map".into(),
            map_kind: CollectionSortKind::Library,
        });
        let symbolic = Term::variable(Variable::new("K", sort()));
        for collision in [
            Term::set(set.clone(), vec![symbolic.clone(); 2], None),
            Term::map(map.clone(), vec![(symbolic, one.clone()); 2], None),
            Term::set(set, vec![one.clone(), one.clone()], None),
            Term::map(map.clone(), vec![(one.clone(), one.clone()); 2], None),
            Term::map(
                map,
                vec![
                    (one.clone(), one),
                    (two.clone(), two.clone()),
                    (two.clone(), Term::raw_domain_value(sort(), "3")),
                ],
                None,
            ),
        ] {
            assert!(!collision.attributes().evaluated);
            assert!(!collision.attributes().constructor_like);
            assert!(
                !collision.concrete_after_normalization(),
                "collision retains a positive shape: {collision:?}"
            );
        }
    }

    fn assert_collision_shape(term: &Term) {
        assert!(!term.attributes().constructor_like, "{term:?}");
        assert!(!term.concrete_after_normalization(), "{term:?}");
    }

    #[test]
    fn collisions_propagate_through_every_immediate_child_position() {
        let value = Term::raw_domain_value(sort(), "1");
        let map = Arc::new(MapDefinition {
            symbols: collection_symbols(),
            key_sort: Sort::simple("Key"),
            value_sort: Sort::simple("Value"),
            map_sort: "Map".into(),
            map_kind: CollectionSortKind::Library,
        });
        let set = Arc::new(SetDefinition {
            symbols: collection_symbols(),
            element_sort: Sort::simple("Element"),
            list_sort: "Set".into(),
            set_kind: crate::term::SetSortKind::Library,
        });
        let list = Arc::new(ListDefinition {
            symbols: collection_symbols(),
            element_sort: Sort::simple("Element"),
            list_sort: "List".into(),
            set_kind: crate::term::SetSortKind::Library,
        });
        let mut anywhere = Symbol::constructor("anywhere", vec![sort()], sort());
        anywhere.attributes.anywhere = true;
        let anywhere = Arc::new(anywhere);
        let collisions = [
            Term::set(set.clone(), vec![value.clone(); 2], None),
            Term::map(map.clone(), vec![(value.clone(), value.clone()); 2], None),
        ];
        for collision in collisions {
            let contexts = [
                Term::and(collision.clone(), value.clone()),
                Term::and(value.clone(), collision.clone()),
                Term::application(constructor(), vec![], vec![collision.clone()]),
                Term::application(anywhere.clone(), vec![], vec![collision.clone()]),
                Term::injection(sort(), Sort::simple("Target"), collision.clone()),
                Term::list(list.clone(), vec![collision.clone()], None),
                Term::list(
                    list.clone(),
                    vec![value.clone()],
                    Some((collision.clone(), vec![value.clone()])),
                ),
                Term::list(
                    list.clone(),
                    vec![value.clone()],
                    Some((value.clone(), vec![collision.clone()])),
                ),
                Term::map(map.clone(), vec![(collision.clone(), value.clone())], None),
                Term::map(map.clone(), vec![(value.clone(), collision.clone())], None),
                Term::map(
                    map.clone(),
                    vec![(Term::raw_domain_value(sort(), "2"), value.clone())],
                    Some(collision.clone()),
                ),
                Term::set(set.clone(), vec![collision.clone()], None),
                Term::set(
                    set.clone(),
                    vec![Term::raw_domain_value(sort(), "2")],
                    Some(collision.clone()),
                ),
            ];
            assert_collision_shape(&collision);
            let marked = collision.with_evaluated_mark_for_test();
            assert!(
                !marked.attributes().evaluated,
                "a collision root overrides a cache mark"
            );
            assert_collision_shape(&marked);
            for context in contexts {
                assert_collision_shape(&context);
                assert_collision_shape(&context.with_evaluated_mark_for_test());
            }
        }
    }

    #[test]
    fn flattening_concat_substitution_and_child_replacement_create_collisions() {
        let value = Term::raw_domain_value(sort(), "1");
        let other = Term::raw_domain_value(sort(), "2");
        let map = Arc::new(MapDefinition {
            symbols: collection_symbols(),
            key_sort: Sort::simple("Key"),
            value_sort: Sort::simple("Value"),
            map_sort: "Map".into(),
            map_kind: CollectionSortKind::Library,
        });
        let set = Arc::new(SetDefinition {
            symbols: collection_symbols(),
            element_sort: Sort::simple("Element"),
            list_sort: "Set".into(),
            set_kind: crate::term::SetSortKind::Library,
        });
        let singleton_set = Term::set(set.clone(), vec![value.clone()], None);
        let singleton_map = Term::map(map.clone(), vec![(value.clone(), value.clone())], None);
        assert_collision_shape(&Term::set(
            set.clone(),
            vec![value.clone()],
            Some(singleton_set.clone()),
        ));
        assert_collision_shape(&Term::map(
            map.clone(),
            vec![(value.clone(), other.clone())],
            Some(singleton_map.clone()),
        ));
        for (metadata, singleton) in [
            (CollectionMetadata::Map(map.clone()), singleton_map),
            (CollectionMetadata::Set(set.clone()), singleton_set),
        ] {
            let mut concat =
                Symbol::constructor("concat", vec![singleton.sort(); 2], singleton.sort());
            concat.attributes.collection = Some(metadata);
            assert_collision_shape(&Term::application(
                Arc::new(concat),
                vec![],
                vec![singleton.clone(), singleton],
            ));
        }
        let x = Variable::new("X", sort());
        let y = Variable::new("Y", sort());
        let bindings = BTreeMap::from([(x.clone(), value.clone()), (y.clone(), value.clone())]);
        for symbolic in [
            Term::set(
                set.clone(),
                vec![Term::variable(x.clone()), Term::variable(y.clone())],
                None,
            ),
            Term::map(
                map.clone(),
                vec![
                    (Term::variable(x), value.clone()),
                    (Term::variable(y), other.clone()),
                ],
                None,
            ),
        ] {
            assert_collision_shape(&crate::substitution::substitute(&symbolic, &bindings));
        }
        for distinct in [
            Term::set(set, vec![value.clone(), other.clone()], None),
            Term::map(
                map,
                vec![
                    (value.clone(), value.clone()),
                    (other.clone(), value.clone()),
                ],
                None,
            ),
        ] {
            assert!(distinct.concrete_after_normalization());
            let unchanged = distinct
                .try_map_children::<()>(|child| Ok(child.clone()))
                .unwrap();
            assert!(distinct.ptr_eq(&unchanged));
            let replaced = distinct
                .try_map_children::<()>(|child| {
                    Ok(if child == &other {
                        value.clone()
                    } else {
                        child.clone()
                    })
                })
                .unwrap();
            assert_collision_shape(&replaced);
        }
    }

    /// Keys rigid through free roots with one skeleton share a header, so a map or set of them
    /// without a rest and without a repeat is `ceil_free`, read from the items' summary: key
    /// cells `id(1)`, `id(2)`, alone, injected, or nested in another constructor. Keys of two
    /// constructors, of one constructor over two sorts, under an equation head (`anywhere`), or
    /// holding a variable share none. Each constructor's injectivity is written (form F3, as
    /// kompile writes it), but a constructor no sentence equates is injective in every reading
    /// of kk:t396-ctor-attribute-alone (t396 (4)), so its keys (`kd`) share a header with no
    /// written injectivity too. The contrast is the cause: keys of a constructor a written
    /// equation equates with a variable (`ke`), whose injectivity rests on `constructor{}()`'s
    /// reading alone, share none, so their pairs go to a decision that asks it.
    #[test]
    fn keys_of_one_free_constructor_skeleton_share_a_header() {
        let map_definition = Arc::new(MapDefinition {
            symbols: collection_symbols(),
            key_sort: Sort::simple("Key"),
            value_sort: Sort::simple("Value"),
            map_sort: "Map".into(),
            map_kind: CollectionSortKind::Library,
        });
        let set_definition = Arc::new(SetDefinition {
            symbols: collection_symbols(),
            element_sort: Sort::simple("Element"),
            list_sort: "Set".into(),
            set_kind: crate::term::SetSortKind::Library,
        });
        let unwritten = |name: &str, equated: bool| {
            let mut symbol = Symbol::constructor(name, vec![], Sort::simple("Key"));
            symbol.attributes = SymbolAttributes::constructor();
            symbol.attributes.equated_with_variable = equated;
            Arc::new(symbol)
        };
        let symbol = |name: &str, anywhere: bool| {
            let mut symbol = Symbol::constructor(name, vec![], Sort::simple("Key"));
            symbol.attributes = SymbolAttributes::constructor()
                .with_anywhere(anywhere)
                .with_stated_facts(StatedSymbolFacts::new(false, true, BTreeSet::new()));
            Arc::new(symbol)
        };
        let (id, jd, pair, tag, kd, ke) = (
            symbol("id", false),
            symbol("jd", false),
            symbol("pair", false),
            symbol("tag", true),
            unwritten("kd", false),
            unwritten("ke", true),
        );
        let apply = |symbol: &Arc<Symbol>, arguments: Vec<Term>| {
            Term::application(symbol.clone(), vec![], arguments)
        };
        let int = |value: &str| Term::raw_domain_value(Sort::simple("SortInt"), value);
        let string = |value: &str| Term::raw_domain_value(Sort::simple("SortString"), value);
        let injected =
            |term: Term| Term::injection(Sort::simple("Key"), Sort::simple("KItem"), term);
        let cases = [
            (
                vec![apply(&id, vec![int("1")]), apply(&id, vec![int("2")])],
                true,
            ),
            (
                vec![
                    injected(apply(&id, vec![int("1")])),
                    injected(apply(&id, vec![int("2")])),
                ],
                true,
            ),
            (
                vec![
                    apply(&pair, vec![apply(&id, vec![int("1")]), int("1")]),
                    apply(&pair, vec![apply(&id, vec![int("1")]), int("2")]),
                    apply(&pair, vec![apply(&id, vec![int("2")]), int("1")]),
                ],
                true,
            ),
            (
                vec![apply(&id, vec![int("1")]), apply(&jd, vec![int("2")])],
                false,
            ),
            (
                vec![apply(&id, vec![int("1")]), apply(&id, vec![string("2")])],
                false,
            ),
            (
                vec![apply(&tag, vec![int("1")]), apply(&tag, vec![int("2")])],
                false,
            ),
            (
                vec![apply(&kd, vec![int("1")]), apply(&kd, vec![int("2")])],
                true,
            ),
            (
                vec![apply(&ke, vec![int("1")]), apply(&ke, vec![int("2")])],
                false,
            ),
            (
                vec![
                    apply(&id, vec![int("1")]),
                    apply(
                        &id,
                        vec![Term::variable(Variable::new("X", Sort::simple("SortInt")))],
                    ),
                ],
                false,
            ),
        ];
        for (keys, shared) in cases {
            let value = int("0");
            let entries = keys
                .iter()
                .map(|key| (key.clone(), value.clone()))
                .collect();
            let map = Term::map(map_definition.clone(), entries, None);
            let set = Term::set(set_definition.clone(), keys.clone(), None);
            for collection in [&map, &set] {
                let summary = match collection.kind() {
                    TermKind::Map { entries, .. } => {
                        entries.summary().extra.keys_share_one_header()
                    }
                    TermKind::Set { elements, .. } => {
                        elements.summary().extra.keys_share_one_header()
                    }
                    _ => unreachable!("a map or a set"),
                };
                assert_eq!(summary, shared, "{keys:?}");
                assert_eq!(collection.ceil_free(), shared, "{keys:?}");
            }
            // A repeated key keeps the header but not the attribute.
            let mut twice = keys.clone();
            twice.push(keys[0].clone());
            let repeated = Term::set(set_definition.clone(), twice, None);
            let TermKind::Set { elements, .. } = repeated.kind() else {
                unreachable!("a set");
            };
            assert_eq!(elements.summary().extra.keys_share_one_header(), shared);
            assert!(elements.summary().collision);
            assert!(!repeated.ceil_free(), "{keys:?}");
        }
    }

    #[test]
    fn valid_collection_shapes_and_anywhere_certificates_keep_their_contracts() {
        let value = Term::raw_domain_value(sort(), "1");
        let map = Arc::new(MapDefinition {
            symbols: collection_symbols(),
            key_sort: Sort::simple("Key"),
            value_sort: Sort::simple("Value"),
            map_sort: "Map".into(),
            map_kind: CollectionSortKind::Library,
        });
        let set = Arc::new(SetDefinition {
            symbols: collection_symbols(),
            element_sort: Sort::simple("Element"),
            list_sort: "Set".into(),
            set_kind: crate::term::SetSortKind::Library,
        });
        let key = |name| {
            Term::application(
                Arc::new(Symbol::constructor(name, vec![], sort())),
                vec![],
                vec![],
            )
        };
        for keys in [
            vec![],
            vec![value.clone()],
            vec![value.clone(), Term::raw_domain_value(sort(), "2")],
            vec![key("a"), key("b")],
        ] {
            let map = Term::map(
                map.clone(),
                keys.iter()
                    .map(|key| (key.clone(), value.clone()))
                    .collect(),
                None,
            );
            let set = Term::set(set.clone(), keys.clone(), None);
            for collection in [map, set] {
                assert!(collection.attributes().constructor_like);
                assert!(collection.concrete_after_normalization());
                assert!(collection.attributes().evaluated);
                if keys
                    .first()
                    .is_some_and(|key| matches!(key.kind(), TermKind::Application { .. }))
                {
                    assert!(
                        !collection.ceil_free(),
                        "keys of two constructors share no header"
                    );
                }
            }
        }
        let syntax = k_rust_kore::kore::parser::parse_definition(
            r#"[] module MAIN
            sort SomeSort{} [hasDomainValues{}()]
            symbol tag{}(SomeSort{}) : SomeSort{} [anywhere{}(), functional{}()]
        endmodule []"#,
        )
        .unwrap();
        let definition =
            crate::definition::BackendDefinition::internalize(&syntax, "MAIN").unwrap();
        let ground = Term::application(definition.symbols()["tag"].clone(), vec![], vec![value]);
        assert!(ground.concrete_after_normalization());
        assert!(!ground.attributes().constructor_like);
        assert!(!ground.attributes().evaluated);
        let certified = crate::simplify::simplify(
            &definition,
            &ground,
            crate::simplify::SimplificationOptions::default(),
        )
        .unwrap()
        .unwrap()
        .term;
        assert!(certified.attributes().evaluated);
        assert!(certified.concrete_after_normalization());
        assert!(!certified.attributes().constructor_like);
        assert!(certified.ptr_eq(&certified.with_evaluated_mark_for_test()));
        let wrapped = Term::application(constructor(), vec![], vec![certified]);
        assert!(
            wrapped.attributes().evaluated,
            "a child certificate survives structural synthesis"
        );
        assert!(wrapped.concrete_after_normalization());
        assert!(!wrapped.attributes().constructor_like);
    }

    #[test]
    fn caches_free_variables_and_constructor_attributes() {
        let variable = Variable::new("X", sort());
        let term = Term::application(
            constructor(),
            Vec::new(),
            vec![Term::variable(variable.clone())],
        );
        assert_eq!(
            term.attributes().variables.to_btree_set(),
            std::collections::BTreeSet::from([variable])
        );
        assert!(!term.attributes().constructor_like);

        let concrete = Term::application(
            constructor(),
            Vec::new(),
            vec![Term::raw_domain_value(sort(), "value")],
        );
        assert!(concrete.attributes().constructor_like);
        assert!(concrete.attributes().evaluated);
    }

    #[test]
    fn nullary_constructors_are_constructor_like() {
        let term = Term::application(
            Arc::new(Symbol::constructor("constant", Vec::new(), sort())),
            Vec::new(),
            Vec::new(),
        );

        assert!(term.attributes().constructor_like);
        assert!(term.attributes().evaluated);
    }

    #[test]
    fn collapses_nested_injections() {
        let a = Sort::simple("A");
        let b = Sort::simple("B");
        let c = Sort::simple("C");
        let value = Term::raw_domain_value(a, "value");
        let nested = Term::injection(b, c, Term::injection(a, b, value.clone()));
        assert_eq!(nested, Term::injection(a, c, value));
    }

    #[test]
    fn clones_share_immutable_storage() {
        let term = Term::raw_domain_value(sort(), "value");
        assert!(Arc::ptr_eq(&term.0, &term.clone().0));
    }

    #[test]
    fn int_domain_values_are_canonical_at_construction() {
        let int_sort = Sort::simple("SortInt");
        for (source, expected) in [("+3", "3"), ("007", "7"), ("-0", "0"), ("-12", "-12")] {
            let term = Term::domain_value_of(DomainKind::Int, int_sort, source);
            let TermKind::DomainValue { value, .. } = term.kind() else {
                unreachable!()
            };
            assert_eq!(value, expected, "{source}");
        }

        let canonical = KoreString::from("12");
        let canonical_term = Term::domain_value_of(DomainKind::Int, int_sort, canonical.clone());
        let TermKind::DomainValue { value, .. } = canonical_term.kind() else {
            unreachable!()
        };
        assert!(std::ptr::eq(value.as_bytes(), canonical.as_bytes()));

        let signed = Term::domain_value_of(DomainKind::Int, int_sort, "+3");
        let unsigned = Term::domain_value_of(DomainKind::Int, int_sort, "3");
        assert_eq!(signed, unsigned);
        assert_eq!(
            calculate_hash(signed.kind()),
            calculate_hash(unsigned.kind())
        );
    }

    /// A Float literal denotes the value its decimal rounds to in its format, so every spelling
    /// of one value constructs that value's canonical text; an already canonical text keeps its
    /// allocation; the NaN of a format is one term, and the zeros of the two signs are two.
    #[test]
    fn float_domain_values_are_canonical_at_construction() {
        let float_sort = Sort::builtin(BuiltinSort::Float);
        let built = |source: &str| Term::domain_value_of(DomainKind::Float, float_sort, source);
        let text = |term: &Term| match term.kind() {
            TermKind::DomainValue { value, .. } => value.as_utf8().unwrap().to_owned(),
            _ => unreachable!(),
        };
        for (source, expected) in [
            ("0.2e1", "2.0000000000000000e+00p53x11"),
            ("2.0p053x011", "2.0000000000000000e+00p53x11"),
            ("2.0f", "2.00000000e+00p24x8"),
            ("1.0001p11x5", "1e0p11x5"),
            ("NaNd", "NaNp53x11"),
        ] {
            assert_eq!(text(&built(source)), expected, "{source}");
        }
        assert_eq!(built("NaN"), built("NaNd"));
        assert_eq!(built("1.0p11x5"), built("1.0001p11x5"));
        assert_ne!(built("0.0"), built("-0.0"));
        assert_ne!(built("0.5"), built("0.5f"));

        let canonical = KoreString::from("1e0p11x5");
        let canonical_term =
            Term::domain_value_of(DomainKind::Float, float_sort, canonical.clone());
        let TermKind::DomainValue { value, .. } = canonical_term.kind() else {
            unreachable!()
        };
        assert!(std::ptr::eq(value.as_bytes(), canonical.as_bytes()));
        assert_eq!(
            Term::domain_value_of_canonical(DomainKind::Float, float_sort, "1e0p11x5"),
            canonical_term
        );
    }

    /// A free constructor's application against a certified normal form of a production
    /// kk:t818-kore-anywhere-apart's row does not speak of (it heads no anywhere equation,
    /// t818 (7)) is apart by nothing: kk:t396 says nothing of a symbol without `constructor{}()`
    /// (t396 (6)). The search does not stop at that pair, which would separate nothing, but goes
    /// on to the next argument pair: `p(c(1), a)` and `p(wout(1), b)` are apart through `a` and
    /// `b`, two free constructors no sentence equates, in every reading and reading nothing,
    /// while `p(c(1), a)` and `p(wout(1), a)`, which differ only at the unstated pair, are not.
    #[test]
    fn an_unstated_root_pair_leaves_the_search_to_the_next_argument_pair() {
        use crate::open_point::{ReadingMode, ReadingScope};
        let s = Sort::simple("SortS");
        let constructor =
            |name: &str, arity: usize| Arc::new(Symbol::constructor(name, vec![s; arity], s));
        let apply = |symbol: &Arc<Symbol>, arguments: Vec<Term>| {
            Term::application(Arc::clone(symbol), Vec::new(), arguments)
        };
        let (c, p) = (constructor("c", 1), constructor("p", 2));
        let (a, b) = (
            apply(&constructor("a", 0), vec![]),
            apply(&constructor("b", 0), vec![]),
        );
        let mut wout = Symbol::constructor("wout", vec![s], s);
        wout.attributes = wout
            .attributes
            .clone()
            .into_anywhere_production_for_test(false);
        let wout = Arc::new(wout);
        let one = Term::raw_domain_value(s, "1");
        let c_one = apply(&c, vec![one.clone()]);
        let wout_one = apply(&wout, vec![one]).with_evaluated_mark_for_test();
        let undecided = |_: &Term, _: &Term| InjectionComparison::Undecided;
        assert!(c_one.apart_with(&wout_one, &undecided).is_none());
        assert!(wout_one.apart_with(&c_one, &undecided).is_none());
        let left = apply(&p, vec![c_one.clone(), a.clone()]);
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let scope = ReadingScope::enter(mode);
            let apart = left.apart_with(&apply(&p, vec![wout_one.clone(), b.clone()]), &undecided);
            assert!(
                apart.is_some_and(|apart| head::ConstructorGround::every_reading(
                    apart.constructor_ground()
                )),
                "{mode:?}"
            );
            assert!(
                left.apart_with(&apply(&p, vec![wout_one.clone(), a.clone()]), &undecided)
                    .is_none(),
                "{mode:?}"
            );
            assert_eq!(scope.opened(), None);
            assert_eq!(scope.readings(), Vec::new());
        }
    }

    /// [`Term::written_selected_count`] by the walk of every node it replaced.
    fn selected_count_by_every_node(
        term: &Term,
        kept: &dyn Fn(&Symbol) -> bool,
    ) -> Option<WrittenSelectedCount> {
        let mut count = None;
        let mut pending = vec![term];
        while let Some(term) = pending.pop() {
            if let TermKind::Application { symbol, .. } = term.kind()
                && kept(symbol)
            {
                count = WrittenSelectedCount::joined(count, WrittenSelectedCount::of(symbol));
            }
            pending.extend(immediate_children(term.kind()));
        }
        count
    }

    /// The stored join of the selected applications (`TermAttributes::selected_count`) is the
    /// walk's over every node, and the walk of the applications of some heads, which passes over
    /// what adds nothing, finds what the walk of every node does: on terms of selected symbols of
    /// each reading, a unit-law one, unselected ones, and lists, sets and maps holding them, with
    /// and without a rest, for every selection of heads.
    #[test]
    fn selected_counts_are_those_of_the_walk_of_every_node() {
        let item_sort = Sort::builtin(BuiltinSort::KItem);
        let selected = |name: &str, arity: usize, functional: bool, unit_law: bool| {
            let mut symbol = Symbol::constructor(name, vec![item_sort; arity], item_sort);
            symbol.attributes.t400_selected = true;
            symbol.attributes.t400_functional = functional;
            symbol.attributes.one_element_by_unit_law = unit_law;
            Arc::new(symbol)
        };
        let symbols = [
            selected("a", 0, false, false),
            selected("f", 1, true, false),
            selected("g", 2, false, false),
            selected("u", 0, false, true),
            Arc::new(Symbol::constructor("p", vec![item_sort; 2], item_sort)),
        ];
        let [a, f, g, u, p] = symbols.clone();
        let apply = |symbol: &Arc<Symbol>, arguments: Vec<Term>| {
            Term::application(symbol.clone(), Vec::new(), arguments)
        };
        let one = Term::raw_domain_value(item_sort, "1");
        let x = Term::variable(Variable::new("X", item_sort));
        let leaves = [
            apply(&a, vec![]),
            apply(&f, vec![one.clone()]),
            apply(&g, vec![apply(&u, vec![]), x.clone()]),
            apply(&p, vec![one.clone(), apply(&f, vec![apply(&a, vec![])])]),
            apply(&p, vec![one.clone(), x.clone()]),
            one.clone(),
        ];
        let set = Arc::new(SetDefinition {
            symbols: collection_symbols(),
            element_sort: item_sort,
            list_sort: "Set".into(),
            set_kind: crate::term::SetSortKind::Library,
        });
        let list = Arc::new(ListDefinition {
            symbols: collection_symbols(),
            element_sort: item_sort,
            list_sort: "List".into(),
            set_kind: crate::term::SetSortKind::Library,
        });
        let map = Arc::new(MapDefinition {
            symbols: collection_symbols(),
            key_sort: item_sort,
            value_sort: item_sort,
            map_sort: "Map".into(),
            map_kind: CollectionSortKind::Library,
        });
        let mut terms: Vec<Term> = leaves.to_vec();
        for (index, leaf) in leaves.iter().enumerate() {
            let other = &leaves[(index + 1) % leaves.len()];
            let many: Vec<Term> = (0..40)
                .map(|value| {
                    let value = Term::raw_domain_value(item_sort, value.to_string());
                    if value == one {
                        value
                    } else {
                        apply(&p, vec![value, one.clone()])
                    }
                })
                .collect();
            let mut elements = many.clone();
            elements.push(leaf.clone());
            terms.push(Term::set(set.clone(), elements.clone(), None));
            terms.push(Term::set(
                set.clone(),
                elements.clone(),
                Some(Term::variable(Variable::new("S", item_sort))),
            ));
            terms.push(Term::list(list.clone(), elements.clone(), None));
            terms.push(Term::list(
                list.clone(),
                vec![other.clone()],
                Some((x.clone(), vec![leaf.clone()])),
            ));
            let entries: Vec<(Term, Term)> = many
                .iter()
                .map(|key| (key.clone(), other.clone()))
                .chain([(leaf.clone(), one.clone())])
                .collect();
            terms.push(Term::map(map.clone(), entries, None));
            terms.push(apply(
                &g,
                vec![leaf.clone(), Term::set(set.clone(), elements, None)],
            ));
            terms.push(Term::and(leaf.clone(), other.clone()));
            terms.push(Term::injection(
                item_sort,
                Sort::simple("Other"),
                leaf.clone(),
            ));
        }
        let mut found = [0_usize; 2];
        for term in &terms {
            assert_eq!(
                term.written_selected_count(),
                selected_count_by_every_node(term, &|_| true),
                "{term:?}"
            );
            for mask in 0_u32..(1 << symbols.len()) {
                let heads: Vec<&Name> = (0..symbols.len())
                    .filter(|index| mask & (1 << index) != 0)
                    .map(|index| &symbols[index].name)
                    .collect();
                let kept = |symbol: &Symbol| heads.contains(&&symbol.name);
                let walked = selected_count_by_every_node(term, &kept);
                assert_eq!(
                    term.selected_count_where(&kept),
                    walked,
                    "{term:?} {heads:?}"
                );
                found[usize::from(walked.is_some())] += 1;
            }
        }
        assert!(found[0] > 100 && found[1] > 100, "{found:?}");
    }

    /// A member set of reading-free literals, other constructor-like terms, reading-pair values
    /// and repeats, for [`members_apart_reading_nothing`]'s check against the comparison of
    /// every pair it replaced.
    pub(crate) fn apartness_members() -> Vec<Term> {
        let int_sort = Sort::builtin(BuiltinSort::Int);
        let float_sort = Sort::builtin(BuiltinSort::Float);
        let kitem = Sort::simple("SortKItem");
        let token_sort = Sort::simple("SortId");
        let sort = Sort::simple("SortS");
        let symbol =
            |name: &str, arguments: Vec<Sort>| Arc::new(Symbol::constructor(name, arguments, sort));
        let mut equated = Symbol::constructor("v", Vec::new(), sort);
        equated.attributes.equated_with_variable = true;
        let float = |text: &str| Term::domain_value_of(DomainKind::Float, float_sort, text);
        let token = |text: &str| Term::domain_value_of(DomainKind::Token, token_sort, text);
        let int_item = |value: i64| Term::injection(int_sort, kitem, Term::int(value));
        vec![
            Term::int(1),
            Term::int(2),
            int_item(1),
            int_item(3),
            Term::injection(Sort::builtin(BuiltinSort::String), kitem, Term::string("s")),
            float("1.0"),
            float("0.0"),
            float("-0.0"),
            token("x"),
            token("y"),
            Term::application(symbol("a", Vec::new()), Vec::new(), Vec::new()),
            Term::application(symbol("b", Vec::new()), Vec::new(), Vec::new()),
            Term::application(Arc::new(equated), Vec::new(), Vec::new()),
            Term::application(symbol("c", vec![int_sort]), Vec::new(), vec![Term::int(1)]),
            Term::injection(
                sort,
                kitem,
                Term::application(symbol("a", Vec::new()), Vec::new(), Vec::new()),
            ),
            Term::raw_domain_value(sort, "1"),
        ]
    }

    /// [`members_apart_reading_nothing`] as it was: every pair of different members compared.
    fn members_apart_by_every_pair(members: &[&Term]) -> bool {
        let mut distinct: Vec<&Term> = Vec::new();
        for member in members {
            if !distinct.contains(member) {
                distinct.push(member);
            }
        }
        let holds_collection = |term: &Term| {
            let mut pending = vec![term];
            while let Some(term) = pending.pop() {
                if matches!(
                    term.kind(),
                    TermKind::Map { .. } | TermKind::List { .. } | TermKind::Set { .. }
                ) {
                    return true;
                }
                pending.extend(immediate_children(term.kind()));
            }
            false
        };
        if distinct.iter().any(|member| holds_collection(member)) {
            return false;
        }
        distinct.iter().enumerate().all(|(index, first)| {
            distinct[index + 1..]
                .iter()
                .all(|second| constructor_like_difference(first, second).is_none())
        })
    }

    /// Skipping the pairs of two reading-free literals answers as comparing every pair did, on
    /// every selection of up to four members (and on all of them, each order), repeats included;
    /// and two different reading-free literals are apart reading nothing, in every pair.
    #[test]
    fn members_apart_reading_nothing_answers_as_every_pair_did() {
        use crate::open_point::{ReadingMode, ReadingScope};
        let members = apartness_members();
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let scope = ReadingScope::enter(mode);
            for first in &members {
                for second in &members {
                    if reading_free_literal(first)
                        && reading_free_literal(second)
                        && first != second
                    {
                        assert!(
                            constructor_like_difference(first, second).is_none(),
                            "{first:?} {second:?}"
                        );
                    }
                }
            }
            let count = members.len();
            let mut checked = 0;
            let mut answers = [0_usize; 2];
            for mask in 1_u32..(1 << count) {
                if mask.count_ones() > 4 {
                    continue;
                }
                let mut selection: Vec<&Term> = (0..count)
                    .filter(|index| mask & (1 << index) != 0)
                    .map(|index| &members[index])
                    .collect();
                // A repeat of the first member, as a side with a syntactic repeat gives it.
                if mask.count_ones() == 3 {
                    selection.push(selection[0]);
                }
                let apart = members_apart_by_every_pair(&selection);
                assert_eq!(
                    members_apart_reading_nothing(selection.iter().copied()),
                    apart,
                    "{selection:?}"
                );
                answers[usize::from(apart)] += 1;
                selection.reverse();
                assert_eq!(
                    members_apart_reading_nothing(selection.iter().copied()),
                    members_apart_by_every_pair(&selection),
                    "{selection:?}"
                );
                checked += 1;
            }
            assert!(checked > 2000);
            assert!(answers[0] > 100 && answers[1] > 100, "{answers:?}");
            let all: Vec<&Term> = members.iter().collect();
            assert_eq!(
                members_apart_reading_nothing(all.iter().copied()),
                members_apart_by_every_pair(&all)
            );
            assert_eq!(scope.readings(), Vec::new(), "{mode:?}");
            assert_eq!(scope.opened(), None, "{mode:?}");
        }
    }

    /// float-zero-literal-sign at apartness: the two zero tokens of one format are apart only
    /// where the work takes `written-sign`. A default-mode run takes and records it, a strict run
    /// stops there, and work in no scope withholds. Equal zero tokens, and a zero against a
    /// nonzero value or a zero of another format, decide with no reading, and so does a pair
    /// of applications apart at another argument.
    #[test]
    fn float_zero_tokens_are_apart_only_under_written_sign() {
        use crate::open_point::{
            OpenPoint, ParameterReading, ReadingMode, ReadingScope, WRITTEN_SIGN,
        };
        let float_sort = Sort::builtin(BuiltinSort::Float);
        let float = |source: &str| Term::domain_value_of(DomainKind::Float, float_sort, source);
        let pair = Arc::new(Symbol::constructor(
            "pair",
            vec![float_sort, float_sort],
            Sort::simple("Pair"),
        ));
        let pair_of = |left: &str, right: &str| {
            Term::application(
                Arc::clone(&pair),
                Vec::new(),
                vec![float(left), float(right)],
            )
        };
        let undecided = |_: &Term, _: &Term| InjectionComparison::Undecided;
        let apart = |left: &Term, right: &Term| left.apart_with(right, &undecided).is_some();
        let (zero, negative_zero) = (float("0.0"), float("-0.0"));
        assert!(zero.holds_reading_float() && negative_zero.holds_reading_float());
        assert!(!float("1.0").holds_reading_float());
        assert!(pair_of("1.0", "-0.0").holds_reading_float());

        let point = OpenPoint::FLOAT_ZERO_LITERAL_SIGN;
        let reading_free = [
            (zero.clone(), zero.clone(), false),
            (zero.clone(), float("1.0"), true),
            (negative_zero.clone(), float("-1.0e-300"), true),
            (zero.clone(), float("-0.0f"), true),
            (pair_of("1.0", "0.0"), pair_of("2.0", "-0.0"), true),
            (pair_of("1.0", "0.0"), pair_of("1.0", "0.0"), false),
        ];
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let scope = ReadingScope::enter(mode);
            for (left, right, expected) in &reading_free {
                assert_eq!(apart(left, right), *expected, "{left:?} {right:?}");
            }
            assert_eq!(scope.opened(), None);
            assert_eq!(scope.readings(), Vec::new());
        }

        for (left, right) in [
            (zero.clone(), negative_zero.clone()),
            (float("-0.0f"), float("0.0f")),
            (float("0.0p11x5"), float("-0.0p11x5")),
            (pair_of("1.0", "0.0"), pair_of("1.0", "-0.0")),
        ] {
            assert!(!apart(&left, &right), "no scope withholds: {left:?}");
            assert!(left.apart_reading_free(&right, &undecided).is_none());
            {
                let scope = ReadingScope::enter(ReadingMode::Strict);
                assert!(!apart(&left, &right));
                assert_eq!(scope.opened(), Some(point.into()));
                assert_eq!(scope.readings(), Vec::new());
            }
            let scope = ReadingScope::enter(ReadingMode::Default);
            assert!(apart(&left, &right), "{left:?} {right:?}");
            assert_eq!(scope.opened(), None);
            assert_eq!(
                scope.readings(),
                vec![ParameterReading::of(point, WRITTEN_SIGN)]
            );
        }
    }

    /// A pair separated by a reading below a free constructor's decomposition is lifted with
    /// that decomposition's ground: `c(0.0)` and `c(-0.0)` are apart where the work takes
    /// `written-sign` and `c`'s injectivity, which for a `c` a written equation equates with a
    /// variable rests on `constructor{}()` alone (kk:t396-ctor-attribute-alone (4) holds only
    /// where no sentence equates its terms), so its reader asks kk:t396's reading too. The
    /// contrast differs only in that cause: a free `c` no sentence equates is injective in
    /// every reading, and the pair reads `written-sign` alone.
    #[test]
    fn a_reading_pair_below_a_decomposition_keeps_the_decomposition_ground() {
        use crate::open_point::{
            CONSTRUCTORS_UNLESS_EQUATED, OpenPoint, ParameterReading, ReadingMode, ReadingScope,
            WRITTEN_SIGN,
        };
        let float_sort = Sort::builtin(BuiltinSort::Float);
        let float = |source: &str| Term::domain_value_of(DomainKind::Float, float_sort, source);
        let undecided = |_: &Term, _: &Term| InjectionComparison::Undecided;
        let free = Symbol::constructor("c", vec![float_sort], Sort::simple("C"));
        let mut equated = free.clone();
        equated.attributes.equated_with_variable = true;
        let sign = ParameterReading::of(OpenPoint::FLOAT_ZERO_LITERAL_SIGN, WRITTEN_SIGN);
        let attribute = CONSTRUCTORS_UNLESS_EQUATED;
        for (symbol, ground, readings) in [
            (
                equated,
                head::ConstructorGround::AttributeOnly,
                vec![attribute, sign],
            ),
            (free, head::ConstructorGround::ReadingFree, vec![sign]),
        ] {
            let symbol = Arc::new(symbol);
            let of = |source: &str| {
                Term::application(Arc::clone(&symbol), Vec::new(), vec![float(source)])
            };
            let (left, right) = (of("0.0"), of("-0.0"));
            let scope = ReadingScope::enter(ReadingMode::Default);
            // A reader that keeps only the yes or no asks the route's ground.
            assert!(crate::definedness::terms_apart_read(None, &left, &right));
            assert_eq!(scope.opened(), None);
            assert_eq!(scope.readings(), readings, "{ground:?}");
            let apart = left
                .apart_with(&right, &undecided)
                .expect("apart under written-sign");
            assert_eq!(apart.constructor_ground(), Some(ground));
            drop(scope);
            // The search asks the pair's reading before its reader asks the ground, so a strict
            // run stops at the pair's.
            let scope = ReadingScope::enter(ReadingMode::Strict);
            assert!(!crate::definedness::terms_apart_read(None, &left, &right));
            assert_eq!(
                scope.opened(),
                Some(OpenPoint::FLOAT_ZERO_LITERAL_SIGN.into())
            );
        }
    }

    /// A `MInt{W}` literal denotes its signed decimal reduced modulo `2^W`, so every spelling of
    /// one element constructs the residue in `[0, 2^W)`, a lowercase `p` and the digits of the
    /// sort's own width argument.
    #[test]
    fn mint_domain_values_are_canonical_at_construction() {
        let mint =
            |width: &str| Sort::application("SortMInt", vec![Sort::simple(format!("Sort{width}"))]);
        let built = |sort: Sort, source: KoreString| {
            let width = mint_width(&sort).expect("a machine-integer sort");
            Term::domain_value_of(DomainKind::MInt(width), sort, source)
        };
        let text = |term: &Term| match term.kind() {
            TermKind::DomainValue { value, .. } => value.clone(),
            _ => unreachable!(),
        };
        for (width, source, expected) in [
            ("8", "256p8", "0p8"),
            ("8", "-1p8", "255p8"),
            ("8", "0377p8", "121p8"),
            ("8", "+5P8", "5p8"),
            ("8", "0p08", "0p8"),
            ("8", "-256p8", "0p8"),
            ("8", "511p8", "255p8"),
            ("08", "0p8", "0p08"),
            ("08", "0p08", "0p08"),
            ("1", "-1p1", "1p1"),
            ("0", "0p0", "0p0"),
            ("0", "-7p0", "0p0"),
        ] {
            let term = built(mint(width), source.into());
            assert_eq!(text(&term), expected, "{source} at width {width}");
        }

        let spelled = built(mint("8"), "-1p8".into());
        let canonical_term = built(mint("8"), "255p8".into());
        assert_eq!(spelled, canonical_term);
        assert_eq!(
            calculate_hash(spelled.kind()),
            calculate_hash(canonical_term.kind())
        );

        let canonical = KoreString::from("200p8");
        let kept = built(mint("8"), canonical.clone());
        assert!(std::ptr::eq(text(&kept).as_bytes(), canonical.as_bytes()));

        // A negative literal wider than `MAX_INT_RESULT_BITS` would need a decimal of about as
        // many bits; the constructor keeps the text (and its allocation), and load refuses it.
        let wide = KoreString::from("-1p33554432");
        let kept = built(mint("33554432"), wide.clone());
        assert!(std::ptr::eq(text(&kept).as_bytes(), wide.as_bytes()));
    }

    #[test]
    fn domain_value_equality_and_hash_preserve_raw_bytes() {
        let sort = Sort::builtin(BuiltinSort::String);
        let raw = Term::raw_domain_value(sort, vec![0xff, 0x80]);
        let same = Term::raw_domain_value(sort, vec![0xff, 0x80]);
        let utf8 = Term::raw_domain_value(sort, "ÿ\u{80}");

        assert_eq!(raw, same);
        assert_eq!(calculate_hash(raw.kind()), calculate_hash(same.kind()));
        assert_ne!(raw, utf8);
    }

    #[test]
    fn sequential_values_and_wrappers_have_distinct_hashes() {
        let sort = Sort::builtin(BuiltinSort::Int);
        let wrapper = Arc::new(Symbol::constructor("hashWrapper", vec![sort], sort));
        let mut hashes = std::collections::HashSet::new();
        for value in 0..10_000 {
            let child = Term::raw_domain_value(sort, value.to_string());
            let wrapped = Term::application(wrapper.clone(), Vec::new(), vec![child.clone()]);
            assert!(hashes.insert(child.attributes().hash));
            assert!(hashes.insert(wrapped.attributes().hash));
        }
    }

    #[test]
    fn canonicalizes_internal_collections() {
        let one = Term::raw_domain_value(sort(), "1");
        let two = Term::raw_domain_value(sort(), "2");
        let map_definition = Arc::new(MapDefinition {
            symbols: collection_symbols(),
            key_sort: Sort::simple("Key"),
            value_sort: Sort::simple("Value"),
            map_sort: "Map".into(),
            map_kind: CollectionSortKind::Library,
        });
        let nested_map = Term::map(
            map_definition.clone(),
            vec![(two.clone(), one.clone())],
            None,
        );
        let map = Term::map(
            map_definition,
            vec![(one.clone(), two.clone()), (one.clone(), two.clone())],
            Some(nested_map),
        );
        let TermKind::Map { entries, .. } = map.kind() else {
            panic!("expected an internal map")
        };
        // An identical binding is kept too: a map binds a key once, so this map is bottom.
        assert_eq!(entries.len(), 3);
        assert!(entries.iter().is_sorted());
        assert_eq!(map.repeated_map_key(), Some(&one));
        assert!(!map.ceil_free());
        assert!(!map.attributes().evaluated);

        let set_definition = Arc::new(SetDefinition {
            symbols: collection_symbols(),
            element_sort: Sort::simple("Element"),
            list_sort: "Set".into(),
            set_kind: crate::term::SetSortKind::Library,
        });
        let set = Term::set(
            set_definition,
            vec![two.clone(), one.clone(), one.clone()],
            None,
        );
        let TermKind::Set { elements, .. } = set.kind() else {
            panic!("expected an internal set")
        };
        // A repeated element is kept: set concatenation is nilpotent, so this set is bottom.
        assert_eq!(elements.to_vec(), [one.clone(), one.clone(), two]);
        assert!(!set.ceil_free());
        assert_eq!(set.repeated_collection_key(), Some(&one));
        assert!(!set.attributes().evaluated);
        assert!(!set.attributes().constructor_like);
    }

    #[test]
    fn builtin_sort_equals_simple_of_its_kore_name() {
        for sort in BuiltinSort::ALL {
            assert_eq!(
                Sort::builtin(sort),
                Sort::simple(sort.kore_name()),
                "{sort:?}"
            );
            assert!(Sort::builtin(sort).is_builtin(sort), "{sort:?}");
            assert!(Sort::simple(sort.kore_name()).is_builtin(sort), "{sort:?}");
        }
        let SortNode::Application { name: first, .. } = Sort::builtin(BuiltinSort::Int).node()
        else {
            unreachable!()
        };
        let SortNode::Application { name: second, .. } = Sort::builtin(BuiltinSort::Int).node()
        else {
            unreachable!()
        };
        assert!(
            Arc::ptr_eq(first, second),
            "builtin names share one allocation"
        );
    }

    #[test]
    fn is_builtin_rejects_a_parametric_application_of_the_same_name() {
        let parametric = Sort::application(
            BuiltinSort::Map.kore_name(),
            vec![Sort::builtin(BuiltinSort::K)],
        );
        assert!(!parametric.is_builtin(BuiltinSort::Map));
        assert!(!Sort::variable("SortMap").is_builtin(BuiltinSort::Map));
        assert!(!Sort::builtin(BuiltinSort::Set).is_builtin(BuiltinSort::Map));
        let symbol = Symbol::constructor("inj", Vec::new(), Sort::builtin(BuiltinSort::K));
        assert!(symbol.is(WellKnownSymbol::Inj));
        assert!(!symbol.is(WellKnownSymbol::KSeq));
    }

    /// Builders retain raw facts; every call recomputes the role, including combinations
    /// that the loader rejects. Neither builder order nor a function flag restores freeness
    /// while an algebraic constructor's identifying axioms are present.
    #[test]
    fn algebraic_constructor_builders_cannot_restore_a_fixed_role() {
        for axioms in [
            AlgebraicAxioms::assoc(),
            AlgebraicAxioms::comm(),
            AlgebraicAxioms::idem(),
            AlgebraicAxioms::unit(),
        ] {
            for declared in [false, true] {
                for attributes in [
                    SymbolAttributes::constructor()
                        .with_declared_function(declared)
                        .with_algebraic_axioms(axioms),
                    SymbolAttributes::constructor()
                        .with_algebraic_axioms(axioms)
                        .with_declared_function(declared),
                ] {
                    assert_eq!(attributes.head_role(), HeadRole::Uninterpreted);
                    assert_eq!(
                        attributes
                            .clone()
                            .with_anywhere(true)
                            .with_injective(true)
                            .head_role(),
                        HeadRole::Uninterpreted
                    );
                    let mut symbol = Symbol::constructor("g", Vec::new(), Sort::simple("SortS"));
                    symbol.attributes = attributes.clone();
                    let term = Term::application(Arc::new(symbol), Vec::new(), Vec::new());
                    assert!(matches!(
                        head::classify_pattern(head::PatternReading::AsWritten, &term),
                        head::Head::Open(head::Open::Uninterpreted)
                    ));
                    assert!(matches!(
                        head::classify_value(&term, &mut head::NoEvidence),
                        head::Head::Open(head::Open::Uninterpreted)
                    ));
                    assert!(!term.concrete_after_normalization());
                    assert!(!term.attributes().constructor_like);
                    assert_eq!(
                        attributes
                            .with_algebraic_axioms(AlgebraicAxioms::default())
                            .head_role(),
                        HeadRole::FreeConstructor
                    );
                }
            }
        }
    }

    /// The role of each declared flag combination (`SymbolAttributes::head_role`): the
    /// `instance_normal.rs` fixture's `wrap` (`anywhere`, `functional`, `injective`) is an
    /// equation head, and the combinations on which the flags disagreed get one answer each.
    #[test]
    fn head_role_decides_each_declared_combination() {
        let syntax = k_rust_kore::kore::parser::parse_definition(
            r#"[]
            module MAIN
                sort SortNat{} []
                symbol z{}() : SortNat{} [constructor{}(), functional{}(), injective{}()]
                symbol wrap{}(SortNat{}) : SortNat{}
                    [anywhere{}(), functional{}(), injective{}()]
                symbol anywhereConstructor{}(SortNat{}) : SortNat{}
                    [constructor{}(), anywhere{}(), functional{}(), injective{}()]
                symbol constructorMacro{}(SortNat{}) : SortNat{}
                    [constructor{}(), functional{}(), injective{}(), macro{}()]
                symbol functionalMacro{}(SortNat{}) : SortNat{}
                    [functional{}(), injective{}(), macro{}()]
                symbol anywhereAlias{}(SortNat{}) : SortNat{}
                    [anywhere{}(), functional{}(), alias'Kywd'{}()]
                symbol anywhereFunction{}(SortNat{}) : SortNat{}
                    [anywhere{}(), function{}(), total{}(), injective{}()]
                symbol injectiveFunction{}(SortNat{}) : SortNat{}
                    [function{}(), total{}(), injective{}()]
                symbol injectiveFunctional{}(SortNat{}) : SortNat{}
                    [functional{}(), injective{}()]
                symbol functionalOnly{}(SortNat{}) : SortNat{} [functional{}()]
                symbol algebraic{}(SortNat{}) : SortNat{} [functional{}(), assoc{}()]
                symbol algebraicFunction{}(SortNat{}) : SortNat{}
                    [function{}(), total{}(), injective{}(), comm{}()]
                symbol injectiveOnly{}(SortNat{}) : SortNat{} [injective{}()]
                symbol anywhereOnly{}(SortNat{}) : SortNat{} [anywhere{}()]
                symbol noAttribute{}(SortNat{}) : SortNat{} []
            endmodule []"#,
        )
        .expect("role definition should parse");
        let definition = crate::definition::BackendDefinition::internalize(&syntax, "MAIN")
            .expect("role definition should internalize");
        let role = |name: &str| definition.symbols()[name].attributes.head_role();

        assert_eq!(role("functionalOnly"), HeadRole::Uninterpreted);
        assert_eq!(role("algebraic"), HeadRole::Uninterpreted);
        assert_eq!(
            role("algebraicFunction"),
            HeadRole::Function {
                declared: true,
                refutable_arguments: false
            }
        );
        assert_eq!(role("z"), HeadRole::FreeConstructor);
        assert_eq!(role("wrap"), HeadRole::EquationHead);
        // B1: `anywhere` equations identify applications, whatever the `constructor` attribute.
        assert_eq!(role("anywhereConstructor"), HeadRole::EquationHead);
        // B2: a macro or alias is residual, whatever its type and its `anywhere` attribute.
        assert_eq!(role("constructorMacro"), HeadRole::Residual);
        assert_eq!(role("functionalMacro"), HeadRole::Residual);
        assert_eq!(role("anywhereAlias"), HeadRole::Residual);
        // `injective{}()` changes no role (kk:t493 does not reach it at a function without
        // `anywhere`, and its unique-output states one value beside it): a declared function has
        // the
        // role of one without the attribute, with or without `anywhere`, and `functional` with
        // `injective` has the role of `functional` alone.
        assert_eq!(
            role("anywhereFunction"),
            HeadRole::Function {
                declared: true,
                refutable_arguments: true
            }
        );
        assert_eq!(
            role("injectiveFunction"),
            HeadRole::Function {
                declared: true,
                refutable_arguments: true
            }
        );
        assert_eq!(role("injectiveFunctional"), role("functionalOnly"));
        assert_eq!(role("injectiveFunctional"), HeadRole::Uninterpreted);
        // `injective{}()` alone states nothing: the symbol is plain, like one with no attribute,
        // and one way would be a written sentence.
        let plain = |name: &str| definition.symbols()[name].attributes.is_plain();
        assert_eq!(role("noAttribute"), HeadRole::Plain);
        assert!(plain("noAttribute"));
        assert_eq!(role("injectiveOnly"), HeadRole::Plain);
        assert!(plain("injectiveOnly"));
        // `anywhere{}()` alone keeps the equation-head role (its anywhere rules are equations of
        // it) and states no value: the symbol is plain, computed only as a shape, and its normal
        // forms are never rigid (`kk:t490`: `anywhere` adds no sentence).
        assert_eq!(role("anywhereOnly"), HeadRole::EquationHead);
        assert!(plain("anywhereOnly"));
        let attributes = &definition.symbols()["anywhereOnly"].attributes;
        assert!(attributes.is_computed());
        assert!(!attributes.exactly_one_value());
        assert!(!attributes.has_rigid_normal_forms());
        // Contrast: with `functional{}()` or `constructor{}()` beside `anywhere{}()` the equation
        // head's normal forms are rigid. `wrap`'s rest on `functional{}()` alone (no sentence
        // states its one value), so they are kk:t397's reading `functional-axiom`: outside every
        // run they withhold, a default run takes and records the reading, a strict run stops at
        // the point taking none; under the reading, asking nothing, the form holds.
        let wrap = &definition.symbols()["wrap"].attributes;
        assert!(wrap.rigidity_rests_on_functional_axiom());
        assert!(wrap.rigid_normal_forms_under_functional_axiom());
        assert!(!wrap.has_rigid_normal_forms());
        {
            let run =
                crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Default);
            assert!(wrap.has_rigid_normal_forms());
            assert_eq!(run.readings(), [crate::open_point::FUNCTIONAL_AXIOM]);
        }
        {
            let strict =
                crate::open_point::ReadingScope::enter(crate::open_point::ReadingMode::Strict);
            assert!(!wrap.has_rigid_normal_forms());
            assert_eq!(
                strict.opened(),
                Some(crate::open_point::OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING.into())
            );
        }
        assert!(
            !definition.symbols()["anywhereConstructor"]
                .attributes
                .rigidity_rests_on_functional_axiom()
        );
        assert!(
            definition.symbols()["anywhereConstructor"]
                .attributes
                .has_rigid_normal_forms()
        );
        // Contrast: `functional{}()` beside `injective{}()` is not plain.
        assert!(!plain("injectiveFunctional"));
    }

    /// A conjunction of two sides each defined under kk:t397's reading `functional-axiom`
    /// denotes the one element both denote, if they share one, so it is defined where the sides'
    /// first conjuncts are one term (`definedness::and_side`). `p` and `q` are plain symbols
    /// stated apart (form F2), each with a written one value, and `tag` is declared
    /// `functional{}()` alone: `p(tag(z) /\ tag(z))` and `q(tag(z) /\ tag(z))` are apart by the
    /// sentence, and different values where one is defined (R-eq, `stated_apart_step`). A
    /// default run takes the reading and records it, a strict run stops there, and outside every
    /// run the pair withholds. A conjunction of two different first conjuncts owes their
    /// equality, which the reading does not state, and one built without `tag` is defined by
    /// construction: neither reads anything.
    #[test]
    fn a_functional_alone_conjunction_is_defined_under_the_reading_where_its_conjuncts_agree() {
        use crate::open_point::{FUNCTIONAL_AXIOM, OpenPoint, ReadingMode, ReadingScope};
        let syntax = k_rust_kore::kore::parser::parse_definition(
            r#"[]
            module MAIN
                sort SortNat{} []
                symbol z{}() : SortNat{} [constructor{}(), functional{}(), injective{}()]
                symbol s{}(SortNat{}) : SortNat{} [constructor{}(), functional{}(), injective{}()]
                symbol tag{}(SortNat{}) : SortNat{} [anywhere{}(), functional{}()]
                symbol p{}(SortNat{}) : SortNat{} []
                symbol q{}(SortNat{}) : SortNat{} []
                axiom{R} \exists{R}(V:SortNat{}, \equals{SortNat{}, R}(p{}(X:SortNat{}), V:SortNat{})) []
                axiom{R} \exists{R}(V:SortNat{}, \equals{SortNat{}, R}(q{}(X:SortNat{}), V:SortNat{})) []
                axiom{} \not{SortNat{}}(\and{SortNat{}}(p{}(X:SortNat{}), q{}(Y:SortNat{}))) []
            endmodule []"#,
        )
        .expect("definition should parse");
        let definition = crate::definition::BackendDefinition::internalize(&syntax, "MAIN")
            .expect("definition should internalize");
        let term = |source: &str| {
            definition
                .internalize_term(
                    &k_rust_kore::kore::parser::parse_pattern(source).expect("term should parse"),
                    &[],
                )
                .expect("term should internalize")
        };
        let pair = |argument: &str| {
            (
                term(&format!("p{{}}({argument})")),
                term(&format!("q{{}}({argument})")),
            )
        };
        let apart = |(left, right): &(Term, Term)| {
            left.apart_with(right, &|_, _| InjectionComparison::Undecided)
                .is_some()
        };
        let agreeing = pair(r"\and{SortNat{}}(tag{}(z{}()), tag{}(z{}()))");
        let TermKind::Application { arguments, .. } = agreeing.0.kind() else {
            panic!("an application: {:?}", agreeing.0);
        };
        assert!(matches!(arguments[0].kind(), TermKind::And(..)));
        assert!(!arguments[0].ceil_free());
        assert!(arguments[0].ceil_free_under_functional_axiom());
        {
            let run = ReadingScope::enter(ReadingMode::Default);
            assert!(apart(&agreeing));
            assert_eq!(run.readings(), [FUNCTIONAL_AXIOM]);
        }
        {
            let strict = ReadingScope::enter(ReadingMode::Strict);
            assert!(!apart(&agreeing));
            assert_eq!(
                strict.opened(),
                Some(OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING.into())
            );
        }
        assert!(!apart(&agreeing));

        let differing = pair(r"\and{SortNat{}}(tag{}(z{}()), tag{}(s{}(z{}())))");
        let free = pair(r"\and{SortNat{}}(z{}(), z{}())");
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            let run = ReadingScope::enter(mode);
            assert!(!apart(&differing));
            assert!(apart(&free));
            assert!(run.readings().is_empty());
            assert_eq!(run.opened(), None);
        }
    }
}
