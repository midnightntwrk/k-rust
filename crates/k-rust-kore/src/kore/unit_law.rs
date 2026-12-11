//! The unit law a symbol declaration states with `unit{}(e())`, and a sufficient condition for a
//! theory holding that law to have no model.
//!
//! At a symbol `c : S, S -> S` declared with exactly one `unit{}(e())`, `e` a symbol of no
//! argument and result sort `S`, the theory holds `c(K:S, e()) = K:S` and `c(e(), K:S) = K:S`
//! (kk:t100-ctor-unit [ruling.kore] (2)). Beside facts of the theory's symbols the law can leave
//! the theory no model ((3)); [`unit_law_no_model`] reads four such meetings, each derived below
//! from the law, the facts and matching logic's semantics alone. It is a sufficient condition:
//! a theory it finds nothing in may still have no model.
//!
//! The facts are read from the written text and from what the catalogue rules attributes to state
//! under every reading krust takes, nothing else:
//!
//! - the written sentences' facts ([`super::stated_facts`]: one value, apart, one way; compiler
//!   errata and named silences state none);
//! - `constructor{}()` at a symbol without `anywhere{}()`: its no confusion with itself (one way)
//!   and with the other symbols of its result sort that carry it (apart), kk:t396-ctor-attribute-
//!   alone's decided default `constructors-for-sort`; [ruling.kore] (4) there: the reading
//!   reaches a symbol that also carries `unit{}()`. That entry's `stated-laws-only` states
//!   neither fact at a symbol with `unit{}()`, so a meeting that reads one rests on the reading:
//!   [`UnitNoModel::constructor_facts`] says so, and its caller records the reading;
//! - existence: a symbol kk:t400-ctor-functional's reader's test selects ([ruling.kore] (3))
//!   has a value at every argument under both of that entry's readings (`one-value` and
//!   `at-least-one` share the lower bound), so it rests on no reading. It is an ingredient no
//!   written sentence states, though: where a meeting uses such an element, the no model rests
//!   on kk:t400-ctor-functional ([`UnitNoModel::ingredient`]; KCore's ruling of 2026-12-04), an
//!   entry that supplies only a value count, which a reader records and does not name (t836's
//!   naming line, 2026-12-05). The law supplies some elements itself (every element `a` is in
//!   `c(a, e())`, so `e()` is not empty), and those rest on no entry.
//!
//! Every meeting is kk:t836-written-facts-no-denotation's construct, a tie of apart values, so
//! its no model names that entry beside kk:t100-ctor-unit ([`UnitNoModel::construct`]).
//!
//! `total{}()`, `injective{}()` and `functional{}()` are not read, and neither is t400's
//! at-most-one value, which is a reading's alone: the check is weaker for it, never stronger.
//!
//! One more fact rests on a reading: `e` one element at a symbol t400's reader's test selects,
//! which its `one-value` reading states and `at-least-one` does not. Meeting (c) reads it where no
//! written sentence states it ([`UnitNoModel::one_value_reading`]).
//!
//! The check is taken on growing sets of facts ([`unit_law_no_model`]): first the written facts
//! alone, then with t400's `one-value`, then with `constructor{}()`'s facts, then with both; and
//! each of these first without t400's existence, then with it. Each meeting asks only that some
//! facts hold, so a meeting found in a pass and missed by the passes before it rests on the facts
//! that pass adds, and one the first pass finds rests on none.
//!
//! Where the check finds no meeting, [`unit_law_fragment`] says whether the theory lies in a
//! fragment where that absence shows a model ([`UnitFragment`]); outside both, nothing is known.
//!
//! The check reads no sentence at [`Silence::UNIT_NO_CONFUSION_UNDER_SORT_PARAMETERS`]. Such a
//! sentence, kk:t100-ctor-unit [ruling.kore] (4)'s form written with sort parameters, is read
//! apart, by kk:t833-erratum-parametric-variant's steps alone ([`variant_no_model`]), and its no
//! model is named by that entry.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use super::ast::{Attributes, Definition, Module, Pattern, Sentence, Sort, VariableKind};
use super::errata::{Declarations, expanded_axiom, matching_in};
use super::query::attribute;
use super::silence::Silence;
use super::stated_facts::{StatedFact, StatedFacts, passed_silence, stated_fact, stated_facts};

/// The entry that rules the unit law, the id of a no model it gives.
pub const UNIT_LAW_ENTRY: &str = "kk:t100-ctor-unit";

/// The entry whose construct a unit law's meeting is, a tie of apart values
/// ([`UnitNoModel::construct`]), named beside [`UNIT_LAW_ENTRY`].
pub const TIE_ENTRY: &str = "kk:t836-written-facts-no-denotation";

/// The entry whose reader's test gives a symbol it selects an element at every argument under
/// both of its readings ([ruling.kore] (3), (4)), named beside [`UNIT_LAW_ENTRY`] where a meeting
/// uses such an element ([`UnitNoModel::ingredient`]).
pub const VALUE_COUNT_ENTRY: &str = "kk:t400-ctor-functional";

/// The attributes that take a symbol out of kk:t400-ctor-functional's reader's test
/// ([ruling.kore] (3)); `alias` is written `alias'Kywd'`, `alias` being a keyword of KORE.
const T400_EXCLUDED: [&str; 7] = [
    "function",
    "sortInjection",
    "anywhere",
    "macro",
    "macro-rec",
    "alias'Kywd'",
    "alias-rec",
];

/// A unit law the theory holds: `symbol(K, unit()) = K` and `symbol(unit(), K) = K` at `sort`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnitLaw<'a> {
    pub symbol: &'a str,
    pub unit: &'a str,
    pub sort: &'a Sort,
}

/// Which meeting of the law with the facts leaves the theory no model; `c` is the law's symbol,
/// `e` its unit, `S` their sort.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NoModelCase<'a> {
    /// (a) `c` apart from `other`, which is `e` or a symbol of `S` with a value at every argument.
    /// Every element `a` of `S` is in `c(a, e())`, so `e()` is not empty (a symbol applied to the
    /// empty set is empty); `other`'s element, and an element `u` of `e()` (in `c(u, u1)` for
    /// some `u1` of `e()`), is an element of a `c`-term.
    Apart { other: &'a str },
    /// (b) `c` one way, and `other`, a symbol of `S` with a value at every argument, apart from
    /// `e`. Every element `a` is in `c(a, u1)` and in `c(u2, a)` for some `u1`, `u2` of `e()`, so
    /// one way puts it in `c(a and u2, u1 and a)`, empty unless `a` is `u2`: `e()` is all of `S`,
    /// and `other`'s element is `e()`'s.
    OneWayUnitApart { other: &'a str },
    /// (c) `c` one way, `e` one element (a written sentence, or kk:t400's `one-value` at a symbol
    /// its reader's test selects), and `first` and `second` apart, each with a value: `S` is
    /// `e()` (as in (b)), one element, which both denote.
    OneWayOneUnit { first: &'a str, second: &'a str },
    /// (d) `c` one way with a value at every argument, and `first` and `second` apart, each with
    /// a value: with `a` of `first` and `b` of `second`, both in `e()` (as in (b)), an element of
    /// `c(a, b)` is in `c(a, e()) = {a}` and in `c(e(), b) = {b}`, so `a` is `b`.
    OneWayValued { first: &'a str, second: &'a str },
}

/// A unit law and the meeting that leaves the theory with no model.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnitNoModel<'a> {
    pub law: UnitLaw<'a>,
    pub case: NoModelCase<'a>,
    /// Whether the meeting reads a fact of `constructor{}()` (one way or apart), so that it
    /// rests on kk:t396-ctor-attribute-alone's `constructors-for-sort`: no meeting of the
    /// written facts and existence alone is found (the module's header).
    pub constructor_facts: bool,
    /// Whether the meeting reads `e` one element by kk:t400-ctor-functional's `one-value` alone
    /// (meeting (c), no written sentence stating it), so that it rests on that reading.
    pub one_value_reading: bool,
    /// Whether the meeting uses an element that only kk:t400-ctor-functional's existence gives:
    /// the element of a symbol its reader's test selects whose one-value sentence is not written
    /// ([`NoModelCase`]'s `other`, `first`, `second`, or `c` in (d)), where no meeting of the
    /// written facts alone is found under the same readings. That existence is the at-least part
    /// both of t400's readings share, so it rests on no reading, but it is an ingredient of the
    /// no model that no written sentence states ([`UnitNoModel::ingredient`]). The elements the
    /// law supplies itself are not counted: every element `a` is in `c(a, e())`, so `e()` is not
    /// empty and `c(a, e())` has an element, whatever is written of `e` and `c`.
    pub value_count_element: bool,
}

impl<'a> UnitNoModel<'a> {
    /// Whether the meeting rests on no reading: it reads neither a fact of `constructor{}()` nor
    /// `e` one element by kk:t400's `one-value` alone, only the written facts and existence,
    /// which hold under every reading (the module's header). The theory then has no model under
    /// every reading, a fact of the whole text.
    #[must_use]
    pub const fn rests_on_no_reading(&self) -> bool {
        !self.constructor_facts && !self.one_value_reading
    }

    /// The entry that supplies an ingredient of the no model beside the law and the written
    /// sentences: kk:t400-ctor-functional where the meeting uses an element only its existence
    /// gives ([`UnitNoModel::value_count_element`]), else none: the law, the written sentences and
    /// the non-empty carrier give every ingredient. It supplies only a value count, so a reader
    /// records it and does not name it (t836's naming line, 2026-12-05).
    #[must_use]
    pub const fn ingredient(&self) -> Option<&'static str> {
        if self.value_count_element {
            Some(VALUE_COUNT_ENTRY)
        } else {
            None
        }
    }

    /// The entries named beside [`UNIT_LAW_ENTRY`] for the construct the meeting is
    /// ([`TIE_ENTRY`]): each of [`NoModelCase`]'s four meetings is a tie of apart values. The law
    /// makes an element of one application an element of another (`c(a, e())` is `a`, so
    /// `other`'s element is a `c`-term's in (a); in (b), (c) and (d) the law with `c` one way
    /// makes two values one), beside a sentence that makes the two share no element: a written
    /// apartness, or `constructor{}()`'s where [`UnitNoModel::constructor_facts`] holds. That is
    /// kk:t836-written-facts-no-denotation's construct, its clauses (f) and (g), whose "written
    /// sentences" cover a sentence a convention the naming line names adds (a law; KCore's ruling
    /// of 2026-12-05, k-rust-a8's OVLTOP-4d ruling 2 (b)): without the law the written sentences
    /// have a model, so t100 is named beside t836. A parametric variant's no model
    /// ([`variant_no_model`]) is no such meeting and names its own entry alone.
    #[must_use]
    pub const fn construct(&self) -> &'static [&'static str] {
        &[TIE_ENTRY]
    }

    /// The facts the law meets, as the end of this no model's rendering words them.
    #[must_use]
    pub const fn meeting(&self) -> UnitMeeting<'_, 'a> {
        UnitMeeting(self)
    }
}

/// The facts a unit law meets in a [`UnitNoModel`] ([`UnitNoModel::meeting`]).
pub struct UnitMeeting<'b, 'a>(&'b UnitNoModel<'a>);

impl std::fmt::Display for UnitNoModel<'_> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let UnitLaw { symbol, unit, .. } = self.law;
        write!(
            formatter,
            "the unit law of {symbol} with {unit} ({UNIT_LAW_ENTRY}) meets {}",
            self.meeting()
        )
    }
}

impl std::fmt::Display for UnitMeeting<'_, '_> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let UnitLaw { symbol, unit, .. } = self.0.law;
        match self.0.case {
            NoModelCase::Apart { other } => write!(formatter, "{symbol} apart from {other}"),
            NoModelCase::OneWayUnitApart { other } => {
                write!(formatter, "{symbol} one way and {other} apart from {unit}")
            }
            NoModelCase::OneWayOneUnit { first, second } => write!(
                formatter,
                "{symbol} one way, {unit} one element, and {first} apart from {second}"
            ),
            NoModelCase::OneWayValued { first, second } => write!(
                formatter,
                "{symbol} one way with a value, and {first} apart from {second}"
            ),
        }
    }
}

/// A symbol declaration of the theory, declared once, without sort parameters.
struct Declared<'a> {
    hooked: bool,
    argument_sorts: &'a [Sort],
    result_sort: &'a Sort,
    attributes: &'a Attributes,
}

/// The modules of `definition` that `module` imports, directly or not, `module` among them.
pub(crate) fn closure<'a>(definition: &'a Definition, module: &str) -> Vec<&'a Module> {
    let modules: BTreeMap<&str, &Module> = definition
        .modules
        .iter()
        .map(|module| (module.name.as_str(), module))
        .collect();
    let mut reached = BTreeSet::new();
    let mut pending = vec![module];
    let mut found = Vec::new();
    while let Some(name) = pending.pop() {
        let Some(&module) = modules.get(name) else {
            continue;
        };
        if !reached.insert(name) {
            continue;
        }
        found.push(module);
        pending.extend(
            module
                .sentences
                .iter()
                .filter_map(|sentence| match sentence {
                    Sentence::Import { module, .. } => Some(module.as_str()),
                    _ => None,
                }),
        );
    }
    found
}

/// What a symbol declaration's `unit{}()` attributes state, by kk:t100-ctor-unit [ruling.kore]
/// (2) ([`unit_shape`]).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnitShape<'a> {
    /// No `unit{}()` attribute.
    NoUnit,
    /// (2)'s form, `c : S, S -> S` with exactly one `unit{}(e())`, `e : -> S`: the law holds.
    Law { unit: &'a str, sort: &'a Sort },
    /// (2) (i), by its heading: `c` declared without sort parameters, and at none of its
    /// `unit{}()` attributes naming a declared symbol two different argument places of `c`, one
    /// taking the operand (a pattern of `c`'s result sort) and the other the unit. No form of the
    /// law is a well-sorted sentence, so the attribute states nothing and `c` heads no unit law
    /// (k-rust-a8's ruling of 2026-12-11, Q4). Also every shape whose `unit{}(e())` attributes all
    /// name an `e` declared nowhere: `c(K, e())` is then no pattern and no form of the law can be
    /// written (k-rust-a8's ruling of 2026-12-11 on BOUNDALIAS2).
    Void,
    /// Every other shape: (2) (ii), where some form of the law is well sorted but none is (2)'s
    /// (three or more argument places where two of them fit among them), and a declaration with
    /// sort parameters, which the test above does not read. The point is open (kore.k's ticket
    /// KK-UNIT-SHAPE).
    Other,
}

/// What a unit attribute's `e` is declared as, for [`unit_shape_of`].
pub(crate) struct UnitDeclared<'a> {
    pub sort_parameters_empty: bool,
    pub argument_sorts: &'a [Sort],
    pub result_sort: &'a Sort,
}

/// The symbol `e` of a unit attribute `unit{}(e{}())`: the attribute and `e` applied with no
/// sort arguments, `e` to no argument.
fn unit_named(attribute: &Pattern) -> Option<&str> {
    let Pattern::Application { symbol, arguments } = attribute else {
        return None;
    };
    match arguments.as_slice() {
        [
            Pattern::Application {
                symbol: e,
                arguments: unit_arguments,
            },
        ] if symbol.sort_parameters.is_empty()
            && e.sort_parameters.is_empty()
            && unit_arguments.is_empty() =>
        {
            Some(e.name.as_str())
        }
        _ => None,
    }
}

/// The [`UnitShape`] of the declaration `c : argument_sorts -> result_sort` (with sort parameters
/// where `sort_parameters_empty` does not hold) carrying `attributes`. `declared` gives the
/// declaration of a unit attribute's `e` (`None` where it is declared nowhere), and
/// `below(a, b)` whether `a` is below `b` in the closed subsort relation. kore.k reads the same
/// split at `unitOf` (its rules `t100-unit-undeclared-no-law` and `t100-unit-shape-no-form`).
pub(crate) fn unit_shape_of<'a>(
    sort_parameters_empty: bool,
    argument_sorts: &'a [Sort],
    result_sort: &'a Sort,
    attributes: &'a Attributes,
    declared: impl Fn(&str) -> Option<UnitDeclared<'a>>,
    below: impl Fn(&Sort, &Sort) -> bool,
) -> UnitShape<'a> {
    let units: Vec<&'a Pattern> = attributes
        .0
        .iter()
        .filter(|attribute| {
            matches!(attribute, Pattern::Application { symbol, .. } if symbol.name == "unit")
        })
        .collect();
    // The attributes but those naming a symbol declared nowhere.
    let named: Vec<&'a Pattern> = units
        .iter()
        .copied()
        .filter(|attribute| unit_named(attribute).is_none_or(|e| declared(e).is_some()))
        .collect();
    if units.is_empty() {
        return UnitShape::NoUnit;
    }
    // Every unit names a symbol declared nowhere: no form of the law can be written, since no
    // sentence applies an undeclared symbol, so the attribute is of a (2) (i) shape (k-rust-a8's
    // ruling of 2026-12-11 on BOUNDALIAS2, narrowing K005): it marks nothing at (4), and the
    // no-confusion axioms kompile writes stand.
    if named.is_empty() {
        return UnitShape::Void;
    }
    if let ([attribute], true) = (units.as_slice(), sort_parameters_empty)
        && argument_sorts.len() == 2
        && argument_sorts.iter().all(|sort| sort == result_sort)
        && let Some(e) = unit_named(attribute)
        && let Some(unit) = declared(e)
        && unit.sort_parameters_empty
        && unit.argument_sorts.is_empty()
        && unit.result_sort == result_sort
    {
        return UnitShape::Law {
            unit: e,
            sort: result_sort,
        };
    }
    // (2) (i)'s heading, on the attributes that name a declared symbol: at none of them is some
    // form of the law a well-sorted sentence. A unit law equates `c` applied with its unit at one
    // argument to the operand at another, so a form needs two different argument places, one that
    // takes the operand (a pattern of `c`'s result sort) and one that takes the unit; a place of
    // sort `A` takes a pattern of `A` or, through `inj`, of a sort below `A`. The two may not share
    // one place: `c : S, W -> S` with `e : S`, `W` neither `S` nor above it, is of (i). A unit whose
    // sort is not read (an argument that is no `e()`, or `e` declared with sort parameters or
    // arguments) fits every place, so it decides nothing. At three or more places a form leaves a
    // third place the entry gives nothing at, and where two places fit the shape stays `Other`.
    // Until LATENTERR (DEEPREVIEW K182) the test was (i)'s sufficient condition alone, the operand
    // and the unit each fitting some argument, possibly the same one, at exactly one attribute.
    let place = |argument: &Sort, sort: Option<&Sort>| {
        sort.is_none_or(|sort| argument == sort || below(sort, argument))
    };
    let unit_sort = |attribute: &Pattern| {
        unit_named(attribute)
            .and_then(&declared)
            .filter(|unit| unit.sort_parameters_empty && unit.argument_sorts.is_empty())
            .map(|unit| unit.result_sort)
    };
    let two_places = |unit: Option<&Sort>| {
        argument_sorts.iter().enumerate().any(|(i, operand_place)| {
            place(operand_place, Some(result_sort))
                && argument_sorts
                    .iter()
                    .enumerate()
                    .any(|(j, unit_place)| i != j && place(unit_place, unit))
        })
    };
    if sort_parameters_empty
        && !named
            .iter()
            .any(|attribute| two_places(unit_sort(attribute)))
    {
        return UnitShape::Void;
    }
    UnitShape::Other
}

/// The [`UnitShape`] of `symbol`'s one declaration in `declarations`' definition, read with the
/// definition's declarations and written subsort relation ([`Declarations::below`]); `None`
/// where `symbol` is not declared exactly once.
#[must_use]
pub fn unit_shape<'a>(declarations: &Declarations<'a>, symbol: &str) -> Option<UnitShape<'a>> {
    let ((declared, result_sort, attributes), argument_sorts) =
        declarations.sole_with_arguments(symbol)?;
    Some(unit_shape_of(
        declared.sort_parameters.is_empty(),
        argument_sorts,
        result_sort,
        attributes,
        |e| {
            declarations
                .sole_with_arguments(e)
                .map(|((unit, result_sort, _), argument_sorts)| UnitDeclared {
                    sort_parameters_empty: unit.sort_parameters.is_empty(),
                    argument_sorts,
                    result_sort,
                })
        },
        |sub, sup| declarations.below(sub, sup),
    ))
}

/// The symbols the modules of `modules` declare exactly once, without sort parameters.
fn declared<'a>(modules: &[&'a Module]) -> BTreeMap<&'a str, Declared<'a>> {
    let mut once: BTreeMap<&str, Option<Declared<'a>>> = BTreeMap::new();
    for sentence in modules.iter().flat_map(|module| &module.sentences) {
        if let Sentence::SymbolDeclaration {
            hooked,
            symbol,
            argument_sorts,
            result_sort,
            attributes,
        } = sentence
        {
            let declaration = symbol.sort_parameters.is_empty().then_some(Declared {
                hooked: *hooked,
                argument_sorts,
                result_sort,
                attributes,
            });
            once.entry(symbol.name.as_str())
                .and_modify(|seen| *seen = None)
                .or_insert(declaration);
        }
    }
    once.into_iter()
        .filter_map(|(name, declaration)| Some((name, declaration?)))
        .collect()
}

/// The unit laws of the theory of `module`: each symbol declared by a symbol sentence (not
/// hooked: a hooked symbol's law is read through the hook's computation, and a sentence beside it
/// that is not is found by [`hooked_unit_laws_unread`]) as `c : S, S -> S`, without sort
/// parameters, with exactly one `unit{}(..)`, whose argument is `e()`, `e` applied with no sort
/// arguments and declared once without sort parameters at no argument and result sort `S`. At a
/// declaration of another shape K's text states no form of the law (kk:t100-ctor-unit
/// [ruling.kore] (2)), and none is read.
#[must_use]
pub fn unit_laws<'a>(definition: &'a Definition, module: &str) -> Vec<UnitLaw<'a>> {
    unit_laws_in(&closure(definition, module))
}

/// [`unit_laws`] of the theory whose modules are `modules`: a module and every module it
/// imports, directly or not, for a reader that has resolved the imports itself.
#[must_use]
pub fn unit_laws_in<'a>(modules: &[&'a Module]) -> Vec<UnitLaw<'a>> {
    unit_laws_of(&declared(modules))
}

fn unit_laws_of<'a>(declarations: &BTreeMap<&'a str, Declared<'a>>) -> Vec<UnitLaw<'a>> {
    laws_of(declarations, false)
}

/// The unit laws of `declarations`' symbols in the law's shape ([`unit_laws`]) that are hooked
/// where `hooked` holds, and unhooked otherwise.
fn laws_of<'a>(declarations: &BTreeMap<&'a str, Declared<'a>>, hooked: bool) -> Vec<UnitLaw<'a>> {
    declarations
        .iter()
        .filter_map(|(&symbol, declaration)| {
            if declaration.hooked != hooked {
                return None;
            }
            // Only the law's own shape is read here; the subsort relation decides between (2)'s
            // other shapes alone.
            let UnitShape::Law { unit, sort } = unit_shape_of(
                true,
                declaration.argument_sorts,
                declaration.result_sort,
                declaration.attributes,
                |e| {
                    declarations.get(e).map(|unit| UnitDeclared {
                        sort_parameters_empty: true,
                        argument_sorts: unit.argument_sorts,
                        result_sort: unit.result_sort,
                    })
                },
                |_, _| false,
            ) else {
                return None;
            };
            Some(UnitLaw { symbol, unit, sort })
        })
        .collect()
}

/// The facts the check reads (the module's header): the written ones, t400's existence, and,
/// where `constructor_facts` holds, t396's `constructors-for-sort`.
struct Facts<'d, 'a> {
    written: &'d StatedFacts,
    declarations: &'d BTreeMap<&'a str, Declared<'a>>,
    constructor_facts: bool,
    one_value_reading: bool,
    /// Whether a symbol t400's reader's test selects is read valued with no written sentence.
    value_count_existence: bool,
}

impl Facts<'_, '_> {
    fn carries(&self, symbol: &str, key: &str) -> bool {
        self.declarations
            .get(symbol)
            .is_some_and(|declaration| attribute(declaration.attributes, key).is_some())
    }

    /// `constructor{}()` read by kk:t396's `constructors-for-sort`, where the pass reads it: an
    /// unhooked symbol sentence carrying it, without `anywhere{}()`.
    fn constructor(&self, symbol: &str) -> bool {
        self.constructor_facts
            && self
                .declarations
                .get(symbol)
                .is_some_and(|declaration| !declaration.hooked)
            && self.carries(symbol, "constructor")
            && !self.carries(symbol, "anywhere")
    }

    fn one_way(&self, symbol: &str) -> bool {
        self.written.one_way(symbol) || self.constructor(symbol)
    }

    fn apart(&self, f: &str, g: &str) -> bool {
        f != g
            && (self.written.apart(f, g)
                || (self.constructor(f)
                    && self.constructor(g)
                    && self.declarations[f].result_sort == self.declarations[g].result_sort))
    }

    /// A value at every argument: a written one-value sentence, or, where the pass reads it,
    /// kk:t400's reader's test.
    fn valued(&self, symbol: &str) -> bool {
        self.written.one_value(symbol) || (self.value_count_existence && self.t400_selected(symbol))
    }

    /// One element at every argument: a written one-value sentence, or, where the pass reads it,
    /// kk:t400's `one-value` at a symbol its reader's test selects.
    fn one_element(&self, symbol: &str) -> bool {
        self.written.one_value(symbol) || (self.one_value_reading && self.t400_selected(symbol))
    }

    /// Whether kk:t400-ctor-functional's reader's test ([ruling.kore] (3)) selects `symbol`.
    fn t400_selected(&self, symbol: &str) -> bool {
        self.declarations.get(symbol).is_some_and(|declaration| {
            !declaration.hooked
                && !matches!(
                    declaration.result_sort,
                    Sort::Application { name, arguments } if name == "SortK" && arguments.is_empty()
                )
                && T400_EXCLUDED
                    .iter()
                    .all(|key| attribute(declaration.attributes, key).is_none())
        })
    }
}

/// Whether a sentence of `modules` carries `overload{}(..)` or `symbol-overload{}(..)`: the
/// theory holds an overload family, whose members are apart by no fact at covered arguments
/// (kk:t407-overload-uncovered, kk:t197-overload-ctor: the written no confusion is false there,
/// and kk:t396's apart gives way), so the check reads no apartness in such a theory at all.
fn holds_overload(modules: &[&Module]) -> bool {
    modules
        .iter()
        .flat_map(|module| &module.sentences)
        .any(|sentence| match sentence {
            Sentence::Axiom { attributes, .. } => ["overload", "symbol-overload"]
                .iter()
                .any(|key| attribute(attributes, key).is_some()),
            _ => false,
        })
}

/// The first unit law of the theory of `module` (in symbol order) that meets the facts in one of
/// [`NoModelCase`]'s four ways, leaving the theory no model; `None` where none does, which says
/// nothing of whether the theory has a model. A theory that holds an overload family is not read
/// ([`holds_overload`]). The meeting is sought first without `constructor{}()`'s facts, then with
/// them ([`UnitNoModel::constructor_facts`], the module's header).
#[must_use]
pub fn unit_law_no_model<'a>(definition: &'a Definition, module: &str) -> Option<UnitNoModel<'a>> {
    // A law's own first meeting is found in the first pass that finds it, so the first pass that
    // finds any law's is the least of the laws' own, the first law (in symbol order) among ties.
    let mut first: Option<(usize, UnitNoModel<'a>)> = None;
    for (pass, found) in law_meetings(definition, module).into_iter().flatten() {
        if first.as_ref().is_none_or(|(least, _)| pass < *least) {
            first = Some((pass, found));
        }
    }
    first.map(|(_, found)| found)
}

/// Each unit law of the theory of `module` ([`unit_laws`], in symbol order) with its own first
/// meeting ([`NoModelCase`]) in the passes of [`unit_law_no_model`], or `None` where no pass finds
/// one at that law. Every law is `None` in a theory that holds an overload family
/// ([`holds_overload`]).
///
/// A meeting at a law leaves the theory no model by that law and the facts it reads, and names
/// that law's entries ([`UnitNoModel::ingredient`]); it says nothing of another law, which is a
/// sentence of the theory of its own.
#[must_use]
pub fn unit_law_meetings<'a>(
    definition: &'a Definition,
    module: &str,
) -> Vec<(UnitLaw<'a>, Option<UnitNoModel<'a>>)> {
    let laws = unit_laws(definition, module);
    let meetings = law_meetings(definition, module);
    laws.into_iter()
        .zip(meetings)
        .map(|(law, found)| (law, found.map(|(_, found)| found)))
        .collect()
}

/// The unit-law meetings a no model of the theory of `module` names, by the same-rank union
/// (KCore R3, 2026-12-04): the meetings at the top rank, a meeting resting on no reading above
/// one resting on a reading. Ids are part of the value, so every route reads this one set.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TopMeetings<'a> {
    /// No law meets the facts in any pass.
    None,
    /// Every law's own meeting that rests on no reading ([`UnitNoModel::rests_on_no_reading`]),
    /// in the order of [`unit_laws`]; not empty. Each leaves the theory no model under every
    /// reading, so the no model names the union of their entries, and a meeting resting on a
    /// reading beside them adds nothing: the answer does not rest on it.
    ReadingFree(Vec<UnitNoModel<'a>>),
    /// No law's meeting rests on no reading: [`unit_law_no_model`]'s meeting, the first found in
    /// the passes (the least reading the passes add, the first law in symbol order among ties).
    /// The rank of two meetings resting on readings is not ruled; this is the behaviour before
    /// the same-rank union, kept.
    ReadingBased(UnitNoModel<'a>),
}

/// [`TopMeetings`] of the theory of `module`. A theory that holds an overload family is not read
/// ([`holds_overload`]): [`TopMeetings::None`].
#[must_use]
pub fn unit_law_top_meetings<'a>(definition: &'a Definition, module: &str) -> TopMeetings<'a> {
    let found: Vec<(usize, UnitNoModel<'a>)> = law_meetings(definition, module)
        .into_iter()
        .flatten()
        .collect();
    let reading_free: Vec<UnitNoModel<'a>> = found
        .iter()
        .filter(|(_, found)| found.rests_on_no_reading())
        .map(|(_, found)| found.clone())
        .collect();
    if !reading_free.is_empty() {
        return TopMeetings::ReadingFree(reading_free);
    }
    found
        .into_iter()
        .reduce(|first, next| if next.0 < first.0 { next } else { first })
        .map_or(TopMeetings::None, |(_, found)| {
            TopMeetings::ReadingBased(found)
        })
}

/// Each unit law's own first meeting with the index of the pass that finds it, in the order of
/// [`unit_laws`]: the passes read growing sets of facts (the module's header), each first without
/// t400's existence, then with it.
fn law_meetings<'a>(
    definition: &'a Definition,
    module: &str,
) -> Vec<Option<(usize, UnitNoModel<'a>)>> {
    let modules = closure(definition, module);
    let declarations = declared(&modules);
    let laws = unit_laws_of(&declarations);
    if laws.is_empty() || holds_overload(&modules) {
        return vec![None; laws.len()];
    }
    let written = stated_facts(definition, module);
    let passes: Vec<(bool, bool, bool)> =
        [(false, false), (false, true), (true, false), (true, true)]
            .into_iter()
            .flat_map(|(constructor_facts, one_value_reading)| {
                [false, true].map(|value_count_existence| {
                    (constructor_facts, one_value_reading, value_count_existence)
                })
            })
            .collect();
    laws.iter()
        .map(|law| {
            passes.iter().enumerate().find_map(
                |(pass, &(constructor_facts, one_value_reading, value_count_existence))| {
                    let facts = Facts {
                        written: &written,
                        declarations: &declarations,
                        constructor_facts,
                        one_value_reading,
                        value_count_existence,
                    };
                    meeting(law, &facts, &declarations).map(|case| {
                        (
                            pass,
                            UnitNoModel {
                                law: law.clone(),
                                case,
                                constructor_facts,
                                one_value_reading,
                                value_count_element: value_count_existence,
                            },
                        )
                    })
                },
            )
        })
        .collect()
}

/// The unit-law sentences of a theory outside [`UnitFragment`]'s fragments that no meeting reads
/// ([`unread_unit_laws`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnreadUnitLaws<'a> {
    /// Why the theory lies in neither fragment.
    pub outside: Outside,
    /// The unit laws at which [`unit_law_meetings`] finds no meeting of their own, or, beside a
    /// constructor whose result sort is a sort variable, only one that reads `constructor{}()`'s
    /// facts ([`unread_unit_laws`]).
    pub unmet: Vec<UnitLaw<'a>>,
    /// The unhooked symbols carrying `unit{}(..)` that state no law of [`unit_laws`]' shape (a
    /// unit declared nowhere, an argument of another shape, a symbol declared twice or with sort
    /// parameters): what each states is open (kk:t100-ctor-unit [ruling.kore] (2)), so no meeting
    /// is found at it.
    pub shapeless: Vec<&'a str>,
}

/// The unit laws of the theory of `module` that krust does not read, law by law: where the
/// theory lies in neither of [`UnitFragment`]'s fragments ([`unit_law_fragment`]), each law at
/// which [`unit_law_meetings`] finds no meeting of its own, and each unhooked `unit{}(..)` in no
/// law's shape; `None` where the theory lies in a fragment or every law has its own meeting and
/// every `unit{}(..)` is a law.
///
/// Outside the fragments a law is a sentence of the theory that no check computes but its own
/// meeting: a meeting at another law shows the theory no model by that law and its facts, and
/// says nothing of this one. An answer that leaves an unread law out is an answer about the
/// theory without that sentence, a different theory, so a reader refuses where this is `Some`,
/// before any meeting at another law, whether that meeting rests on a reading or on none.
///
/// A parametric variant [`variant_no_model_by_attribute`] decides, under the caller's
/// `apart_by_attribute`, is its law's own meeting: the variant's sentence and that law leave the
/// theory no model by kk:t833-erratum-parametric-variant's steps, so the law is read there. It
/// reads no other law.
#[must_use]
pub fn unread_unit_laws<'a>(
    definition: &'a Definition,
    module: &str,
    apart_by_attribute: &dyn Fn(&str, &str) -> bool,
) -> Option<UnreadUnitLaws<'a>> {
    let outside = unit_law_fragment(definition, module).err()?;
    let variant_law = variant_no_model_by_attribute(definition, module, apart_by_attribute)
        .map(|variant| variant.law);
    // A meeting that reads `constructor{}()`'s facts rests on kk:t396's `constructors-for-sort`,
    // which no default takes: a run under another reading reads the law with no meeting. The
    // meetings read the symbols of `S` declared without sort parameters only, so beside a
    // constructor whose result sort is a sort variable, whose instance at `S` is a constructor of
    // `S` (KCore, 2026-12-05), a meeting under the run's readings may be missed, and the law is
    // unread there (VARUNIT). The law whose meeting rests on no reading, or on t400's decided
    // `one-value`, has a no model that holds whatever that instance is.
    let variable_result = !variable_result_constructors(&closure(definition, module)).is_empty();
    let unmet: Vec<UnitLaw<'a>> = unit_law_meetings(definition, module)
        .into_iter()
        .filter_map(|(law, found)| {
            found
                .is_none_or(|found| variable_result && found.constructor_facts)
                .then_some(law)
        })
        .filter(|law| variant_law.as_ref() != Some(law))
        .collect();
    let laws: BTreeSet<&str> = unit_laws(definition, module)
        .into_iter()
        .map(|law| law.symbol)
        .collect();
    let shapeless: Vec<&'a str> = closure(definition, module)
        .into_iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::SymbolDeclaration {
                hooked: false,
                symbol,
                attributes,
                ..
            } if attribute(attributes, "unit").is_some()
                && !laws.contains(symbol.name.as_str()) =>
            {
                Some(symbol.name.as_str())
            }
            _ => None,
        })
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    (!unmet.is_empty() || !shapeless.is_empty()).then_some(UnreadUnitLaws {
        outside,
        unmet,
        shapeless,
    })
}

/// A unit law at a hooked symbol beside a written sentence that may contradict it and that krust
/// does not read with it ([`hooked_unit_laws_unread`]).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HookedUnitUnread<'a> {
    /// The law, its symbol hooked.
    pub law: UnitLaw<'a>,
    /// The module that writes the sentence, and the sentence's pattern.
    pub module: &'a str,
    pub pattern: &'a Pattern,
    /// The named silence the sentence stands at, where it stands at one; otherwise it states a
    /// fact of apartness or one way.
    pub silence: Option<Silence>,
}

/// Each unit law of the theory of `module` at a hooked symbol, in [`unit_laws`]' shape, with the
/// first written sentence (in module and sentence order) that may contradict it and that krust
/// does not read with it; laws with no such sentence are left out.
///
/// The law: kk:t100-ctor-unit [ruling.kore] (2) states it at a symbol or hooked-symbol sentence
/// carrying `unit{}(e())` (KCore's Q-T3 of 2026-12-04: hooked symbols included), and it is a
/// sentence of the theory like the unhooked law. krust reads a hooked symbol's law only through
/// the hook's computation: a run matches and evaluates the rules the load classifies (rewrites,
/// equations, simplifications, ceil axioms) at the hook's values, where the law holds. A sentence
/// the load reads as no rule is not read with the law, and where it applies the law's symbol or
/// its unit it may contradict the law, leaving the theory no model by (3)'s principle (its (4),
/// last point). The sentences found are those:
/// - a sentence at a named silence ([`passed_silence`]): kk:t100-ctor-unit (4)'s erratum form
///   written with sort parameters, at the silence kk:t833-erratum-parametric-variant names, which
///   stays in the theory and states its pattern;
/// - a written fact of apartness or one way ([`stated_fact`]'s F2 and F3), which the load reads
///   as a fact and not with the law.
///
/// Not found, each by its own ruling or reader: the erratum forms of kk:t100-ctor-unit (4),
/// which reach a hooked symbol too and are out of the theory ([`matching_in`]); a one-value
/// fact (F1), which the law, stating which element an application is, leaves a model for (the
/// free monoid over the other elements, each application one element); the hook's own laws
/// written as equations (`assoc{}()`, `comm{}()`, `idem{}()`, `unit{}()`), the whole-text
/// collection form's; and every sentence the load reads otherwise or refuses itself. Deciding
/// whether a sentence found does contradict the law (kk:t405-hook-attribute (D) for the hook's
/// values) is not done here.
#[must_use]
pub fn hooked_unit_laws_unread<'a>(
    definition: &'a Definition,
    module: &str,
) -> Vec<HookedUnitUnread<'a>> {
    let modules = closure(definition, module);
    let laws = laws_of(&declared(&modules), true);
    if laws.is_empty() {
        return Vec::new();
    }
    let index = Declarations::indexed(definition);
    laws.into_iter()
        .filter_map(|law| {
            modules.iter().find_map(|written| {
                written.sentences.iter().find_map(|sentence| {
                    let Sentence::Axiom { pattern, .. } = sentence else {
                        return None;
                    };
                    let silence = passed_silence(&index, sentence);
                    if silence.is_none()
                        && !matches!(
                            stated_fact(&index, sentence),
                            Some(StatedFact::Apart(..) | StatedFact::OneWay(_))
                        )
                    {
                        return None;
                    }
                    let mut applies = false;
                    super::walk::for_each_post_order(pattern, |node| {
                        if let Pattern::Application { symbol, .. }
                        | Pattern::AssociativeApplication { symbol, .. } = node
                        {
                            applies |= symbol.name == law.symbol || symbol.name == law.unit;
                        }
                    });
                    applies.then(|| HookedUnitUnread {
                        law: law.clone(),
                        module: written.name.as_str(),
                        pattern,
                        silence,
                    })
                })
            })
        })
        .collect()
}

/// The first of [`NoModelCase`]'s meetings of `law` with `facts`, in its order.
fn meeting<'a>(
    law: &UnitLaw<'a>,
    facts: &Facts<'_, 'a>,
    declarations: &BTreeMap<&'a str, Declared<'a>>,
) -> Option<NoModelCase<'a>> {
    let of_sort: Vec<&str> = declarations
        .iter()
        .filter(|(_, declaration)| declaration.result_sort == law.sort)
        .map(|(&name, _)| name)
        .collect();
    let (c, e) = (law.symbol, law.unit);
    let apart_pair = || {
        of_sort.iter().find_map(|&first| {
            of_sort
                .iter()
                .find(|&&second| {
                    first < second
                        && facts.apart(first, second)
                        && facts.valued(first)
                        && facts.valued(second)
                })
                .map(|&second| (first, second))
        })
    };
    if facts.apart(c, e) {
        Some(NoModelCase::Apart { other: e })
    } else if let Some(&other) = of_sort
        .iter()
        .find(|&&other| facts.apart(c, other) && facts.valued(other))
    {
        Some(NoModelCase::Apart { other })
    } else if !facts.one_way(c) {
        None
    } else if let Some(&other) = of_sort
        .iter()
        .find(|&&other| facts.apart(other, e) && facts.valued(other))
    {
        Some(NoModelCase::OneWayUnitApart { other })
    } else if facts.one_element(e)
        && let Some((first, second)) = apart_pair()
    {
        Some(NoModelCase::OneWayOneUnit { first, second })
    } else if facts.valued(c)
        && let Some((first, second)) = apart_pair()
    {
        Some(NoModelCase::OneWayValued { first, second })
    } else {
        None
    }
}

/// The entry that rules a sentence of kk:t100-ctor-unit [ruling.kore] (4)'s erratum form but for
/// sort parameters its pattern does not use, the id of a no model such a sentence gives beside
/// the unit law ([`variant_no_model`]).
pub const PARAMETRIC_VARIANT_ENTRY: &str = "kk:t833-erratum-parametric-variant";

/// Which fact a parametric variant states, and the element its no model starts from
/// (kk:t833-erratum-parametric-variant (5)); `c` is the law's symbol, `e` its unit, `S` their
/// sort.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum VariantCase<'a> {
    /// (4)(a)'s variant: `c` apart from `other`, a symbol of `S` some application of which has
    /// an element `y`. For an element `e1` of `e()`, `c(y, e1)` holds `y` (the right unit law),
    /// so `c(X0, X1)` at `X0 = y`, `X1 = e1` shares `y` with that application of `other`, against
    /// the sentence.
    Apart { other: &'a str },
    /// (4)(b)'s variant: `c` one way, and `other` a symbol of `S` written apart from `e` some
    /// application of which has an element `y`, so `y` is no element of `e()`. For elements `e1`,
    /// `e2` of `e()` with `y` in `c(y, e1)` and in `c(e2, y)` (the unit laws: `c(y, e())` and
    /// `c(e(), y)` are `{y}`), the sentence at `X0 = y`, `X1 = e1`, `Y0 = e2`, `Y1 = y` puts `y`
    /// within `c(y and e2, e1 and y)`, `c` at the empty set, which is empty.
    OneWay { other: &'a str },
    /// (4)(b)'s variant as [`Self::OneWay`], `other` a symbol carrying `constructor{}()` that no
    /// written sentence states apart from `e`, where `constructor{}()` states the two apart under
    /// every reading of kk:t396-ctor-attribute-alone (the caller's load decides it: two free
    /// constructors no sentence equates with another term). `instance` holds where `other`'s
    /// result sort is a sort variable: its instance at `S` is a constructor of `S`, one per
    /// instance, apart from `e` as any constructor of `S` is (KCore, 2026-12-05). The element `y`
    /// is one of `other`'s applications at `S`: t396's reason (5) gives each constructor
    /// application at least one element under every reading, so no entry is named beside t833.
    /// The steps are (b)'s.
    OneWayConstructor { other: &'a str, instance: bool },
}

/// A parametric variant of kk:t100-ctor-unit [ruling.kore] (4)'s form that, read as the fact it
/// states (kk:t833-erratum-parametric-variant (2), (3)), leaves the theory no model beside the
/// unit law (its (5)).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct VariantNoModel<'a> {
    pub law: UnitLaw<'a>,
    pub case: VariantCase<'a>,
    /// Whether the element the steps start from is only kk:t400-ctor-functional's: `other` is a
    /// symbol its reader's test selects whose one-value sentence is not written. That existence
    /// is the at-least part both of t400's readings share, so it rests on no reading, and the
    /// no model names t400 beside t833 ([`VariantNoModel::ingredient`]), as
    /// [`UnitNoModel::value_count_element`] does beside t100.
    pub value_count_element: bool,
}

impl VariantNoModel<'_> {
    /// The entry named beside [`PARAMETRIC_VARIANT_ENTRY`] in the no model's set:
    /// kk:t400-ctor-functional where the element is only its existence's, else none.
    #[must_use]
    pub const fn ingredient(&self) -> Option<&'static str> {
        if self.value_count_element {
            Some(VALUE_COUNT_ENTRY)
        } else {
            None
        }
    }
}

impl fmt::Display for VariantNoModel<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let UnitLaw { symbol, unit, .. } = self.law;
        match self.case {
            VariantCase::Apart { other } => write!(
                formatter,
                "an axiom whose sort parameters its pattern does not use states {symbol} apart \
                 from {other}, beside the unit law of {symbol} with {unit}"
            ),
            VariantCase::OneWay { other } => write!(
                formatter,
                "an axiom whose sort parameters its pattern does not use states {symbol} one way, \
                 beside the unit law of {symbol} with {unit} and {other} written apart from {unit}"
            ),
            VariantCase::OneWayConstructor { other, instance } => write!(
                formatter,
                "an axiom whose sort parameters its pattern does not use states {symbol} one way, \
                 beside the unit law of {symbol} with {unit} and the constructor {other}{} apart \
                 from {unit} under every reading of kk:t396-ctor-attribute-alone",
                if instance {
                    format!("{{{}}}", self.law.sort)
                } else {
                    String::new()
                }
            ),
        }
    }
}

/// The first parametric variant of the theory of `module` (in sentence order) that leaves it no
/// model beside a unit law, by kk:t833-erratum-parametric-variant's steps alone; `None` where
/// none does, which says nothing of whether the theory has a model.
///
/// A variant is a sentence at [`Silence::UNIT_NO_CONFUSION_UNDER_SORT_PARAMETERS`]: kk:t100-ctor-
/// unit [ruling.kore] (4)'s form written with sort parameters. Such a sentence states its pattern
/// and stays in the theory as that fact (t833 (2), (3)), and beside the unit law that fact leaves
/// the theory no model where the steps of (5) have an element to start from, and not otherwise.
/// This reads exactly what t833 rules, and nothing it leaves open:
///
/// - the pattern uses no sort variable (t833 (5): a variant whose pattern uses its sort variable
///   is not ruled);
/// - the variant is (4)(a)'s, `\not(\and(c(..), d(..)))` in either order, `c` a unit law's symbol
///   ([`unit_laws`]) and `d` a symbol of its sort declared once without sort parameters. The
///   form's heads are those of the sentence with each alias application expanded (t833 (6)); a
///   sentence whose expansion does not end is read as written, and a head that names no symbol
///   declaration leaves it unread;
/// - the element: an element of some application of `d`. Where `d` is `e`, `e()` has one by the
///   law itself (every element `a` of `S` is in `c(a, e())`, and carriers are not empty,
///   introduction-to-matching-logic.tex:704-707); where `d` is `c`, so has `c(a, e())`, `{a}`;
///   neither names an entry beside t833. Otherwise `d` has one where its one-value sentence is
///   written, and where kk:t400-ctor-functional's reader's test selects it, its existence, named
///   beside t833 ([`VariantNoModel::value_count_element`]). Where nothing gives one, the variant
///   and the law may hold together, and nothing is found;
/// - or the variant is (4)(b)'s, `c` a unit law's symbol, and the steps need an element `y` of
///   `S` that is no element of `e()`: an element of `other`, a symbol of `S` other than `c` and
///   `e`, which a written sentence states apart from `e` (no reading's apartness is read), with
///   an element by the same rule as (a)'s `d`. Where nothing gives `S` such an element, the
///   variant and the law have a model (t833 (5): `e`'s one element `e1` with `c(e1, e1) =
///   {e1}`), and nothing is found.
///
/// A theory that holds an overload family is not read, as in [`unit_law_no_model`].
///
/// This reads no apartness of `constructor{}()`; [`variant_no_model_by_attribute`] does.
#[must_use]
pub fn variant_no_model<'a>(
    definition: &'a Definition,
    module: &str,
) -> Option<VariantNoModel<'a>> {
    variant_no_model_by_attribute(definition, module, &|_, _| false)
}

/// [`variant_no_model`], and where it finds nothing, (4)(b)'s variant with an `other` that
/// `constructor{}()` states apart from `e` under every reading of kk:t396-ctor-attribute-alone
/// ([`VariantCase::OneWayConstructor`]). `apart_by_attribute(other, e)` says whether it does; the
/// caller asks its load, which classifies the pair's clash. The candidates are the symbols of
/// `S` declared once without sort parameters, other than `c` and `e`, and the symbols declared
/// once, unhooked, whose result sort is one of their sort variables, each read at its instance
/// at `S`, all carrying `constructor{}()`. Such an instance is a constructor of `S`
/// (KCore, 2026-12-05: one constructor per instance), so a reader of `S`'s symbols that left it
/// out would miss the element `y` t833 (5)'s steps start from.
#[must_use]
pub fn variant_no_model_by_attribute<'a>(
    definition: &'a Definition,
    module: &str,
    apart_by_attribute: &dyn Fn(&str, &str) -> bool,
) -> Option<VariantNoModel<'a>> {
    let modules = closure(definition, module);
    let declarations = declared(&modules);
    let laws = unit_laws_of(&declarations);
    if laws.is_empty() || holds_overload(&modules) {
        return None;
    }
    let index = Declarations::indexed(definition);
    // A variant is read as its aliases expand it (kk:t833-erratum-parametric-variant (6), as
    // t100 (4)'s form is, 00dc47dfde): its heads are those of the expanded pattern.
    let expanded: Vec<Option<Sentence>> = modules
        .iter()
        .flat_map(|module| &module.sentences)
        .map(|sentence| expanded_axiom(&index, sentence))
        .collect();
    let variants: Vec<VariantShape<'_>> = modules
        .iter()
        .flat_map(|module| &module.sentences)
        .zip(&expanded)
        .filter_map(|(sentence, expanded)| {
            passed_silence(&index, sentence)?;
            variant_shape(expanded.as_ref().unwrap_or(sentence))
        })
        .collect();
    if variants.is_empty() {
        return None;
    }
    let written = stated_facts(definition, module);
    let found_written = [false, true].into_iter().find_map(|value_count_existence| {
        let facts = Facts {
            written: &written,
            declarations: &declarations,
            constructor_facts: false,
            one_value_reading: false,
            value_count_existence,
        };
        // A variant whose element is the law's or a written sentence's is found in the first
        // pass, so one the second pass finds uses t400's.
        let found = |law: &UnitLaw<'a>, case| VariantNoModel {
            law: law.clone(),
            case,
            value_count_element: value_count_existence,
        };
        variants.iter().find_map(|variant| match *variant {
            VariantShape::Apart(first, second) => [(first, second), (second, first)]
                .into_iter()
                .find_map(|(c, other)| {
                    let law = laws.iter().find(|law| law.symbol == c)?;
                    let (&other, declaration) = declarations.get_key_value(other)?;
                    let element = other == law.unit || other == law.symbol || facts.valued(other);
                    (declaration.result_sort == law.sort && element)
                        .then(|| found(law, VariantCase::Apart { other }))
                }),
            VariantShape::OneWay(c) => {
                let law = laws.iter().find(|law| law.symbol == c)?;
                declarations.iter().find_map(|(&other, declaration)| {
                    (declaration.result_sort == law.sort
                        && other != law.symbol
                        && other != law.unit
                        && written.apart(other, law.unit)
                        && facts.valued(other))
                    .then(|| found(law, VariantCase::OneWay { other }))
                })
            }
        })
    });
    if found_written.is_some() {
        return found_written;
    }
    // (b)'s variant beside a constructor `constructor{}()` states apart from `e` under every
    // reading: its element is reason (5)'s, so the no model rests on no reading and names t833
    // alone.
    let variable_result = variable_result_constructors(&modules);
    variants.iter().find_map(|variant| {
        let VariantShape::OneWay(c) = *variant else {
            return None;
        };
        let law = laws.iter().find(|law| law.symbol == c)?;
        let apart = |other: &str| {
            other != law.symbol && other != law.unit && apart_by_attribute(other, law.unit)
        };
        let constructor_of_sort = declarations.iter().find_map(|(&other, declaration)| {
            (declaration.result_sort == law.sort
                && attribute(declaration.attributes, "constructor").is_some()
                && apart(other))
            .then_some(VariantCase::OneWayConstructor {
                other,
                instance: false,
            })
        });
        let case = constructor_of_sort.or_else(|| {
            variable_result
                .iter()
                .find(|&&other| apart(other))
                .map(|&other| VariantCase::OneWayConstructor {
                    other,
                    instance: true,
                })
        })?;
        Some(VariantNoModel {
            law: law.clone(),
            case,
            value_count_element: false,
        })
    })
}

/// The unhooked symbols of `modules` declared once, carrying `constructor{}()`, whose result sort
/// is one of their sort variables: each instance is a constructor of the sort it is taken at,
/// one per instance (KCore, 2026-12-05), at every sort, `S` among them. [`declared`] reads none
/// of them, so neither do the meetings. A symbol declared twice is read nowhere, as there.
fn variable_result_constructors<'a>(modules: &[&'a Module]) -> Vec<&'a str> {
    let mut declared_count: BTreeMap<&str, usize> = BTreeMap::new();
    for sentence in modules.iter().flat_map(|module| &module.sentences) {
        if let Sentence::SymbolDeclaration { symbol, .. } = sentence {
            *declared_count.entry(symbol.name.as_str()).or_default() += 1;
        }
    }
    modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::SymbolDeclaration {
                hooked: false,
                symbol,
                result_sort: Sort::Variable(variable),
                attributes,
                ..
            } if symbol
                .sort_parameters
                .iter()
                .any(|parameter| matches!(parameter, Sort::Variable(name) if name == variable))
                && attribute(attributes, "constructor").is_some()
                && declared_count.get(symbol.name.as_str()) == Some(&1) =>
            {
                Some(symbol.name.as_str())
            }
            _ => None,
        })
        .collect()
}

/// A parametric variant of kk:t100-ctor-unit [ruling.kore] (4)'s form, by its heads as written.
enum VariantShape<'s> {
    /// (a): the heads of the two conjuncts, in the order written.
    Apart(&'s str, &'s str),
    /// (b): the one head.
    OneWay(&'s str),
}

/// The shape of `sentence`, a parametric variant of kk:t100-ctor-unit [ruling.kore] (4)'s form
/// ([`passed_silence`], which the caller asks of the sentence as written) as its aliases expand
/// it, where its pattern uses no sort variable.
fn variant_shape(sentence: &Sentence) -> Option<VariantShape<'_>> {
    let Sentence::Axiom { pattern, .. } = sentence else {
        return None;
    };
    if !pattern.sort_variables().is_empty() {
        return None;
    }
    match pattern.as_ref() {
        Pattern::Not { argument, .. } => {
            let Pattern::And { arguments, .. } = argument.as_ref() else {
                return None;
            };
            match arguments.as_slice() {
                [
                    Pattern::Application { symbol: first, .. },
                    Pattern::Application { symbol: second, .. },
                ] => Some(VariantShape::Apart(
                    first.name.as_str(),
                    second.name.as_str(),
                )),
                _ => None,
            }
        }
        Pattern::Implies { right, .. } => match right.as_ref() {
            Pattern::Application { symbol, .. } => Some(VariantShape::OneWay(symbol.name.as_str())),
            _ => None,
        },
        _ => None,
    }
}

/// A fragment of theories with unit laws in which the theory has a model that krust names, so
/// that [`unit_law_no_model`] finding no meeting is not merely an absence of evidence. Each holds
/// under every reading of kk:t396-ctor-attribute-alone and kk:t400-ctor-functional, since its
/// conditions are taken on the most facts any of them states ([`unit_law_fragment`]).
///
/// Both read a theory whose every sentence is of a kind [`unit_law_fragment`] lists: declarations
/// of unhooked sorts and symbols without sort parameters, carrying only `constructor{}()`,
/// `functional{}()`, `injective{}()`, `total{}()`, `anywhere{}()` and a unit law's `unit{}(..)`;
/// written facts (one value, apart, one way); compiler errata (out of the theory); no-junk
/// sentences `\or{S}(.., \exists X̄. f(X̄), .., \bottom)` naming every symbol of `S`; and rewrite
/// axioms whose right side is a term (symbols applied to terms and element variables, beside
/// `\top`). A rewrite axiom `φ => ψ` is `φ → •ψ`: with the step relation relating every two
/// elements, `•ψ` is all of the sort wherever `ψ` has an element, which a term has in both models
/// below (each symbol a function there), so every rewrite axiom holds.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnitFragment {
    /// FREE-MODULO-UNIT-LAWS: no unit-law symbol `c` is one way (by a written sentence, by
    /// `constructor{}()` under t396's `constructors-for-sort`, or by `injective{}()`), and none is
    /// apart from a symbol of its sort; where `c` has a value at every argument, or a rewrite
    /// axiom stands, `e` has one.
    ///
    /// The model: the ground terms modulo the laws. Rewriting `c(t, e()) → t` and `c(e(), t) → t`
    /// shortens a term, and its one critical pair, `c(e(), e())`, gives `e()` both ways, so each
    /// term has one normal form; an element is a normal form, and a symbol maps normal forms to
    /// the normal form of its application. Every sort is inhabited (checked), every symbol has one
    /// value at every argument (one value, existence and `functional{}()`/`total{}()` hold), two
    /// symbols that are no unit-law symbol give normal forms with different heads (apart holds),
    /// and such a symbol's normal form keeps its arguments (one way holds). A no-junk sentence
    /// naming every symbol of its sort holds, a normal form being headed by one of them.
    ///
    /// The same construction leaves the rest of a model alone: given a model of the theory without
    /// the laws, setting `c(a, u) = a` and `c(u, a) = a` at the one element `u` of `e()` (one
    /// element where `c` has a value, by `c(u1, u2) ⊆ {u1} ∩ {u2}`, and `e` has a value then)
    /// keeps every fact, none speaking of `c` but its value and the no-junk sentences, whose
    /// images only grow, where no rewrite axiom applies `c` (the run's own check, krust's
    /// `direct_answer`). So the laws decide nothing about patterns that apply no unit-law symbol
    /// beyond `e()` being not empty (every `a` is in `c(a, e())`), and one element where `c` has a
    /// value. The first is what `e`'s value states, which the fragment asks for wherever a rewrite
    /// axiom stands, so a step cannot turn on it unstated; the second a written one-value sentence
    /// and t400's `one-value` state anyway, and under `at-least-one` it narrows `e()`, a fact the
    /// run does not miss unless it asks how many elements `e()` has.
    FreeModuloUnitLaws,
    /// ONE-ELEMENT-UNIT-SORT: the theory states no rewrite axiom, and each unit law outside the
    /// first fragment's conditions is at a sort `S` no two of whose symbols are apart (by a
    /// written sentence or by t396). The model: `S` one element, which every symbol of `S`
    /// denotes, every other sort as in the first fragment; every fact and law at `S` holds there,
    /// and a symbol into another sort is one way at its arguments of `S`, all equal. Without a
    /// rewrite axiom the run takes no step, so no step can turn on what `S` being one element
    /// decides.
    OneElementUnitSort,
}

impl fmt::Display for UnitFragment {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(match self {
            Self::FreeModuloUnitLaws => "FREE-MODULO-UNIT-LAWS",
            Self::OneElementUnitSort => "ONE-ELEMENT-UNIT-SORT",
        })
    }
}

/// A theory in one of [`UnitFragment`]'s fragments: its unit laws and the fragment.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InFragment<'a> {
    pub laws: Vec<UnitLaw<'a>>,
    pub fragment: UnitFragment,
}

/// Why a theory that carries `unit{}(..)` lies outside [`UnitFragment`]'s fragments.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Outside {
    /// A declaration carries `unit{}(e())` where `e` is declared nowhere in the theory: the
    /// attribute names no symbol, so it states no law (kk:t100-ctor-unit [ruling.kore] (2)), and
    /// what it states is the catalogue's open ticket.
    UndeclaredUnit { symbol: String, unit: String },
    /// A sentence at a named silence: the theory's statement there is given by no ruling.
    Silence(Silence),
    /// Any other sentence or meeting the fragments do not read, described.
    Other(String),
}

impl fmt::Display for Outside {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UndeclaredUnit { symbol, unit } => write!(
                formatter,
                "the symbol {symbol} carries unit{{}}({unit}{{}}()), and {unit} is declared nowhere \
                 in the theory"
            ),
            Self::Silence(silence) => {
                write!(formatter, "a sentence stands at the silence {silence}")
            }
            Self::Other(what) => formatter.write_str(what),
        }
    }
}

/// The attributes a symbol declaration of a fragment may carry ([`UnitFragment`]).
const FRAGMENT_ATTRIBUTES: [&str; 6] = [
    "constructor",
    "functional",
    "injective",
    "total",
    "anywhere",
    "unit",
];

/// Whether the theory of `module` lies in one of [`UnitFragment`]'s fragments, and which: the
/// first fragment where it does, else the second, else why neither reads it. A theory whose
/// modules carry no unhooked `unit{}(..)` states no unit law, and is in the first with no law.
///
/// The fragment's conditions are taken on the written facts, `constructor{}()`'s under
/// `constructors-for-sort` (which states more than `stated-laws-only`), `injective{}()` as one
/// way, and a value at every symbol: the most facts any reading states, so a theory in a fragment
/// is in it under every reading, and the answer rests on none.
///
/// # Errors
/// [`Outside`], where the theory lies in neither fragment.
pub fn unit_law_fragment<'a>(
    definition: &'a Definition,
    module: &str,
) -> Result<InFragment<'a>, Outside> {
    let modules = closure(definition, module);
    let carries_unit = |attributes: &Attributes| attribute(attributes, "unit").is_some();
    if !modules
        .iter()
        .flat_map(|module| &module.sentences)
        .any(|sentence| {
            matches!(sentence, Sentence::SymbolDeclaration { hooked: false, attributes, .. }
                if carries_unit(attributes))
        })
    {
        return Ok(InFragment {
            laws: Vec::new(),
            fragment: UnitFragment::FreeModuloUnitLaws,
        });
    }
    let declarations = declared(&modules);
    let laws = unit_laws_of(&declarations);
    let law_symbols: BTreeSet<&str> = laws.iter().map(|law| law.symbol).collect();
    let all_symbols: BTreeSet<&str> = modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::SymbolDeclaration { symbol, .. } => Some(symbol.name.as_str()),
            _ => None,
        })
        .collect();
    let index = Declarations::indexed(definition);
    let other = |what: String| -> Result<InFragment<'a>, Outside> { Err(Outside::Other(what)) };
    let mut sorts: BTreeSet<&str> = BTreeSet::new();
    let mut no_junk: Vec<(&Sort, BTreeSet<&str>)> = Vec::new();
    let mut rewrites = false;
    for sentence in modules.iter().flat_map(|module| &module.sentences) {
        match sentence {
            Sentence::Import { .. } | Sentence::Claim { .. } => {}
            Sentence::SortDeclaration {
                hooked,
                name,
                parameters,
                ..
            } => {
                if *hooked || !parameters.is_empty() {
                    return other(format!("the sort {name} is hooked or has sort parameters"));
                }
                sorts.insert(name);
            }
            Sentence::SymbolDeclaration {
                symbol, attributes, ..
            } => {
                let name = symbol.name.as_str();
                if !declarations
                    .get(name)
                    .is_some_and(|declared| !declared.hooked)
                {
                    return other(format!(
                        "the symbol {name} is hooked, has sort parameters or is declared twice"
                    ));
                }
                for attribute in &attributes.0 {
                    let Pattern::Application {
                        symbol: key,
                        arguments,
                    } = attribute
                    else {
                        return other(format!("the symbol {name} carries an attribute of no key"));
                    };
                    if key.name == "unit" && !law_symbols.contains(name) {
                        return match arguments.as_slice() {
                            [Pattern::Application { symbol: unit, .. }]
                                if !all_symbols.contains(unit.name.as_str()) =>
                            {
                                Err(Outside::UndeclaredUnit {
                                    symbol: name.to_owned(),
                                    unit: unit.name.clone(),
                                })
                            }
                            _ => other(format!(
                                "the symbol {name} carries unit{{}}(..) in no law's shape"
                            )),
                        };
                    }
                    if !FRAGMENT_ATTRIBUTES.contains(&key.name.as_str()) {
                        return other(format!(
                            "the symbol {name} carries {}{{}}(..), which the fragments do not read",
                            key.name
                        ));
                    }
                }
            }
            Sentence::AliasDeclaration { alias, .. } => {
                return other(format!("the alias {} is declared", alias.name));
            }
            Sentence::Axiom {
                pattern,
                attributes,
                ..
            } => {
                if attribute(attributes, "simplification").is_some() {
                    return other("a simplification axiom stands".to_owned());
                }
                if let Some(silence) = passed_silence(&index, sentence) {
                    return Err(Outside::Silence(silence));
                }
                if matching_in(&index, sentence).is_some()
                    || stated_fact(&index, sentence).is_some()
                {
                    continue;
                }
                if let Some(listed) = no_junk_sentence(pattern) {
                    no_junk.push(listed);
                    continue;
                }
                if let Pattern::Rewrites { right, .. } = pattern.as_ref()
                    && is_term(right)
                {
                    rewrites = true;
                    continue;
                }
                return other(format!(
                    "the axiom {} is of no form the fragments read",
                    super::printer::Printer::compact().print_pattern(pattern)
                ));
            }
        }
    }
    let of_sort = |sort: &Sort| -> Vec<&str> {
        declarations
            .iter()
            .filter(|(_, declaration)| declaration.result_sort == sort)
            .map(|(&name, _)| name)
            .collect()
    };
    for (sort, listed) in &no_junk {
        if let Some(missing) = of_sort(sort)
            .into_iter()
            .find(|name| !listed.contains(name))
        {
            return other(format!(
                "a no-junk sentence of {sort} does not name {missing}"
            ));
        }
    }
    // Every sort is inhabited by a ground term, so the term model's carriers are not empty.
    let mut inhabited: BTreeSet<&Sort> = BTreeSet::new();
    loop {
        let before = inhabited.len();
        for declaration in declarations.values() {
            if declaration
                .argument_sorts
                .iter()
                .all(|sort| inhabited.contains(sort))
            {
                inhabited.insert(declaration.result_sort);
            }
        }
        if inhabited.len() == before {
            break;
        }
    }
    if let Some(empty) = sorts.iter().find(|name| {
        !inhabited.iter().any(|sort| {
            matches!(sort, Sort::Application { name: found, arguments } if found == *name && arguments.is_empty())
        })
    }) {
        return other(format!("the sort {empty} has no ground term"));
    }
    let written = stated_facts(definition, module);
    let facts = Facts {
        written: &written,
        declarations: &declarations,
        constructor_facts: true,
        one_value_reading: true,
        value_count_existence: true,
    };
    // `injective{}()` is read as one way even though the law itself, which the `unit{}(..)`
    // convention adds, equates terms headed by `c`, so that kk:t493's default
    // `injectivity-unless-equated` states no injectivity of `c`: the fragment's conditions are
    // taken on the most facts any reading states, and reading more only leaves more theories
    // outside it, where nothing is claimed.
    let free = |law: &UnitLaw<'_>| {
        !(facts.one_way(law.symbol) || facts.carries(law.symbol, "injective"))
            && of_sort(law.sort)
                .iter()
                .all(|&other| !facts.apart(law.symbol, other))
            && (!(facts.valued(law.symbol) || rewrites) || facts.valued(law.unit))
    };
    if laws.iter().all(free) {
        return Ok(InFragment {
            laws,
            fragment: UnitFragment::FreeModuloUnitLaws,
        });
    }
    let collapsible = |sort: &Sort| {
        let symbols = of_sort(sort);
        symbols
            .iter()
            .all(|&first| symbols.iter().all(|&second| !facts.apart(first, second)))
    };
    let failing = laws.iter().find(|law| !free(law)).map(|law| law.symbol);
    if !rewrites && laws.iter().all(|law| free(law) || collapsible(law.sort)) {
        return Ok(InFragment {
            laws,
            fragment: UnitFragment::OneElementUnitSort,
        });
    }
    other(format!(
        "the unit law of {} meets a fact that keeps its sort's ground terms modulo the laws from \
         being a model ({}), and {}",
        failing.unwrap_or_default(),
        UnitFragment::FreeModuloUnitLaws,
        if rewrites {
            "a rewrite axiom stands"
        } else {
            "two symbols of its sort are apart"
        }
    ))
}

/// The sort and the symbols a no-junk sentence names: `\or{S}(d1, .., dn)`, nested or not, each
/// `di` `\bottom{S}()` or `\exists X1. .. \exists Xk. f(X1, .., Xk)`, the `Xi` pairwise different
/// element variables, `f` applied with no sort arguments. It states that every element of `S` is
/// in the image of a named symbol.
fn no_junk_sentence(pattern: &Pattern) -> Option<(&Sort, BTreeSet<&str>)> {
    let Pattern::Or { sort, .. } = pattern else {
        return None;
    };
    let mut listed = BTreeSet::new();
    let mut pending = vec![pattern];
    while let Some(pattern) = pending.pop() {
        match pattern {
            Pattern::Or {
                sort: inner,
                arguments,
            } if inner == sort => pending.extend(arguments),
            Pattern::Bottom { .. } => {}
            generator => {
                listed.insert(generated(generator)?);
            }
        }
    }
    Some((sort, listed))
}

/// The symbol `\exists X1. .. \exists Xk. f(X1, .., Xk)` applies, its bound variables pairwise
/// different element variables, exactly its arguments.
fn generated(pattern: &Pattern) -> Option<&str> {
    let mut bound = Vec::new();
    let mut body = pattern;
    while let Pattern::Exists {
        variable,
        body: inner,
        ..
    } = body
    {
        if variable.kind != VariableKind::Element {
            return None;
        }
        bound.push(variable.name.as_str());
        body = inner;
    }
    let Pattern::Application { symbol, arguments } = body else {
        return None;
    };
    let names: Vec<&str> = arguments
        .iter()
        .map(|argument| match argument {
            Pattern::Variable(variable) if variable.kind == VariableKind::Element => {
                Some(variable.name.as_str())
            }
            _ => None,
        })
        .collect::<Option<_>>()?;
    let mut sorted_bound = bound.clone();
    sorted_bound.sort_unstable();
    sorted_bound.dedup();
    let mut sorted_names = names.clone();
    sorted_names.sort_unstable();
    sorted_names.dedup();
    (symbol.sort_parameters.is_empty()
        && sorted_bound.len() == bound.len()
        && sorted_names.len() == names.len()
        && sorted_bound == sorted_names)
        .then_some(symbol.name.as_str())
}

/// Whether `pattern` is a term: an element variable, or a symbol applied to terms, or the
/// conjunction of a term with `\top`.
fn is_term(pattern: &Pattern) -> bool {
    match pattern {
        Pattern::Variable(variable) => variable.kind == VariableKind::Element,
        Pattern::Application { arguments, .. } => arguments.iter().all(is_term),
        Pattern::And { arguments, .. } => {
            let mut terms = arguments
                .iter()
                .filter(|argument| !matches!(argument, Pattern::Top { .. }));
            matches!((terms.next(), terms.next()), (Some(term), None) if is_term(term))
        }
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kore::parser::parse_definition;

    fn no_model(text: &str) -> Option<String> {
        let definition = parse_definition(text).unwrap();
        unit_law_no_model(&definition, "M").map(|found| found.to_string())
    }

    fn module(body: &str) -> String {
        format!("[]\nmodule M\n  sort SortS{{}} []\n{body}\nendmodule []\n")
    }

    const C_UNIT_E: &str =
        "symbol Lblc{}(SortS{}, SortS{}) : SortS{} [constructor{}(), unit{}(Lble{}())]";

    fn variant(text: &str) -> Option<String> {
        let definition = parse_definition(text).unwrap();
        variant_no_model(&definition, "M").map(|found| found.to_string())
    }

    /// The parametric-variant reader reads exactly what kk:t833-erratum-parametric-variant rules:
    /// (4)(a)'s form under `axiom{R}` at `d = x`, `x` written one value, is read, and so is the
    /// same at `d` an alias of `x`, read as the alias expands it ((6)); the same with its
    /// connectives at `R` (a pattern using its sort variable, which (5) does not rule) is not,
    /// though each stands at the sort-parameter silence.
    #[test]
    fn the_variant_reader_reads_no_sort_variable_and_an_alias_head_expanded() {
        let body = |other: &str, sort: &str| {
            module(&format!(
                "  symbol Lble{{}}() : SortS{{}} []\n  symbol Lblx{{}}() : SortS{{}} []\n  \
                 symbol Lblc{{}}(SortS{{}}, SortS{{}}) : SortS{{}} [unit{{}}(Lble{{}}())]\n  \
                 alias Lbly{{}}() : SortS{{}} where Lbly{{}}() := Lblx{{}}() []\n  \
                 axiom{{R}} \\exists{{R}} (Val:SortS{{}}, \\equals{{SortS{{}}, R}} (Val:SortS{{}}, Lblx{{}}())) []\n  \
                 axiom{{R}} \\not{{{sort}}} (\\and{{{sort}}} (Lblc{{}}(X0:SortS{{}}, X1:SortS{{}}), {other}{{}}())) []"
            ))
        };
        let at_silence = |text: &str| {
            let definition = parse_definition(text).unwrap();
            let index = Declarations::indexed(&definition);
            definition.modules[0]
                .sentences
                .iter()
                .any(|sentence| passed_silence(&index, sentence).is_some())
        };
        for read in [body("Lblx", "SortS{}"), body("Lbly", "SortS{}")] {
            assert!(at_silence(&read), "{read}");
            assert_eq!(
                variant(&read).as_deref(),
                Some(
                    "an axiom whose sort parameters its pattern does not use states Lblc apart from \
                     Lblx, beside the unit law of Lblc with Lble"
                ),
                "{read}"
            );
        }
        let unread = body("Lblx", "R");
        assert!(at_silence(&unread), "{unread}");
        assert_eq!(variant(&unread), None, "{unread}");
    }

    /// (4)(b)'s variant beside a constructor the caller's load states apart from `e` under every
    /// reading: a symbol of `S`, or the instance at `S` of one whose result sort is a sort
    /// variable (VARUNIT, c5562). Without that apartness nothing is found, and neither is a
    /// variable-result symbol that carries no `constructor{}()`. A reading-based meeting beside
    /// such a constructor leaves the law unread ([`unread_unit_laws`]).
    #[test]
    fn the_one_way_variant_reads_a_constructor_apart_by_attribute_at_its_instance() {
        let text = |third: &str| {
            module(&format!(
                "  sort SortP{{}} []\n  symbol Lble{{}}() : SortS{{}} [constructor{{}}()]\n  \
                 {C_UNIT_E}\n  {third}\n  \
                 axiom{{R}} \\implies{{SortS{{}}}} (\\and{{SortS{{}}}} (Lblc{{}}(X0:SortS{{}}, X1:SortS{{}}), Lblc{{}}(Y0:SortS{{}}, Y1:SortS{{}})), Lblc{{}}(\\and{{SortS{{}}}} (X0:SortS{{}}, Y0:SortS{{}}), \\and{{SortS{{}}}} (X1:SortS{{}}, Y1:SortS{{}}))) []"
            ))
        };
        let read = |text: &str, apart: bool| {
            let definition = parse_definition(text).unwrap();
            variant_no_model_by_attribute(&definition, "M", &|_, _| apart)
                .map(|found| found.to_string())
        };
        let instance = text("symbol Lblu{R}() : R [constructor{}()]");
        assert_eq!(
            read(&instance, true).as_deref(),
            Some(
                "an axiom whose sort parameters its pattern does not use states Lblc one way, \
                 beside the unit law of Lblc with Lble and the constructor Lblu{SortS{}} apart \
                 from Lble under every reading of kk:t396-ctor-attribute-alone"
            )
        );
        assert_eq!(read(&instance, false), None);
        assert_eq!(read(&text("symbol Lblu{R}() : R []"), true), None);
        assert_eq!(
            read(&text("symbol Lblx{}() : SortS{} [constructor{}()]"), true).as_deref(),
            Some(
                "an axiom whose sort parameters its pattern does not use states Lblc one way, \
                 beside the unit law of Lblc with Lble and the constructor Lblx apart from Lble \
                 under every reading of kk:t396-ctor-attribute-alone"
            )
        );
        // The law's meeting (c apart from e) reads constructors-for-sort: beside u it is unread,
        // unless the variant decides it; without u it stands.
        let definition = parse_definition(&instance).unwrap();
        fn unmet(definition: &Definition, apart: bool) -> Option<Vec<&str>> {
            unread_unit_laws(definition, "M", &|_, _| apart).map(|unread| {
                unread
                    .unmet
                    .iter()
                    .map(|law| law.symbol)
                    .collect::<Vec<_>>()
            })
        }
        assert_eq!(unmet(&definition, false), Some(vec!["Lblc"]));
        assert_eq!(unmet(&definition, true), None);
        let without = parse_definition(&text("")).unwrap();
        assert_eq!(unmet(&without, false), None);
    }

    #[test]
    fn a_constructor_unit_apart_from_a_constructor_has_no_model() {
        let text = module(&format!(
            "  symbol Lble{{}}() : SortS{{}} [constructor{{}}()]\n  {C_UNIT_E}"
        ));
        assert_eq!(
            no_model(&text).as_deref(),
            Some("the unit law of Lblc with Lble (kk:t100-ctor-unit) meets Lblc apart from Lble")
        );
        // Beside an overload axiom no apartness is read: a family's members are apart by no fact
        // at covered arguments (kk:t407-overload-uncovered).
        let overloaded = module(&format!(
            "  symbol Lble{{}}() : SortS{{}} [constructor{{}}()]\n  {C_UNIT_E}\n  \
             symbol Lblf{{}}(SortS{{}}) : SortS{{}} [constructor{{}}()]\n  \
             symbol Lblg{{}}(SortS{{}}) : SortS{{}} [constructor{{}}()]\n  \
             axiom{{R}} \\equals{{SortS{{}}, R}} (Lblf{{}}(X:SortS{{}}), Lblg{{}}(X:SortS{{}})) \
             [symbol-overload{{}}(Lblf{{}}(), Lblg{{}}())]"
        ));
        assert_eq!(no_model(&overloaded), None);
    }

    fn constructor_facts(text: &str) -> Option<bool> {
        let definition = parse_definition(text).unwrap();
        unit_law_no_model(&definition, "M").map(|found| found.constructor_facts)
    }

    /// A meeting rests on kk:t396's `constructors-for-sort` only where no meeting of the written
    /// facts alone is found: c106's (b), `c` one way by a written sentence and `x` apart from `e`,
    /// rests on none though `c` also carries `constructor{}()`; without the written sentence the
    /// one way is the attribute's, and the meeting rests on it, as c170's apart `c` and `e` do.
    #[test]
    fn a_meeting_rests_on_the_constructor_reading_only_where_the_written_facts_miss_it() {
        // c106's sentence: (4)(b)'s form with both inner pairs exchanged, no erratum.
        let written_one_way = "  axiom{} \\implies{SortS{}} (\\and{SortS{}} \
             (Lblc{}(X0:SortS{}, X1:SortS{}), Lblc{}(Y0:SortS{}, Y1:SortS{})), \
             Lblc{}(\\and{SortS{}} (Y0:SortS{}, X0:SortS{}), \\and{SortS{}} (Y1:SortS{}, X1:SortS{}))) []";
        let body = format!(
            "  symbol Lble{{}}() : SortS{{}} []\n  symbol Lblx{{}}() : SortS{{}} []\n  {C_UNIT_E}\n  \
             axiom{{}} \\not{{SortS{{}}}} (\\and{{SortS{{}}}} (Lblx{{}}(), Lble{{}}())) []"
        );
        let with_written = module(&format!("{body}\n{written_one_way}"));
        assert_eq!(
            no_model(&with_written).as_deref(),
            Some(
                "the unit law of Lblc with Lble (kk:t100-ctor-unit) meets Lblc one way and Lblx apart from Lble"
            )
        );
        assert_eq!(constructor_facts(&with_written), Some(false));
        assert_eq!(constructor_facts(&module(&body)), Some(true));
        let apart = module(&format!(
            "  symbol Lble{{}}() : SortS{{}} [constructor{{}}()]\n  {C_UNIT_E}"
        ));
        assert_eq!(constructor_facts(&apart), Some(true));
    }

    #[test]
    fn one_way_alone_beside_a_plain_unit_leaves_a_model() {
        // c171: one way makes e() all of S, which has a model where S is one element.
        let text = module(&format!("  symbol Lble{{}}() : SortS{{}} []\n  {C_UNIT_E}"));
        assert_eq!(no_model(&text), None);
    }

    #[test]
    fn two_apart_valued_symbols_beside_a_valued_one_way_unit_symbol_have_no_model() {
        // c125's (d), with r valued by kk:t400's test alone.
        let text = module(&format!(
            "  symbol Lble{{}}() : SortS{{}} []\n  symbol Lblx{{}}() : SortS{{}} []\n  \
             symbol Lblr{{}}() : SortS{{}} []\n  {C_UNIT_E}\n  \
             axiom{{}} \\not{{SortS{{}}}} (\\and{{SortS{{}}}} (Lblr{{}}(), Lblx{{}}())) []"
        ));
        assert_eq!(
            no_model(&text).as_deref(),
            Some(
                "the unit law of Lblc with Lble (kk:t100-ctor-unit) meets Lblc one way with a \
                 value, and Lblr apart from Lblx"
            )
        );
        // The same with c carrying anywhere{}() beside constructor{}() (c173): t400's test and
        // t396's default leave it, so neither one way nor a value is read.
        let anywhere = text.replace(
            "[constructor{}(), unit",
            "[anywhere{}(), constructor{}(), unit",
        );
        assert_eq!(no_model(&anywhere), None);
        // r's element and c's value at (x, r) are t400's alone: the ingredient is named.
        let definition = parse_definition(&text).unwrap();
        let found = unit_law_no_model(&definition, "M").unwrap();
        assert_eq!(found.ingredient(), Some(VALUE_COUNT_ENTRY));
    }

    /// The ingredient named beside t100 (KCore's ruling of 2026-12-04): t400 exactly where the
    /// meeting uses an element that only its existence gives, a symbol its reader's test selects
    /// with no written one-value sentence; not where the law or a written sentence gives every
    /// element the meeting uses.
    #[test]
    fn t400_is_named_exactly_where_the_meeting_uses_an_element_only_its_existence_gives() {
        let written_one_way = "  axiom{} \\implies{SortS{}} (\\and{SortS{}} \
             (Lblc{}(X0:SortS{}, X1:SortS{}), Lblc{}(Y0:SortS{}, Y1:SortS{})), \
             Lblc{}(\\and{SortS{}} (Y0:SortS{}, X0:SortS{}), \\and{SortS{}} (Y1:SortS{}, X1:SortS{}))) []";
        let x_apart_e = "  axiom{} \\not{SortS{}} (\\and{SortS{}} (Lblx{}(), Lble{}())) []";
        let x_one_value =
            "  axiom{R} \\exists{R} (V:SortS{}, \\equals{SortS{}, R} (V:SortS{}, Lblx{}())) []";
        let c_plain = "symbol Lblc{}(SortS{}, SortS{}) : SortS{} [unit{}(Lble{}())]";
        let found = |body: &str| {
            let definition = parse_definition(&module(body)).unwrap();
            let found = unit_law_no_model(&definition, "M").unwrap();
            (
                found.to_string(),
                found.rests_on_no_reading(),
                found.ingredient(),
            )
        };
        let symbols = format!(
            "  symbol Lble{{}}() : SortS{{}} []\n  symbol Lblx{{}}() : SortS{{}} []\n  {c_plain}"
        );
        let meets_b = "the unit law of Lblc with Lble (kk:t100-ctor-unit) meets Lblc one way and \
                       Lblx apart from Lble"
            .to_owned();
        // c106's (b) with x's one-value sentence written: every element is written or the law's.
        assert_eq!(
            found(&format!(
                "{symbols}\n{x_apart_e}\n{x_one_value}\n{written_one_way}"
            )),
            (meets_b.clone(), true, None)
        );
        // The same without it: x's element is t400's alone, under both its readings.
        assert_eq!(
            found(&format!("{symbols}\n{x_apart_e}\n{written_one_way}")),
            (meets_b, true, Some(VALUE_COUNT_ENTRY))
        );
        // (a) at e (c170's shape; written, c's apartness would be t100 (4)'s erratum (a), so it is
        // constructor{}()'s): e's element is the law's (every a is in c(a, e())), so no
        // ingredient though e has no written sentence and t400's test selects it.
        assert_eq!(
            found(&format!(
                "  symbol Lble{{}}() : SortS{{}} [constructor{{}}()]\n  {C_UNIT_E}"
            )),
            (
                "the unit law of Lblc with Lble (kk:t100-ctor-unit) meets Lblc apart from Lble"
                    .to_owned(),
                false,
                None
            )
        );
        // (a) at a symbol other than e: a written-valued x is taken over a t400-valued a that the
        // search order meets first, so no ingredient; without x's sentence, a's element is used.
        let constructors = format!(
            "  symbol Lbla{{}}() : SortS{{}} [constructor{{}}()]\n  symbol Lble{{}}() : SortS{{}} []\n  \
             symbol Lblx{{}}() : SortS{{}} [constructor{{}}()]\n  {C_UNIT_E}"
        );
        assert_eq!(
            found(&format!("{constructors}\n{x_one_value}")),
            (
                "the unit law of Lblc with Lble (kk:t100-ctor-unit) meets Lblc apart from Lblx"
                    .to_owned(),
                false,
                None
            )
        );
        assert_eq!(
            found(&constructors),
            (
                "the unit law of Lblc with Lble (kk:t100-ctor-unit) meets Lblc apart from Lbla"
                    .to_owned(),
                false,
                Some(VALUE_COUNT_ENTRY)
            )
        );
    }

    #[test]
    fn an_undeclared_or_ill_shaped_unit_states_no_law() {
        // c104: the unit names no declared symbol.
        let undeclared = module(
            "  symbol Lblx{}() : SortS{} [constructor{}()]\n  \
             symbol Lblc{}(SortS{}, SortS{}) : SortS{} [constructor{}(), unit{}(Lbly{}())]",
        );
        assert_eq!(no_model(&undeclared), None);
        // Two unit attributes: no form of the law.
        let twice = module(
            "  symbol Lble{}() : SortS{} [constructor{}()]\n  \
             symbol Lblc{}(SortS{}, SortS{}) : SortS{} [constructor{}(), unit{}(Lble{}()), unit{}(Lble{}())]",
        );
        assert_eq!(no_model(&twice), None);
        // A hooked declaration is the backend's collection.
        let hooked = module(
            "  symbol Lble{}() : SortS{} [constructor{}()]\n  \
             hooked-symbol Lblc{}(SortS{}, SortS{}) : SortS{} [constructor{}(), unit{}(Lble{}())]",
        );
        assert_eq!(no_model(&hooked), None);
    }

    /// Meeting (c) with `e` one element by kk:t400's `one-value` alone: `c` one way by a written
    /// sentence and with no value (`anywhere{}()` leaves it out of t400's test), `e` unmarked,
    /// `x` and `r` apart. Under `at-least-one` `e()` may be all of a two-element `S`, so the no
    /// model rests on `one-value`.
    #[test]
    fn one_way_beside_a_unit_one_element_by_t400_alone_rests_on_one_value() {
        let one_way = "  axiom{} \\implies{SortS{}} (\\and{SortS{}} \
             (Lblc{}(X0:SortS{}, X1:SortS{}), Lblc{}(Y0:SortS{}, Y1:SortS{})), \
             Lblc{}(\\and{SortS{}} (Y0:SortS{}, X0:SortS{}), \\and{SortS{}} (Y1:SortS{}, X1:SortS{}))) []";
        let text = module(&format!(
            "  symbol Lble{{}}() : SortS{{}} []\n  symbol Lblx{{}}() : SortS{{}} []\n  \
             symbol Lblr{{}}() : SortS{{}} []\n  \
             symbol Lblc{{}}(SortS{{}}, SortS{{}}) : SortS{{}} [anywhere{{}}(), unit{{}}(Lble{{}}())]\n  \
             axiom{{}} \\not{{SortS{{}}}} (\\and{{SortS{{}}}} (Lblr{{}}(), Lblx{{}}())) []\n{one_way}"
        ));
        let definition = parse_definition(&text).unwrap();
        let found = unit_law_no_model(&definition, "M").unwrap();
        assert_eq!(
            found.to_string(),
            "the unit law of Lblc with Lble (kk:t100-ctor-unit) meets Lblc one way, Lble one \
             element, and Lblr apart from Lblx"
        );
        assert!(found.one_value_reading && !found.constructor_facts);
    }

    fn fragment(text: &str) -> Result<UnitFragment, String> {
        let definition = parse_definition(text).unwrap();
        unit_law_fragment(&definition, "M")
            .map(|found| found.fragment)
            .map_err(|outside| outside.to_string())
    }

    /// c97's shape: the law beside one-value facts, an apart fact of `e` and `x`, a no-junk
    /// sentence naming every symbol and a rewrite axiom: the ground terms modulo the law are a
    /// model. `c` one way by `constructor{}()` leaves that fragment; with no rewrite axiom and no
    /// apart pair at `S` (c171) a one-element `S` is a model; beside `x` apart from `e` and a
    /// rewrite axiom, neither.
    #[test]
    fn the_fragments_read_the_free_and_the_one_element_models() {
        let declarations = "  symbol Lble{}() : SortS{} []\n  symbol Lblx{}() : SortS{} []\n  \
             symbol Lblc{}(SortS{}, SortS{}) : SortS{} [unit{}(Lble{}())]\n";
        let facts = "  axiom{R} \\exists{R} (V:SortS{}, \\equals{SortS{}, R} (V:SortS{}, Lblc{}(K0:SortS{}, K1:SortS{}))) []\n  \
             axiom{} \\not{SortS{}} (\\and{SortS{}} (Lble{}(), Lblx{}())) []\n  \
             axiom{} \\or{SortS{}} (Lble{}(), \\exists{SortS{}} (X0:SortS{}, \\exists{SortS{}} (X1:SortS{}, \
             Lblc{}(X0:SortS{}, X1:SortS{}))), Lblx{}(), \\bottom{SortS{}}()) []\n  \
             axiom{} \\rewrites{SortS{}} (Lblx{}(), Lble{}()) []";
        assert_eq!(
            fragment(&module(&format!("{declarations}{facts}"))),
            Ok(UnitFragment::FreeModuloUnitLaws)
        );
        let one_way = declarations.replace("[unit", "[constructor{}(), unit");
        assert!(fragment(&module(&format!("{one_way}{facts}"))).is_err());
        assert_eq!(
            fragment(&module(&format!(
                "  symbol Lble{{}}() : SortS{{}} []\n  {C_UNIT_E}"
            ))),
            Ok(UnitFragment::OneElementUnitSort)
        );
        // A no-junk sentence that leaves a symbol out is not read.
        let partial = facts.replace("Lblx{}(), \\bottom", "\\bottom");
        assert!(
            fragment(&module(&format!("{declarations}{partial}")))
                .unwrap_err()
                .contains("does not name Lblx")
        );
    }

    #[test]
    fn a_unit_declared_nowhere_is_outside_by_its_own_cause() {
        let text = module(
            "  symbol Lblx{}() : SortS{} []\n  \
             symbol Lblc{}(SortS{}, SortS{}) : SortS{} [unit{}(Lbly{}())]",
        );
        let definition = parse_definition(&text).unwrap();
        assert_eq!(
            unit_law_fragment(&definition, "M"),
            Err(Outside::UndeclaredUnit {
                symbol: "Lblc".to_owned(),
                unit: "Lbly".to_owned()
            })
        );
    }

    #[test]
    fn a_law_outside_the_requested_module_is_not_read() {
        let text = "[]\nmodule M\n  sort SortS{} []\nendmodule []\nmodule N\n  sort SortT{} []\n  \
             symbol Lble{}() : SortT{} [constructor{}()]\n  \
             symbol Lblc{}(SortT{}, SortT{}) : SortT{} [constructor{}(), unit{}(Lble{}())]\nendmodule []\n";
        assert_eq!(no_model(text), None);
    }

    /// A list sort hooked `LIST.List` whose concatenation, hooked, carries `unit{}(dotLI())`,
    /// beside `extra`.
    fn hooked_list(extra: &str) -> String {
        format!(
            "[]\nmodule M\n  hooked-sort SortInt{{}} [hook{{}}(\"INT.Int\")]\n  \
             hooked-sort SortLI{{}} [hook{{}}(\"LIST.List\"), unit{{}}(dotLI{{}}()), element{{}}(liItem{{}}()), concat{{}}(liConcat{{}}())]\n  \
             hooked-symbol dotLI{{}}() : SortLI{{}} [function{{}}(), total{{}}(), hook{{}}(\"LIST.unit\")]\n  \
             hooked-symbol liItem{{}}(SortInt{{}}) : SortLI{{}} [function{{}}(), total{{}}(), hook{{}}(\"LIST.element\")]\n  \
             hooked-symbol liConcat{{}}(SortLI{{}}, SortLI{{}}) : SortLI{{}} [function{{}}(), total{{}}(), hook{{}}(\"LIST.concat\"), unit{{}}(dotLI{{}}())]\n  \
             {extra}\nendmodule []\n"
        )
    }

    fn hooked_unread(text: &str) -> Vec<(String, Option<Silence>)> {
        let definition = parse_definition(text).unwrap();
        hooked_unit_laws_unread(&definition, "M")
            .into_iter()
            .map(|found| (found.law.symbol.to_owned(), found.silence))
            .collect()
    }

    /// At a hooked unit law (kk:t100-ctor-unit (2), hooked included by KCore's Q-T3): the
    /// parametric variants of (4)(a) and (4)(b) stand at the silence and are found; a written
    /// one way of the concatenation and a written apartness of the unit are found as facts read
    /// without the law. Not found: (4)(a)'s exact erratum form, out of the theory by (4); a
    /// one-value fact at the concatenation; kompile's unit and assoc laws; a rewrite axiom whose
    /// sides apply the concatenation; and the text with no sentence beside the declarations.
    #[test]
    fn a_hooked_unit_law_beside_a_sentence_read_without_it_is_found() {
        let found_at_silence = [(
            "liConcat".to_owned(),
            Some(Silence::UNIT_NO_CONFUSION_UNDER_SORT_PARAMETERS),
        )];
        let found_as_fact = [("liConcat".to_owned(), None)];
        for (extra, expected) in [
            (
                r"axiom{R} \not{SortLI{}} (\and{SortLI{}} (liConcat{}(X0:SortLI{}, X1:SortLI{}), dotLI{}())) []",
                found_at_silence.as_slice(),
            ),
            (
                r"axiom{R} \implies{SortLI{}} (\and{SortLI{}} (liConcat{}(X0:SortLI{}, X1:SortLI{}), liConcat{}(Y0:SortLI{}, Y1:SortLI{})), liConcat{}(\and{SortLI{}} (X0:SortLI{}, Y0:SortLI{}), \and{SortLI{}} (X1:SortLI{}, Y1:SortLI{}))) []",
                found_at_silence.as_slice(),
            ),
            (
                r"axiom{} \implies{SortLI{}} (\and{SortLI{}} (liConcat{}(X0:SortLI{}, X1:SortLI{}), liConcat{}(Y0:SortLI{}, Y1:SortLI{})), liConcat{}(\and{SortLI{}} (X0:SortLI{}, Y0:SortLI{}), \and{SortLI{}} (Y1:SortLI{}, X1:SortLI{}))) []",
                found_as_fact.as_slice(),
            ),
            (
                r"axiom{} \not{SortLI{}} (\and{SortLI{}} (dotLI{}(), liItem{}(Y:SortInt{}))) []",
                found_as_fact.as_slice(),
            ),
            (
                r"axiom{} \not{SortLI{}} (\and{SortLI{}} (liConcat{}(X0:SortLI{}, X1:SortLI{}), dotLI{}())) []",
                [].as_slice(),
            ),
            (
                r"axiom{R} \exists{R} (Val:SortLI{}, \equals{SortLI{}, R} (Val:SortLI{}, liConcat{}(K0:SortLI{}, K1:SortLI{}))) [functional{}()]",
                [].as_slice(),
            ),
            (
                r"axiom{R}\equals{SortLI{}, R} (liConcat{}(K:SortLI{},dotLI{}()),K:SortLI{}) [unit{}()]",
                [].as_slice(),
            ),
            (
                r"axiom{R} \equals{SortLI{}, R} (liConcat{}(liConcat{}(K1:SortLI{},K2:SortLI{}),K3:SortLI{}),liConcat{}(K1:SortLI{},liConcat{}(K2:SortLI{},K3:SortLI{}))) [assoc{}()]",
                [].as_slice(),
            ),
            (
                r"axiom{} \rewrites{SortLI{}} (liConcat{}(liItem{}(K:SortInt{}), M:SortLI{}), liConcat{}(M:SortLI{}, dotLI{}())) []",
                [].as_slice(),
            ),
            ("", [].as_slice()),
        ] {
            assert_eq!(hooked_unread(&hooked_list(extra)), expected, "{extra}");
        }
        // The exact erratum form is the erratum at the hooked symbol too.
        let erratum = hooked_list(
            r"axiom{} \not{SortLI{}} (\and{SortLI{}} (liConcat{}(X0:SortLI{}, X1:SortLI{}), dotLI{}())) []",
        );
        let definition = parse_definition(&erratum).unwrap();
        let index = Declarations::indexed(&definition);
        assert!(
            definition.modules[0]
                .sentences
                .iter()
                .any(|sentence| matching_in(&index, sentence).is_some())
        );
    }
}
