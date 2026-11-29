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
//!   `at-least-one` share the lower bound), so it rests on no reading.
//!
//! `total{}()`, `injective{}()` and `functional{}()` are not read, and neither is t400's
//! at-most-one value, which is a reading's alone: the check is weaker for it, never stronger.
//!
//! The check is taken twice ([`unit_law_no_model`]): first on the written facts and existence
//! alone, then with `constructor{}()`'s facts beside them. Each meeting asks only that some facts
//! hold, so a meeting the first pass misses rests on a fact of `constructor{}()`, and one it finds
//! rests on none, whatever the second would find.

use std::collections::{BTreeMap, BTreeSet};

use super::ast::{Attributes, Definition, Module, Pattern, Sentence, Sort};
use super::query::attribute;
use super::stated_facts::{StatedFacts, stated_facts};

/// The entry that rules the unit law, the id of a no model it gives.
pub const UNIT_LAW_ENTRY: &str = "kk:t100-ctor-unit";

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
    /// (c) `c` one way, `e` one element (a written sentence), and `first` and `second` apart,
    /// each with a value: `S` is `e()` (as in (b)), one element, which both denote.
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
}

impl std::fmt::Display for UnitNoModel<'_> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let UnitLaw { symbol, unit, .. } = self.law;
        write!(
            formatter,
            "the unit law of {symbol} with {unit} ({UNIT_LAW_ENTRY}) meets "
        )?;
        match self.case {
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
fn closure<'a>(definition: &'a Definition, module: &str) -> Vec<&'a Module> {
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
/// hooked: a hooked collection's unit is the backend's) as `c : S, S -> S`, without sort
/// parameters, with exactly one `unit{}(..)`, whose argument is `e()`, `e` applied with no sort
/// arguments and declared once without sort parameters at no argument and result sort `S`. At a
/// declaration of another shape K's text states no form of the law (kk:t100-ctor-unit
/// [ruling.kore] (2)), and none is read.
#[must_use]
pub fn unit_laws<'a>(definition: &'a Definition, module: &str) -> Vec<UnitLaw<'a>> {
    let declarations = declared(&closure(definition, module));
    unit_laws_of(&declarations)
}

fn unit_laws_of<'a>(declarations: &BTreeMap<&'a str, Declared<'a>>) -> Vec<UnitLaw<'a>> {
    declarations
        .iter()
        .filter_map(|(&symbol, declaration)| {
            let sort = declaration.result_sort;
            if declaration.hooked
                || declaration.argument_sorts != [sort.clone(), sort.clone()].as_slice()
            {
                return None;
            }
            let mut units = declaration.attributes.0.iter().filter(
                |attribute| matches!(attribute, Pattern::Application { symbol, .. } if symbol.name == "unit"),
            );
            let (Some(Pattern::Application { arguments, .. }), None) = (units.next(), units.next())
            else {
                return None;
            };
            let [Pattern::Application { symbol: e, arguments: unit_arguments }] =
                arguments.as_slice()
            else {
                return None;
            };
            let unit = declarations.get(e.name.as_str())?;
            (e.sort_parameters.is_empty()
                && unit_arguments.is_empty()
                && unit.argument_sorts.is_empty()
                && unit.result_sort == sort)
                .then_some(UnitLaw {
                    symbol,
                    unit: e.name.as_str(),
                    sort,
                })
        })
        .collect()
}

/// The facts the check reads (the module's header): the written ones, t400's existence, and,
/// where `constructor_facts` holds, t396's `constructors-for-sort`.
struct Facts<'d, 'a> {
    written: &'d StatedFacts,
    declarations: &'d BTreeMap<&'a str, Declared<'a>>,
    constructor_facts: bool,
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

    /// A value at every argument: a written one-value sentence, or kk:t400's reader's test.
    fn valued(&self, symbol: &str) -> bool {
        self.written.one_value(symbol) || self.declarations.get(symbol).is_some_and(|declaration| {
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
    let modules = closure(definition, module);
    let declarations = declared(&modules);
    let laws = unit_laws_of(&declarations);
    if laws.is_empty() || holds_overload(&modules) {
        return None;
    }
    let written = stated_facts(definition, module);
    [false, true].into_iter().find_map(|constructor_facts| {
        let facts = Facts {
            written: &written,
            declarations: &declarations,
            constructor_facts,
        };
        laws.iter().find_map(|law| {
            meeting(law, &facts, &declarations).map(|case| UnitNoModel {
                law: law.clone(),
                case,
                constructor_facts,
            })
        })
    })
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
    } else if facts.written.one_value(e)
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

    #[test]
    fn a_law_outside_the_requested_module_is_not_read() {
        let text = "[]\nmodule M\n  sort SortS{} []\nendmodule []\nmodule N\n  sort SortT{} []\n  \
             symbol Lble{}() : SortT{} [constructor{}()]\n  \
             symbol Lblc{}(SortT{}, SortT{}) : SortT{} [constructor{}(), unit{}(Lble{}())]\nendmodule []\n";
        assert_eq!(no_model(text), None);
    }
}
