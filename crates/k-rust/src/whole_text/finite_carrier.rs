//! Constants written one element each at a sort hooked `BOOL.Bool`, written apart from one
//! another ([`UndecidedForm::FiniteCarrierApart`]): whether the two elements of the sort can be
//! shared among them.
//!
//! The carrier. A sort declared with `hook{}("BOOL.Bool")`, with no sort parameter, is the two
//! values true and false, distinct, each its literal's, and no other (kk:t405-hook-attribute D,
//! settled; [ruling.kore] (3), which keys the sentences on the attribute whichever keyword
//! declares the sort, and names `\dv{S}("true")` and `\dv{S}("false")` alone as literals).
//!
//! The written facts read. A vertex is a symbol of no argument and no sort parameter at such a
//! sort, not hooked, whose one-value sentence `\exists Val. \equals(Val, c())` is written
//! ([`super::written_existence`]): in every model it is exactly one element. The two literals are
//! vertices too, each its own value. Between vertices of one sort:
//! - `\not(\and(x, y))` states that `x` and `y` share no element: one element each, they differ
//!   (an edge);
//! - `\equals(x, y)`, under any `\forall` prefix, and an unranked equation axiom
//!   `\implies(P, \equals(c(), y))` whose premise `P` is `\top` (or a conjunction of `\top`s),
//!   its right side alone or as `\and(y, \top)`, state that they are one element (a merge). An
//!   equation of `c` is read only where no equation of `c` carries `priority`, `owise`,
//!   `concrete` or `symbolic`: then every one of them holds at the one argument there is.
//!
//! The decision. Each model gives each vertex one of the two values, merged vertices one, the two
//! literals theirs, and vertices of an edge different ones: a 2-colouring of the graph whose
//! nodes are the merged classes, with the literals' classes coloured apart. One exists exactly
//! where the graph has no cycle of odd length (a breadth-first search finds one where it exists):
//! around an odd cycle the value changes at every step, an odd number of times, and so the cycle
//! would end on the value it did not start on. So where the classes close an odd cycle the text
//! has no model, by t405 D's carrier (exactly two elements) and written sentences alone, under
//! every reading: the answer is `nomodel` naming kk:t405-hook-attribute, in both modes.
//!
//! A class written apart from itself. Two vertices merged and written apart, or a vertex written
//! apart from itself, leave the text no model at any sort, by written sentences alone and not
//! the carrier's size: kk:t836-written-facts-no-denotation (f), decided by
//! [`written_class_apart_sentences`], which reads the same shapes among every constant of any
//! sort (KCore, 2026-12-04, lane FINCARRIER-2). So do two literals of different values made one
//! set, true and false merged among them: kk:t405-hook-attribute D states each literal one value
//! and the two apart, so t405 and t836 (f) decide it (KCore, 2026-12-04, lane FINCARRIER-3). The
//! colouring leaves every such component to that form.
//!
//! What refuses. A 2-colourable component one of whose constants heads a sentence of these shapes
//! that is not read (an equation axiom with a premise or a rank, an apartness from or an equality
//! with a pattern that is no vertex): the colouring found need not meet it, and krust does not
//! establish that a model exists (k-rust-a8's ruling, lane FINCARRIER: a sound fallback, not a
//! complete solver), with the ticket `KK-KRUST-L3-FINITE-APART` (kore.k's
//! KK-NOMODEL-FINITE-APART, krs/semantics/kore/native/TICKETS.toml). A 2-colourable component
//! with nothing unread is a model of the sentences read, and the run stands.
//!
//! Two literals made one set whose apartness is unruled. A class (at any sort) holding two
//! literals whose identity K's text does not state in every reading refuses with the same ticket
//! ([`merged_literal_sentences`], KCore, 2026-12-04, lane FINCARRIER-4): a run treats the two
//! either as one element or as two, and either may be false. These are two NaN literals, a NaN
//! against another format's value, an above-range Float, MInt literals and the `\dv`s of a sort
//! with no builtin hook ([`BackendDefinition::literal_pair`] `Unstated` or `None`).
//!
//! Narrowed to what is written. `\not(\equals(x, y))` is not read as apartness (no form of this
//! module reads it). Other finite carriers are not read: MINT.MInt's carrier is settled at a width
//! (kk:t810-mint-carrier), but the width rests on kk:t800-mint-kore-width's reading, which a
//! whole-text form does not record.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use k_rust_kore::kore::ast::{Attributes, Module, Pattern, Sentence, Sort};
use k_rust_kore::kore::errata;
use k_rust_kore::kore::printer::Printer;
use k_rust_kore::kore::query::attribute_string;

use k_rust_backend::definition::{BackendDefinition, LiteralPair};
use k_rust_backend::open_point::{OpenPoint, ParameterReading};
use k_rust_backend::term::Sort as BackendSort;
use k_rust_kore::kore::ast::KoreString;

use super::{
    FalseSentence, Found, TOTAL_FUNCTION_ENTRY, UndecidedForm, UndecidedSentence,
    VALUE_COUNT_ENTRY, WRITTEN_FACTS_ENTRY, has_attribute, written_existence,
};

/// The sort hooks a literal of which gives its class an element in [`class_verdicts`]: domains
/// kk:t405-hook-attribute D states (its values, each its literals', different values different
/// elements), each literal of which names one value. A Float literal is not among them (an
/// above-range one names no value under `rest`).
const ELEMENT_DOMAINS: [&str; 3] = ["INT.Int", "STRING.String", "BYTES.Bytes"];

/// kk:t397-functional-attribute-alone's default `functional-axiom` of
/// `functional-attribute-meaning`: `functional{}()` states its symbol's one-value sentence.
const FUNCTIONAL_AXIOM: ParameterReading =
    ParameterReading::at(OpenPoint::FUNCTIONAL_ATTRIBUTE_MEANING, "functional-axiom");

/// kk:t290-float-literal-neg-zero's default `written-sign` of `float-zero-literal-sign`: a zero
/// token names the zero of its written sign, so `0.0` and `-0.0` are two elements.
const WRITTEN_SIGN: ParameterReading =
    ParameterReading::at(OpenPoint::FLOAT_ZERO_LITERAL_SIGN, "written-sign");

/// The entry whose carrier the written sentences meet: a sort hooked `BOOL.Bool` is exactly true
/// and false (its D, settled, form no-model).
const BOOL_CARRIER_ENTRY: &str = "kk:t405-hook-attribute";

/// The sort hook whose carrier is read.
const BOOL_DOMAIN: &str = "BOOL.Bool";

/// The literals of a sort hooked [`BOOL_DOMAIN`], each its own value, distinct.
const BOOL_VALUES: [&str; 2] = ["true", "false"];

/// The attributes that narrow where an equation axiom holds (kk:t12-eq-priority-owise), or mark
/// one this module does not read.
const RANKING_KEYS: [&str; 4] = ["priority", "owise", "concrete", "symbolic"];

/// A vertex of a sort's graph: a literal of a sort hooked [`BOOL_DOMAIN`], by its index in
/// [`BOOL_VALUES`], a constant, or a `\dv` of any other sort, by its text.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Node<'a> {
    Value(usize),
    Constant(&'a str),
    Literal(&'a KoreString),
}

impl Node<'_> {
    fn name(self, sort: &Sort) -> String {
        match self {
            Self::Value(index) => format!("\\dv{{{sort}}}(\"{}\")", BOOL_VALUES[index]),
            Self::Constant(name) => name.to_owned(),
            Self::Literal(value) => Printer::compact().print_pattern(&Pattern::DomainValue {
                sort: sort.clone(),
                value: value.clone(),
            }),
        }
    }

    /// Whether the node is a literal.
    fn is_literal(self) -> bool {
        matches!(self, Self::Value(_) | Self::Literal(_))
    }
}

/// An axiom of the theory with its attributes and its module's name.
type Axiom<'a> = (&'a Pattern, &'a Attributes, &'a str);

/// The written sentences read at one sort: edges, merges, and the constants that head a sentence
/// of the read shapes not read, each with the sentence's index among the theory's axioms.
#[derive(Default)]
struct SortGraph<'a> {
    apart: Vec<(Node<'a>, Node<'a>, usize)>,
    equal: Vec<(Node<'a>, Node<'a>, usize)>,
    unread: Vec<(Node<'a>, usize)>,
}

/// The sorts hooked [`BOOL_DOMAIN`], whether a `\dv` of any other sort is a vertex, and the
/// vertices' constants, by name, each with its sort.
struct Vertices<'a> {
    sorts: BTreeSet<&'a str>,
    literals: bool,
    constants: BTreeMap<&'a str, &'a Sort>,
}

impl<'a> Vertices<'a> {
    /// The sort and node `pattern` is, where it is a vertex.
    fn node(&self, pattern: &'a Pattern) -> Option<(&'a Sort, Node<'a>)> {
        match pattern {
            Pattern::Application { symbol, arguments }
                if arguments.is_empty() && symbol.sort_parameters.is_empty() =>
            {
                self.constants
                    .get(symbol.name.as_str())
                    .map(|sort| (*sort, Node::Constant(symbol.name.as_str())))
            }
            Pattern::DomainValue { sort, value } => match sort {
                Sort::Application { name, arguments }
                    if arguments.is_empty() && self.sorts.contains(name.as_str()) =>
                {
                    BOOL_VALUES
                        .iter()
                        .position(|literal| literal.as_bytes() == value.as_bytes())
                        .map(|index| (sort, Node::Value(index)))
                }
                Sort::Application { .. } if self.literals => Some((sort, Node::Literal(value))),
                _ => None,
            },
            _ => None,
        }
    }

    /// The sort and node of the constant `pattern` applies, where it is a vertex constant.
    fn constant(&self, pattern: &'a Pattern) -> Option<(&'a Sort, Node<'a>)> {
        self.node(pattern)
            .filter(|(_, node)| matches!(node, Node::Constant(_)))
    }
}

/// The sentences of the theory of `modules` that meet a sort hooked `BOOL.Bool` with written
/// one-element constants written apart (module documentation): decided false where the graph
/// closes an odd cycle, found undecided where krust does not establish a colouring meets them.
pub(super) fn finite_carrier_sentences(
    errata_declarations: &errata::Declarations<'_>,
    modules: &[&Module],
) -> Vec<Found> {
    let sorts = bool_sorts(modules);
    if sorts.is_empty() {
        return Vec::new();
    }
    let axioms = theory(errata_declarations, modules);
    let constants: BTreeMap<&str, &Sort> = modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::SymbolDeclaration {
                hooked,
                symbol,
                argument_sorts,
                result_sort: result_sort @ Sort::Application { name, arguments },
                attributes,
            } if !*hooked
                && !has_attribute(attributes, "hook")
                && argument_sorts.is_empty()
                && symbol.sort_parameters.is_empty()
                && arguments.is_empty()
                && sorts.contains(name.as_str())
                && axioms
                    .iter()
                    .any(|(axiom, _, _)| written_existence(axiom, &symbol.name)) =>
            {
                Some((symbol.name.as_str(), result_sort))
            }
            _ => None,
        })
        .collect();
    if constants.is_empty() {
        return Vec::new();
    }
    let vertices = Vertices {
        sorts,
        literals: false,
        constants,
    };
    let graphs = read_graphs(&vertices, &axioms);
    let mut found = Vec::new();
    for (sort, graph) in &graphs {
        found.extend(decide(sort, graph, &axioms));
    }
    found
}

/// How a sentence names `sort`: by its name where it has no argument, else as KORE writes it.
fn sort_text(sort: &Sort) -> String {
    match sort {
        Sort::Application { name, arguments } if arguments.is_empty() => name.clone(),
        sort => sort.to_string(),
    }
}

/// The axioms of the theory of `modules`: each written axiom no erratum's ruling leaves out,
/// carrying no `simplification` (which marks a claim rather than an axiom).
fn theory<'a>(
    errata_declarations: &errata::Declarations<'_>,
    modules: &[&'a Module],
) -> Vec<Axiom<'a>> {
    modules
        .iter()
        .flat_map(|module| {
            module
                .sentences
                .iter()
                .filter_map(|sentence| match sentence {
                    Sentence::Axiom {
                        pattern,
                        attributes,
                        ..
                    } if !has_attribute(attributes, "simplification")
                        && errata::matching_in(errata_declarations, sentence).is_none() =>
                    {
                        Some((pattern.as_ref(), attributes, module.name.as_str()))
                    }
                    _ => None,
                })
        })
        .collect()
}

/// The sorts of `modules` declared with no sort parameter and hooked [`BOOL_DOMAIN`].
fn bool_sorts<'a>(modules: &[&'a Module]) -> BTreeSet<&'a str> {
    sorts_hooked(modules, &[BOOL_DOMAIN])
}

/// The sorts of `modules` declared with no sort parameter and hooked with one of `domains`.
fn sorts_hooked<'a>(modules: &[&'a Module], domains: &[&str]) -> BTreeSet<&'a str> {
    modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::SortDeclaration {
                name,
                parameters,
                attributes,
                ..
            } if parameters.is_empty()
                && attribute_string(attributes, "hook")
                    .is_some_and(|hook| domains.contains(&hook)) =>
            {
                Some(name.as_str())
            }
            _ => None,
        })
        .collect()
}

/// What gives a class of constants an element ([`class_verdicts`]).
struct ClassElement {
    /// The member whose element it is.
    member: String,
    /// The entry beside kk:t836-written-facts-no-denotation that states it, if any (ruling a8
    /// NOMODELSET (ii)).
    ingredient: Option<&'static str>,
    /// The phrase naming it in a witness.
    stated: &'static str,
    /// The reading it rests on, if any.
    resting: Option<ParameterReading>,
}

/// A class's no model ([`class_verdicts`]): the sentence decided false, and the reading the
/// decision rests on, `None` where it rests on none.
type ClassVerdict = (FalseSentence, Option<ParameterReading>);

/// The classes' verdicts and unruled merged-literal findings, computed once so
/// `read_sentences_with_cancel` does not run [`class_verdicts`] twice.
pub(super) fn read_classes(
    errata_declarations: &errata::Declarations<'_>,
    loaded: &BackendDefinition,
    modules: &[&Module],
) -> (Vec<Found>, Vec<FalseSentence>) {
    let ClassReading { verdicts, unruled } = class_verdicts(errata_declarations, loaded, modules);
    let merged_literals = unruled.into_iter().map(|sentence| (sentence, None)).collect();
    let written_apart = verdicts
        .into_iter()
        .filter_map(|(sentence, resting)| resting.is_none().then_some(sentence))
        .collect();
    (merged_literals, written_apart)
}

/// The no models of [`class_verdicts`] that rest on no reading: each holds under every reading,
/// so the text has none ([`super::read_sentences`]).
#[cfg(test)]
#[allow(dead_code)]
pub(super) fn written_class_apart_sentences(
    errata_declarations: &errata::Declarations<'_>,
    loaded: &BackendDefinition,
    modules: &[&Module],
) -> Vec<FalseSentence> {
    class_verdicts(errata_declarations, loaded, modules)
        .verdicts
        .into_iter()
        .filter_map(|(sentence, resting)| resting.is_none().then_some(sentence))
        .collect()
}

/// The first no model of [`class_verdicts`] that rests on a reading, with that reading, where
/// none of them rests on no reading (one that does answers under every reading,
/// [`written_class_apart_sentences`]): a run that takes the reading answers it, and a strict run
/// stops at its point (`direct_answer::run_record`).
pub(super) fn written_class_apart_resting(
    errata_declarations: &errata::Declarations<'_>,
    loaded: &BackendDefinition,
    modules: &[&Module],
) -> Option<(FalseSentence, ParameterReading)> {
    let verdicts = class_verdicts(errata_declarations, loaded, modules).verdicts;
    if verdicts.iter().any(|(_, resting)| resting.is_none()) {
        return None;
    }
    verdicts
        .into_iter()
        .find_map(|(sentence, resting)| resting.map(|reading| (sentence, reading)))
}

/// The classes of constants written equal and written apart that leave the text no model, at
/// any sort, each decided false by kk:t836-written-facts-no-denotation (f)
/// ([`UndecidedForm::WrittenEqualityApart`]).
///
/// The constants are the symbols declared with no argument and no sort parameter, at any sort,
/// and the `\dv`s of every sort (at a sort hooked `BOOL.Bool` its two literals). The written
/// sentences read are those of the Bool graph's shapes ([`read_graphs`]): `\not(\and(x, y))` (an
/// apartness) and `\equals(x, y)` under any `\forall` prefix, or an unranked equation axiom of
/// `x` whose premise is `\top` (a merge), between constants of one sort. A class is a set of
/// constants joined by merges.
///
/// Where a written apartness has both sides `x` and `y` in one class (`x` and `y` may be one
/// constant), and some member of the class has an element, the text has no model. The merges hold
/// at every valuation (the constants have no argument, so an equation axiom with a premise of
/// `\top`s and no rank among its symbol's equations holds as a bare equality, kk:t12-eq-priority-
/// owise [ruling.kore]), so the class's members denote one set (introduction-to-matching-logic.tex
/// :880-885). The apartness states that `x`'s set and `y`'s share no element (tex:732-736): that
/// one set shares none with itself, and is empty. The member's element is in it: no model. That
/// is t836's (f), two applications made one set and apart, with every sentence written.
///
/// The member's element, in this order:
/// - a written one-value sentence of a member constant ([`written_existence`]), its at-least part
///   (tex:960-964): t836 alone;
/// - a literal `\dv{S}("true")` or `\dv{S}("false")` at a sort hooked `BOOL.Bool`, or a literal
///   of a sort with no argument hooked with one of [`ELEMENT_DOMAINS`], one value by
///   kk:t405-hook-attribute D (settled): t405 named beside t836, an ingredient no clause of t836
///   admits;
/// - a member constant declared `function{}()` beside `total{}()`, which states its one value at
///   every argument (kk:t465-total-with-function, settled): t465 named beside t836 (KCore,
///   2026-12-04, lane FINCARRIER-3);
/// - a member constant kk:t400-ctor-functional's reader's test selects, each of whose readings
///   states an element (its [ruling.kore] (4), as [`super::element_by`] reads it): t400 named
///   beside t836;
/// - a member constant declared `functional{}()` whose one value nothing above states: it rests
///   on kk:t397-functional-attribute-alone's `functional-axiom` (unsettled), so the no model is
///   t836's under that reading, recorded where a run takes it and a strict run's stop
///   ([`written_class_apart_resting`]).
///
/// Where nothing states an element the members may all denote the empty set, which meets both
/// the merges and the apartness.
///
/// Two literals made one set. Where a class holds two literals that kk:t405-hook-attribute D
/// gives different values (at a sort hooked `INT.Int`, `STRING.String`, `BYTES.Bytes`,
/// `BOOL.Bool` or `FLOAT.Float`, read by [`BackendDefinition::literal_pair`]), no written
/// apartness is needed: D states each literal one element and the two different, and the merges
/// make their sets one, so the text has no model, by t836 (f) with t405 named beside it, under
/// every reading. Two zero tokens of one Float format are two elements only under `written-sign`
/// of float-zero-literal-sign (kk:t290-float-literal-neg-zero): that no model rests on it.
///
/// Two literals whose apartness is unruled. A class with no pair of the paragraph above that
/// holds two literals whose identity K's text does not state in every reading
/// ([`BackendDefinition::literal_pair`] `Unstated` or `None`: two NaN literals, a NaN against
/// another format's value, an above-range Float, MInt literals, the `\dv`s of a sort with no
/// builtin hook) is refused ([`ClassReading::unruled`], KCore, 2026-12-04, lane FINCARRIER-4):
/// a run treats the two as one element or as two, and either may be false. A NaN literal against
/// a number of its own format is two elements, a pair of the paragraph above. A written apartness
/// inside such a class with an element still decides it (that no model does not read the pair),
/// and so outranks the refusal.
///
/// Narrowed to what is read: an apartness written as `\not(\equals(x, y))` is not read, nor a
/// Float, MInt or hookless literal as a class's element.
fn class_verdicts(
    errata_declarations: &errata::Declarations<'_>,
    loaded: &BackendDefinition,
    modules: &[&Module],
) -> ClassReading {
    let mut declared: BTreeMap<&str, &Attributes> = BTreeMap::new();
    let constants: BTreeMap<&str, &Sort> = modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::SymbolDeclaration {
                symbol,
                argument_sorts,
                result_sort: result_sort @ Sort::Application { .. },
                attributes,
                ..
            } if argument_sorts.is_empty() && symbol.sort_parameters.is_empty() => {
                declared.insert(symbol.name.as_str(), attributes);
                Some((symbol.name.as_str(), result_sort))
            }
            _ => None,
        })
        .collect();
    let axioms = theory(errata_declarations, modules);
    let existence_heads: BTreeSet<&str> = axioms
        .iter()
        .filter_map(|(axiom, _, _)| super::existence_head(axiom))
        .filter(|head| head.sort_parameters.is_empty())
        .map(|head| head.name.as_str())
        .collect();
    let element_sorts = sorts_hooked(modules, &ELEMENT_DOMAINS);
    let vertices = Vertices {
        sorts: bool_sorts(modules),
        literals: true,
        constants,
    };
    let print = |index: &usize| {
        let (pattern, _, module) = axioms[*index];
        format!(
            "{} of the module {module}",
            Printer::compact().print_pattern(pattern)
        )
    };
    let element = |members: &[Node<'_>], sort: &Sort| -> Option<ClassElement> {
        fn constant<'a>(node: &Node<'a>) -> Option<&'a str> {
            match node {
                Node::Constant(name) => Some(name),
                Node::Value(_) | Node::Literal(_) => None,
            }
        }
        let settled = |member: String, ingredient, stated| ClassElement {
            member,
            ingredient,
            stated,
            resting: None,
        };
        let declared_with = |name: &str, key: &str| {
            declared
                .get(name)
                .is_some_and(|attributes| has_attribute(attributes, key))
        };
        if let Some(name) = members
            .iter()
            .filter_map(constant)
            .find(|name| existence_heads.contains(*name))
        {
            return Some(settled(
                name.to_owned(),
                None,
                "its written one-value sentence states",
            ));
        }
        let element_sort = matches!(sort, Sort::Application { name, arguments }
            if arguments.is_empty() && element_sorts.contains(name.as_str()));
        if let Some(literal) = members.iter().find(|node| {
            matches!(node, Node::Value(_)) || (matches!(node, Node::Literal(_)) && element_sort)
        }) {
            return Some(settled(
                literal.name(sort),
                Some(BOOL_CARRIER_ENTRY),
                "kk:t405-hook-attribute D states, a literal of a sort hooked with a builtin \
                 domain being its one value",
            ));
        }
        if let Some(name) = members
            .iter()
            .filter_map(constant)
            .find(|name| declared_with(name, "function") && declared_with(name, "total"))
        {
            return Some(settled(
                name.to_owned(),
                Some(TOTAL_FUNCTION_ENTRY),
                "kk:t465-total-with-function states, the constant being declared function{}() \
                 beside total{}()",
            ));
        }
        if let Some(name) = members.iter().filter_map(constant).find(|name| {
            loaded
                .symbols()
                .get(*name)
                .is_some_and(|symbol| symbol.attributes.value_count_reader_selects())
        }) {
            return Some(settled(
                name.to_owned(),
                Some(VALUE_COUNT_ENTRY),
                "kk:t400-ctor-functional's readings each state, no sentence of it written",
            ));
        }
        members
            .iter()
            .filter_map(constant)
            .find(|name| declared_with(name, "functional"))
            .map(|name| ClassElement {
                member: name.to_owned(),
                ingredient: None,
                stated: "functional{}() states under kk:t397-functional-attribute-alone's \
                         functional-axiom",
                resting: Some(FUNCTIONAL_AXIOM),
            })
    };
    let mut found = Vec::new();
    let mut unruled = Vec::new();
    for (sort, graph) in read_graphs(&vertices, &axioms) {
        let (parent, nodes) = merged(&graph);
        let mut members_by_class: BTreeMap<Node<'_>, Vec<Node<'_>>> = BTreeMap::new();
        for &node in &nodes {
            members_by_class
                .entry(find(&parent, node))
                .or_default()
                .push(node);
        }
        let mut merges_by_class: BTreeMap<Node<'_>, BTreeSet<usize>> = BTreeMap::new();
        for &(one, _, printed) in &graph.equal {
            merges_by_class
                .entry(find(&parent, one))
                .or_default()
                .insert(printed);
        }
        let mut aparts_by_class: BTreeMap<Node<'_>, Vec<(Node<'_>, Node<'_>, usize)>> =
            BTreeMap::new();
        for &(one, other, printed) in &graph.apart {
            let r1 = find(&parent, one);
            if r1 == find(&parent, other) {
                aparts_by_class
                    .entry(r1)
                    .or_default()
                    .push((one, other, printed));
            }
        }
        let sort_name = sort_text(sort);
        for (class, members) in members_by_class {
            let empty_merges = BTreeSet::new();
            let merges = merges_by_class.get(&class).unwrap_or(&empty_merges);
            let names: Vec<String> = members.iter().map(|node| node.name(sort)).collect();
            let sentence = |written: &BTreeSet<usize>| {
                format!(
                    "the written sentences {} of the constants {} at the sort {sort_name}",
                    written.iter().map(print).collect::<Vec<_>>().join(", "),
                    names.join(", ")
                )
            };
            // Two literals of the class that kk:t405-hook-attribute D gives two values, in every
            // reading, else under `written-sign` alone; else two whose apartness is unruled.
            let literals: Vec<Node<'_>> = members
                .iter()
                .copied()
                .filter(|node| node.is_literal())
                .collect();
            let mut apart = None;
            let mut zero_signs = None;
            let mut unstated = None;
            for (index, one) in literals.iter().enumerate() {
                for other in &literals[index + 1..] {
                    match literal_pair(loaded, sort, *one, *other) {
                        Some(LiteralPair::Apart) => {
                            apart.get_or_insert((*one, *other));
                        }
                        Some(LiteralPair::ZeroSigns) => {
                            zero_signs.get_or_insert((*one, *other));
                        }
                        Some(LiteralPair::One) => {}
                        Some(LiteralPair::Unstated) | None => {
                            unstated.get_or_insert((*one, *other));
                        }
                    }
                }
            }
            if let (None, Some((one, other))) = (apart, unstated) {
                unruled.push(UndecidedSentence {
                    form: UndecidedForm::FiniteCarrierApart,
                    sentence: format!(
                        "{}, which make the literals {} and {} one set, though K's text does not \
                         state in every reading whether they are one element or two (a NaN, an \
                         above-range Float, a NaN of another format, or a literal of a sort whose \
                         hook states no literal's element here)",
                        sentence(merges),
                        one.name(sort),
                        other.name(sort)
                    ),
                });
            }
            for ((one, other), resting) in apart
                .map(|pair| (pair, None))
                .into_iter()
                .chain(zero_signs.map(|pair| (pair, Some(WRITTEN_SIGN))))
                .take(1)
            {
                let under = if resting.is_some() {
                    ", under written-sign of float-zero-literal-sign"
                } else {
                    ""
                };
                found.push((
                    FalseSentence {
                        form: UndecidedForm::WrittenEqualityApart,
                        entry: WRITTEN_FACTS_ENTRY,
                        ingredient: Some(BOOL_CARRIER_ENTRY),
                        apartness: &[],
                        sentence: sentence(merges),
                        witness: format!(
                            "at every valuation: {} and {} are two different elements, each its \
                             literal's one value (kk:t405-hook-attribute D{under}), while the \
                             written equalities make {} one set, so the two are one element",
                            one.name(sort),
                            other.name(sort),
                            names.join(" = ")
                        ),
                    },
                    resting,
                ));
            }
            if apart.is_some() {
                continue;
            }
            // The written apartnesses inside the class.
            let Some(aparts) = aparts_by_class.get(&class) else {
                continue;
            };
            let Some(&(one, other, _)) = aparts.first() else {
                continue;
            };
            let Some(ClassElement {
                member,
                ingredient,
                stated,
                resting,
            }) = element(&members, sort)
            else {
                continue;
            };
            let written: BTreeSet<usize> = aparts
                .iter()
                .map(|(_, _, printed)| *printed)
                .chain(merges.iter().copied())
                .collect();
            found.push((
                FalseSentence {
                    form: UndecidedForm::WrittenEqualityApart,
                    entry: WRITTEN_FACTS_ENTRY,
                    ingredient,
                    apartness: &[],
                    sentence: sentence(&written),
                    witness: format!(
                        "at every valuation: {member}'s set has an element, which {stated}; the \
                         written equalities make {} one set, and the written apartness of {} and \
                         {} makes that set share no element with itself, so it is empty",
                        names.join(" = "),
                        one.name(sort),
                        other.name(sort)
                    ),
                },
                resting,
            ));
        }
    }
    ClassReading {
        verdicts: found,
        unruled,
    }
}

/// What [`class_verdicts`] reads of the classes.
struct ClassReading {
    /// The classes' no models.
    verdicts: Vec<ClassVerdict>,
    /// The classes, with no pair of literals two elements in every reading, that merge two
    /// literals whose identity K's text does not state in every reading.
    unruled: Vec<UndecidedSentence>,
}

/// The classes that merge two literals whose identity K's text does not state in every reading,
/// found undecided ([`UndecidedForm::FiniteCarrierApart`], which refuses with
/// `KK-KRUST-L3-FINITE-APART`; KCore, 2026-12-04, lane FINCARRIER-4): a run would treat the two
/// as one element or as two, and either may be false ([`class_verdicts`]). A no model the text
/// has under every reading outranks them ([`super::read_sentences`]).
#[cfg(test)]
#[allow(dead_code)]
pub(super) fn merged_literal_sentences(
    errata_declarations: &errata::Declarations<'_>,
    loaded: &BackendDefinition,
    modules: &[&Module],
) -> Vec<Found> {
    class_verdicts(errata_declarations, loaded, modules)
        .unruled
        .into_iter()
        .map(|sentence| (sentence, None))
        .collect()
}

/// Whether the literals `one` and `other` of `sort` are one element or two: at a sort hooked
/// [`BOOL_DOMAIN`] two by kk:t405-hook-attribute D where they differ; at any other sort with no
/// argument as the loaded definition reads its hook ([`BackendDefinition::literal_pair`], `None`
/// at a sort whose hook states no literal's element there, MInt's and a sort with no builtin
/// hook among them). `None` at a sort with an argument (MInt's at a width), and where either is
/// no literal.
fn literal_pair(
    loaded: &BackendDefinition,
    sort: &Sort,
    one: Node<'_>,
    other: Node<'_>,
) -> Option<LiteralPair> {
    match (one, other) {
        (Node::Value(one), Node::Value(other)) => Some(if one == other {
            LiteralPair::One
        } else {
            LiteralPair::Apart
        }),
        (Node::Literal(one), Node::Literal(other)) => match sort {
            Sort::Application { name, arguments } if arguments.is_empty() => {
                loaded.literal_pair(BackendSort::application(name.as_str(), vec![]), one, other)
            }
            _ => None,
        },
        _ => None,
    }
}

/// The nodes of `graph` (the literals, where its sort is hooked `BOOL.Bool`, among them) and the
/// union-find parent of each under its merges.
#[allow(clippy::type_complexity)]
fn merged<'a>(graph: &SortGraph<'a>) -> (BTreeMap<Node<'a>, Node<'a>>, BTreeSet<Node<'a>>) {
    let mut nodes: BTreeSet<Node<'a>> = BTreeSet::new();
    for (one, other, _) in graph.apart.iter().chain(&graph.equal) {
        nodes.insert(*one);
        nodes.insert(*other);
    }
    let mut parent: BTreeMap<Node<'a>, Node<'a>> =
        nodes.iter().map(|node| (*node, *node)).collect();
    for (one, other, _) in &graph.equal {
        let (one, other) = (find_compress(&mut parent, *one), find_compress(&mut parent, *other));
        if one != other {
            parent.insert(one.max(other), one.min(other));
        }
    }
    // Flatten every node directly to its root so subsequent `find` calls are O(1) hops.
    for &node in &nodes {
        let _ = find_compress(&mut parent, node);
    }
    (parent, nodes)
}

fn find_compress<'a>(parent: &mut BTreeMap<Node<'a>, Node<'a>>, node: Node<'a>) -> Node<'a> {
    let root = find(parent, node);
    let mut cur = node;
    while let Some(&next) = parent.get(&cur) {
        if next == root {
            break;
        }
        parent.insert(cur, root);
        cur = next;
    }
    root
}

/// The written sentences of the read shapes at each sort, by sort.
fn read_graphs<'a>(
    vertices: &Vertices<'a>,
    axioms: &[Axiom<'a>],
) -> BTreeMap<&'a Sort, SortGraph<'a>> {
    // The constants an equation axiom of which carries a rank: none of their equations is read.
    let ranked: BTreeSet<&str> = axioms
        .iter()
        .filter(|(_, attributes, _)| {
            RANKING_KEYS
                .iter()
                .any(|key| has_attribute(attributes, key))
        })
        .filter_map(|(axiom, _, _)| match axiom {
            Pattern::Implies { right, .. } => match right.as_ref() {
                Pattern::Equals { left, .. } => vertices.constant(left),
                _ => None,
            },
            _ => None,
        })
        .filter_map(|(_, node)| match node {
            Node::Constant(name) => Some(name),
            Node::Value(_) | Node::Literal(_) => None,
        })
        .collect();
    let mut graphs: BTreeMap<&Sort, SortGraph<'_>> = BTreeMap::new();
    let unread =
        |graphs: &mut BTreeMap<&'a Sort, SortGraph<'a>>, sides: &[&'a Pattern], printed: usize| {
            for side in sides {
                if let Some((sort, node)) = vertices.constant(side) {
                    graphs.entry(sort).or_default().unread.push((node, printed));
                }
            }
        };
    for (printed, &(axiom, _, _)) in axioms.iter().enumerate() {
        if let Pattern::Not { argument, .. } = axiom {
            let Pattern::And { arguments, .. } = argument.as_ref() else {
                continue;
            };
            let [first, second] = arguments.as_slice() else {
                continue;
            };
            match (vertices.node(first), vertices.node(second)) {
                (Some((sort, one)), Some((again, other))) if sort == again => {
                    graphs
                        .entry(sort)
                        .or_default()
                        .apart
                        .push((one, other, printed));
                }
                _ => unread(&mut graphs, &[first, second], printed),
            }
            continue;
        }
        let mut body = axiom;
        while let Pattern::Forall { body: inner, .. } = body {
            body = inner;
        }
        let (left, right) = match body {
            Pattern::Equals { left, right, .. } => (left.as_ref(), right.as_ref()),
            Pattern::Implies { left, right, .. } => {
                let Pattern::Equals {
                    left: applied,
                    right: value,
                    ..
                } = right.as_ref()
                else {
                    continue;
                };
                let Some((_, Node::Constant(head))) = vertices.constant(applied) else {
                    continue;
                };
                let value = match value.as_ref() {
                    Pattern::And { arguments, .. } => match arguments.as_slice() {
                        [value, Pattern::Top { .. }] => value,
                        _ => value.as_ref(),
                    },
                    value => value,
                };
                if ranked.contains(head) || !all_top(left) {
                    unread(&mut graphs, &[applied], printed);
                    continue;
                }
                (applied.as_ref(), value)
            }
            _ => continue,
        };
        match (vertices.node(left), vertices.node(right)) {
            (Some((sort, one)), Some((again, other))) if sort == again => {
                graphs
                    .entry(sort)
                    .or_default()
                    .equal
                    .push((one, other, printed));
            }
            _ => unread(&mut graphs, &[left, right], printed),
        }
    }
    graphs
}

/// Whether `premise` is `\top` or a conjunction of `\top`s.
fn all_top(premise: &Pattern) -> bool {
    match premise {
        Pattern::Top { .. } => true,
        Pattern::And { arguments, .. } => arguments.iter().all(all_top),
        _ => false,
    }
}

/// The class representative of `node` under `parent` (a union-find without ranks; the classes
/// are small).
fn find<'a>(parent: &BTreeMap<Node<'a>, Node<'a>>, mut node: Node<'a>) -> Node<'a> {
    while let Some(&next) = parent.get(&node) {
        if next == node {
            break;
        }
        node = next;
    }
    node
}

/// The sentences found at one sort's graph: one for each component that holds a written
/// apartness and either has no 2-colouring or has a constant with a sentence not read.
fn decide<'a>(sort: &'a Sort, graph: &SortGraph<'a>, axioms: &[Axiom<'a>]) -> Vec<Found> {
    let print = |index: &usize| {
        let (pattern, _, module) = axioms[*index];
        format!(
            "{} of the module {module}",
            Printer::compact().print_pattern(pattern)
        )
    };
    let mut parent: BTreeMap<Node<'a>, Node<'a>> = BTreeMap::new();
    let mut nodes: BTreeSet<Node<'a>> = BTreeSet::from([Node::Value(0), Node::Value(1)]);
    for (one, other, _) in graph.apart.iter().chain(&graph.equal) {
        nodes.insert(*one);
        nodes.insert(*other);
    }
    for (node, _) in &graph.unread {
        nodes.insert(*node);
    }
    for node in &nodes {
        parent.insert(*node, *node);
    }
    for (one, other, _) in &graph.equal {
        let (one, other) = (find(&parent, *one), find(&parent, *other));
        if one != other {
            parent.insert(one.max(other), one.min(other));
        }
    }
    // The edges between classes: the literals' (D: two distinct values), then the written ones.
    let mut edges: Vec<(Node<'a>, Node<'a>)> =
        vec![(find(&parent, Node::Value(0)), find(&parent, Node::Value(1)))];
    edges.extend(
        graph
            .apart
            .iter()
            .map(|(one, other, _)| (find(&parent, *one), find(&parent, *other))),
    );
    let mut adjacent: BTreeMap<Node<'a>, BTreeSet<Node<'a>>> = BTreeMap::new();
    for &(one, other) in &edges {
        adjacent.entry(one).or_default().insert(other);
        adjacent.entry(other).or_default().insert(one);
    }
    let classes: BTreeSet<Node<'a>> = nodes.iter().map(|node| find(&parent, *node)).collect();
    let mut visited: BTreeSet<Node<'a>> = BTreeSet::new();
    let mut found = Vec::new();
    for &start in &classes {
        if visited.contains(&start) {
            continue;
        }
        // Breadth-first: each class's side and its parent in the search tree.
        let mut side: BTreeMap<Node<'a>, (bool, Option<Node<'a>>)> =
            BTreeMap::from([(start, (false, None))]);
        let mut queue = VecDeque::from([start]);
        let mut conflict = None;
        let mut self_edge = false;
        while let Some(class) = queue.pop_front() {
            visited.insert(class);
            let (colour, _) = side[&class];
            for &next in adjacent.get(&class).into_iter().flatten() {
                if next == class {
                    self_edge = true;
                    continue;
                }
                match side.get(&next) {
                    None => {
                        side.insert(next, (!colour, Some(class)));
                        queue.push_back(next);
                    }
                    Some(&(again, _)) if again == colour && conflict.is_none() => {
                        conflict = Some((class, next));
                    }
                    Some(_) => {}
                }
            }
        }
        let in_component = |node: &Node<'a>| side.contains_key(&find(&parent, *node));
        let mut written: BTreeSet<usize> = graph
            .apart
            .iter()
            .filter(|(one, _, _)| in_component(one))
            .map(|(_, _, printed)| *printed)
            .collect();
        if written.is_empty() {
            continue;
        }
        written.extend(
            graph
                .equal
                .iter()
                .filter(|(one, _, _)| in_component(one))
                .map(|(_, _, printed)| *printed),
        );
        let unread: BTreeSet<usize> = graph
            .unread
            .iter()
            .filter(|(node, _)| in_component(node))
            .map(|(_, printed)| *printed)
            .collect();
        let class_name = |class: Node<'a>| {
            let names: Vec<String> = nodes
                .iter()
                .filter(|node| find(&parent, **node) == class)
                .map(|node| node.name(sort))
                .collect();
            names.join(" = ")
        };
        let constants: Vec<String> = nodes
            .iter()
            .filter(|node| matches!(node, Node::Constant(_)) && in_component(node))
            .map(|node| node.name(sort))
            .collect();
        let sentence = |unread: &BTreeSet<usize>| {
            let mut text = format!(
                "the written sentences {} of the constants {} at the sort {} hooked \
                 {BOOL_DOMAIN}",
                written.iter().map(print).collect::<Vec<_>>().join(", "),
                sort_text(sort),
                constants.join(", ")
            );
            if !unread.is_empty() {
                text.push_str(", beside the sentences not read ");
                text.push_str(&unread.iter().map(print).collect::<Vec<_>>().join(", "));
            }
            UndecidedSentence {
                form: UndecidedForm::FiniteCarrierApart,
                sentence: text,
            }
        };
        if self_edge {
            // An apartness inside a class, written or the literals' own (true and false merged),
            // is decided false at every sort, naming kk:t836-written-facts-no-denotation
            // ([`written_class_apart_sentences`], which reads these merges and apartnesses among
            // more constants, each of this graph's having an element, and the two literals'
            // values by kk:t405-hook-attribute D).
            continue;
        }
        if let Some((one, other)) = conflict {
            // The odd cycle: `one` up the tree to the classes' meeting, down to `other`, and the
            // edge back to `one`.
            let ancestors = |mut class: Node<'a>| {
                let mut path = vec![class];
                while let Some((_, Some(up))) = side.get(&class) {
                    class = *up;
                    path.push(class);
                }
                path
            };
            let up = ancestors(one);
            let down = ancestors(other);
            let meeting = up
                .iter()
                .position(|class| down.contains(class))
                .unwrap_or(up.len() - 1);
            let mut cycle: Vec<Node<'a>> = up[..=meeting].to_vec();
            let joined = down
                .iter()
                .position(|class| *class == up[meeting])
                .unwrap_or(down.len() - 1);
            cycle.extend(down[..joined].iter().rev());
            let witness = format!(
                "at every valuation: each constant is one of the two values true and false and \
                 no other, merged ones one value, and each pair written apart two, so around the \
                 cycle {} of {} steps the value changes at every step, an odd number of times, \
                 and the cycle ends where it started",
                cycle
                    .iter()
                    .chain(cycle.first())
                    .map(|class| class_name(*class))
                    .collect::<Vec<_>>()
                    .join(", "),
                cycle.len()
            );
            found.push((
                sentence(&BTreeSet::new()),
                Some((BOOL_CARRIER_ENTRY, witness)),
            ));
            continue;
        }
        if !unread.is_empty() {
            found.push((sentence(&unread), None));
        }
    }
    found
}
