//! A canonical form of KORE sentences and patterns: rewrites that change how a sentence is
//! written, never what it says, so that two sentences equal in meaning by these laws are equal
//! after them. Each step names the law it rests on.
//!
//! - Alpha-equivalence: the variables a sentence binds, and its free variables, which it
//!   quantifies implicitly, are renamed injectively in order of first occurrence; so are the
//!   sort variables an axiom or claim quantifies.
//! - `\exists x . \exists y . P` is `\exists y . \exists x . P`: adjacent existential binders
//!   commute.
//! - `\or` and `\and` are associative and commutative: a constructor's no-junk alternatives, a
//!   constructor no-confusion pair, an `owise` equation's negated competitor disjunction, and,
//!   for comparison, every nest of one connective at one sort, are ordered.
//! - The order of attributes is never significant (kore-syntax.md:228): attribute lists are
//!   ordered, and none is dropped. Two attributes with one key are both kept; a reader that
//!   takes "the first" of them, as [`super::query::attribute`] does, picks one of two the text
//!   states alike, which decides an open point of its own (kk:t410-two-priority-attributes) and
//!   is that reader's defect, not this form's.
//! - A module's sentences are a set: within a module, the order of non-import sentences is not
//!   significant (kore-syntax.md:321). They are read as a multiset, which identifies fewer
//!   texts than a set would.
//! - A LIST, SET or MAP concatenation has its sort's unit as unit and is associative, and a SET
//!   or MAP one commutes (kk:t34-collection-values [ruling.kore] (2)(b)): a nest of one is
//!   flattened, its units dropped, its operands ordered for SET and MAP only, and it is rebuilt
//!   right-nested. These laws reach a text only through the hook attributes of its declarations
//!   (kk:t405-hook-attribute [ruling.kore] (2), D at (3), and (5) at a cell collection's sort),
//!   never through a symbol's name or an `assoc` or `comm` attribute
//!   (kk:t398-hooked-algebraic-attribute, kk:t406-ctor-algebraic-attribute [ruling.kore] (1)), so
//!   they are a step of their own that reads the definition ([`order_collections`]). No two
//!   operands are merged: SET concatenation is nilpotent, not idempotent
//!   (kk:t35-set-concat-overlap).
//! - `\left-assoc{}(f(P))` and `\right-assoc{}(f(P))` are `P`: the notation stands for the chain
//!   of binary applications of `f` folded over its operands, and the fold of one operand is that
//!   operand, a chain with no application in it, whatever `P`'s sort (kk:t691-assoc-chain
//!   (1)(e)). A one-operand form is replaced by its operand, from the leaves up, before any step
//!   orders operands, so that the order reads the operand ([`collapse_one_operand_notation`]).
//!   The entry states the law at a binary `f`, and a valid text has no other head under the
//!   notation (validity refuses one), so the step reads no declaration. A form with no operand
//!   is no pattern (kk:t691-assoc-chain (1)(f)) and is left as written.
//!
//! These laws are stated for valid KORE texts. The multiset leaves out where an import stands
//! among its module's sentences, which validity fixes (every import comes before the module's
//! other sentences); a text that breaks that is invalid (kk:t415-import-order), and this form
//! does not tell it from the valid one. A canonical sentence order written back as a text
//! ([`order_module_sentences`]) keeps every import first, so that the text it writes is valid
//! when the input is.
//!
//! Which attributes or sentences a comparison leaves out, and which symbol names it pairs, are a
//! comparison's policy, not part of this form.
//!
//! The walks recurse on the pattern.

use std::collections::{BTreeMap, BTreeSet};

use super::ast::{Attributes, Definition, Pattern, Sentence, Sort, Symbol, Variable, VariableKind};
use super::query::{
    self, COLLECTION_HOOKS, CollectionHooks, attribute_string, sentence_attributes_mut,
    sentence_patterns_mut,
};

/// Order `attributes`; none is dropped.
///
/// The order of attributes is never significant (kore-syntax.md:228), so ordering them keeps
/// what the sentence says. Two with one key are both kept, ordered by their whole pattern; a
/// reader that takes the first of them, as [`super::query::attribute`] does, picks one of two
/// the text states alike (kk:t410-two-priority-attributes), which is that reader's defect, not
/// this step's.
pub fn sort_attributes(attributes: &mut Attributes) {
    attributes.0.sort();
}

/// Renames the sort variables an axiom or claim quantifies, in order of first
/// occurrence in its pattern, and sorts its parameter list.
///
/// An axiom or claim binds its sort parameters: it states its pattern at every instance of
/// them. Renaming them injectively, in the parameter list and at every occurrence in the
/// pattern, is alpha-equivalence and keeps the sentence's theory; the order of the parameter
/// list binds nothing, so it is sorted. Declared sorts and sort variables the sentence does not
/// bind are never touched, and neither are the attributes: an attribute that writes a bound
/// sort variable keeps its old name, so two sentences that differ only there are not
/// identified.
pub fn normalize_sort_variables(sentence: &mut Sentence) {
    let (Sentence::Axiom {
        parameters,
        pattern,
        ..
    }
    | Sentence::Claim {
        parameters,
        pattern,
        ..
    }) = sentence
    else {
        return;
    };
    let bound: BTreeSet<String> = parameters.iter().cloned().collect();
    let mut names = BTreeMap::<String, String>::new();
    visit_pattern_sorts(pattern, &mut |sort| {
        rename_sort_variables(sort, &bound, &mut names);
    });
    for parameter in parameters.iter_mut() {
        let next = names.len();
        let canonical = names
            .entry(parameter.clone())
            .or_insert_with(|| format!("#SortVariable{next}"));
        parameter.clone_from(canonical);
    }
    parameters.sort();
}

fn rename_sort_variables(
    sort: &mut Sort,
    bound: &BTreeSet<String>,
    names: &mut BTreeMap<String, String>,
) {
    match sort {
        Sort::Variable(name) => {
            if bound.contains(name.as_str()) {
                let next = names.len();
                let canonical = names
                    .entry(name.clone())
                    .or_insert_with(|| format!("#SortVariable{next}"));
                name.clone_from(canonical);
            }
        }
        Sort::Application { arguments, .. } => {
            for argument in arguments {
                rename_sort_variables(argument, bound, names);
            }
        }
    }
}

/// Calls `visit` on every sort written in `pattern`, in preorder.
pub(crate) fn visit_pattern_sorts(pattern: &mut Pattern, visit: &mut impl FnMut(&mut Sort)) {
    match pattern {
        Pattern::String(_) => {}
        Pattern::Variable(variable) => visit(&mut variable.sort),
        Pattern::Application { symbol, arguments }
        | Pattern::AssociativeApplication {
            symbol, arguments, ..
        } => {
            symbol.sort_parameters.iter_mut().for_each(&mut *visit);
            for argument in arguments {
                visit_pattern_sorts(argument, visit);
            }
        }
        Pattern::Top { sort } | Pattern::Bottom { sort } | Pattern::DomainValue { sort, .. } => {
            visit(sort);
        }
        Pattern::And { sort, arguments } | Pattern::Or { sort, arguments } => {
            visit(sort);
            for argument in arguments {
                visit_pattern_sorts(argument, visit);
            }
        }
        Pattern::Not { sort, argument } | Pattern::Next { sort, argument } => {
            visit(sort);
            visit_pattern_sorts(argument, visit);
        }
        Pattern::Implies { sort, left, right }
        | Pattern::Iff { sort, left, right }
        | Pattern::Rewrites { sort, left, right } => {
            visit(sort);
            visit_pattern_sorts(left, visit);
            visit_pattern_sorts(right, visit);
        }
        Pattern::Exists {
            sort,
            variable,
            body,
        }
        | Pattern::Forall {
            sort,
            variable,
            body,
        } => {
            visit(sort);
            visit(&mut variable.sort);
            visit_pattern_sorts(body, visit);
        }
        Pattern::Mu { variable, body } | Pattern::Nu { variable, body } => {
            visit(&mut variable.sort);
            visit_pattern_sorts(body, visit);
        }
        Pattern::Ceil {
            operand_sort,
            result_sort,
            argument,
        }
        | Pattern::Floor {
            operand_sort,
            result_sort,
            argument,
        } => {
            visit(operand_sort);
            visit(result_sort);
            visit_pattern_sorts(argument, visit);
        }
        Pattern::Equals {
            operand_sort,
            result_sort,
            left,
            right,
        }
        | Pattern::In {
            operand_sort,
            result_sort,
            left,
            right,
        } => {
            visit(operand_sort);
            visit(result_sort);
            visit_pattern_sorts(left, visit);
            visit_pattern_sorts(right, visit);
        }
    }
}

/// Replace every `\left-assoc` or `\right-assoc` application of one operand in `pattern` by that
/// operand, from the leaves up, so that nested ones collapse whole: the notation stands for the
/// fold of a chain of binary applications over its operands, and the fold of one operand is the
/// operand itself, of its own sort (kk:t691-assoc-chain (1)(e), stated at a binary head, the
/// only head a valid text has under the notation, so no declaration is read). A form with
/// two or more operands is kept, and so is one with none, which is no pattern
/// (kk:t691-assoc-chain (1)(f)).
pub fn collapse_one_operand_notation(pattern: &mut Pattern) {
    for child in children_mut(pattern) {
        collapse_one_operand_notation(child);
    }
    collapse_one_operand_node(pattern);
}

/// [`collapse_one_operand_notation`]'s step at `pattern` alone, whose operand is already
/// collapsed.
fn collapse_one_operand_node(pattern: &mut Pattern) {
    if let Pattern::AssociativeApplication { arguments, .. } = pattern
        && arguments.len() == 1
    {
        let operand = arguments.pop().expect("one operand");
        *pattern = operand;
    }
}

/// Order the operands of every `\and` and `\or` in `sentence`'s pattern, an axiom's or claim's
/// or an alias's right side, never its attributes: each connective is associative and
/// commutative, so a nest of one connective at one sort is flattened and its operands ordered,
/// and the sentence keeps its theory.
///
/// Operands are ordered by their form under a renaming of their own variables, so the order does
/// not depend on variable names; operands with one such form keep their written order, so two
/// texts that differ only there may keep different forms, but no two texts with different theories
/// get one. An associative application of one operand is its operand
/// ([`collapse_one_operand_notation`]), collapsed first, so that the order reads the operand.
/// This step is for comparing sentences; callers that print a sentence to store it do not take it.
pub fn order_connective_operands(sentence: &mut Sentence) {
    match sentence {
        Sentence::Axiom { pattern, .. } | Sentence::Claim { pattern, .. } => {
            order_operands(pattern);
        }
        Sentence::AliasDeclaration { right, .. } => order_operands(right),
        Sentence::Import { .. }
        | Sentence::SortDeclaration { .. }
        | Sentence::SymbolDeclaration { .. } => {}
    }
}

/// The direct subpatterns of `pattern`, to change.
fn children_mut(pattern: &mut Pattern) -> Vec<&mut Pattern> {
    match pattern {
        Pattern::Application { arguments, .. }
        | Pattern::AssociativeApplication { arguments, .. }
        | Pattern::And { arguments, .. }
        | Pattern::Or { arguments, .. } => arguments.iter_mut().collect(),
        Pattern::Not { argument, .. }
        | Pattern::Next { argument, .. }
        | Pattern::Ceil { argument, .. }
        | Pattern::Floor { argument, .. }
        | Pattern::Exists { body: argument, .. }
        | Pattern::Forall { body: argument, .. }
        | Pattern::Mu { body: argument, .. }
        | Pattern::Nu { body: argument, .. } => vec![argument.as_mut()],
        Pattern::Implies { left, right, .. }
        | Pattern::Iff { left, right, .. }
        | Pattern::Rewrites { left, right, .. }
        | Pattern::Equals { left, right, .. }
        | Pattern::In { left, right, .. } => vec![left.as_mut(), right.as_mut()],
        Pattern::String(_)
        | Pattern::Variable(_)
        | Pattern::Top { .. }
        | Pattern::Bottom { .. }
        | Pattern::DomainValue { .. } => Vec::new(),
    }
}

/// [`order_connective_operands`] of one pattern, from the leaves up, a one-operand associative
/// application collapsed at its own node ([`collapse_one_operand_node`]) before its parent orders.
fn order_operands(pattern: &mut Pattern) {
    for child in children_mut(pattern) {
        order_operands(child);
    }
    collapse_one_operand_node(pattern);
    let is_and = matches!(pattern, Pattern::And { .. });
    let (Pattern::And { sort, arguments } | Pattern::Or { sort, arguments }) = pattern else {
        return;
    };
    let mut operands = Vec::new();
    flatten_connective(is_and, sort, std::mem::take(arguments), &mut operands);
    operands.sort_by_cached_key(|operand| {
        let mut key = operand.clone();
        normalize_commuting_exists(&mut key);
        alpha_normalize_pattern(&mut key, &mut Names::default());
        key
    });
    *arguments = operands;
}

/// The operands of a nest of `\and` (`is_and`) or `\or` of one sort, in order.
pub(crate) fn flatten_connective(
    is_and: bool,
    sort: &Sort,
    operands: Vec<Pattern>,
    output: &mut Vec<Pattern>,
) {
    for mut operand in operands {
        let nested = match &mut operand {
            Pattern::And {
                sort: nested,
                arguments,
            } if is_and && nested == sort => Some(arguments),
            Pattern::Or {
                sort: nested,
                arguments,
            } if !is_and && nested == sort => Some(arguments),
            _ => None,
        };
        if let Some(arguments) = nested {
            let arguments = std::mem::take(arguments);
            flatten_connective(is_and, sort, arguments, output);
        } else {
            output.push(operand);
        }
    }
}

/// What [`order_collections`] and [`CollectionLaws::overlap`] need of a definition: the
/// concatenation symbols of its LIST, SET and MAP collection sorts that the collection laws hold
/// of, each with the unit and element symbols of its sort.
///
/// Every fact is read from the hook attributes of the written declarations: the laws are the
/// sentences kk:t34-collection-values [ruling.kore] (2)(b) states, which reach the written text
/// only through the hook attributes (kk:t34-collection-values [ruling.kore] (1)): by
/// kk:t405-hook-attribute's conventions at the symbols ([ruling.kore] (2)) and at the sort (D,
/// [ruling.kore] (3)), and at a cell collection's sort by [ruling.kore] (5) (reason (8)). The key
/// is never a symbol's name and never an `assoc`, `comm`, `idem` or `unit` attribute: kompile
/// writes no `comm{}()` at all, and `assoc` only as an axiom (kk:t398-hooked-algebraic-attribute
/// [ruling.kore] (1), kk:t406-ctor-algebraic-attribute [ruling.kore] (1)), so such an attribute
/// states no law here, and a user symbol that is associative or commutative in K, or that is a
/// concatenation in all but its hook, has none.
///
/// - The sorts: a sort declared exactly once, without sort parameters, with `hook{}("LIST.List")`,
///   `hook{}("SET.Set")` or `hook{}("MAP.Map")`, that passes kk:t405-hook-attribute
///   [ruling.kore] (2)'s test: its `element{}()` attribute names a symbol hooked `LIST.element`,
///   `SET.element` or `MAP.element` (its sort's domain's) and declared at the element sorts K's
///   text gives ([`query::library_collection_sort`]), or, for SET and MAP only, it is a cell
///   collection's sort, told from the written cell declarations ([`query::cell_collection_sort`],
///   kk:t405-hook-attribute [ruling.kore] (5)). A sort that fails the test has no law here.
///   RANGEMAP is not among them: kk:t34-collection-values rules LIST, SET and MAP.
/// - The concatenations: a symbol declared exactly once, without sort parameters, with the
///   concatenation hook of its sort's domain (`LIST.concat`, `SET.concat`, `MAP.concat`), at
///   `(S, S) : S` for such a sort `S`.
/// - The units: a symbol declared exactly once, without sort parameters, with the unit hook of
///   `S`'s domain (`LIST.unit`, `SET.unit`, `MAP.unit`), at `() : S`.
/// - The elements: a symbol declared exactly once, without sort parameters, with the element hook
///   of `S`'s domain at the arity the hook gives it: `LIST.element` and `SET.element` at one
///   argument, `MAP.element` at two (a key and a value), each of any sort, of result sort `S`. No
///   law of [`order_collections`] reads them; they are kept so that
///   [`CollectionLaws::constructs`] names every symbol a collection of these sorts is written
///   with, and so that [`CollectionLaws::overlap`] tells a set's elements and a map's bindings
///   among a concatenation's operands. A symbol with the element hook at another arity is given
///   no meaning by the hook, and is not named.
///
/// A name declared more than once makes the text invalid ("No sort, symbol, or alias may be
/// declared more than once", `kore-syntax.md`, "Validity", 3), and its declarations give no law.
#[derive(Clone, Debug, Default)]
pub struct CollectionLaws {
    /// By symbol name, the concatenations the laws hold of.
    concatenations: BTreeMap<String, Concatenation>,
    /// The names of the concatenation, unit and element symbols of the sorts the laws hold at,
    /// each told from its hook at its arity, on the same condition whether or not the sort has
    /// a concatenation.
    constructors: BTreeSet<String>,
}

/// A concatenation symbol of [`CollectionLaws`].
#[derive(Clone, Debug)]
struct Concatenation {
    /// Whether it commutes: `SET.concat` and `MAP.concat` do, `LIST.concat` does not.
    commutative: bool,
    /// Whether its sort is a MAP's, whose elements are bindings of a key to a value.
    keyed: bool,
    /// The names of the unit symbols of its sort.
    units: BTreeSet<String>,
    /// The names of the element symbols of its sort, each at its hook's arity.
    elements: BTreeSet<String>,
}

impl CollectionLaws {
    /// The collection laws `definition`'s written declarations give.
    #[must_use]
    pub fn of(definition: &Definition) -> Self {
        let all = || {
            definition
                .modules
                .iter()
                .flat_map(|module| &module.sentences)
        };
        let mut sort_declarations = BTreeMap::<&str, usize>::new();
        let mut symbol_declarations = BTreeMap::<&str, usize>::new();
        // Invariant: each map counts the declarations of each name among the sentences visited.
        for sentence in all() {
            match sentence {
                Sentence::SortDeclaration { name, .. } => {
                    *sort_declarations.entry(name).or_default() += 1;
                }
                Sentence::SymbolDeclaration { symbol, .. } => {
                    *symbol_declarations.entry(&symbol.name).or_default() += 1;
                }
                _ => {}
            }
        }
        let mut sorts = BTreeMap::<&str, &CollectionHooks>::new();
        // Invariant: `sorts` holds, with its domain's hooks, each sort visited that the laws hold at.
        for sentence in all() {
            let Sentence::SortDeclaration {
                name,
                parameters,
                attributes,
                ..
            } = sentence
            else {
                continue;
            };
            let Some(hooks) = attribute_string(attributes, "hook").and_then(|hook| {
                COLLECTION_HOOKS
                    .iter()
                    .find(|hooks| hooks.sort == hook && hooks.sort != "RANGEMAP.RangeMap")
            }) else {
                continue;
            };
            if !parameters.is_empty() || sort_declarations.get(name.as_str()) != Some(&1) {
                continue;
            }
            let library = query::library_collection_sort(definition, name).is_some_and(|sort| {
                sort.hook == hooks.sort
                    && attribute_string(query::sentence_attributes(sort.element), "hook")
                        == Some(hooks.element)
            });
            let cell_collection =
                hooks.sort != "LIST.List" && query::cell_collection_sort(definition, name);
            if library || cell_collection {
                sorts.insert(name, hooks);
            }
        }
        let mut concatenations = Vec::<(&str, &str)>::new();
        let mut units = BTreeMap::<&str, BTreeSet<String>>::new();
        let mut elements = BTreeMap::<&str, BTreeSet<String>>::new();
        let mut constructors = BTreeSet::new();
        // Invariant: `concatenations` holds each concatenation visited with its sort, `units`
        // each unit visited under its sort, `elements` each element visited under its sort, and
        // `constructors` the name of each concatenation, unit and element visited.
        for sentence in all() {
            let Sentence::SymbolDeclaration {
                symbol,
                argument_sorts,
                result_sort,
                attributes,
                ..
            } = sentence
            else {
                continue;
            };
            let Sort::Application {
                name: sort,
                arguments,
            } = result_sort
            else {
                continue;
            };
            let Some(hooks) = sorts.get(sort.as_str()) else {
                continue;
            };
            if !arguments.is_empty()
                || !symbol.sort_parameters.is_empty()
                || symbol_declarations.get(symbol.name.as_str()) != Some(&1)
            {
                continue;
            }
            let hook = attribute_string(attributes, "hook");
            if hook == Some(hooks.concat)
                && argument_sorts.len() == 2
                && argument_sorts
                    .iter()
                    .all(|argument| argument == result_sort)
            {
                concatenations.push((&symbol.name, sort));
                constructors.insert(symbol.name.clone());
            } else if hook == Some(hooks.unit) && argument_sorts.is_empty() {
                units.entry(sort).or_default().insert(symbol.name.clone());
                constructors.insert(symbol.name.clone());
            } else if hook == Some(hooks.element) {
                // A map element is a key and a value; a list or set element is one item.
                let arity = if hooks.sort == "MAP.Map" { 2 } else { 1 };
                if argument_sorts.len() == arity {
                    elements
                        .entry(sort)
                        .or_default()
                        .insert(symbol.name.clone());
                    constructors.insert(symbol.name.clone());
                }
            }
        }
        let concatenations = concatenations
            .into_iter()
            .map(|(name, sort)| {
                (
                    name.to_owned(),
                    Concatenation {
                        commutative: sorts[sort].sort != "LIST.List",
                        keyed: sorts[sort].sort == "MAP.Map",
                        units: units.get(sort).cloned().unwrap_or_default(),
                        elements: elements.get(sort).cloned().unwrap_or_default(),
                    },
                )
            })
            .collect();
        Self {
            concatenations,
            constructors,
        }
    }

    /// Whether `name` is a concatenation, a unit or an element symbol of a sort these laws hold
    /// at: one of the symbols a collection of that sort is written with, each told from its hook
    /// attribute at its arity as the laws are, never from its name. It does not say that a term
    /// built from them is defined: a set or map concatenation of operands that share an element
    /// or a key has no value (kk:t35-set-concat-overlap); [`CollectionLaws::overlap`] finds the
    /// overlaps that are certain.
    #[must_use]
    pub fn constructs(&self, name: &str) -> bool {
        self.constructors.contains(name)
    }

    /// Whether `name` is a concatenation these laws hold of that commutes (`SET.concat`,
    /// `MAP.concat`) or not (`LIST.concat`); `None` where it is no such concatenation.
    #[must_use]
    pub fn concatenation_commutes(&self, name: &str) -> Option<bool> {
        self.concatenations
            .get(name)
            .map(|concatenation| concatenation.commutative)
    }

    /// Whether `unit` is a unit symbol of the sort of `concatenation`, a concatenation these laws
    /// hold of: the identity of that concatenation (kk:t34-collection-values [ruling.kore]
    /// (2)(b)).
    #[must_use]
    pub fn is_unit_of(&self, concatenation: &str, unit: &str) -> bool {
        self.concatenations
            .get(concatenation)
            .is_some_and(|concatenation| concatenation.units.contains(unit))
    }

    /// Whether `element` is an element symbol of the sort of `concatenation`, a concatenation
    /// these laws hold of, at its hook's arity: the collection of one item (one binding, for a
    /// MAP) (kk:t34-collection-values [ruling.kore] (2)).
    #[must_use]
    pub fn is_element_of(&self, concatenation: &str, element: &str) -> bool {
        self.concatenations
            .get(concatenation)
            .is_some_and(|concatenation| concatenation.elements.contains(element))
    }

    /// An application, at any depth of `pattern`, of a SET or MAP concatenation of these laws
    /// whose operands certainly overlap, where there is one: among the operands of its maximal
    /// nest, two applications of an element symbol of its sort ([`CollectionLaws`]) that are
    /// equal, for a SET, or that bind equal keys, for a MAP, whatever their values.
    ///
    /// Why a found overlap is certain. Equality is decided on [`order_collections`]'s form of
    /// `pattern`, which is written in the same form first: that form keeps what a pattern
    /// denotes, so two elements equal in it, such as two nested sets written in different
    /// orders, are equal in meaning. The shared element or key is required to be a term, built
    /// only from applications, domain values and element variables, and such a term denotes at
    /// most one value under any valuation of its variables, reading each symbol, as a K
    /// definition's symbols are read, as a constructor or a function, total or partial. Two equal
    /// terms then denote the same value: a SET concatenation of operands that share an element,
    /// or a MAP one of operands that bind one key, is undefined (SET.concat and MAP.concat are
    /// defined only on disjoint operands, kk:t35-set-concat-overlap), and that concatenation
    /// has no value; applications are strict, so a term with it as a subterm has none either.
    /// The certainty does not reach past a connective or a set variable around it: an `\or` may
    /// have a value through its other operand. An element or key that is no term, such as an
    /// `\or` of two keys or a set variable, may denote several values, of which only some
    /// coincide, and is never compared.
    ///
    /// Variables need no case of their own: two elements written with one variable, as
    /// `SetItem(X)` twice, overlap under every valuation and are found. Two written with
    /// different variables, as `SetItem(X)` and `SetItem(Y)`, are not: they overlap only where
    /// `X` and `Y` are equal. Nor is an operand that is no element application, such as an opaque
    /// rest written twice or a function application written twice, since either may be empty.
    ///
    /// Finding none proves no disjointness, and a caller must never read `None` as a fact:
    /// `SetItem(f(1))` and `SetItem(2)` share an element where `f(1)` is `2`; two domain values
    /// of different texts at a sort without a hook are apart only under kk:t440's reading; and
    /// two nested collections that [`order_collections`] keeps in
    /// different forms, differing only in the order of operands it cannot order without their
    /// variable names, are not found equal. A caller uses it only to refuse a definite overlap.
    ///
    /// A LIST concatenation never overlaps: LIST.concat is defined on every pair of lists. When
    /// several overlaps exist, which one is returned is not specified.
    #[must_use]
    pub fn overlap(&self, pattern: &Pattern) -> Option<Overlap> {
        if self.concatenations.is_empty() {
            return None;
        }
        let mut canonical = pattern.clone();
        order_collections(&mut canonical, self);
        let mut work = vec![&canonical];
        // Invariant: every overlap of `canonical` is at a pattern in `work` or under one.
        while let Some(pattern) = work.pop() {
            let Some((symbol, concatenation)) = self.concatenation(pattern) else {
                work.extend(super::walk::children(pattern));
                continue;
            };
            let operands = concatenation_operands(symbol, pattern);
            if concatenation.commutative {
                let mut seen = BTreeSet::new();
                // Invariant: `seen` holds the elements or keys of the operands visited, and no
                // two of them are equal.
                for operand in &operands {
                    let Some(shared) = concatenation.identity(operand) else {
                        continue;
                    };
                    if is_term(shared) && !seen.insert(shared) {
                        return Some(Overlap {
                            concatenation: symbol.name.clone(),
                            shared: shared.clone(),
                        });
                    }
                }
            }
            work.extend(operands);
        }
        None
    }

    /// The symbol `pattern` applies and its law, where it is an application of a concatenation of
    /// these laws with no sort parameters: written out, to two arguments, or as the `\left-assoc`
    /// or `\right-assoc` notation for a nest of them, to two or more.
    fn concatenation<'p>(&self, pattern: &'p Pattern) -> Option<(&'p Symbol, &Concatenation)> {
        let (Pattern::Application { symbol, arguments }
        | Pattern::AssociativeApplication {
            symbol, arguments, ..
        }) = pattern
        else {
            return None;
        };
        let arity = match pattern {
            Pattern::Application { .. } => arguments.len() == 2,
            _ => arguments.len() >= 2,
        };
        if !arity || !symbol.sort_parameters.is_empty() {
            return None;
        }
        self.concatenations
            .get(&symbol.name)
            .map(|concatenation| (symbol, concatenation))
    }
}

/// A certain overlap [`CollectionLaws::overlap`] found: an application of a SET or MAP
/// concatenation that has no value, since two of its operands share an element or a key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Overlap {
    /// The name of the concatenation symbol applied.
    pub concatenation: String,
    /// What two operands share, in [`order_collections`]'s form: for a SET, the element
    /// application written twice; for a MAP, the key two bindings bind.
    pub shared: Pattern,
}

impl Concatenation {
    /// What decides whether `operand` overlaps another operand, where it is an application of
    /// an element symbol of this concatenation's sort with no sort parameters at the hook's
    /// arity: for a SET, the element application itself; for a MAP, the key it binds.
    fn identity<'p>(&self, operand: &'p Pattern) -> Option<&'p Pattern> {
        let Pattern::Application { symbol, arguments } = operand else {
            return None;
        };
        if !symbol.sort_parameters.is_empty() || !self.elements.contains(&symbol.name) {
            return None;
        }
        match (self.keyed, arguments.as_slice()) {
            (true, [key, _]) => Some(key),
            (false, [_]) => Some(operand),
            _ => None,
        }
    }
}

/// The operands of the maximal nest of applications of the concatenation `symbol` at `pattern`,
/// in order, as [`flatten_concatenation`] gives them, without taking `pattern` apart.
fn concatenation_operands<'p>(symbol: &Symbol, pattern: &'p Pattern) -> Vec<&'p Pattern> {
    let mut output = Vec::new();
    let mut work = vec![pattern];
    // Invariant: `output` followed by `work` reversed are the operands of the nest, in order,
    // where each pattern in `work` stands for its own operands.
    while let Some(pattern) = work.pop() {
        match pattern {
            Pattern::Application {
                symbol: applied,
                arguments,
            } if applied == symbol && arguments.len() == 2 => {
                work.extend(arguments.iter().rev());
            }
            Pattern::AssociativeApplication {
                symbol: applied,
                arguments,
                ..
            } if applied == symbol && arguments.len() >= 2 => {
                work.extend(arguments.iter().rev());
            }
            _ => output.push(pattern),
        }
    }
    output
}

/// Whether `pattern` is a term: built only from applications (written out or in the
/// `\left-assoc` or `\right-assoc` notation for a nest of them), domain values and element
/// variables, with no connective, quantifier or set variable anywhere in it.
pub(crate) fn is_term(pattern: &Pattern) -> bool {
    let mut work = vec![pattern];
    // Invariant: every pattern of `pattern` visited and not in `work` is an application, a
    // domain value or an element variable.
    while let Some(pattern) = work.pop() {
        match pattern {
            Pattern::Application { arguments, .. }
            | Pattern::AssociativeApplication { arguments, .. } => work.extend(arguments),
            Pattern::DomainValue { .. } => {}
            Pattern::Variable(variable) if variable.kind == VariableKind::Element => {}
            _ => return false,
        }
    }
    true
}

/// Write every collection in `pattern` in one form: two terms equal by kk:t34-collection-values
/// [ruling.kore] (2)(b)'s unit, associativity and (for SET and MAP) commutativity laws, written
/// with the same elements in another order or nesting, or with a unit among them, get one form.
///
/// At an application of a concatenation of `laws` ([`CollectionLaws`]), from the leaves up:
/// the maximal nest of applications of that same symbol is flattened into its operands (a
/// `\left-assoc` or `\right-assoc` application of it is notation for such a nest, and is read as
/// one); every operand that is an application of a unit of its sort is dropped (the unit laws);
/// for SET and MAP only the remaining operands are ordered (commutativity); and they are
/// rebuilt as the right-nested chain `CONCAT(o1, CONCAT(o2, ... on))` (associativity), the shape
/// of kk:t34-collection-values [ruling.kore] (2)'s `Tn`. No operand left gives one application of
/// a unit (the least of those dropped); one operand left gives that operand alone. A LIST keeps
/// its order: LIST.concat does not commute (kk:t34-collection-values [ruling.kore] (2)(b), (3)).
///
/// No operand is ever merged with or dropped for another: a SET written with one element twice,
/// or a MAP with one key bound twice, keeps both. SET.concat is nilpotent, not idempotent, and
/// the `idem` attribute states no law (kk:t35-set-concat-overlap): such a term has no value, and
/// saying so is evaluation, not this form. Ordering it is still sound: the order laws hold also
/// where one side has no value, the other then having none (kk:t34-collection-values
/// [ruling.kore] (2)(b)).
///
/// The operands are ordered by [`Pattern`]'s order of their form under a renaming of their own
/// variables, as [`order_connective_operands`] orders its operands, so the order does not depend
/// on variable names. An opaque rest, an operand that is a variable, comes after every other
/// operand. Operands with one such form keep their written order: two opaque rests keep their
/// written order, since no order that does not depend on their names separates them, and so do
/// two elements that differ only in the names of their variables. Two texts that differ only
/// there may keep different forms, but no two texts with different meanings get one.
///
/// An associative application of one operand is its operand ([`collapse_one_operand_notation`]),
/// collapsed first, so that a nest and the order read the operand.
///
/// The step is for comparing patterns, such as the ends of two executions; a caller that prints
/// a pattern to store it does not take it.
pub fn order_collections(pattern: &mut Pattern, laws: &CollectionLaws) {
    collapse_one_operand_notation(pattern);
    order_collections_in(pattern, laws);
}

/// [`order_collections`] of a pattern with no one-operand associative application.
fn order_collections_in(pattern: &mut Pattern, laws: &CollectionLaws) {
    if laws.concatenations.is_empty() {
        return;
    }
    let Some((symbol, concatenation)) = laws.concatenation(pattern) else {
        for child in children_mut(pattern) {
            order_collections_in(child, laws);
        }
        return;
    };
    let symbol = Symbol {
        name: symbol.name.clone(),
        sort_parameters: Vec::new(),
    };
    let mut written = Vec::new();
    let nest = std::mem::replace(pattern, Pattern::String(String::new().into()));
    flatten_concatenation(&symbol, nest, &mut written);
    for operand in &mut written {
        order_collections_in(operand, laws);
    }
    *pattern = order_nest(&symbol, concatenation, written, &BTreeSet::new());
}

/// The concatenation symbol `pattern` applies, where it is an application of a concatenation of
/// `laws` ([`CollectionLaws`]); `None` otherwise.
pub(crate) fn nest_symbol<'p>(pattern: &'p Pattern, laws: &CollectionLaws) -> Option<&'p Symbol> {
    laws.concatenation(pattern).map(|(symbol, _)| symbol)
}

/// [`order_collections`]'s step at `pattern` alone, where every operand of its maximal nest is
/// already in that form (or in a form that contains it, as the end normal form's): at an
/// application of a concatenation of `laws`, the nest is flattened, its units dropped, its
/// operands ordered for SET and MAP, and it is rebuilt right-nested; any other pattern is left as
/// it is. No operand is visited. The operands are ordered by [`renamed_by_first_occurrence`]
/// keeping the variables of `fixed`, an end's start variables, by their names.
pub(crate) fn order_collection_nest(
    pattern: &mut Pattern,
    laws: &CollectionLaws,
    fixed: &BTreeSet<Variable>,
) {
    let Some((symbol, concatenation)) = laws.concatenation(pattern) else {
        return;
    };
    let symbol = Symbol {
        name: symbol.name.clone(),
        sort_parameters: Vec::new(),
    };
    let mut written = Vec::new();
    let nest = std::mem::replace(pattern, Pattern::String(String::new().into()));
    flatten_concatenation(&symbol, nest, &mut written);
    *pattern = order_nest(&symbol, concatenation, written, fixed);
}

/// The nest of `symbol` over `written`, its operands each in [`order_collections`]'s form, in
/// that form: units dropped, operands ordered where the concatenation commutes, rebuilt
/// right-nested. The order's key renames every variable but those of `fixed` by first
/// occurrence ([`renamed_by_first_occurrence`]).
fn order_nest(
    symbol: &Symbol,
    concatenation: &Concatenation,
    written: Vec<Pattern>,
    fixed: &BTreeSet<Variable>,
) -> Pattern {
    // An operand's own form can be a nest of the same symbol, where another concatenation of the
    // sort around it was left with one operand.
    let mut operands = Vec::new();
    let mut units = Vec::new();
    // Invariant: `operands` and `units` hold, in written order, the operands of the operands taken
    // so far, the applications of the sort's units in `units` and the others in `operands`.
    for operand in written {
        let mut flat = Vec::new();
        flatten_concatenation(symbol, operand, &mut flat);
        for operand in flat {
            if matches!(&operand, Pattern::Application { symbol, arguments }
                if arguments.is_empty()
                    && symbol.sort_parameters.is_empty()
                    && concatenation.units.contains(&symbol.name))
            {
                units.push(operand);
            } else {
                operands.push(operand);
            }
        }
    }
    if concatenation.commutative {
        operands.sort_by_cached_key(|operand| {
            let mut key = operand.clone();
            normalize_commuting_exists(&mut key);
            alpha_normalize_pattern(&mut key, &mut Names::fixing(fixed));
            (matches!(operand, Pattern::Variable(_)), key)
        });
    }
    let Some(mut chain) = operands.pop() else {
        return units
            .into_iter()
            .min()
            .expect("a concatenation has operands, and here every one is a unit");
    };
    // Invariant: `chain` is the right-nested chain of the operands popped so far, in order.
    while let Some(operand) = operands.pop() {
        chain = Pattern::Application {
            symbol: symbol.clone(),
            arguments: vec![operand, chain],
        };
    }
    chain
}

/// The operands of the maximal nest of applications of the concatenation `symbol` at `pattern`,
/// in order, appended to `output`; a pattern that is no such application is its own one operand.
/// A `\left-assoc` or `\right-assoc` application of `symbol` is notation for a nest of it, so its
/// arguments are its operands in order whichever its associativity.
fn flatten_concatenation(symbol: &Symbol, pattern: Pattern, output: &mut Vec<Pattern>) {
    let mut work = vec![pattern];
    // Invariant: `output` followed by `work` reversed are the operands of the nest, in order,
    // where each pattern in `work` stands for its own operands.
    while let Some(mut pattern) = work.pop() {
        let nest = match &pattern {
            Pattern::Application {
                symbol: applied,
                arguments,
            } => applied == symbol && arguments.len() == 2,
            Pattern::AssociativeApplication {
                symbol: applied,
                arguments,
                ..
            } => applied == symbol && arguments.len() >= 2,
            _ => false,
        };
        if nest {
            work.extend(super::walk::take_children(&mut pattern).into_iter().rev());
        } else {
            output.push(pattern);
        }
    }
}

/// [`order_collections`] at each pattern of `sentence` that states its theory: an axiom's or
/// claim's pattern, or an alias's right side. Attributes are left as written, as
/// [`order_connective_operands`] leaves them.
pub fn order_sentence_collections(sentence: &mut Sentence, laws: &CollectionLaws) {
    match sentence {
        Sentence::Axiom { pattern, .. } | Sentence::Claim { pattern, .. } => {
            order_collections(pattern, laws);
        }
        Sentence::AliasDeclaration { right, .. } => order_collections(right, laws),
        Sentence::Import { .. }
        | Sentence::SortDeclaration { .. }
        | Sentence::SymbolDeclaration { .. } => {}
    }
}

/// The per-sentence canonical form: every associative application of one operand is first
/// replaced by its operand ([`collapse_one_operand_notation`], kk:t691-assoc-chain (1)(e)), then
/// a constructor no-junk axiom, an `owise` equation's competitors and a constructor
/// no-confusion pair are ordered (each by the law its function states), then adjacent
/// existential binders commute, then every variable of the sentence is renamed in order of
/// first occurrence. That last renaming is alpha-equivalence: it is injective, its free
/// variables are quantified implicitly by the sentence, and one renaming covers all of the
/// sentence's patterns, so a variable shared between them stays shared.
pub fn alpha_normalize_sentence(sentence: &mut Sentence) {
    for pattern in sentence_patterns_mut(sentence) {
        collapse_one_operand_notation(pattern);
    }
    canonicalize_no_junk_axiom(sentence);
    canonicalize_owise_competitors(sentence);
    canonicalize_no_confusion_pair(sentence);
    let mut names = Names::default();
    for pattern in sentence_patterns_mut(sentence) {
        normalize_commuting_exists(pattern);
        alpha_normalize_pattern(pattern, &mut names);
    }
}

/// Canonicalize the alternatives in one constructor no-junk axiom, a disjunction of one
/// alternative per constructor of a sort.
///
/// `\or` is associative and commutative, so the alternatives are ordered. Each alternative
/// binds its own existential variables; one with no free variable is renamed on its own, an
/// alpha-renaming of what it binds, so that the order does not depend on its names. One with a
/// free variable keeps its names: that variable is the whole axiom's, shared with the other
/// alternatives, and renaming it in one alternative alone would change what the axiom says.
fn canonicalize_no_junk_axiom(sentence: &mut Sentence) {
    let Sentence::Axiom {
        pattern,
        attributes,
        ..
    } = sentence
    else {
        return;
    };
    if !has_constructor_marker(attributes) {
        return;
    }
    let Pattern::Or { arguments, .. } = pattern.as_mut() else {
        return;
    };
    for argument in arguments.iter_mut() {
        normalize_commuting_exists(argument);
        // Renaming inside an alternative is alpha-equivalence only where it has no free variable:
        // a free one is the whole axiom's, shared with the other alternatives.
        if super::validity::free_variables(argument).is_empty() {
            alpha_normalize_pattern(argument, &mut Names::default());
        }
    }
    arguments.sort();
}

/// Canonicalize the competitor disjunction of one `owise` equation.
///
/// An `owise` equation gives its value where no other equation of its function applies, which
/// its axiom states as the negation of the disjunction of the other equations' applicability
/// conditions. `\or` is associative and commutative, so each negated disjunction of the
/// axiom's condition is flattened and its disjuncts ordered. They are ordered by their form
/// under a renaming of their own variables, which the key alone undergoes, so the order does
/// not depend on variable names; the disjuncts themselves keep theirs until the sentence's
/// ordinary alpha-renaming.
fn canonicalize_owise_competitors(sentence: &mut Sentence) {
    let Sentence::Axiom {
        pattern,
        attributes,
        ..
    } = sentence
    else {
        return;
    };
    if !has_owise_marker(attributes) {
        return;
    }
    let Pattern::Implies { left, .. } = pattern.as_mut() else {
        return;
    };
    let Pattern::And { arguments, .. } = left.as_mut() else {
        return;
    };
    for conjunct in arguments.iter_mut() {
        let Pattern::Not { argument, .. } = conjunct else {
            continue;
        };
        let Pattern::Or { sort, arguments } = argument.as_mut() else {
            continue;
        };
        let mut disjuncts = Vec::new();
        flatten_disjunction(sort, std::mem::take(arguments), &mut disjuncts);
        disjuncts.sort_by_cached_key(|disjunct| {
            let mut key = disjunct.clone();
            normalize_commuting_exists(&mut key);
            alpha_normalize_pattern(&mut key, &mut Names::default());
            key
        });
        *arguments = disjuncts;
    }
}

/// The disjuncts of a nested disjunction of one sort, in order.
pub fn flatten_disjunction(sort: &Sort, disjuncts: Vec<Pattern>, output: &mut Vec<Pattern>) {
    for mut disjunct in disjuncts {
        if let Pattern::Or {
            sort: nested,
            arguments,
        } = &mut disjunct
            && nested == sort
        {
            flatten_disjunction(sort, std::mem::take(arguments), output);
        } else {
            output.push(disjunct);
        }
    }
}

fn has_owise_marker(attributes: &Attributes) -> bool {
    attributes.0.iter().any(|attribute| {
        matches!(
            attribute,
            Pattern::Application { symbol, arguments }
                if symbol.name == "owise" && arguments.is_empty()
        )
    })
}

/// Canonicalize the constructor pair in one no-confusion axiom, the negated conjunction of two
/// constructor applications over variables.
///
/// `\and` is commutative, so the two applications are ordered, by symbol and argument sorts.
/// Their variables are the axiom's free variables, which it quantifies implicitly; where no
/// variable is written twice, naming each by its side and position is an injective renaming of
/// them, alpha-equivalence, so the names do not depend on which side came first. Where one is
/// written twice, the sharing is part of what the axiom says, and the names are left to the
/// sentence's ordinary alpha-renaming.
fn canonicalize_no_confusion_pair(sentence: &mut Sentence) {
    let Sentence::Axiom {
        pattern,
        attributes,
        ..
    } = sentence
    else {
        return;
    };
    if !has_constructor_marker(attributes) {
        return;
    }
    let Pattern::Not { argument, .. } = pattern.as_mut() else {
        return;
    };
    let Pattern::And { arguments, .. } = argument.as_mut() else {
        return;
    };
    if arguments.len() != 2 || !arguments.iter().all(is_application_over_variables) {
        return;
    }
    arguments.sort_by_cached_key(no_confusion_conjunct_key);
    // Renaming by position is a renaming of the axiom's free variables only where no variable is
    // written twice, on one side or across the two: a shared one is part of what it says.
    let mut seen = BTreeSet::new();
    let distinct = arguments.iter().all(|conjunct| {
        let Pattern::Application { arguments, .. } = conjunct else {
            unreachable!("no-confusion conjunct shape was checked")
        };
        arguments.iter().all(|argument| {
            let Pattern::Variable(variable) = argument else {
                unreachable!("no-confusion argument shape was checked")
            };
            seen.insert((variable.kind, variable.name.as_str()))
        })
    });
    if !distinct {
        return;
    }
    for (side, conjunct) in arguments.iter_mut().enumerate() {
        let Pattern::Application { arguments, .. } = conjunct else {
            unreachable!("no-confusion conjunct shape was checked")
        };
        for (position, argument) in arguments.iter_mut().enumerate() {
            let Pattern::Variable(variable) = argument else {
                unreachable!("no-confusion argument shape was checked")
            };
            variable.name = format!("NoConfusionSide{side}Arg{position}");
        }
    }
}

fn has_constructor_marker(attributes: &Attributes) -> bool {
    attributes.0.iter().any(|attribute| {
        matches!(
            attribute,
            Pattern::Application { symbol, arguments }
                if symbol.name == "constructor" && arguments.is_empty()
        )
    })
}

fn is_application_over_variables(pattern: &Pattern) -> bool {
    matches!(
        pattern,
        Pattern::Application { arguments, .. }
            if arguments.iter().all(|argument| matches!(argument, Pattern::Variable(_)))
    )
}

fn no_confusion_conjunct_key(pattern: &Pattern) -> (Symbol, Vec<Sort>) {
    let Pattern::Application { symbol, arguments } = pattern else {
        unreachable!("only applications over variables are keyed")
    };
    let sorts = arguments
        .iter()
        .map(|argument| match argument {
            Pattern::Variable(variable) => variable.sort.clone(),
            _ => unreachable!("only applications over variables are keyed"),
        })
        .collect();
    (symbol.clone(), sorts)
}

/// Normalize one standalone pattern, read on its own: adjacent existential binders
/// commute, then every variable is renamed in order of first occurrence; all remaining
/// structure is exact.
///
/// The renaming is injective and covers the pattern's free variables too, so it identifies two
/// patterns exactly when one is the other under an injective renaming of all its variables.
/// That keeps the meaning only of a pattern read on its own. Where a pattern's free variables
/// are shared with something outside it, such as a proof residual whose free variables are its
/// claim's, this form identifies `P(x, y)` with `P(y, x)`, which can differ in meaning there;
/// such a pattern is compared by [`normalize_with_context`].
pub fn normalize_standalone_pattern(pattern: &mut Pattern) {
    normalize_commuting_exists(pattern);
    alpha_normalize_pattern(pattern, &mut Names::default());
}

/// Rename the variables of `pattern`, which shares its free variables with `context` (a proof
/// residual with the claim it was proved from), so that its names depend only on its context.
///
/// A free variable of `context` is the context's: in a residual, a claim variable stands for the
/// value the claim gave it, so two residuals agree only where they say the same of the same
/// claim variables. Each one is named after its first free occurrence in `context`
/// (`VarContext<i>`), the same table renaming both, so that table is a renaming of the pair, not
/// of `pattern` alone; it identifies `P(x, y)` and `P(y, x)` only where the context does too.
/// A free variable of `pattern` that `context` does not have is `pattern`'s own; those are named
/// in order of their first free occurrence in `pattern` (`VarFree<j>`). Such a variable is shared
/// with nothing outside `pattern`, so the quantifier that closes it (in a proof residual, the
/// universal closure of the obligation it states) covers `pattern` alone, and quantifiers of one
/// kind over one pattern commute: any injective renaming among these variables keeps what the
/// pattern says, which is why they, unlike the context's, may be renamed. Each binder gets a name of
/// its own, in preorder (`VarBound<k>`), and so does every occurrence it binds, so a bound name
/// never depends on what it was written as and never captures.
///
/// The three name families are disjoint and each is injective, so the renaming is injective on the
/// pair. Two residuals compared this way are compared in the same names only when their contexts
/// are equal under the same renaming of themselves ([`normalize_with_context`] of the context
/// with itself as its context), which a caller checks.
///
/// Adjacent existential binders are first ordered ([`normalize_commuting_exists`]), which does
/// not depend on their names.
pub fn normalize_with_context(pattern: &mut Pattern, context: &Pattern) {
    let mut free = BTreeMap::new();
    for variable in free_in_order(context) {
        let name = format!("VarContext{}", free.len());
        free.insert(variable, name);
    }
    let mut own = 0;
    for variable in free_in_order(pattern) {
        free.entry(variable).or_insert_with(|| {
            own += 1;
            format!("VarFree{}", own - 1)
        });
    }
    normalize_commuting_exists(pattern);
    rename_in_scope(pattern, &mut Vec::new(), &free, &mut 0);
}

/// The free variables of `pattern`, each once, in order of first free occurrence (preorder).
fn free_in_order(pattern: &Pattern) -> Vec<Variable> {
    fn walk(pattern: &Pattern, bound: &mut Vec<Variable>, output: &mut Vec<Variable>) {
        match pattern {
            Pattern::Variable(variable) => {
                if !bound.contains(variable) && !output.contains(variable) {
                    output.push(variable.clone());
                }
            }
            Pattern::Exists { variable, body, .. }
            | Pattern::Forall { variable, body, .. }
            | Pattern::Mu { variable, body }
            | Pattern::Nu { variable, body } => {
                bound.push((**variable).clone());
                walk(body, bound, output);
                bound.pop();
            }
            _ => {
                for child in super::walk::children(pattern) {
                    walk(child, bound, output);
                }
            }
        }
    }
    let mut output = Vec::new();
    walk(pattern, &mut Vec::new(), &mut output);
    output
}

/// Rename every variable of `pattern`: a bound one after its binder's new name, the innermost
/// binder of that variable first; a free one by `free`.
fn rename_in_scope(
    pattern: &mut Pattern,
    scope: &mut Vec<(Variable, String)>,
    free: &BTreeMap<Variable, String>,
    next: &mut usize,
) {
    match pattern {
        Pattern::Variable(variable) => {
            let name = scope
                .iter()
                .rev()
                .find(|(binder, _)| binder == variable)
                .map(|(_, name)| name)
                .or_else(|| free.get(variable))
                .expect("every free variable is named")
                .clone();
            variable.name = name;
        }
        Pattern::Exists { variable, body, .. }
        | Pattern::Forall { variable, body, .. }
        | Pattern::Mu { variable, body }
        | Pattern::Nu { variable, body } => {
            let name = format!("VarBound{next}");
            *next += 1;
            scope.push(((**variable).clone(), name.clone()));
            rename_in_scope(body, scope, free, next);
            scope.pop();
            variable.name = name;
        }
        _ => {
            for child in children_mut(pattern) {
                rename_in_scope(child, scope, free, next);
            }
        }
    }
}

/// Rename the variables `pattern` binds, and only those, as `VarAlpha<n>`: the renaming of one
/// final of an end whose free variables are its start's (SCHEMA.md 2.3, the finals row; a8's
/// ruling of 2026-11-30). `kept` holds the names of the variables that keep theirs, the start's
/// free variables.
///
/// Adjacent existential binders are first ordered ([`normalize_commuting_exists`]). Then each
/// binder's variable, one per kind, name and sort, takes the next number in order of first
/// binder, the pattern walked in preorder and a binder before its body; a number whose
/// `VarAlpha<n>` is a name in `kept` is passed over, whatever that variable's sort. A binder's
/// new name is applied at the binder and to the occurrences it binds, never to a free occurrence.
///
/// This is alpha-equivalence, so the pattern denotes what it did at every valuation:
/// - each binder still binds exactly the occurrences it bound: two variables get two names (one
///   number each), and no new name is a kept one, so no binder captures a free occurrence of a
///   kept variable;
/// - every free variable keeps its name, so the pattern says the same of the same free
///   variables.
///
/// Where `pattern` has no free variable and `kept` is empty, every occurrence is under a binder
/// of its variable, so a variable's first occurrence is its first binder and the names are those
/// [`normalize_standalone_pattern`] gives.
pub fn rename_bound_variables(pattern: &mut Pattern, kept: &BTreeSet<String>) {
    fn binders(pattern: &Pattern, output: &mut Vec<Variable>) {
        if let Pattern::Exists { variable, .. }
        | Pattern::Forall { variable, .. }
        | Pattern::Mu { variable, .. }
        | Pattern::Nu { variable, .. } = pattern
            && !output.contains(variable)
        {
            output.push((**variable).clone());
        }
        for child in super::walk::children(pattern) {
            binders(child, output);
        }
    }
    fn rename(
        pattern: &mut Pattern,
        names: &BTreeMap<Variable, String>,
        scope: &mut Vec<Variable>,
    ) {
        match pattern {
            Pattern::Variable(variable) => {
                if scope.contains(variable) {
                    variable.name.clone_from(&names[variable]);
                }
            }
            Pattern::Exists { variable, body, .. }
            | Pattern::Forall { variable, body, .. }
            | Pattern::Mu { variable, body }
            | Pattern::Nu { variable, body } => {
                scope.push((**variable).clone());
                rename(body, names, scope);
                scope.pop();
                variable.name.clone_from(&names[variable.as_ref()]);
            }
            _ => {
                for child in children_mut(pattern) {
                    rename(child, names, scope);
                }
            }
        }
    }
    normalize_commuting_exists(pattern);
    let mut bound = Vec::new();
    binders(pattern, &mut bound);
    let mut names = BTreeMap::new();
    let mut next = 0;
    for variable in bound {
        let name = loop {
            let candidate = format!("VarAlpha{next}");
            next += 1;
            if !kept.contains(&candidate) {
                break candidate;
            }
        };
        names.insert(variable, name);
    }
    rename(pattern, &names, &mut Vec::new());
}

/// Order every run of adjacent existential binders in `pattern`.
///
/// `\exists x . \exists y . P` is `\exists y . \exists x . P`: a binder's sort does not depend
/// on another variable, so adjacent existential binders commute. Binders are ordered by where
/// the body first uses them, then by kind and sort, which does not depend on their names, so
/// alpha-renaming after this step gives one form to every order of one run.
pub fn normalize_commuting_exists(pattern: &mut Pattern) {
    match pattern {
        Pattern::Application { arguments, .. }
        | Pattern::And { arguments, .. }
        | Pattern::Or { arguments, .. }
        | Pattern::AssociativeApplication { arguments, .. } => {
            for argument in arguments {
                normalize_commuting_exists(argument);
            }
        }
        Pattern::Not { argument, .. }
        | Pattern::Next { argument, .. }
        | Pattern::Ceil { argument, .. }
        | Pattern::Floor { argument, .. } => normalize_commuting_exists(argument),
        Pattern::Implies { left, right, .. }
        | Pattern::Iff { left, right, .. }
        | Pattern::Rewrites { left, right, .. }
        | Pattern::Equals { left, right, .. }
        | Pattern::In { left, right, .. } => {
            normalize_commuting_exists(left);
            normalize_commuting_exists(right);
        }
        Pattern::Exists { body, .. }
        | Pattern::Forall { body, .. }
        | Pattern::Mu { body, .. }
        | Pattern::Nu { body, .. } => normalize_commuting_exists(body),
        Pattern::String(_)
        | Pattern::Variable(_)
        | Pattern::Top { .. }
        | Pattern::Bottom { .. }
        | Pattern::DomainValue { .. } => {}
    }

    if matches!(pattern, Pattern::Exists { .. }) {
        let mut binders = Vec::new();
        let mut current = &*pattern;
        while let Pattern::Exists { variable, body, .. } = current {
            binders.push(variable.clone());
            current = body;
        }
        // Adjacent existential quantifiers commute because their sorts are
        // non-dependent. Bound occurrence order gives same-sort binders a
        // name-independent canonical order before alpha normalization.
        binders.sort_by_key(|variable| {
            (
                first_bound_occurrence(current, variable).map_or((true, 0), |index| (false, index)),
                variable.kind,
                variable.sort.clone(),
            )
        });
        let mut current = pattern;
        for binder in binders {
            let Pattern::Exists { variable, body, .. } = current else {
                unreachable!("binder count came from this existential prefix")
            };
            *variable = binder;
            current = body;
        }
    }
}

fn first_bound_occurrence(pattern: &Pattern, target: &Variable) -> Option<usize> {
    fn walk(
        pattern: &Pattern,
        target: &Variable,
        position: &mut usize,
        shadowed: bool,
    ) -> Option<usize> {
        match pattern {
            Pattern::Variable(variable) => {
                let here = *position;
                *position += 1;
                (!shadowed && variable == target).then_some(here)
            }
            Pattern::Application { arguments, .. }
            | Pattern::And { arguments, .. }
            | Pattern::Or { arguments, .. }
            | Pattern::AssociativeApplication { arguments, .. } => arguments
                .iter()
                .find_map(|argument| walk(argument, target, position, shadowed)),
            Pattern::Not { argument, .. }
            | Pattern::Next { argument, .. }
            | Pattern::Ceil { argument, .. }
            | Pattern::Floor { argument, .. } => walk(argument, target, position, shadowed),
            Pattern::Implies { left, right, .. }
            | Pattern::Iff { left, right, .. }
            | Pattern::Rewrites { left, right, .. }
            | Pattern::Equals { left, right, .. }
            | Pattern::In { left, right, .. } => walk(left, target, position, shadowed)
                .or_else(|| walk(right, target, position, shadowed)),
            Pattern::Exists { variable, body, .. }
            | Pattern::Forall { variable, body, .. }
            | Pattern::Mu { variable, body }
            | Pattern::Nu { variable, body } => walk(
                body,
                target,
                position,
                shadowed || variable.as_ref() == target,
            ),
            Pattern::String(_)
            | Pattern::Top { .. }
            | Pattern::Bottom { .. }
            | Pattern::DomainValue { .. } => None,
        }
    }

    walk(pattern, target, &mut 0, false)
}

fn alpha_normalize_pattern(pattern: &mut Pattern, names: &mut Names) {
    alpha_normalize_pattern_with(pattern, names, Renaming::Every);
}

/// `pattern` with its variables renamed injectively in order of first occurrence, on its own,
/// except the variables of `fixed`, which keep their names: two patterns that differ only by an
/// injective renaming of their variables outside `fixed` are equal after it. A key to order by,
/// never a form to keep.
///
/// `fixed` holds the variables that are names, not places: the free variables of an end's start,
/// one variable across all of its finals (a8's ruling of 2026-11-30). Two patterns that differ in
/// which of them they hold, or where, say different things, so their keys differ: the key of
/// `p(Y)` is `p(Y)` and that of `p(Z)` is `p(Z)`, not `p(VarAlpha0)` for both. No new name is
/// one of theirs, so no renamed variable takes a fixed variable's key. With `fixed` empty every
/// variable, free and bound, is renamed.
pub(crate) fn renamed_by_first_occurrence(
    pattern: &Pattern,
    fixed: &BTreeSet<Variable>,
) -> Pattern {
    let mut key = pattern.clone();
    alpha_normalize_pattern(&mut key, &mut Names::fixing(fixed));
    key
}

/// The new names a per-sentence renaming has given, by kind, old name and sort, and the names it
/// may not give.
#[derive(Default)]
struct Names {
    given: BTreeMap<(VariableKind, String, Sort), String>,
    /// The number the next new name is tried with.
    next: usize,
    /// The names of the variables the renaming leaves as they are.
    kept: BTreeSet<String>,
    /// The variables, each its kind, name and sort, that the renaming leaves as they are.
    fixed: BTreeSet<Variable>,
}

impl Names {
    /// For a renaming that leaves the variables of `fixed` as they are, and gives none their names.
    fn fixing(fixed: &BTreeSet<Variable>) -> Self {
        Self {
            kept: fixed.iter().map(|variable| variable.name.clone()).collect(),
            fixed: fixed.clone(),
            ..Self::default()
        }
    }

    /// For a renaming of `sentence`'s generated variables: no new name is the name of a variable
    /// that keeps its name.
    fn keeping(sentence: &Sentence) -> Self {
        let mut kept = BTreeSet::new();
        for pattern in super::query::sentence_patterns(sentence) {
            kept_names(pattern, &mut kept);
        }
        Self {
            kept,
            ..Self::default()
        }
    }
}

/// The names of the variables of `pattern` that are not generated.
fn kept_names(pattern: &Pattern, kept: &mut BTreeSet<String>) {
    let mut keep = |variable: &Variable| {
        if !is_generated(&variable.name) {
            kept.insert(variable.name.clone());
        }
    };
    match pattern {
        Pattern::Variable(variable) => keep(variable),
        Pattern::Exists { variable, .. }
        | Pattern::Forall { variable, .. }
        | Pattern::Mu { variable, .. }
        | Pattern::Nu { variable, .. } => keep(variable),
        _ => {}
    }
    for child in super::walk::children(pattern) {
        kept_names(child, kept);
    }
}

/// Whether `name` is a generated variable's: [`GENERATED_VARIABLE`] and a nonempty run of digits.
fn is_generated(name: &str) -> bool {
    name.strip_prefix(GENERATED_VARIABLE).is_some_and(|suffix| {
        !suffix.is_empty() && suffix.bytes().all(|byte| byte.is_ascii_digit())
    })
}

/// Normalize only compiler-generated variable names in a sentence for location-independent digests,
/// as `VarAlpha<n>` in order of first occurrence.
///
/// Generated free variables are implicitly quantified by their sentence, so their names are alpha names too.
/// The renaming is injective on the sentence, so it is alpha-equivalence: each generated variable
/// gets one new name per kind, name and sort, and no new name is that of a variable that keeps
/// its name (a text may itself write a variable `VarAlpha0`, as the encoding of a K variable
/// `Alpha0` does), so a number such a variable's name takes is passed over.
pub fn alpha_normalize_generated_variables(sentence: &mut Sentence) {
    let mut names = Names::keeping(sentence);
    for pattern in sentence_patterns_mut(sentence) {
        alpha_normalize_pattern_with(pattern, &mut names, Renaming::GeneratedAsAlpha);
    }
}

/// Renumber the generated variables of a sentence `Var'Unds'Gen0`, `Var'Unds'Gen1`, ... in
/// order of first occurrence (KB-2).
///
/// A generated variable is any variable whose name is [`GENERATED_VARIABLE`] followed by a
/// nonempty run of digits, whoever wrote it: K's encoding writes a K variable `_Gen3` as
/// `Var'Unds'Gen3`, and a hand-written text may write the name itself.
///
/// The renaming is injective on the sentence, so no variable is captured:
/// - every generated variable is renamed, so none keeps its old name;
/// - each gets one new name per kind, name and sort, the same at every occurrence, so `X:S1`
///   and `X:S2` stay distinct and a binder keeps binding the occurrences it bound;
/// - the new names are generated names, and every other variable keeps its name.
///
/// The new names follow the order in which the sentence's patterns are walked
/// ([`super::query::sentence_patterns`], each in preorder, a binder before its body), so two
/// sentences renumber to the same sentence exactly when one is the other under an injective
/// renaming of its generated variables. That is alpha-equivalence on generated variables where
/// each name is bound at most once; a name a sentence binds twice, or binds and also leaves free,
/// is renamed as one name.
pub fn renumber_generated_variables(sentence: &mut Sentence) {
    let mut names = Names::keeping(sentence);
    for pattern in sentence_patterns_mut(sentence) {
        alpha_normalize_pattern_with(pattern, &mut names, Renaming::GeneratedInPlace);
    }
}

/// Leave out of `sentence`'s attributes each one whose key is in `keys` (KB-1). An attribute's
/// key is the name of the symbol it applies: `label` in `label{}("IMP.plus")`.
///
/// The keys are the caller's choice. The canonical form itself leaves out no attribute.
pub fn drop_attributes(sentence: &mut Sentence, keys: &[&str]) {
    sentence_attributes_mut(sentence).0.retain(|attribute| {
        !matches!(attribute, Pattern::Application { symbol, .. } if keys.contains(&symbol.name.as_str()))
    });
}

/// Whether `left` and `right` are the same sentence once each leaves out the attributes `keys`
/// names ([`drop_attributes`]) and has its generated variables renumbered
/// ([`renumber_generated_variables`]) (KB-3).
///
/// Nothing else is identified: other variables' names, the order of binders, operands and
/// attributes, and every other part of the sentence must be the same.
#[must_use]
pub fn equal_modulo(left: &Sentence, right: &Sentence, keys: &[&str]) -> bool {
    let read = |sentence: &Sentence| {
        let mut sentence = sentence.clone();
        drop_attributes(&mut sentence, keys);
        renumber_generated_variables(&mut sentence);
        sentence
    };
    read(left) == read(right)
}

/// The variables a per-sentence alpha renaming renames, and the spelling of their new names.
#[derive(Clone, Copy)]
enum Renaming {
    /// Every variable, as `VarAlpha<n>`.
    Every,
    /// The compiler-generated variables, as `VarAlpha<n>`.
    GeneratedAsAlpha,
    /// The compiler-generated variables, as generated variables `Var'Unds'Gen<n>`.
    GeneratedInPlace,
}

/// The name prefix of a compiler-generated variable, which a nonempty run of digits follows.
pub const GENERATED_VARIABLE: &str = "Var'Unds'Gen";

fn alpha_normalize_pattern_with(pattern: &mut Pattern, names: &mut Names, renaming: Renaming) {
    match pattern {
        Pattern::Variable(variable) => {
            alpha_normalize_variable_with(variable, names, renaming);
        }
        Pattern::Application { arguments, .. }
        | Pattern::And { arguments, .. }
        | Pattern::Or { arguments, .. }
        | Pattern::AssociativeApplication { arguments, .. } => {
            for argument in arguments {
                alpha_normalize_pattern_with(argument, names, renaming);
            }
        }
        Pattern::Not { argument, .. }
        | Pattern::Next { argument, .. }
        | Pattern::Ceil { argument, .. }
        | Pattern::Floor { argument, .. } => {
            alpha_normalize_pattern_with(argument, names, renaming);
        }
        Pattern::Implies { left, right, .. }
        | Pattern::Iff { left, right, .. }
        | Pattern::Rewrites { left, right, .. }
        | Pattern::Equals { left, right, .. }
        | Pattern::In { left, right, .. } => {
            alpha_normalize_pattern_with(left, names, renaming);
            alpha_normalize_pattern_with(right, names, renaming);
        }
        Pattern::Exists { variable, body, .. }
        | Pattern::Forall { variable, body, .. }
        | Pattern::Mu { variable, body }
        | Pattern::Nu { variable, body } => {
            alpha_normalize_variable_with(variable, names, renaming);
            alpha_normalize_pattern_with(body, names, renaming);
        }
        Pattern::String(_)
        | Pattern::Top { .. }
        | Pattern::Bottom { .. }
        | Pattern::DomainValue { .. } => {}
    }
}

fn alpha_normalize_variable_with(variable: &mut Variable, names: &mut Names, renaming: Renaming) {
    if !matches!(renaming, Renaming::Every) && !is_generated(&variable.name)
        || names.fixed.contains(variable)
    {
        return;
    }
    let key = (variable.kind, variable.name.clone(), variable.sort.clone());
    if let Some(name) = names.given.get(&key) {
        variable.name.clone_from(name);
        return;
    }
    let name = loop {
        let next = names.next;
        names.next += 1;
        let candidate = match renaming {
            Renaming::Every | Renaming::GeneratedAsAlpha => format!("VarAlpha{next}"),
            Renaming::GeneratedInPlace => format!("{GENERATED_VARIABLE}{next}"),
        };
        if !names.kept.contains(&candidate) {
            break candidate;
        }
    };
    variable.name.clone_from(&name);
    names.given.insert(key, name);
}

/// A module's sentences in canonical order: its imports first, then its other sentences, each
/// part ordered by its key (a stable sort, so sentences with equal keys keep their order).
///
/// Within a module, the order of non-import sentences is not significant (kore-syntax.md:321),
/// so an order of them by a key that does not read where a sentence stands says what the
/// module says. Where an import stands is fixed by validity: no import follows a non-import
/// sentence of its module (definition 6b, kk:t415-import-order). Putting the imports first,
/// whatever their keys, keeps a valid module valid, which an order by key alone does not: an
/// `axiom` sentence can order before an `import` one. The imports among themselves are ordered
/// by their keys; the scope they give the module is the union of the modules they name, which
/// no order of them changes.
///
/// The key is the caller's: what it reads of a sentence (its printed form, or the form some
/// normalization leaves) is the caller's choice of canonical form. This is the one sentence
/// order a canonical KORE text is written in.
pub fn order_module_sentences<K: Ord>(mut keyed: Vec<(K, Sentence)>) -> Vec<Sentence> {
    keyed.sort_by(|(left_key, left), (right_key, right)| {
        let left_import = matches!(left, Sentence::Import { .. });
        let right_import = matches!(right, Sentence::Import { .. });
        right_import
            .cmp(&left_import)
            .then_with(|| left_key.cmp(right_key))
    });
    keyed.into_iter().map(|(_, sentence)| sentence).collect()
}

/// A module's sentences as a multiset, each counted by its `Debug` form. It canonicalizes
/// nothing itself; callers normalize each sentence first.
///
/// Within a module, the order of non-import sentences is not significant (kore-syntax.md:321),
/// and a valid module's imports all come first; so for valid modules the multiset loses nothing
/// of what the sentence list says. A multiset keeps a repeated sentence's count, so it
/// identifies no more texts than a set would.
pub fn sentence_multiset(sentences: &[Sentence]) -> BTreeMap<String, usize> {
    let mut result = BTreeMap::new();
    for sentence in sentences {
        *result.entry(format!("{sentence:?}")).or_default() += 1;
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sort() -> Sort {
        Sort::Application {
            name: "SortS".to_owned(),
            arguments: Vec::new(),
        }
    }

    fn application(name: &str, arguments: Vec<Pattern>) -> Pattern {
        Pattern::Application {
            symbol: Symbol {
                name: name.to_owned(),
                sort_parameters: Vec::new(),
            },
            arguments,
        }
    }

    #[test]
    fn commuting_existential_prefixes_normalize_identically() {
        fn named_sort(name: &str) -> Sort {
            Sort::Application {
                name: name.to_owned(),
                arguments: Vec::new(),
            }
        }

        let int = Variable {
            kind: VariableKind::Element,
            name: "Counter".to_owned(),
            sort: named_sort("SortInt"),
        };
        let value = Variable {
            kind: VariableKind::Element,
            name: "Result".to_owned(),
            sort: named_sort("SortValue"),
        };
        let body = application(
            "pair",
            vec![
                Pattern::Variable(int.clone()),
                Pattern::Variable(value.clone()),
            ],
        );
        let prefix = |outer: Variable, inner: Variable| Pattern::Exists {
            sort: sort(),
            variable: Box::new(outer),
            body: Box::new(Pattern::Exists {
                sort: sort(),
                variable: Box::new(inner),
                body: Box::new(body.clone()),
            }),
        };
        let mut reference = prefix(value.clone(), int.clone());
        let mut native = prefix(int, value);

        normalize_commuting_exists(&mut reference);
        normalize_commuting_exists(&mut native);
        let mut reference_names = Names::default();
        let mut native_names = Names::default();
        alpha_normalize_pattern(&mut reference, &mut reference_names);
        alpha_normalize_pattern(&mut native, &mut native_names);

        assert_eq!(reference, native);
    }

    #[test]
    fn same_sort_existential_prefixes_normalize_identically() {
        let variable = |name: &str| Variable {
            kind: VariableKind::Element,
            name: name.to_owned(),
            sort: sort(),
        };
        let prefix = |outer: Variable, inner: Variable, body: Pattern| Pattern::Exists {
            sort: sort(),
            variable: Box::new(outer),
            body: Box::new(Pattern::Exists {
                sort: sort(),
                variable: Box::new(inner),
                body: Box::new(body),
            }),
        };
        let x = variable("X");
        let y = variable("Y");
        let body = application(
            "pair",
            vec![Pattern::Variable(y.clone()), Pattern::Variable(x.clone())],
        );
        let mut reference = prefix(x, y, body);
        let native_x = variable("Alpha");
        let native_y = variable("Beta");
        let native_body = application(
            "pair",
            vec![
                Pattern::Variable(native_y.clone()),
                Pattern::Variable(native_x.clone()),
            ],
        );
        let mut native = prefix(native_y, native_x, native_body);

        normalize_standalone_pattern(&mut reference);
        normalize_standalone_pattern(&mut native);
        assert_eq!(reference, native);
    }

    #[test]
    fn unused_existential_binder_sorts_after_a_used_binder() {
        let variable = |name: &str| Variable {
            kind: VariableKind::Element,
            name: name.to_owned(),
            sort: sort(),
        };
        let prefix = |outer: Variable, inner: Variable| Pattern::Exists {
            sort: sort(),
            variable: Box::new(outer),
            body: Box::new(Pattern::Exists {
                sort: sort(),
                variable: Box::new(inner),
                body: Box::new(Pattern::Variable(variable("Used"))),
            }),
        };
        let mut reference = prefix(variable("Unused"), variable("Used"));
        let mut native = prefix(variable("Used"), variable("Unused"));

        normalize_standalone_pattern(&mut reference);
        normalize_standalone_pattern(&mut native);
        assert_eq!(reference, native);
    }

    #[test]
    fn commutative_no_confusion_pairs_normalize_identically() {
        fn variable(name: &str) -> Pattern {
            Pattern::Variable(Variable {
                kind: VariableKind::Element,
                name: name.to_owned(),
                sort: sort(),
            })
        }

        fn no_confusion(left: Pattern, right: Pattern) -> Sentence {
            Sentence::Axiom {
                parameters: Vec::new(),
                pattern: Box::new(Pattern::Not {
                    sort: sort(),
                    argument: Box::new(Pattern::And {
                        sort: sort(),
                        arguments: vec![left, right],
                    }),
                }),
                attributes: Attributes(vec![application("constructor", Vec::new())]),
            }
        }

        let pair = application("pair", vec![variable("X"), variable("Y")]);
        let zero = application("zero", Vec::new());
        let mut reference = no_confusion(pair.clone(), zero.clone());
        let mut native = no_confusion(zero, pair);

        alpha_normalize_sentence(&mut reference);
        alpha_normalize_sentence(&mut native);

        assert_eq!(reference, native);
    }

    #[test]
    fn commutative_no_junk_alternatives_normalize_identically() {
        fn alternative(name: &str, variable_name: &str) -> Pattern {
            let variable = Variable {
                kind: VariableKind::Element,
                name: variable_name.to_owned(),
                sort: sort(),
            };
            Pattern::Exists {
                sort: sort(),
                variable: Box::new(variable.clone()),
                body: Box::new(application(name, vec![Pattern::Variable(variable)])),
            }
        }

        fn no_junk(arguments: Vec<Pattern>) -> Sentence {
            Sentence::Axiom {
                parameters: Vec::new(),
                pattern: Box::new(Pattern::Or {
                    sort: sort(),
                    arguments,
                }),
                attributes: Attributes(vec![application("constructor", Vec::new())]),
            }
        }

        let bottom = Pattern::Bottom { sort: sort() };
        let mut reference = no_junk(vec![
            alternative("left", "X"),
            alternative("right", "Y"),
            bottom.clone(),
        ]);
        let mut native = no_junk(vec![
            bottom,
            alternative("right", "Other"),
            alternative("left", "Value"),
        ]);

        alpha_normalize_sentence(&mut reference);
        alpha_normalize_sentence(&mut native);

        assert_eq!(reference, native);
    }

    fn variable(name: &str) -> Pattern {
        Pattern::Variable(Variable {
            kind: VariableKind::Element,
            name: name.to_owned(),
            sort: sort(),
        })
    }

    fn constructor_axiom(pattern: Pattern) -> Sentence {
        Sentence::Axiom {
            parameters: Vec::new(),
            pattern: Box::new(pattern),
            attributes: Attributes(vec![application("constructor", Vec::new())]),
        }
    }

    fn normalized(mut sentence: Sentence) -> Sentence {
        alpha_normalize_sentence(&mut sentence);
        sentence
    }

    /// A constructor axiom's free variables are the whole sentence's, quantified once around it:
    /// `c(X) or d(Y)` is not `c(X) or d(X)`, and an alternative with a free variable is not
    /// renamed on its own. A closed alternative still is.
    #[test]
    fn no_junk_alternatives_keep_the_free_variables_they_share() {
        let or = |arguments: Vec<Pattern>| {
            constructor_axiom(Pattern::Or {
                sort: sort(),
                arguments,
            })
        };
        let two = or(vec![
            application("c", vec![variable("X")]),
            application("d", vec![variable("Y")]),
        ]);
        let one = or(vec![
            application("c", vec![variable("X")]),
            application("d", vec![variable("X")]),
        ]);
        assert_ne!(normalized(two), normalized(one));
        let bound_with_free = |free: &str| {
            or(vec![
                Pattern::Exists {
                    sort: sort(),
                    variable: Box::new(Variable {
                        kind: VariableKind::Element,
                        name: "X".to_owned(),
                        sort: sort(),
                    }),
                    body: Box::new(application("c", vec![variable("X"), variable("Z")])),
                },
                application("d", vec![variable(free)]),
            ])
        };
        assert_ne!(
            normalized(bound_with_free("Z")),
            normalized(bound_with_free("W"))
        );
    }

    /// A no-confusion axiom's arguments are renamed by position only where no variable is
    /// written twice, on one side or across both: `c(X) and d(X)` is not `c(X) and d(Y)`, and
    /// `c(X, Y) and d(Y, X)` is not `c(X, Y) and d(X, Y)`.
    #[test]
    fn no_confusion_pairs_keep_the_variables_they_share() {
        let pair = |left: Pattern, right: Pattern| {
            constructor_axiom(Pattern::Not {
                sort: sort(),
                argument: Box::new(Pattern::And {
                    sort: sort(),
                    arguments: vec![left, right],
                }),
            })
        };
        assert_ne!(
            normalized(pair(
                application("c", vec![variable("X")]),
                application("d", vec![variable("X")]),
            )),
            normalized(pair(
                application("c", vec![variable("X")]),
                application("d", vec![variable("Y")]),
            ))
        );
        assert_ne!(
            normalized(pair(
                application("c", vec![variable("X"), variable("Y")]),
                application("d", vec![variable("Y"), variable("X")]),
            )),
            normalized(pair(
                application("c", vec![variable("X"), variable("Y")]),
                application("d", vec![variable("X"), variable("Y")]),
            ))
        );
    }

    fn ordered(mut sentence: Sentence) -> Sentence {
        order_connective_operands(&mut sentence);
        normalized(sentence)
    }

    fn axiom(pattern: Pattern) -> Sentence {
        Sentence::Axiom {
            parameters: Vec::new(),
            pattern: Box::new(pattern),
            attributes: Attributes(Vec::new()),
        }
    }

    fn and(arguments: Vec<Pattern>) -> Pattern {
        Pattern::And {
            sort: sort(),
            arguments,
        }
    }

    /// `\and` is associative and commutative: operands written in another order, nested
    /// otherwise, or under other variable names give one form.
    #[test]
    fn connective_operands_are_flattened_and_ordered() {
        let left = axiom(and(vec![
            application("f", vec![variable("X")]),
            and(vec![
                application("g", vec![variable("Y")]),
                application("h", Vec::new()),
            ]),
        ]));
        let right = axiom(and(vec![
            and(vec![
                application("h", Vec::new()),
                application("g", vec![variable("B")]),
            ]),
            application("f", vec![variable("A")]),
        ]));
        assert_eq!(ordered(left), ordered(right));
    }

    /// Ordering keeps what operands share: `f(X) and g(X)` is not `f(X) and g(Y)`, whatever
    /// order either is written in.
    #[test]
    fn ordered_operands_keep_the_variables_they_share() {
        let shared = axiom(and(vec![
            application("f", vec![variable("X")]),
            application("g", vec![variable("X")]),
        ]));
        let apart = axiom(and(vec![
            application("g", vec![variable("Y")]),
            application("f", vec![variable("X")]),
        ]));
        assert_ne!(ordered(shared), ordered(apart));
    }

    /// An attribute is not part of the theory, and its patterns are not reordered.
    #[test]
    fn attributes_are_not_reordered() {
        let attribute = and(vec![
            application("g", Vec::new()),
            application("f", Vec::new()),
        ]);
        let mut sentence = Sentence::Axiom {
            parameters: Vec::new(),
            pattern: Box::new(Pattern::Top { sort: sort() }),
            attributes: Attributes(vec![attribute.clone()]),
        };
        order_connective_operands(&mut sentence);
        let Sentence::Axiom { attributes, .. } = sentence else {
            unreachable!()
        };
        assert_eq!(attributes.0, [attribute]);
    }

    fn in_context(pattern: &Pattern, context: &Pattern) -> Pattern {
        let mut pattern = pattern.clone();
        normalize_with_context(&mut pattern, context);
        pattern
    }

    fn exists(name: &str, body: Pattern) -> Pattern {
        Pattern::Exists {
            sort: sort(),
            variable: Box::new(Variable {
                kind: VariableKind::Element,
                name: name.to_owned(),
                sort: sort(),
            }),
            body: Box::new(body),
        }
    }

    #[test]
    fn a_context_variable_keeps_its_place_in_the_context() {
        let claim = application("f", vec![variable("X"), variable("Y")]);
        let residual = application("g", vec![variable("X"), variable("Y")]);
        let swapped = application("g", vec![variable("Y"), variable("X")]);
        assert_ne!(in_context(&residual, &claim), in_context(&swapped, &claim));
        // The same residual of a claim that names its variables otherwise.
        let renamed_claim = application("f", vec![variable("A"), variable("B")]);
        let renamed = application("g", vec![variable("A"), variable("B")]);
        assert_eq!(
            in_context(&residual, &claim),
            in_context(&renamed, &renamed_claim)
        );
        assert_eq!(
            in_context(&claim, &claim),
            in_context(&renamed_claim, &renamed_claim)
        );
    }

    #[test]
    fn a_context_variable_written_otherwise_on_each_side_is_paired_by_its_place() {
        // One claim, its anonymous variable written `Gen0` on one side and `Counter7` on the other.
        let left_claim = application("f", vec![variable("N"), variable("Gen0")]);
        let right_claim = application("f", vec![variable("N"), variable("Counter7")]);
        let left = application("g", vec![variable("Gen0"), variable("N")]);
        let right = application("g", vec![variable("Counter7"), variable("N")]);
        assert_eq!(
            in_context(&left_claim, &left_claim),
            in_context(&right_claim, &right_claim)
        );
        assert_eq!(
            in_context(&left, &left_claim),
            in_context(&right, &right_claim)
        );
    }

    #[test]
    fn own_free_variables_are_renamed_and_bound_ones_never_capture() {
        let claim = application("f", vec![variable("Y")]);
        // A residual's own free variables, which the claim does not have, are renamed.
        assert_eq!(
            in_context(&application("g", vec![variable("Fresh1")]), &claim),
            in_context(&application("g", vec![variable("Fresh2")]), &claim),
        );
        // A binder named like a claim variable binds only its own occurrences.
        let shadowing = exists("Y", application("h", vec![variable("Y"), variable("Y")]));
        let shared = exists("Z", application("h", vec![variable("Z"), variable("Y")]));
        let bound = exists("Z", application("h", vec![variable("Z"), variable("Z")]));
        assert_eq!(in_context(&shadowing, &claim), in_context(&bound, &claim));
        assert_ne!(in_context(&shadowing, &claim), in_context(&shared, &claim));
    }

    /// kk:t691-assoc-chain (1)(e): an associative application of one operand is that operand,
    /// under either notation, and of the operand's own sort, so its canonical form is the
    /// operand's, nested ones collapsing whole. The step reads no declaration, so the heads here
    /// need none. Two operands, and none ((1)(f): no pattern), are kept as written.
    #[test]
    fn an_associative_application_of_one_operand_is_its_operand() {
        let parse = |text: &str| crate::kore::parser::parse_pattern(text).unwrap();
        let collapsed = |text: &str| {
            let mut pattern = parse(text);
            collapse_one_operand_notation(&mut pattern);
            pattern
        };
        for (written, operand) in [
            (r"\left-assoc{}(cat{}(a{}()))", r"a{}()"),
            (r"\right-assoc{}(cat{}(a{}()))", r"a{}()"),
            // The operand need not have the head's sorts: `u` is of another sort than `cat`'s.
            (r"\left-assoc{}(cat{}(u{}()))", r"u{}()"),
            (r"\right-assoc{}(p{}(X:SortS{}))", r"X:SortS{}"),
            (
                r"\left-assoc{}(cat{}(\right-assoc{}(g{}(\left-assoc{}(cat{}(a{}()))))))",
                r"a{}()",
            ),
            (
                r"f{}(\left-assoc{}(cat{}(a{}())), \right-assoc{}(cat{}(b{}())))",
                r"f{}(a{}(), b{}())",
            ),
            (
                r"\left-assoc{}(cat{}(\right-assoc{}(cat{}(a{}())), b{}()))",
                r"\left-assoc{}(cat{}(a{}(), b{}()))",
            ),
        ] {
            assert_eq!(collapsed(written), parse(operand), "{written}");
        }
        for kept in [
            r"\left-assoc{}(cat{}(a{}(), b{}()))",
            r"\right-assoc{}(cat{}(a{}(), b{}(), c{}()))",
            r"\left-assoc{}(cat{}())",
        ] {
            assert_eq!(collapsed(kept), parse(kept), "{kept}");
        }

        // The comparison forms take the law: `order_collections`, with or without laws, and the
        // sentence forms, before operands are ordered, so `\or` of the one-operand form and of
        // its operand get one form.
        let no_laws = CollectionLaws::of(
            &crate::kore::parser::parse_definition("[] module M endmodule []").unwrap(),
        );
        let mut pattern = parse(r"\left-assoc{}(cat{}(f{}(\right-assoc{}(cat{}(a{}())))))");
        order_collections(&mut pattern, &no_laws);
        assert_eq!(pattern, parse(r"f{}(a{}())"));
        let sentence = |text: &str| {
            let mut sentence = crate::kore::parser::parse_sentence(text).unwrap();
            order_connective_operands(&mut sentence);
            alpha_normalize_sentence(&mut sentence);
            sentence
        };
        assert_eq!(
            sentence(r"axiom{} \or{SortS{}}(\left-assoc{}(cat{}(z{}())), a{}()) []"),
            sentence(r"axiom{} \or{SortS{}}(a{}(), z{}()) []"),
        );
        let mut alone = crate::kore::parser::parse_sentence(
            r"axiom{} \right-assoc{}(cat{}(\left-assoc{}(cat{}(X:SortS{})))) []",
        )
        .unwrap();
        alpha_normalize_sentence(&mut alone);
        let mut operand = crate::kore::parser::parse_sentence(r"axiom{} Y:SortS{} []").unwrap();
        alpha_normalize_sentence(&mut operand);
        assert_eq!(alone, operand);
    }
}
