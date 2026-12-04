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
//! What refuses. A class with an edge to itself (two vertices merged and written apart, or a
//! vertex written apart from itself) has no model either, by written sentences and literal
//! distinctness rather than the carrier's size: no entry is named for it here, so it refuses
//! with the form's ticket. So does a 2-colourable component one of whose constants heads a
//! sentence of these shapes that is not read (an equation axiom with a premise or a rank, an
//! apartness from or an equality with a pattern that is no vertex): the colouring found need not
//! meet it, and krust does not establish that a model exists (k-rust-a8's ruling, lane
//! FINCARRIER: a sound fallback, not a complete solver). A 2-colourable component with nothing
//! unread is a model of the sentences read, and the run stands.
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

use super::{Found, UndecidedForm, UndecidedSentence, has_attribute, written_existence};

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

/// A vertex of a sort's graph: a literal, by its index in [`BOOL_VALUES`], or a constant.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Node<'a> {
    Value(usize),
    Constant(&'a str),
}

impl Node<'_> {
    fn name(self, sort: &str) -> String {
        match self {
            Self::Value(index) => format!("\\dv{{{sort}{{}}}}(\"{}\")", BOOL_VALUES[index]),
            Self::Constant(name) => name.to_owned(),
        }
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

/// The sorts hooked [`BOOL_DOMAIN`] and their vertices' constants, by name.
struct Vertices<'a> {
    sorts: BTreeSet<&'a str>,
    constants: BTreeMap<&'a str, &'a str>,
}

impl<'a> Vertices<'a> {
    /// The sort and node `pattern` is, where it is a vertex.
    fn node(&self, pattern: &'a Pattern) -> Option<(&'a str, Node<'a>)> {
        match pattern {
            Pattern::Application { symbol, arguments }
                if arguments.is_empty() && symbol.sort_parameters.is_empty() =>
            {
                self.constants
                    .get(symbol.name.as_str())
                    .map(|sort| (*sort, Node::Constant(symbol.name.as_str())))
            }
            Pattern::DomainValue {
                sort: Sort::Application { name, arguments },
                value,
            } if arguments.is_empty() && self.sorts.contains(name.as_str()) => BOOL_VALUES
                .iter()
                .position(|literal| literal.as_bytes() == value.as_bytes())
                .map(|index| (name.as_str(), Node::Value(index))),
            _ => None,
        }
    }

    /// The sort and node of the constant `pattern` applies, where it is a vertex constant.
    fn constant(&self, pattern: &'a Pattern) -> Option<(&'a str, Node<'a>)> {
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
    let axioms: Vec<Axiom<'_>> = modules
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
        .collect();
    let sorts: BTreeSet<&str> = modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::SortDeclaration {
                name,
                parameters,
                attributes,
                ..
            } if parameters.is_empty()
                && attribute_string(attributes, "hook") == Some(BOOL_DOMAIN) =>
            {
                Some(name.as_str())
            }
            _ => None,
        })
        .collect();
    if sorts.is_empty() {
        return Vec::new();
    }
    let constants: BTreeMap<&str, &str> = modules
        .iter()
        .flat_map(|module| &module.sentences)
        .filter_map(|sentence| match sentence {
            Sentence::SymbolDeclaration {
                hooked,
                symbol,
                argument_sorts,
                result_sort: Sort::Application { name, arguments },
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
                Some((symbol.name.as_str(), name.as_str()))
            }
            _ => None,
        })
        .collect();
    if constants.is_empty() {
        return Vec::new();
    }
    let vertices = Vertices { sorts, constants };
    let graphs = read_graphs(&vertices, &axioms);
    let mut found = Vec::new();
    for (sort, graph) in &graphs {
        found.extend(decide(sort, graph, &axioms));
    }
    found
}

/// The written sentences of the read shapes at each sort, by sort.
fn read_graphs<'a>(
    vertices: &Vertices<'a>,
    axioms: &[Axiom<'a>],
) -> BTreeMap<&'a str, SortGraph<'a>> {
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
            Node::Value(_) => None,
        })
        .collect();
    let mut graphs: BTreeMap<&str, SortGraph<'_>> = BTreeMap::new();
    let unread =
        |graphs: &mut BTreeMap<&'a str, SortGraph<'a>>, sides: &[&'a Pattern], printed: usize| {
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
fn decide<'a>(sort: &'a str, graph: &SortGraph<'a>, axioms: &[Axiom<'a>]) -> Vec<Found> {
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
                "the written sentences {} of the constants {} at the sort {sort} hooked \
                 {BOOL_DOMAIN}",
                written.iter().map(print).collect::<Vec<_>>().join(", "),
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
            found.push((sentence(&unread), None));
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
