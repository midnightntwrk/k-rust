//! One-call questions about a K term: where two terms first differ, the items of a computation,
//! the tokens it holds and the cells it holds.
//!
//! A place in a term is a path of child steps, one level of [`Term::children`] per step, so
//! [`Term::at_path`] of the path is the subterm. Annotations are not nodes: they are skipped by the
//! steps and ignored by every comparison here, as [`Term::eq`] ignores them.
//!
//! Every walk keeps the subterms still to visit in an explicit list, so a term of any depth is
//! walked on any thread.

use std::collections::BTreeMap;

use super::{Label, NodeHead, Sort, Term};
use crate::definition::checks::production_shapes::cell_name;
use crate::definition::{AttributeKey, Definition, Sentence};

/// A subterm and the path that leads to it from the term a question was asked of.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Located<'t> {
    pub path: Vec<u32>,
    pub term: &'t Term,
}

/// The path, in pre-order, of the first place where `left` and `right` differ, or `None` when
/// they are equal as [`Term::eq`] compares them.
///
/// Two places differ when their nodes differ in variant, label, token or variable (name and sort),
/// or in their number of children; the path then leads to that node in both terms. Equal nodes
/// are compared child by child.
pub fn first_difference(left: &Term, right: &Term) -> Option<Vec<u32>> {
    let mut pending = vec![(Vec::new(), left, right)];
    while let Some((path, left, right)) = pending.pop() {
        let (left_children, right_children) = (left.children(), right.children());
        if NodeHead::of(left) != NodeHead::of(right) || left_children.len() != right_children.len()
        {
            return Some(path);
        }
        // Later siblings are pushed first so that the first child is compared next.
        for (step, (left, right)) in left_children
            .into_iter()
            .zip(right_children)
            .enumerate()
            .rev()
        {
            pending.push((child_path(&path, step), left, right));
        }
    }
    None
}

/// The items of `term` read as a computation, `~>` being associative with unit `.K`: the items of
/// a sequence, its nested sequences flattened, and otherwise the term itself as the one item.
pub fn sequence_items(term: &Term) -> Vec<Located<'_>> {
    let mut items = Vec::new();
    let mut pending = vec![(Vec::new(), term)];
    while let Some((path, term)) = pending.pop() {
        if let Term::Sequence(_) = term.unannotated() {
            for (step, child) in term.children().into_iter().enumerate().rev() {
                pending.push((child_path(&path, step), child));
            }
        } else {
            items.push(Located { path, term });
        }
    }
    items
}

/// The tokens of `term` in pre-order, each with its path; with `sort`, only the tokens of that
/// sort.
pub fn tokens<'t>(term: &'t Term, sort: Option<&Sort>) -> Vec<Located<'t>> {
    let mut found = Vec::new();
    preorder(term, |path, term| {
        if let Term::Token { sort: own, .. } = term.unannotated()
            && sort.is_none_or(|sort| sort == own)
        {
            found.push(Located {
                path: path.to_vec(),
                term,
            });
        }
    });
    found
}

/// The cells a definition declares: the label of each production with the `cell` attribute,
/// with the name its syntax `<name> ... </name>` gives the cell.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct CellCatalog {
    names: BTreeMap<Label, String>,
}

impl CellCatalog {
    /// The cell productions of every module of `definition`. A definition that declares no cell
    /// has an empty catalog.
    pub fn of(definition: &Definition) -> Self {
        let names = definition
            .modules
            .iter()
            .flat_map(|module| &module.local_sentences)
            .filter_map(|sentence| match &**sentence {
                Sentence::Production {
                    label: Some(label),
                    items,
                    attributes,
                    ..
                } if attributes.has(AttributeKey::Cell) => {
                    Some((label.clone(), cell_name(items)?.to_owned()))
                }
                _ => None,
            })
            .collect();
        Self { names }
    }

    /// The name of the cell `label` builds, if it builds one.
    pub fn name(&self, label: &Label) -> Option<&str> {
        self.names.get(label).map(String::as_str)
    }
}

/// A cell of a term: its name, and where it is.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Cell<'c, 't> {
    pub name: &'c str,
    pub located: Located<'t>,
}

/// The cells of `term` in pre-order, nested ones included, each an application of a label the
/// catalog names; with `name`, only the cells of that name.
pub fn cells<'c, 't>(
    term: &'t Term,
    catalog: &'c CellCatalog,
    name: Option<&str>,
) -> Vec<Cell<'c, 't>> {
    let mut found = Vec::new();
    preorder(term, |path, term| {
        if let Term::Apply { label, .. } = term.unannotated()
            && let Some(own) = catalog.name(label)
            && name.is_none_or(|name| name == own)
        {
            found.push(Cell {
                name: own,
                located: Located {
                    path: path.to_vec(),
                    term,
                },
            });
        }
    });
    found
}

/// Visit `term` and its subterms in pre-order, each with its path.
fn preorder<'t>(term: &'t Term, mut visit: impl FnMut(&[u32], &'t Term)) {
    let mut pending = vec![(Vec::new(), term)];
    while let Some((path, term)) = pending.pop() {
        visit(&path, term);
        for (step, child) in term.children().into_iter().enumerate().rev() {
            pending.push((child_path(&path, step), child));
        }
    }
}

fn child_path(path: &[u32], step: usize) -> Vec<u32> {
    let mut child = path.to_vec();
    child.push(u32::try_from(step).expect("a term has fewer than 2^32 children"));
    child
}
