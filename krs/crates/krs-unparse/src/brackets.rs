//! Bracket insertion: the simple, linear algorithm of K's printers (`addBrackets.cpp` of the LLVM
//! backend, `AddBrackets.java` of the frontend).
//!
//! A child needs brackets when priority, associativity or sorts forbid it at its position, or when
//! it begins (ends) with a non-terminal and could be captured by the nearest production to its left
//! (right) that ends (begins) with a non-terminal. The algorithm is unsound by design, exactly as
//! K's: it is what `krun --output pretty` and `kast --output program` use. Injections are removed.

use std::cell::RefCell;
use std::collections::BTreeSet;

use k_rust::kore::ast::Sort;

use crate::data::PrintData;
use crate::node::{App, Node, Sym};
use crate::stack::guarded;

const BARE_LEFT: u8 = 1;
const BARE_RIGHT: u8 = 2;

/// What to do when a child needs brackets and its sort has no bracket production. Either way
/// the child's sort is kept ([`Brackets::unbracketed`]): the text is not what the grammar of a
/// program reads as the term.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Fallback {
    /// `kprint`: K's default bracket `( .. )`, which no production of the definition declares.
    Parentheses,
    /// `kast --output program`: print the child as it is.
    Nothing,
}

pub(crate) struct Brackets<'a> {
    data: &'a PrintData,
    fallback: Fallback,
    /// The sorts of the children that needed a bracket no production of the definition gives,
    /// by K name.
    unbracketed: RefCell<BTreeSet<String>>,
}

/// `get_nt_position_in_prod`: the item index of the `position`-th non-terminal.
pub(crate) fn item_position(terminals: &[u8], position: usize) -> usize {
    let mut nonterminal = 0;
    for (index, item) in terminals.iter().enumerate() {
        if *item == b'0' {
            if nonterminal == position {
                return index;
            }
            nonterminal += 1;
        }
    }
    terminals.len()
}

fn terminal_at(terminals: &[u8], position: Option<usize>) -> bool {
    position.is_some_and(|position| terminals.get(position) == Some(&b'1'))
}

impl<'a> Brackets<'a> {
    pub fn new(data: &'a PrintData, fallback: Fallback) -> Self {
        Self {
            data,
            fallback,
            unbracketed: RefCell::new(BTreeSet::new()),
        }
    }

    /// The sorts of the children the fallback printed: where priority, associativity or a sort
    /// requires a bracket around a child and no bracket production of a sort the position admits
    /// takes the child's sort. With [`Fallback::Parentheses`] they are grouped in K's default
    /// bracket ([`crate::Printed::grouped`]), with [`Fallback::Nothing`] printed bare
    /// ([`crate::Warning::Ungrouped`]).
    pub fn unbracketed(self) -> BTreeSet<String> {
        self.unbracketed.into_inner()
    }

    /// `sym`'s production items, `1` a terminal and `0` a non-terminal. A list's last element
    /// prints as the element alone, and the empty list as no text ([`crate::user_list`]).
    fn terminals(&self, sym: &Sym) -> Option<&'a [u8]> {
        match sym.name.as_str() {
            crate::user_list::LAST => Some(b"0"),
            crate::user_list::EMPTY => Some(b""),
            name => self.data.terminals.get(name).map(String::as_bytes),
        }
    }

    /// The fixity of the `position`-th argument within `sym`'s production.
    fn argument_fixity(&self, position: usize, sym: &Sym) -> u8 {
        let Some(terminals) = self.terminals(sym) else {
            return 0;
        };
        let at = item_position(terminals, position);
        let mut fixity = 0;
        if !terminal_at(terminals, at.checked_add(1)) {
            fixity |= BARE_RIGHT;
        }
        if !terminal_at(terminals, at.checked_sub(1)) {
            fixity |= BARE_LEFT;
        }
        fixity
    }

    /// Whether `sym`'s production begins and ends with a non-terminal.
    fn fixity(&self, sym: &Sym) -> u8 {
        let Some(terminals) = self.terminals(sym) else {
            return 0;
        };
        let mut fixity = 0;
        if terminals.first() == Some(&b'0') {
            fixity |= BARE_LEFT;
        }
        if terminals.last() == Some(&b'0') {
            fixity |= BARE_RIGHT;
        }
        fixity
    }

    fn is_priority_wrong(&self, outer: Applied<'_>, inner: Applied<'_>, position: usize) -> bool {
        let outer_name = outer.sym.name.as_str();
        let inner_name = inner.sym.name.as_str();
        if let (Some(inner_sort), Some(outer_sort)) = (
            return_sort(inner),
            argument_sort(outer.sym, position, outer.args.first().and_then(Node::sort)),
        ) && !self.data.less_than_eq(&inner_sort, &outer_sort)
        {
            return true;
        }
        if self
            .data
            .priorities
            .get(outer_name)
            .is_some_and(|lower| lower.contains(inner_name))
        {
            return true;
        }
        let Some(terminals) = self.terminals(outer.sym) else {
            return false;
        };
        let at = item_position(terminals, position);
        if self
            .data
            .left_assoc
            .get(outer_name)
            .is_some_and(|names| names.contains(inner_name))
            && at + 1 == terminals.len()
        {
            return true;
        }
        self.data
            .right_assoc
            .get(outer_name)
            .is_some_and(|names| names.contains(inner_name))
            && at == 0
    }

    fn requires_bracket(
        &self,
        outer: Applied<'_>,
        left_capture: Option<Applied<'_>>,
        right_capture: Option<Applied<'_>>,
        inner: &Node,
        position: usize,
    ) -> bool {
        let Node::App(inner) = inner else {
            return false;
        };
        let inner = Applied::of(inner);
        let inner_name = inner.sym.name.as_str();
        if inner_name == outer.sym.name && self.data.assoc.contains(inner_name) {
            return false;
        }
        if inner_name == "\\dv" {
            return false;
        }
        if self.argument_fixity(position, outer.sym) == 0 {
            return false;
        }
        if self.is_priority_wrong(outer, inner, position) {
            return true;
        }
        if self.terminals(inner.sym) == Some(b"0".as_slice()) {
            return false;
        }
        let inner_fixity = self.fixity(inner.sym);
        if inner_fixity & BARE_RIGHT != 0
            && let Some(capture) = right_capture
        {
            let inverse =
                self.is_priority_wrong(inner, capture, inner.args.len().saturating_sub(1));
            if !inverse && self.fixity(capture.sym) & BARE_LEFT != 0 {
                return true;
            }
        }
        if inner_fixity & BARE_LEFT != 0
            && let Some(capture) = left_capture
        {
            let inverse = self.is_priority_wrong(inner, capture, 0);
            return !inverse && self.fixity(capture.sym) & BARE_RIGHT != 0;
        }
        false
    }

    /// The symbol of the bracket around `inner`, the `position`-th child of `outer`, which
    /// needs one: a bracket production of the definition, or the fallback's; `None` where the
    /// fallback prints the child as it is.
    fn bracket(&self, inner: &Node, outer: Applied<'_>, position: usize) -> Option<Sym> {
        let outer_sort =
            argument_sort(outer.sym, position, outer.args.first().and_then(Node::sort));
        let inner_sort = match inner {
            Node::App(app) => return_sort(Applied::of(app)),
            _ => inner.sort().cloned(),
        };
        if let (Some(outer_sort), Some(inner_sort)) = (&outer_sort, &inner_sort) {
            for (sort, symbols) in &self.data.brackets {
                if !self.data.less_than_eq(sort, outer_sort) {
                    continue;
                }
                for symbol in symbols {
                    if symbol
                        .argument
                        .as_ref()
                        .is_some_and(|argument| self.data.less_than_eq(inner_sort, argument))
                    {
                        let mut sym = Sym::new(symbol.name.clone(), Vec::new());
                        sym.arguments = symbol.argument.iter().cloned().collect();
                        sym.sort = Some(sort.clone());
                        return Some(sym);
                    }
                }
            }
        }
        self.unbracketed
            .borrow_mut()
            .insert(sort_name(inner_sort.as_ref()));
        match self.fallback {
            Fallback::Nothing => None,
            Fallback::Parentheses => {
                let mut sym = Sym::new("bracket", Vec::new());
                sym.sort = inner_sort;
                Some(sym)
            }
        }
    }

    /// `add_brackets(t, previous_left_capture, previous_right_capture)`.
    ///
    /// `node` is read where it stands and each of its nodes is written to the result once, so
    /// the pass takes time and memory linear in the size of `node`.
    /// `node` with every bracket needed in context `(left_capture, right_capture)`, returning
    /// `Err(depth)` if `max_depth` is `Some(limit)` and recursion/output depth would exceed `limit`.
    pub fn try_add(
        &self,
        node: &Node,
        left_capture: Option<Applied<'_>>,
        right_capture: Option<Applied<'_>>,
        max_depth: Option<usize>,
    ) -> Result<Node, usize> {
        self.add_at(node, left_capture, right_capture, 1, max_depth)
    }

    fn add_at(
        &self,
        node: &Node,
        left_capture: Option<Applied<'_>>,
        right_capture: Option<Applied<'_>>,
        depth: usize,
        max_depth: Option<usize>,
    ) -> Result<Node, usize> {
        if max_depth.is_some_and(|limit| depth > limit) {
            return Err(depth);
        }
        match node {
            Node::App(app) => {
                self.add_applied_at(Applied::of(app), left_capture, right_capture, depth, max_depth)
            }
            leaf => Ok(leaf.clone()),
        }
    }

    /// [`Self::try_add`] of the application `outer`.
    fn add_applied_at(
        &self,
        outer: Applied<'_>,
        left_capture: Option<Applied<'_>>,
        right_capture: Option<Applied<'_>>,
        depth: usize,
        max_depth: Option<usize>,
    ) -> Result<Node, usize> {
        if max_depth.is_some_and(|limit| depth > limit) {
            return Err(depth);
        }
        if outer.sym.name == "\\dv" || outer.sym.name == crate::instance::KORE_TEXT {
            return Ok(Node::app(outer.sym.clone(), outer.args.to_vec()));
        }
        let outer_fixity = self.fixity(outer.sym);
        let last = outer.args.len().saturating_sub(1);
        let mut args = Vec::with_capacity(outer.args.len());
        for (position, inner) in outer.args.iter().enumerate() {
            let left = if position == 0 && outer_fixity & BARE_LEFT != 0 {
                left_capture
            } else {
                Some(outer)
            };
            let right = if position == last && outer_fixity & BARE_RIGHT != 0 {
                right_capture
            } else {
                Some(outer)
            };
            // An injection prints as its argument.
            let mut inner = inner;
            while let Node::App(app) = inner
                && app.sym.name == "inj"
                && let Some(child) = app.args.first()
            {
                inner = child;
            }
            let bracket = if self.requires_bracket(outer, left, right, inner, position) {
                self.bracket(inner, outer, position)
            } else {
                None
            };
            let child = guarded(|| match &bracket {
                // The bracket's application of the child, which it borrows.
                Some(sym) => self.add_applied_at(
                    Applied {
                        sym,
                        args: std::slice::from_ref(inner),
                    },
                    left,
                    right,
                    depth + 1,
                    max_depth,
                ),
                None => self.add_at(inner, left, right, depth + 1, max_depth),
            })?;
            args.push(child);
        }
        Ok(Node::app(outer.sym.clone(), args))
    }
}

/// An application read where it stands: a node of the term, or a bracket's application of a
/// child of the term, which no node holds.
#[derive(Clone, Copy)]
pub(crate) struct Applied<'n> {
    sym: &'n Sym,
    args: &'n [Node],
}

impl<'n> Applied<'n> {
    const fn of(app: &'n App) -> Self {
        Self {
            sym: &app.sym,
            args: app.args.as_slice(),
        }
    }
}

const SAME_SORT_CONNECTIVES: &[&str] = &[
    "\\and",
    "\\not",
    "\\or",
    "\\implies",
    "\\iff",
    "\\ceil",
    "\\floor",
    "\\equals",
    "\\in",
    "\\next",
    "\\rewrites",
    "weakAlwaysFinally",
    "weakExistsFinally",
    "allPathGlobally",
];

/// The K name of `sort`, a KORE sort (`Map` for `SortMap{}`).
pub(crate) fn sort_name(sort: Option<&Sort>) -> String {
    match sort {
        Some(Sort::Application { name, arguments }) if arguments.is_empty() => name
            .strip_prefix("Sort")
            .map_or_else(|| name.clone(), crate::format::decode_kore),
        Some(sort) => sort.to_string(),
        None => "a term of no known sort".to_owned(),
    }
}

/// `get_arg_sort`: the sort expected at argument `position` of `sym`.
fn argument_sort(sym: &Sym, position: usize, first_argument: Option<&Sort>) -> Option<Sort> {
    if !sym.is_builtin() {
        return sym.arguments.get(position).cloned();
    }
    let name = sym.name.as_str();
    if SAME_SORT_CONNECTIVES.contains(&name) {
        return sym.formals.first().cloned();
    }
    match name {
        "\\forall" | "\\exists" if position == 0 => first_argument.cloned(),
        "\\forall" | "\\exists" => sym.formals.first().cloned(),
        "\\mu" | "\\nu" => first_argument.cloned(),
        _ => None,
    }
}

/// `get_return_sort`: the sort of an application.
fn return_sort(app: Applied<'_>) -> Option<Sort> {
    let sym = app.sym;
    if !sym.is_builtin() {
        return sym.sort.clone();
    }
    match sym.name.as_str() {
        "\\top" | "\\bottom" | "\\and" | "\\not" | "\\or" | "\\implies" | "\\iff" | "\\exists"
        | "\\forall" | "\\next" | "\\rewrites" | "weakAlwaysFinally" | "weakExistsFinally"
        | "allPathGlobally" => sym.formals.first().cloned(),
        "\\ceil" | "\\floor" | "\\equals" | "\\in" => sym.formals.get(1).cloned(),
        "\\mu" | "\\nu" => app.args.first().and_then(Node::sort).cloned(),
        _ => None,
    }
}
