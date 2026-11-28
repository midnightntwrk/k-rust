//! ```toml algorithm
//! id = "kore.pattern.walk"
//! name = "explicit-stack traversal and rebuilding of KORE patterns"
//! sites = ["children", "for_each_post_order", "rebuild", "clone_node", "take_children"]
//! variable = "p = pattern nodes"
//! counters = []
//! no_counter = "pattern traversal has no dedicated counter"
//! span = "none"
//!
//! [[cost]]
//! mode = "one traversal"
//! bound = "O(|p|)"
//! ```
//!
//! One traversal of [`Pattern`] (children in field order, post-order visit with an explicit
//! stack, and rebuild) and the walkers derived from it. Each traversal visits every pattern
//! node once, and a derived walker that collects variables adds one ordered-set insertion per
//! variable node.

use std::collections::{BTreeMap, BTreeSet};

use super::ast::{Pattern, Sort, Symbol, Variable, VariableKind};

pub fn children(pattern: &Pattern) -> Vec<&Pattern> {
    match pattern {
        Pattern::Application { arguments, .. }
        | Pattern::And { arguments, .. }
        | Pattern::Or { arguments, .. }
        | Pattern::AssociativeApplication { arguments, .. } => arguments.iter().collect(),
        Pattern::Not { argument, .. }
        | Pattern::Next { argument, .. }
        | Pattern::Ceil { argument, .. }
        | Pattern::Floor { argument, .. } => vec![argument],
        Pattern::Implies { left, right, .. }
        | Pattern::Iff { left, right, .. }
        | Pattern::Rewrites { left, right, .. }
        | Pattern::Equals { left, right, .. }
        | Pattern::In { left, right, .. } => vec![left, right],
        Pattern::Exists { body, .. }
        | Pattern::Forall { body, .. }
        | Pattern::Mu { body, .. }
        | Pattern::Nu { body, .. } => vec![body],
        Pattern::String(_)
        | Pattern::Variable(_)
        | Pattern::Top { .. }
        | Pattern::Bottom { .. }
        | Pattern::DomainValue { .. } => Vec::new(),
    }
}

pub fn for_each_post_order(pattern: &Pattern, mut visit: impl FnMut(&Pattern)) {
    let mut work = vec![(pattern, false)];
    // Invariant: `visit` has seen, in post-order, every node whose `(pattern, true)` entry was popped, and `work` holds the remaining entries in reverse visit order; each node is pushed once as `(pattern, false)` and once as `(pattern, true)`, so `work` empties after 2 * |pattern| pops.
    while let Some((pattern, complete)) = work.pop() {
        if complete {
            visit(pattern);
            continue;
        }
        work.push((pattern, true));
        let children = children(pattern);
        work.extend(children.into_iter().rev().map(|child| (child, false)));
    }
}

pub fn rebuild<T>(root: &Pattern, mut build: impl FnMut(&Pattern, Vec<T>) -> T) -> T {
    struct Frame<'a, T> {
        pattern: &'a Pattern,
        children: Vec<&'a Pattern>,
        next: usize,
        built: Vec<T>,
    }

    impl<'a, T> Frame<'a, T> {
        fn new(pattern: &'a Pattern) -> Self {
            Self {
                pattern,
                children: children(pattern),
                next: 0,
                built: Vec::new(),
            }
        }
    }

    let mut stack = vec![Frame::new(root)];
    // Invariant: `stack` holds one `Frame` per node on the path from `root` to the current node, and each frame's `built` holds the values of its finished children in order; each node's frame is pushed once and popped once, so the loop returns the value of `root` after |root| pops.
    loop {
        let frame = stack
            .last_mut()
            .expect("the root frame remains until return");
        if let Some(child) = frame.children.get(frame.next).copied() {
            frame.next += 1;
            stack.push(Frame::new(child));
            continue;
        }

        let frame = stack.pop().expect("the completed frame is present");
        let value = build(frame.pattern, frame.built);
        if let Some(parent) = stack.last_mut() {
            parent.built.push(value);
        } else {
            return value;
        }
    }
}

/// `pattern`'s own node with `children` in place of its children, in [`children`]'s order: the
/// step [`rebuild`] takes at a node it leaves as it is.
pub fn clone_node(pattern: &Pattern, children: Vec<Pattern>) -> Pattern {
    let mut children = children.into_iter();
    let mut child = || {
        Box::new(
            children
                .next()
                .expect("the traversal supplies every pattern child"),
        )
    };
    match pattern {
        Pattern::String(value) => Pattern::String(value.clone()),
        Pattern::Variable(variable) => Pattern::Variable(variable.clone()),
        Pattern::Application { symbol, .. } => Pattern::Application {
            symbol: symbol.clone(),
            arguments: children.collect(),
        },
        Pattern::Top { sort } => Pattern::Top { sort: sort.clone() },
        Pattern::Bottom { sort } => Pattern::Bottom { sort: sort.clone() },
        Pattern::And { sort, .. } => Pattern::And {
            sort: sort.clone(),
            arguments: children.collect(),
        },
        Pattern::Or { sort, .. } => Pattern::Or {
            sort: sort.clone(),
            arguments: children.collect(),
        },
        Pattern::Not { sort, .. } => Pattern::Not {
            sort: sort.clone(),
            argument: child(),
        },
        Pattern::Next { sort, .. } => Pattern::Next {
            sort: sort.clone(),
            argument: child(),
        },
        Pattern::Implies { sort, .. } => Pattern::Implies {
            sort: sort.clone(),
            left: child(),
            right: child(),
        },
        Pattern::Iff { sort, .. } => Pattern::Iff {
            sort: sort.clone(),
            left: child(),
            right: child(),
        },
        Pattern::Rewrites { sort, .. } => Pattern::Rewrites {
            sort: sort.clone(),
            left: child(),
            right: child(),
        },
        Pattern::Exists { sort, variable, .. } => Pattern::Exists {
            sort: sort.clone(),
            variable: variable.clone(),
            body: child(),
        },
        Pattern::Forall { sort, variable, .. } => Pattern::Forall {
            sort: sort.clone(),
            variable: variable.clone(),
            body: child(),
        },
        Pattern::Mu { variable, .. } => Pattern::Mu {
            variable: variable.clone(),
            body: child(),
        },
        Pattern::Nu { variable, .. } => Pattern::Nu {
            variable: variable.clone(),
            body: child(),
        },
        Pattern::Ceil {
            operand_sort,
            result_sort,
            ..
        } => Pattern::Ceil {
            operand_sort: operand_sort.clone(),
            result_sort: result_sort.clone(),
            argument: child(),
        },
        Pattern::Floor {
            operand_sort,
            result_sort,
            ..
        } => Pattern::Floor {
            operand_sort: operand_sort.clone(),
            result_sort: result_sort.clone(),
            argument: child(),
        },
        Pattern::Equals {
            operand_sort,
            result_sort,
            ..
        } => Pattern::Equals {
            operand_sort: operand_sort.clone(),
            result_sort: result_sort.clone(),
            left: child(),
            right: child(),
        },
        Pattern::In {
            operand_sort,
            result_sort,
            ..
        } => Pattern::In {
            operand_sort: operand_sort.clone(),
            result_sort: result_sort.clone(),
            left: child(),
            right: child(),
        },
        Pattern::DomainValue { sort, value } => Pattern::DomainValue {
            sort: sort.clone(),
            value: value.clone(),
        },
        Pattern::AssociativeApplication {
            associativity,
            symbol,
            ..
        } => Pattern::AssociativeApplication {
            associativity: *associativity,
            symbol: symbol.clone(),
            arguments: children.collect(),
        },
    }
}

pub(crate) fn take_children(pattern: &mut Pattern) -> Vec<Pattern> {
    fn take_box(pattern: &mut Box<Pattern>) -> Pattern {
        std::mem::replace(pattern.as_mut(), Pattern::String(String::new().into()))
    }

    match pattern {
        Pattern::Application { arguments, .. }
        | Pattern::And { arguments, .. }
        | Pattern::Or { arguments, .. }
        | Pattern::AssociativeApplication { arguments, .. } => std::mem::take(arguments),
        Pattern::Not { argument, .. }
        | Pattern::Next { argument, .. }
        | Pattern::Ceil { argument, .. }
        | Pattern::Floor { argument, .. } => vec![take_box(argument)],
        Pattern::Implies { left, right, .. }
        | Pattern::Iff { left, right, .. }
        | Pattern::Rewrites { left, right, .. }
        | Pattern::Equals { left, right, .. }
        | Pattern::In { left, right, .. } => vec![take_box(left), take_box(right)],
        Pattern::Exists { body, .. }
        | Pattern::Forall { body, .. }
        | Pattern::Mu { body, .. }
        | Pattern::Nu { body, .. } => vec![take_box(body)],
        Pattern::String(_)
        | Pattern::Variable(_)
        | Pattern::Top { .. }
        | Pattern::Bottom { .. }
        | Pattern::DomainValue { .. } => Vec::new(),
    }
}

impl Pattern {
    pub fn variables(&self) -> BTreeSet<Variable> {
        let mut result = BTreeSet::new();
        for_each_post_order(self, |pattern| match pattern {
            Pattern::Variable(variable) => {
                result.insert(variable.clone());
            }
            Pattern::Exists { variable, .. }
            | Pattern::Forall { variable, .. }
            | Pattern::Mu { variable, .. }
            | Pattern::Nu { variable, .. } => {
                result.insert((**variable).clone());
            }
            _ => {}
        });
        result
    }

    pub fn variable_occurrences(&self) -> BTreeMap<(VariableKind, String), usize> {
        let mut result = BTreeMap::new();
        for_each_post_order(self, |pattern| match pattern {
            Pattern::Variable(variable) => {
                *result
                    .entry((variable.kind, variable.name.clone()))
                    .or_default() += 1;
            }
            Pattern::Exists { variable, .. }
            | Pattern::Forall { variable, .. }
            | Pattern::Mu { variable, .. }
            | Pattern::Nu { variable, .. } => {
                *result
                    .entry((variable.kind, variable.name.clone()))
                    .or_default() += 1;
            }
            _ => {}
        });
        result
    }

    pub fn free_variables(&self) -> BTreeSet<Variable> {
        enum Step<'a> {
            Enter(&'a Pattern),
            Leave(&'a Variable),
        }

        let mut result = BTreeSet::new();
        let mut bound = BTreeMap::<&Variable, usize>::new();
        let mut work = vec![Step::Enter(self)];
        // Invariant: `bound` counts, per variable, the binders entered and not yet left, and `result` holds every `Variable` node entered while not in `bound`; each node is entered once and each binder pushes one `Leave` below its children, so `work` empties.
        while let Some(step) = work.pop() {
            match step {
                Step::Leave(variable) => {
                    let count = bound
                        .get_mut(variable)
                        .expect("a binder remains active until its leave step");
                    *count -= 1;
                    if *count == 0 {
                        bound.remove(variable);
                    }
                }
                Step::Enter(pattern) => {
                    if let Pattern::Variable(variable) = pattern
                        && !bound.contains_key(variable)
                    {
                        result.insert(variable.clone());
                    }
                    let binder = match pattern {
                        Pattern::Exists { variable, .. }
                        | Pattern::Forall { variable, .. }
                        | Pattern::Mu { variable, .. }
                        | Pattern::Nu { variable, .. } => Some(variable),
                        _ => None,
                    };
                    if let Some(variable) = binder {
                        *bound.entry(variable).or_default() += 1;
                        work.push(Step::Leave(variable));
                    }
                    work.extend(children(pattern).into_iter().rev().map(Step::Enter));
                }
            }
        }
        result
    }

    /// `self` with every free occurrence of `variable` replaced by `replacement`, or `None` when
    /// a binder of `self` binds `variable` or a free variable of `replacement`.
    ///
    /// Without such a binder no occurrence of `variable` is bound and no variable of
    /// `replacement` is captured where it is placed, so the result states of `replacement` what
    /// `self` states of `variable`. With one, renaming would be needed first; the caller decides
    /// instead of this function choosing names.
    pub fn substitute_free(&self, variable: &Variable, replacement: &Pattern) -> Option<Pattern> {
        let free = replacement.free_variables();
        let mut captured = false;
        for_each_post_order(self, |pattern| {
            if let Pattern::Exists {
                variable: bound, ..
            }
            | Pattern::Forall {
                variable: bound, ..
            }
            | Pattern::Mu {
                variable: bound, ..
            }
            | Pattern::Nu {
                variable: bound, ..
            } = pattern
            {
                captured |= **bound == *variable || free.contains(&**bound);
            }
        });
        if captured {
            return None;
        }
        Some(rebuild(self, |pattern, children| match pattern {
            Pattern::Variable(found) if found == variable => replacement.clone(),
            _ => clone_node(pattern, children),
        }))
    }

    /// Visit every sort that a node of `self` carries, node by node in post-order and, within a
    /// node, in field order: a variable's sort, an application's sort parameters, a connective's
    /// sort, a binder's sort and its bound variable's sort, the operand and result sorts of a
    /// predicate, and a domain value's sort. Sort arguments are not visited separately: a visited
    /// `Sort::Application` carries its own arguments.
    ///
    /// This is the one enumeration of the sorts each `Pattern` variant carries; its match is
    /// exhaustive, so a new variant must say which sorts it carries.
    pub fn for_each_sort(&self, mut visit: impl FnMut(&Sort)) {
        for_each_post_order(self, |pattern| match pattern {
            Pattern::String(_) => {}
            Pattern::Variable(variable) => visit(&variable.sort),
            Pattern::Application { symbol, .. }
            | Pattern::AssociativeApplication { symbol, .. } => {
                symbol.sort_parameters.iter().for_each(&mut visit);
            }
            Pattern::Top { sort }
            | Pattern::Bottom { sort }
            | Pattern::And { sort, .. }
            | Pattern::Or { sort, .. }
            | Pattern::Not { sort, .. }
            | Pattern::Next { sort, .. }
            | Pattern::Implies { sort, .. }
            | Pattern::Iff { sort, .. }
            | Pattern::Rewrites { sort, .. }
            | Pattern::DomainValue { sort, .. } => visit(sort),
            Pattern::Exists { sort, variable, .. } | Pattern::Forall { sort, variable, .. } => {
                visit(sort);
                visit(&variable.sort);
            }
            Pattern::Mu { variable, .. } | Pattern::Nu { variable, .. } => visit(&variable.sort),
            Pattern::Ceil {
                operand_sort,
                result_sort,
                ..
            }
            | Pattern::Floor {
                operand_sort,
                result_sort,
                ..
            }
            | Pattern::Equals {
                operand_sort,
                result_sort,
                ..
            }
            | Pattern::In {
                operand_sort,
                result_sort,
                ..
            } => {
                visit(operand_sort);
                visit(result_sort);
            }
        });
    }

    pub fn sort_variables(&self) -> BTreeSet<String> {
        let mut result = BTreeSet::new();
        self.for_each_sort(|sort| {
            let mut work = vec![sort];
            // Invariant: `result` holds every `Sort::Variable` popped so far and `work` holds unvisited subsorts of `sort`; each pop pushes only its direct arguments, so each subsort occurrence is popped once.
            while let Some(sort) = work.pop() {
                match sort {
                    Sort::Variable(name) => {
                        result.insert(name.clone());
                    }
                    Sort::Application { arguments, .. } => work.extend(arguments),
                }
            }
        });
        result
    }

    pub fn syntactic_sort(&self) -> Option<&Sort> {
        match self {
            Pattern::Variable(variable) => Some(&variable.sort),
            Pattern::Top { sort }
            | Pattern::Bottom { sort }
            | Pattern::And { sort, .. }
            | Pattern::Or { sort, .. }
            | Pattern::Not { sort, .. }
            | Pattern::Next { sort, .. }
            | Pattern::Implies { sort, .. }
            | Pattern::Iff { sort, .. }
            | Pattern::Rewrites { sort, .. }
            | Pattern::Exists { sort, .. }
            | Pattern::Forall { sort, .. } => Some(sort),
            Pattern::Ceil { result_sort, .. }
            | Pattern::Floor { result_sort, .. }
            | Pattern::Equals { result_sort, .. }
            | Pattern::In { result_sort, .. } => Some(result_sort),
            Pattern::DomainValue { sort, .. } => Some(sort),
            Pattern::String(_)
            | Pattern::Application { .. }
            | Pattern::Mu { .. }
            | Pattern::Nu { .. }
            | Pattern::AssociativeApplication { .. } => None,
        }
    }

    pub fn strip_exists(&self) -> &Pattern {
        let mut pattern = self;
        while let Pattern::Exists { body, .. } = pattern {
            pattern = body;
        }
        pattern
    }

    pub fn leading_existentials(&self) -> (&Pattern, Vec<&Variable>) {
        let mut pattern = self;
        let mut variables = Vec::new();
        while let Pattern::Exists { variable, body, .. } = pattern {
            variables.push(variable.as_ref());
            pattern = body;
        }
        (pattern, variables)
    }

    pub fn conjuncts_at(&self, sort: &Sort) -> Vec<&Pattern> {
        self.flatten_at(sort, true)
    }

    pub fn disjuncts_at(&self, sort: &Sort) -> Vec<&Pattern> {
        self.flatten_at(sort, false)
    }

    fn flatten_at(&self, sort: &Sort, conjunction: bool) -> Vec<&Pattern> {
        let mut result = Vec::new();
        let mut work = vec![self];
        // Invariant: `result` holds, left to right, the popped operands that are neither a matching `And`/`Or` at `sort` nor its unit, and `work` holds the unvisited operands in reverse order; each pop pushes only the direct arguments of a matching node, so each subpattern of `self` is popped at most once.
        while let Some(pattern) = work.pop() {
            let arguments = match pattern {
                Pattern::And {
                    sort: node_sort,
                    arguments,
                } if conjunction && node_sort == sort => Some(arguments),
                Pattern::Or {
                    sort: node_sort,
                    arguments,
                } if !conjunction && node_sort == sort => Some(arguments),
                Pattern::Top { sort: node_sort } if conjunction && node_sort == sort => continue,
                Pattern::Bottom { sort: node_sort } if !conjunction && node_sort == sort => {
                    continue;
                }
                _ => None,
            };
            if let Some(arguments) = arguments {
                work.extend(arguments.iter().rev());
            } else {
                result.push(pattern);
            }
        }
        result
    }

    /// The operands `conjuncts_at` returns, moved out of `self` instead of borrowed, so that a
    /// caller that consumes the conjunction does not hold it and a copy of its operands at once.
    pub fn into_conjuncts_at(self, sort: &Sort) -> Vec<Pattern> {
        self.into_flattened_at(sort, true)
    }

    /// The operands `disjuncts_at` returns, moved out of `self` instead of borrowed.
    pub fn into_disjuncts_at(self, sort: &Sort) -> Vec<Pattern> {
        self.into_flattened_at(sort, false)
    }

    fn into_flattened_at(self, sort: &Sort, conjunction: bool) -> Vec<Pattern> {
        let mut result = Vec::new();
        let mut work = vec![self];
        // Invariant: as in `flatten_at`, with ownership: `result` holds, left to right, the popped operands that are neither a matching `And`/`Or` at `sort` nor its unit, and `work` holds the unvisited operands in reverse order. A matching node's arguments are taken out of it (`Pattern` implements `Drop`, so they cannot be destructured out) and pushed; the emptied node is then dropped. So every operand is moved, never copied, and the output equals `flatten_at(sort, conjunction)` element by element.
        while let Some(mut pattern) = work.pop() {
            let arguments = match &mut pattern {
                Pattern::And {
                    sort: node_sort,
                    arguments,
                } if conjunction && node_sort == sort => Some(std::mem::take(arguments)),
                Pattern::Or {
                    sort: node_sort,
                    arguments,
                } if !conjunction && node_sort == sort => Some(std::mem::take(arguments)),
                Pattern::Top { sort: node_sort } if conjunction && node_sort == sort => continue,
                Pattern::Bottom { sort: node_sort } if !conjunction && node_sort == sort => {
                    continue;
                }
                _ => None,
            };
            if let Some(arguments) = arguments {
                work.extend(arguments.into_iter().rev());
            } else {
                result.push(pattern);
            }
        }
        result
    }

    pub fn find_application(
        &self,
        mut accept: impl FnMut(&Symbol, &[Pattern]) -> bool,
    ) -> Option<&Pattern> {
        let mut work = vec![(self, false)];
        // Invariant: no `Application` whose `(pattern, true)` entry was popped satisfies `accept`, and `work` holds the remaining entries in reverse post-order; each node is pushed once as `(pattern, false)` and once as `(pattern, true)`, so `work` empties after at most 2 * |self| pops.
        while let Some((pattern, complete)) = work.pop() {
            if complete {
                if let Pattern::Application { symbol, arguments } = pattern
                    && accept(symbol, arguments)
                {
                    return Some(pattern);
                }
            } else {
                work.push((pattern, true));
                work.extend(
                    children(pattern)
                        .into_iter()
                        .rev()
                        .map(|child| (child, false)),
                );
            }
        }
        None
    }
}

#[cfg(test)]
mod tests {
    use super::super::ast::{Associativity, Pattern, Sort, Symbol, Variable, VariableKind};

    fn sort(name: &str) -> Sort {
        Sort::Application {
            name: name.into(),
            arguments: Vec::new(),
        }
    }

    fn variable(sort_name: &str) -> Box<Variable> {
        Box::new(Variable {
            kind: VariableKind::Element,
            name: "X".into(),
            sort: sort(sort_name),
        })
    }

    /// A child that carries no sort, so a fixture's visited sorts are its own node's.
    fn leaf() -> Box<Pattern> {
        Box::new(Pattern::String("s".into()))
    }

    fn symbol(sort_names: &[&str]) -> Symbol {
        Symbol {
            name: "f".into(),
            sort_parameters: sort_names.iter().map(|name| sort(name)).collect(),
        }
    }

    /// The variant name of `pattern`; exhaustive, so a new variant fails to compile here until
    /// it is named and given a fixture below.
    fn variant(pattern: &Pattern) -> &'static str {
        match pattern {
            Pattern::String(_) => "String",
            Pattern::Variable(_) => "Variable",
            Pattern::Application { .. } => "Application",
            Pattern::Top { .. } => "Top",
            Pattern::Bottom { .. } => "Bottom",
            Pattern::And { .. } => "And",
            Pattern::Or { .. } => "Or",
            Pattern::Not { .. } => "Not",
            Pattern::Next { .. } => "Next",
            Pattern::Implies { .. } => "Implies",
            Pattern::Iff { .. } => "Iff",
            Pattern::Rewrites { .. } => "Rewrites",
            Pattern::Exists { .. } => "Exists",
            Pattern::Forall { .. } => "Forall",
            Pattern::Mu { .. } => "Mu",
            Pattern::Nu { .. } => "Nu",
            Pattern::Ceil { .. } => "Ceil",
            Pattern::Floor { .. } => "Floor",
            Pattern::Equals { .. } => "Equals",
            Pattern::In { .. } => "In",
            Pattern::DomainValue { .. } => "DomainValue",
            Pattern::AssociativeApplication { .. } => "AssociativeApplication",
        }
    }

    const VARIANTS: [&str; 22] = [
        "String",
        "Variable",
        "Application",
        "Top",
        "Bottom",
        "And",
        "Or",
        "Not",
        "Next",
        "Implies",
        "Iff",
        "Rewrites",
        "Exists",
        "Forall",
        "Mu",
        "Nu",
        "Ceil",
        "Floor",
        "Equals",
        "In",
        "DomainValue",
        "AssociativeApplication",
    ];

    /// One node of every variant, each with the sorts it carries in field order.
    fn fixtures() -> Vec<(Pattern, Vec<&'static str>)> {
        vec![
            (Pattern::String("s".into()), vec![]),
            (
                Pattern::Variable(*variable("SortVariable")),
                vec!["SortVariable"],
            ),
            (
                Pattern::Application {
                    symbol: symbol(&["SortApp1", "SortApp2"]),
                    arguments: vec![*leaf()],
                },
                vec!["SortApp1", "SortApp2"],
            ),
            (
                Pattern::Top {
                    sort: sort("SortTop"),
                },
                vec!["SortTop"],
            ),
            (
                Pattern::Bottom {
                    sort: sort("SortBottom"),
                },
                vec!["SortBottom"],
            ),
            (
                Pattern::And {
                    sort: sort("SortAnd"),
                    arguments: vec![*leaf()],
                },
                vec!["SortAnd"],
            ),
            (
                Pattern::Or {
                    sort: sort("SortOr"),
                    arguments: vec![*leaf()],
                },
                vec!["SortOr"],
            ),
            (
                Pattern::Not {
                    sort: sort("SortNot"),
                    argument: leaf(),
                },
                vec!["SortNot"],
            ),
            (
                Pattern::Next {
                    sort: sort("SortNext"),
                    argument: leaf(),
                },
                vec!["SortNext"],
            ),
            (
                Pattern::Implies {
                    sort: sort("SortImplies"),
                    left: leaf(),
                    right: leaf(),
                },
                vec!["SortImplies"],
            ),
            (
                Pattern::Iff {
                    sort: sort("SortIff"),
                    left: leaf(),
                    right: leaf(),
                },
                vec!["SortIff"],
            ),
            (
                Pattern::Rewrites {
                    sort: sort("SortRewrites"),
                    left: leaf(),
                    right: leaf(),
                },
                vec!["SortRewrites"],
            ),
            (
                Pattern::Exists {
                    sort: sort("SortExists"),
                    variable: variable("SortExistsVar"),
                    body: leaf(),
                },
                vec!["SortExists", "SortExistsVar"],
            ),
            (
                Pattern::Forall {
                    sort: sort("SortForall"),
                    variable: variable("SortForallVar"),
                    body: leaf(),
                },
                vec!["SortForall", "SortForallVar"],
            ),
            (
                Pattern::Mu {
                    variable: variable("SortMuVar"),
                    body: leaf(),
                },
                vec!["SortMuVar"],
            ),
            (
                Pattern::Nu {
                    variable: variable("SortNuVar"),
                    body: leaf(),
                },
                vec!["SortNuVar"],
            ),
            (
                Pattern::Ceil {
                    operand_sort: Box::new(sort("SortCeilOp")),
                    result_sort: sort("SortCeilRes"),
                    argument: leaf(),
                },
                vec!["SortCeilOp", "SortCeilRes"],
            ),
            (
                Pattern::Floor {
                    operand_sort: Box::new(sort("SortFloorOp")),
                    result_sort: sort("SortFloorRes"),
                    argument: leaf(),
                },
                vec!["SortFloorOp", "SortFloorRes"],
            ),
            (
                Pattern::Equals {
                    operand_sort: Box::new(sort("SortEqualsOp")),
                    result_sort: sort("SortEqualsRes"),
                    left: leaf(),
                    right: leaf(),
                },
                vec!["SortEqualsOp", "SortEqualsRes"],
            ),
            (
                Pattern::In {
                    operand_sort: Box::new(sort("SortInOp")),
                    result_sort: sort("SortInRes"),
                    left: leaf(),
                    right: leaf(),
                },
                vec!["SortInOp", "SortInRes"],
            ),
            (
                Pattern::DomainValue {
                    sort: sort("SortDv"),
                    value: "1".into(),
                },
                vec!["SortDv"],
            ),
            (
                Pattern::AssociativeApplication {
                    associativity: Associativity::Left,
                    symbol: symbol(&["SortAssoc"]),
                    arguments: vec![*leaf(), *leaf()],
                },
                vec!["SortAssoc"],
            ),
        ]
    }

    fn visited(pattern: &Pattern) -> Vec<Sort> {
        let mut result = Vec::new();
        pattern.for_each_sort(|sort| result.push(sort.clone()));
        result
    }

    #[test]
    fn for_each_sort_visits_the_sorts_of_every_pattern_variant() {
        let fixtures = fixtures();
        assert_eq!(
            fixtures
                .iter()
                .map(|(pattern, _)| variant(pattern))
                .collect::<Vec<_>>(),
            VARIANTS,
            "one fixture per Pattern variant"
        );
        for (pattern, expected) in &fixtures {
            assert_eq!(
                visited(pattern),
                expected.iter().map(|name| sort(name)).collect::<Vec<_>>(),
                "sorts of {}",
                variant(pattern)
            );
        }
    }

    #[test]
    fn for_each_sort_visits_nested_nodes_and_not_sort_arguments() {
        let parametric = Sort::Application {
            name: "SortList".into(),
            arguments: vec![sort("SortElement"), Sort::Variable("W".into())],
        };
        let pattern = Pattern::Not {
            sort: sort("SortOuter"),
            argument: Box::new(Pattern::Variable(Variable {
                kind: VariableKind::Element,
                name: "X".into(),
                sort: parametric.clone(),
            })),
        };
        assert_eq!(visited(&pattern), [parametric, sort("SortOuter")]);
    }

    /// Substitution replaces exactly the free occurrences of the variable, and refuses a pattern
    /// with a binder of the variable or of a variable of the replacement.
    #[test]
    fn substitution_replaces_free_occurrences_and_refuses_capture() {
        let x = *variable("SortInt");
        let y = Variable {
            name: "Y".into(),
            ..x.clone()
        };
        let application = |arguments: Vec<Pattern>| Pattern::Application {
            symbol: symbol(&[]),
            arguments,
        };
        let replacement = application(vec![Pattern::Variable(y.clone())]);
        let pattern = Pattern::And {
            sort: sort("SortInt"),
            arguments: vec![
                Pattern::Variable(x.clone()),
                application(vec![
                    Pattern::Variable(x.clone()),
                    Pattern::Variable(y.clone()),
                ]),
            ],
        };
        assert_eq!(
            pattern.substitute_free(&x, &replacement),
            Some(Pattern::And {
                sort: sort("SortInt"),
                arguments: vec![
                    replacement.clone(),
                    application(vec![replacement.clone(), Pattern::Variable(y.clone())]),
                ],
            })
        );
        for bound in [x.clone(), y.clone()] {
            let binder = Pattern::Exists {
                sort: sort("SortInt"),
                variable: Box::new(bound),
                body: Box::new(pattern.clone()),
            };
            assert_eq!(binder.substitute_free(&x, &replacement), None);
        }
    }
}
