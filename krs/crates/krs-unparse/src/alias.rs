//! Alias reversal: printing an alias's application where a term matches its clause's result.
//!
//! The arguments of every application are reversed first, each on a chain of its own. Then the
//! application, if its symbol heads the right-hand side of a macro axiom, is matched against each
//! `alias` and `alias-rec` axiom's right-hand side in `macros.kore` order, and the first that
//! reverses replaces it by its left-hand side under the match. A non-recursive alias applies at
//! most once on one chain; `macro` and `macro-rec` axioms are never reversed (a desugar is
//! one-way).
//!
//! A reversal is printed only if the printed alias application expands back to the term
//! ([`reversal`]):
//!
//! - every variable of the left-hand side must be bound, through the right-hand side's match or
//!   through a conjunction: a subterm the subject shares with the result reaches `macros.kore`
//!   conjoined with the variable the result names it by (`whole(box(\and(\dv("1"), V))) =
//!   tag(V)`), and the term at a conjunction must match every conjunct, so `tag(3)`, which gives
//!   `V` the value `3`, does not reverse there;
//! - the left-hand side under the match, matched against the clause's left-hand side, must give
//!   back the term through its right-hand side, compared by key but for the sort an injection at
//!   the root injects into (the position's): the reversal is verified by construction, for every
//!   shape of clause;
//! - a variable is bound only to a term of its sort, as expansion binds it.
//!
//! After a reversal only the nodes the left-hand side writes are reversed again, on the chain
//! that applied it: the values the match bound are already reversed. So a clause whose subject
//! writes a term its result matches (`fc(kk(1), x) => kk(x)`) prints `kk(5)` as `fc(kk(1), 5)`
//! and stops there.
//!
//! An axiom whose right-hand side is a variable is never reversed: emission writes a clause whose
//! subject holds its whole result (`cc(x, hold(x)) => hold(x)`) as `cc(X, \and(hold(X), W)) = W`,
//! whose right-hand side names no head and matches every term, so printing it would write every
//! term inside a larger one that holds it again.

use std::collections::{BTreeMap, BTreeSet};

use crate::data::{Macro, PrintData};
use crate::node::{App, BUILTINS, Node, Sym};
use crate::stack::guarded;
use k_rust::kore::ast::Sort;

/// How many reversals one chain may make before it is reported as unbounded and printed
/// unreversed.
pub(crate) const REVERSAL_BOUND: usize = 4096;

pub(crate) struct Reverser<'a> {
    data: &'a PrintData,
    macros: &'a [Macro],
    symbols: BTreeSet<&'a str>,
    max_depth: Option<usize>,
    /// Set when a chain of reversals reached [`REVERSAL_BOUND`]: the symbol whose reversal was cut off.
    pub exceeded: Option<String>,
}

type Substitution = BTreeMap<String, (Node, usize)>;

impl<'a> Reverser<'a> {
    pub fn new(data: &'a PrintData, macros: &'a [Macro]) -> Self {
        let symbols = macros
            .iter()
            .filter_map(|rule| rule.right.as_app().map(|app| app.sym.name.as_str()))
            .collect();
        Self {
            data,
            macros,
            symbols,
            max_depth: None,
            exceeded: None,
        }
    }

    pub const fn with_max_depth(mut self, max_depth: Option<usize>) -> Self {
        self.max_depth = max_depth;
        self
    }

    pub fn try_expand(&mut self, node: &Node) -> Result<Node, usize> {
        let (expanded, _) = self.expand_with(node, 1)?;
        Ok(expanded)
    }

    fn check_depth(&self, depth: usize) -> Result<(), usize> {
        if self.max_depth.is_some_and(|limit| depth > limit) {
            Err(depth)
        } else {
            Ok(())
        }
    }

    /// `node` with its arguments reversed, each on a chain of its own, and then itself,
    /// returning `(expanded_node, subtree_height)`.
    fn expand_with(&mut self, node: &Node, call_depth: usize) -> Result<(Node, usize), usize> {
        self.check_depth(call_depth)?;
        let Node::App(app) = node else {
            return Ok((node.clone(), 1));
        };
        let mut args = Vec::with_capacity(app.args.len());
        let mut max_child_height = 0usize;
        for argument in &app.args {
            let (expanded_arg, child_height) =
                guarded(|| self.expand_with(argument, call_depth + 1))?;
            max_child_height = max_child_height.max(child_height);
            args.push(expanded_arg);
        }
        let height = 1 + max_child_height;
        self.check_depth(height)?;
        self.check_depth(call_depth.saturating_sub(1).saturating_add(height))?;
        let applied = App {
            sym: app.sym.clone(),
            args,
        };
        self.reverse(applied, height, &BTreeSet::new(), 0, call_depth)
    }

    /// `applied`, whose arguments are reversed (and whose subtree height is `height`), replaced by
    /// the first reversal on the chain that applied `applied_rules` after `depth` reversals.
    fn reverse(
        &mut self,
        applied: App,
        height: usize,
        applied_rules: &BTreeSet<usize>,
        depth: usize,
        call_depth: usize,
    ) -> Result<(Node, usize), usize> {
        self.check_depth(call_depth)?;
        self.check_depth(height)?;
        self.check_depth(call_depth.saturating_sub(1).saturating_add(height))?;
        if !self.symbols.contains(applied.sym.name.as_str()) {
            return Ok((Node::App(applied), height));
        }
        let term = Node::App(applied);
        for (index, rule) in self.macros.iter().enumerate() {
            if !rule.reversible() {
                continue;
            }
            if !rule.recursive && applied_rules.contains(&index) {
                continue;
            }
            if let Some(limit) = self.max_depth {
                crate::stack::check_node_depth(&rule.right, limit)?;
                crate::stack::check_node_depth(&rule.left, limit)?;
            }
            let Some(substitution) = reversal(self.data, rule, &term, self.max_depth)? else {
                continue;
            };
            if depth >= REVERSAL_BOUND {
                if let Node::App(app) = &term {
                    self.exceeded.get_or_insert_with(|| app.sym.name.clone());
                }
                return Ok((term, height));
            }
            let mut chain = applied_rules.clone();
            chain.insert(index);
            return self.written(&rule.left, &substitution, &chain, depth + 1, call_depth + 1);
        }
        Ok((term, height))
    }

    /// The left-hand side `node` of a reversal under `substitution`, which [`reversal`] resolved:
    /// a variable's value as it is, since the match bound it to a reversed term, a conjunction's
    /// the value of a variable conjunct or else of its first conjunct, and each application the
    /// left-hand side writes rebuilt and reversed on `chain`.
    fn written(
        &mut self,
        node: &Node,
        substitution: &Substitution,
        chain: &BTreeSet<usize>,
        depth: usize,
        call_depth: usize,
    ) -> Result<(Node, usize), usize> {
        self.check_depth(call_depth)?;
        match node {
            Node::Var { name, .. } => {
                let (value, height) = substitution
                    .get(name)
                    .cloned()
                    .unwrap_or_else(|| (node.clone(), 1));
                self.check_depth(height)?;
                self.check_depth(call_depth.saturating_sub(1).saturating_add(height))?;
                Ok((value, height))
            }
            Node::Str(_) => Ok((node.clone(), 1)),
            Node::App(app) if is_conjunction(app) => {
                let conjunct = app
                    .args
                    .iter()
                    .find(|conjunct| matches!(conjunct, Node::Var { .. }))
                    .unwrap_or(&app.args[0]);
                self.written(conjunct, substitution, chain, depth, call_depth + 1)
            }
            Node::App(app) if app.sym.name == "\\dv" => {
                let height = crate::stack::node_depth(node);
                self.check_depth(height)?;
                Ok((node.clone(), height))
            }
            Node::App(app) => {
                let mut args = Vec::with_capacity(app.args.len());
                let mut max_child_height = 0usize;
                for argument in &app.args {
                    let (written_arg, child_height) = guarded(|| {
                        self.written(argument, substitution, chain, depth, call_depth + 1)
                    })?;
                    max_child_height = max_child_height.max(child_height);
                    args.push(written_arg);
                }
                let height = 1 + max_child_height;
                self.check_depth(height)?;
                self.check_depth(call_depth.saturating_sub(1).saturating_add(height))?;
                let rebuilt = App {
                    sym: app.sym.clone(),
                    args,
                };
                self.reverse(rebuilt, height, chain, depth, call_depth + 1)
            }
        }
    }
}

/// The substitution under which `rule` reverses `term`, or `None` if its printed left-hand side
/// would not expand back to `term`.
///
/// 1. The right-hand side matches `term`.
/// 2. Every conjunction of the left-hand side is resolved, until none is left: once one of its
///    conjuncts has a value under the substitution, every conjunct must match that value, which
///    binds their other variables. A conjunction none of whose conjuncts gets a value, or whose
///    conjuncts differ, is no reversal.
/// 3. The left-hand side under the substitution must bind every variable and write only
///    symbols, conjunctions and domain values (no other connective has one term to print).
/// 4. Verification by construction: that term, matched against the left-hand side, must give
///    back `term` through the right-hand side.
fn reversal(
    data: &PrintData,
    rule: &Macro,
    term: &Node,
    max_depth: Option<usize>,
) -> Result<Option<Substitution>, usize> {
    let mut substitution = Substitution::new();
    if !matches(data, &rule.right, term, &mut substitution, 1, max_depth)?
        || !writable(&rule.left, 1, max_depth)?
    {
        return Ok(None);
    }
    let mut pending = Vec::new();
    conjunctions(&rule.left, &mut pending, 1, max_depth)?;
    while !pending.is_empty() {
        let before = pending.len();
        let mut unresolved = Vec::new();
        for conjunction in pending {
            let mut resolved_value = None;
            for conjunct in &conjunction.args {
                if let Some((value, _)) = instantiate(conjunct, &substitution, 1, max_depth)? {
                    resolved_value = Some(value);
                    break;
                }
            }
            let Some(value) = resolved_value else {
                unresolved.push(conjunction);
                continue;
            };
            let mut all_match = true;
            for conjunct in &conjunction.args {
                if !matches(data, conjunct, &value, &mut substitution, 1, max_depth)? {
                    all_match = false;
                    break;
                }
            }
            if !all_match {
                return Ok(None);
            }
        }
        if unresolved.len() == before {
            return Ok(None);
        }
        pending = unresolved;
    }
    let Some((reversed, _)) = instantiate(&rule.left, &substitution, 1, max_depth)? else {
        return Ok(None);
    };
    let mut expansion = Substitution::new();
    if !matches(data, &rule.left, &reversed, &mut expansion, 1, max_depth)? {
        return Ok(None);
    }
    let Some((expanded, _)) = instantiate(&rule.right, &expansion, 1, max_depth)? else {
        return Ok(None);
    };
    Ok(same_value(data, &expanded, term, 1, max_depth)?.then_some(substitution))
}

/// Whether `expanded` is `term`, compared by key, but for the sort an injection at the root
/// injects into: a reversal replaces the term at its position, which injects the printed alias
/// into the position's sort, so `zeroAlias = inj{Int, Exp}(0)` prints `inj{Int, KItem}(0)`, the
/// alias's sort `Exp` being one the position (`KItem`) admits. An alias of a sort the position
/// does not admit (`Stmt` where a `Value` stands) is no term there.
fn same_value(
    data: &PrintData,
    expanded: &Node,
    term: &Node,
    depth: usize,
    max_depth: Option<usize>,
) -> Result<bool, usize> {
    if max_depth.is_some_and(|limit| depth > limit) {
        return Err(depth);
    }
    if let (Node::App(left), Node::App(right)) = (expanded, term)
        && left.sym.name == "inj"
        && right.sym.name == "inj"
    {
        let admitted = match (left.sym.formals.get(1), right.sym.formals.get(1)) {
            (Some(alias), Some(position)) => data.less_than_eq(alias, position),
            _ => false,
        };
        if !admitted
            || left.sym.formals.first() != right.sym.formals.first()
            || left.args.len() != right.args.len()
        {
            return Ok(false);
        }
        for (left, right) in left.args.iter().zip(&right.args) {
            if !same_term(data, left, right, depth + 1, max_depth)? {
                return Ok(false);
            }
        }
        return Ok(true);
    }
    same_term(data, expanded, term, depth, max_depth)
}

/// Whether `left` and `right` are one term: equal keys, but for domain values, which are equal
/// when they are one value of their sort ([`PrintData::same_domain_value`]): an axiom's `1.5` is
/// the state's `0.15000000000000000e1`.
fn same_term(
    data: &PrintData,
    left: &Node,
    right: &Node,
    depth: usize,
    max_depth: Option<usize>,
) -> Result<bool, usize> {
    if max_depth.is_some_and(|limit| depth > limit) {
        return Err(depth);
    }
    match (left, right) {
        (Node::App(left), Node::App(right))
            if left.sym.name == "\\dv" && right.sym.name == "\\dv" =>
        {
            Ok(same_domain_value(data, left, right))
        }
        (Node::App(left), Node::App(right)) => {
            if left.sym != right.sym
                || left.sym.formals != right.sym.formals
                || left.args.len() != right.args.len()
            {
                return Ok(false);
            }
            for (left, right) in left.args.iter().zip(&right.args) {
                if !guarded(|| same_term(data, left, right, depth + 1, max_depth))? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        (
            Node::Var {
                name: left_name,
                set: left_set,
                sort: left_sort,
            },
            Node::Var {
                name: right_name,
                set: right_set,
                sort: right_sort,
            },
        ) => Ok(left_name == right_name && left_set == right_set && left_sort == right_sort),
        (Node::Str(left), Node::Str(right)) => Ok(left == right),
        _ => Ok(false),
    }
}

/// Whether two `\dv` applications are one value of one sort.
fn same_domain_value(data: &PrintData, left: &App, right: &App) -> bool {
    match (
        left.sym.formals.as_slice(),
        right.sym.formals.as_slice(),
        left.args.as_slice(),
        right.args.as_slice(),
    ) {
        ([sort], [other], [Node::Str(left)], [Node::Str(right)]) if sort == other => {
            data.same_domain_value(sort, left, right)
        }
        _ => false,
    }
}

/// Whether `node` writes only variables, domain values, conjunctions and symbols' applications.
fn writable(node: &Node, depth: usize, max_depth: Option<usize>) -> Result<bool, usize> {
    if max_depth.is_some_and(|limit| depth > limit) {
        return Err(depth);
    }
    match node {
        Node::Var { .. } | Node::Str(_) => Ok(true),
        Node::App(app) => {
            if !(app.sym.name == "\\and"
                || app.sym.name == "\\dv"
                || !BUILTINS.contains(&app.sym.name.as_str()))
            {
                return Ok(false);
            }
            for argument in &app.args {
                if !writable(argument, depth + 1, max_depth)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
    }
}

/// The conjunctions of `node`, outermost first.
fn conjunctions<'n>(
    node: &'n Node,
    found: &mut Vec<&'n App>,
    depth: usize,
    max_depth: Option<usize>,
) -> Result<(), usize> {
    if max_depth.is_some_and(|limit| depth > limit) {
        return Err(depth);
    }
    if let Node::App(app) = node {
        if is_conjunction(app) {
            found.push(app);
        }
        for argument in &app.args {
            conjunctions(argument, found, depth + 1, max_depth)?;
        }
    }
    Ok(())
}

/// `node` under `substitution`, `None` while a variable of it is unbound; a conjunction is the
/// value of its first conjunct that has one ([`reversal`] checks that the others agree).
fn instantiate(
    node: &Node,
    substitution: &Substitution,
    depth: usize,
    max_depth: Option<usize>,
) -> Result<Option<(Node, usize)>, usize> {
    if max_depth.is_some_and(|limit| depth > limit) {
        return Err(depth);
    }
    match node {
        Node::Var { name, .. } => match substitution.get(name) {
            Some((value, height)) => {
                let total = depth.saturating_sub(1).saturating_add(*height);
                if max_depth.is_some_and(|limit| total > limit) {
                    return Err(total);
                }
                Ok(Some((value.clone(), *height)))
            }
            None => Ok(None),
        },
        Node::Str(_) => Ok(Some((node.clone(), 1))),
        Node::App(app) if is_conjunction(app) => {
            for conjunct in &app.args {
                if let Some(result) = instantiate(conjunct, substitution, depth + 1, max_depth)? {
                    return Ok(Some(result));
                }
            }
            Ok(None)
        }
        Node::App(app) => {
            let mut args = Vec::with_capacity(app.args.len());
            let mut max_child_height = 0usize;
            for argument in &app.args {
                let Some((arg, child_height)) =
                    guarded(|| instantiate(argument, substitution, depth + 1, max_depth))?
                else {
                    return Ok(None);
                };
                max_child_height = max_child_height.max(child_height);
                args.push(arg);
            }
            let height = 1 + max_child_height;
            if max_depth.is_some_and(|limit| height > limit) {
                return Err(height);
            }
            Ok(Some((
                Node::App(App {
                    sym: app.sym.clone(),
                    args,
                }),
                height,
            )))
        }
    }
}

/// The sort of `node` where it states one: a variable's, an injection's target, a domain
/// value's, or an instantiated symbol's result.
fn sort_of(node: &Node) -> Option<&Sort> {
    match node {
        Node::Var { sort, .. } => Some(sort),
        Node::Str(_) => None,
        Node::App(app) => match app.sym.name.as_str() {
            "inj" => app.sym.formals.get(1),
            "\\dv" => app.sym.formals.first(),
            _ => app.sym.sort.as_ref(),
        },
    }
}

/// `kore_pattern::matches`: syntactic matching of `pattern` against `subject`, where an injection
/// matches an injection between related sorts and an overloaded symbol matches its overload.
fn matches(
    data: &PrintData,
    pattern: &Node,
    subject: &Node,
    substitution: &mut Substitution,
    depth: usize,
    max_depth: Option<usize>,
) -> Result<bool, usize> {
    if max_depth.is_some_and(|limit| depth > limit) {
        return Err(depth);
    }
    match pattern {
        Node::Var { name, sort, .. } => {
            if let Some((bound, _)) = substitution.get(name) {
                return same_term(data, bound, subject, depth, max_depth);
            }
            // A variable binds a term of its sort or a subsort, as expansion binds it.
            if matches!(sort, Sort::Application { .. })
                && sort_of(subject)
                    .is_some_and(|subject_sort| !data.less_than_eq(subject_sort, sort))
            {
                return Ok(false);
            }
            let subject_height = crate::stack::node_depth(subject);
            if max_depth.is_some_and(|limit| subject_height > limit) {
                return Err(subject_height);
            }
            substitution.insert(name.clone(), (subject.clone(), subject_height));
            Ok(true)
        }
        Node::Str(text) => Ok(matches!(subject, Node::Str(other) if other == text)),
        Node::App(pattern_app) if is_conjunction(pattern_app) => {
            for conjunct in &pattern_app.args {
                if !matches(data, conjunct, subject, substitution, depth + 1, max_depth)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        Node::App(pattern_app) => {
            let Node::App(subject_app) = subject else {
                return Ok(false);
            };
            // A domain value matches the same value, however the subject spells it.
            if pattern_app.sym.name == "\\dv" && subject_app.sym.name == "\\dv" {
                return Ok(same_domain_value(data, pattern_app, subject_app));
            }
            if subject_app.sym != pattern_app.sym {
                return mismatched_symbols(
                    data,
                    pattern_app,
                    subject_app,
                    substitution,
                    depth,
                    max_depth,
                );
            }
            if subject_app.args.len() != pattern_app.args.len() {
                return Ok(false);
            }
            for (pattern, subject) in pattern_app.args.iter().zip(&subject_app.args) {
                if !guarded(|| matches(data, pattern, subject, substitution, depth + 1, max_depth))?
                {
                    return Ok(false);
                }
            }
            Ok(true)
        }
    }
}

fn injection(from: &k_rust::kore::ast::Sort, to: &k_rust::kore::ast::Sort, argument: Node) -> Node {
    let mut sym = Sym::new("inj", vec![from.clone(), to.clone()]);
    sym.arguments = vec![from.clone()];
    Node::app(sym, vec![argument])
}

fn mismatched_symbols(
    data: &PrintData,
    pattern: &App,
    subject: &App,
    substitution: &mut Substitution,
    depth: usize,
    max_depth: Option<usize>,
) -> Result<bool, usize> {
    if max_depth.is_some_and(|limit| depth > limit) {
        return Err(depth);
    }
    if subject.sym.name == "inj" && pattern.sym.name == "inj" {
        let (Some(subject_to), Some(pattern_to)) =
            (subject.sym.formals.get(1), pattern.sym.formals.get(1))
        else {
            return Ok(false);
        };
        if subject_to != pattern_to {
            return Ok(false);
        }
        let (Some(a), Some(b)) = (subject.sym.formals.first(), pattern.sym.formals.first()) else {
            return Ok(false);
        };
        let (Some(pattern_child), Some(subject_child)) =
            (pattern.args.first(), subject.args.first())
        else {
            return Ok(false);
        };
        if data
            .subsorts
            .get(b)
            .is_some_and(|supersorts| supersorts.contains(a))
        {
            let narrowed = injection(b, a, pattern_child.clone());
            return matches(
                data,
                &narrowed,
                subject_child,
                substitution,
                depth + 1,
                max_depth,
            );
        }
        if data
            .subsorts
            .get(a)
            .is_some_and(|supersorts| supersorts.contains(b))
        {
            let widened = injection(a, b, subject_child.clone());
            return matches(
                data,
                pattern_child,
                &widened,
                substitution,
                depth + 1,
                max_depth,
            );
        }
        return Ok(false);
    }
    if subject.sym.name != "inj" {
        return Ok(false);
    }
    let Some(Node::App(child)) = subject.args.first() else {
        return Ok(false);
    };
    if !data
        .overloads
        .get(&child.sym.name)
        .is_some_and(|overloads| overloads.contains(&pattern.sym.name))
    {
        return Ok(false);
    }
    let mut greater = App {
        sym: pattern.sym.clone(),
        args: Vec::with_capacity(pattern.args.len()),
    };
    for index in 0..pattern.args.len() {
        let (Some(wide), Some(narrow), Some(argument)) = (
            pattern.sym.arguments.get(index),
            child.sym.arguments.get(index),
            child.args.get(index),
        ) else {
            return Ok(false);
        };
        if wide == narrow {
            greater.args.push(argument.clone());
        } else {
            greater.args.push(injection(narrow, wide, argument.clone()));
        }
    }
    matches(
        data,
        &Node::App(pattern.clone()),
        &Node::App(greater),
        substitution,
        depth + 1,
        max_depth,
    )
}

/// Whether `app` is a conjunction of patterns, `\and{S}(P, Q, ..)`: a term matches it when it
/// matches every conjunct.
fn is_conjunction(app: &App) -> bool {
    app.sym.name == "\\and" && !app.args.is_empty()
}
