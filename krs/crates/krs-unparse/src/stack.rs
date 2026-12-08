//! Native stack for the passes that descend a term one level per level of it.
//!
//! K bounds no term's depth, and a collection a run built is as deep as it is long: a list cell
//! of 100,000 items is a concatenation nested 100,000 levels. A pass that recurses into its
//! term therefore calls [`guarded`] at every level: the level runs on the current stack while at
//! least [`RED_ZONE`] of it remains, and otherwise on a fresh segment of [`SEGMENT`] bytes, which
//! `stacker` maps for the duration of the level. A segment is address space whose pages are
//! committed only as they are used, so a print's depth is bounded by memory, not by the thread
//! it runs on.
//!
//! The check is a thread-local read and a comparison per level. On wasm32 the engine's stack
//! limit is invisible to the module and its stack cannot be switched, so the work runs on the
//! current stack unchanged.

use k_rust::kore::ast::{Pattern, Sort};

use crate::node::Node;

/// Default maximum unparse recursion depth enforced on `wasm32` targets, where `stacker` cannot
/// grow the native stack.
pub const DEFAULT_WASM_MAX_DEPTH: usize = 256;

/// The stack that must remain for one more level: more than the frames any pass of this crate
/// pushes between two guards, in any build (the formatter's, which interprets a production's
/// format between an application and its arguments, takes the most).
#[cfg(not(target_family = "wasm"))]
const RED_ZONE: usize = 256 * 1024;

/// The size of each segment mapped when less than [`RED_ZONE`] remains.
#[cfg(not(target_family = "wasm"))]
const SEGMENT: usize = 16 * 1024 * 1024;

/// Run `work`, one level of a recursion over a term of any depth, with at least [`RED_ZONE`] of
/// native stack, on a fresh segment when the current stack has less.
#[inline]
pub(crate) fn guarded<T>(work: impl FnOnce() -> T) -> T {
    #[cfg(not(target_family = "wasm"))]
    {
        stacker::maybe_grow(RED_ZONE, SEGMENT, work)
    }
    #[cfg(target_family = "wasm")]
    {
        work()
    }
}

/// Iteratively checks that the nesting depth of `sort` does not exceed `max_depth`.
pub(crate) fn check_sort_depth(sort: &Sort, max_depth: usize) -> Result<(), usize> {
    let mut stack = vec![(sort, 1usize)];
    while let Some((current, depth)) = stack.pop() {
        if depth > max_depth {
            return Err(depth);
        }
        if let Sort::Application { arguments, .. } = current {
            for argument in arguments {
                stack.push((argument, depth + 1));
            }
        }
    }
    Ok(())
}

/// Iteratively checks that the effective nesting depth of `pattern` (including sort arguments and
/// binary expansion of n-ary `\and`, `\or`, and associative applications) does not exceed
/// `max_depth`.
///
/// Uses an explicit heap stack so maliciously deep inputs fail cleanly before any recursive pass
/// runs on the call stack.
pub(crate) fn check_pattern_depth(pattern: &Pattern, max_depth: usize) -> Result<(), usize> {
    let mut stack = vec![(pattern, 1usize)];
    while let Some((current, depth)) = stack.pop() {
        if depth > max_depth {
            return Err(depth);
        }
        match current {
            Pattern::String(_) => {}
            Pattern::Variable(variable) => {
                check_sort_depth(&variable.sort, max_depth)?;
            }
            Pattern::Top { sort } | Pattern::Bottom { sort } => {
                check_sort_depth(sort, max_depth)?;
            }
            Pattern::DomainValue { sort, .. } => {
                check_sort_depth(sort, max_depth)?;
                if depth + 1 > max_depth {
                    return Err(depth + 1);
                }
            }
            Pattern::Application { symbol, arguments } => {
                for sort in &symbol.sort_parameters {
                    check_sort_depth(sort, max_depth)?;
                }
                for argument in arguments {
                    stack.push((argument, depth + 1));
                }
            }
            Pattern::And {
                sort, arguments, ..
            }
            | Pattern::Or {
                sort, arguments, ..
            } => {
                check_sort_depth(sort, max_depth)?;
                // `unflatten_and_or` turns an n-ary spine into a binary tree of
                // depth `n - 1` (minimum 1 for children when `n <= 2`).
                let spine = arguments.len().saturating_sub(1).max(1);
                let child_depth = depth.saturating_add(spine);
                if arguments.len() > 2 && child_depth > max_depth {
                    return Err(child_depth);
                }
                for argument in arguments {
                    stack.push((argument, child_depth));
                }
            }
            Pattern::AssociativeApplication {
                symbol, arguments, ..
            } => {
                for sort in &symbol.sort_parameters {
                    check_sort_depth(sort, max_depth)?;
                }
                let spine = arguments.len().saturating_sub(1).max(1);
                let child_depth = depth.saturating_add(spine);
                if arguments.len() > 2 && child_depth > max_depth {
                    return Err(child_depth);
                }
                for argument in arguments {
                    stack.push((argument, child_depth));
                }
            }
            Pattern::Not { sort, argument } | Pattern::Next { sort, argument } => {
                check_sort_depth(sort, max_depth)?;
                stack.push((argument, depth + 1));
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
                check_sort_depth(sort, max_depth)?;
                check_sort_depth(&variable.sort, max_depth)?;
                stack.push((body, depth + 1));
            }
            Pattern::Mu { variable, body } | Pattern::Nu { variable, body } => {
                check_sort_depth(&variable.sort, max_depth)?;
                stack.push((body, depth + 1));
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
                check_sort_depth(operand_sort, max_depth)?;
                check_sort_depth(result_sort, max_depth)?;
                stack.push((argument, depth + 1));
            }
            Pattern::Implies { sort, left, right }
            | Pattern::Iff { sort, left, right }
            | Pattern::Rewrites { sort, left, right } => {
                check_sort_depth(sort, max_depth)?;
                stack.push((left, depth + 1));
                stack.push((right, depth + 1));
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
                check_sort_depth(operand_sort, max_depth)?;
                check_sort_depth(result_sort, max_depth)?;
                stack.push((left, depth + 1));
                stack.push((right, depth + 1));
            }
        }
    }
    Ok(())
}

/// Iteratively computes the nesting depth of `node` without recursing on the call stack.
pub(crate) fn node_depth(node: &Node) -> usize {
    let mut max_seen = 0usize;
    let mut stack = vec![(node, 1usize)];
    while let Some((current, depth)) = stack.pop() {
        if depth > max_seen {
            max_seen = depth;
        }
        if let Node::App(app) = current {
            for argument in &app.args {
                stack.push((argument, depth + 1));
            }
        }
    }
    max_seen
}

/// Iteratively checks that the nesting depth of `node` (and its embedded sorts) does not exceed
/// `max_depth`.
pub(crate) fn check_node_depth(node: &Node, max_depth: usize) -> Result<(), usize> {
    let mut stack = vec![(node, 1usize)];
    while let Some((current, depth)) = stack.pop() {
        if depth > max_depth {
            return Err(depth);
        }
        match current {
            Node::Var { sort, .. } => check_sort_depth(sort, max_depth)?,
            Node::Str(_) => {}
            Node::App(app) => {
                for sort in &app.sym.formals {
                    check_sort_depth(sort, max_depth)?;
                }
                for sort in &app.sym.arguments {
                    check_sort_depth(sort, max_depth)?;
                }
                if let Some(sort) = &app.sym.sort {
                    check_sort_depth(sort, max_depth)?;
                }
                for argument in &app.args {
                    stack.push((argument, depth + 1));
                }
            }
        }
    }
    Ok(())
}
