//! The solutions of a search result: the pattern a search for the instances of one variable
//! returns, read back into the configurations it binds that variable to.
//!
//! A search's result is a disjunction of its solutions, each the condition under which an
//! instance of the variable is a solution: the variable equals a configuration, possibly under a
//! predicate. [`solutions`] reads exactly these forms and refuses every other, naming it:
//!
//! - `\bottom{S}()`: no solution;
//! - a solution, or `\or{S}(d1, ..., dn)` of disjuncts that are each a solution or such an `\or`
//!   (nested to any depth; the solutions in the order the nest writes them, left to right, with
//!   their multiplicity). A `\bottom` inside the nest is refused, though it denotes no solution:
//!   no reading of the result is assumed beyond this list;
//! - a solution is the binding `\equals{S1, S2}(X:S1, C)`, `X` the element variable named, `C`
//!   the configuration, or `\and{S}(c1, ..., cn)` whose conjuncts (an `\and` at the same sort
//!   among them flattened into its conjuncts, and a `\top{S}()`, the unit of the conjunction,
//!   left out) are exactly one binding and predicates.
//!
//! The binding is recognized with the variable on the left of `\equals` only: `\equals` is
//! symmetric, but a binding written the other way is no substitution of the form a search reports
//! a solution as, so it is refused rather than read; this is a question for the result's producer
//! (on its own, the variable on the right of an `\equals` whose left is no variable is refused).
//! A configuration that holds the variable free is refused, since it binds the variable to no
//! value, and so is a predicate that holds it free, since the solution's predicate is then no
//! condition on the configuration alone.
//!
//! A predicate is recognized from its constructors alone: a pattern that denotes, in every
//! model, either every element or none. `\top`, `\bottom`, `\ceil`, `\floor`, `\equals` and `\in`
//! are predicates whatever their operands, and `\not`, `\and`, `\or`, `\implies`, `\iff`,
//! `\exists` and `\forall` are predicates where each operand (the body of a quantifier) is.
//! Every other constructor (an application, a variable, a domain value, a string, `\next`,
//! `\rewrites`, `\mu`, `\nu`, an associative application) is not, and a conjunct holding one
//! outside the operands of `\ceil`, `\floor`, `\equals` or `\in` is refused, naming it.

use std::borrow::Cow;

use crate::json_tree::Node;

use super::ast::{Pattern, Sort, VariableKind};
use super::json;

/// One solution of a search result: the configuration the variable is bound to, and the
/// predicate it is bound under, where one is written.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Solution<'a> {
    pub configuration: &'a Pattern,
    /// The solution's predicate conjuncts, conjoined: the one conjunct where there is one, and
    /// `\and{S}(p1, ..., pn)` at the solution's `\and` sort, in their written order, where there
    /// are several; `None` for a bare binding.
    pub predicate: Option<Cow<'a, Pattern>>,
}

/// A search result of another form than [`solutions`] reads, naming it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ShapeError {
    /// The position of the offending disjunct, from 1, in the order the nest writes them; `None`
    /// where the result itself is at fault.
    pub disjunct: Option<usize>,
    pub message: String,
}

impl std::fmt::Display for ShapeError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.disjunct {
            Some(position) => write!(formatter, "disjunct {position}: {}", self.message),
            None => formatter.write_str(&self.message),
        }
    }
}

impl std::error::Error for ShapeError {}

/// The solutions of the search result `result` for the element variable named `variable`, in
/// the forms the module documentation lists.
///
/// # Errors
///
/// Where `result` is of another form, naming the form and the disjunct.
pub fn solutions<'a>(result: &'a Pattern, variable: &str) -> Result<Vec<Solution<'a>>, ShapeError> {
    if matches!(result, Pattern::Bottom { .. }) {
        return Ok(Vec::new());
    }
    let mut found = Vec::new();
    let mut pending = vec![result];
    // Invariant: `found` holds, in written order, the solutions of every disjunct left of those
    // in `pending`, which holds the unread operands of the `\or` nest in reverse written order;
    // each pop either replaces an `\or` by its operands or reads one disjunct, so every node of
    // the nest is popped once.
    while let Some(pattern) = pending.pop() {
        if let Pattern::Or { arguments, .. } = pattern {
            pending.extend(arguments.iter().rev());
            continue;
        }
        let position = found.len() + 1;
        let at = |message: String| ShapeError {
            disjunct: Some(position),
            message,
        };
        found.push(solution(pattern, variable).map_err(at)?);
    }
    Ok(found)
}

/// One disjunct read as a solution.
fn solution<'a>(disjunct: &'a Pattern, variable: &str) -> Result<Solution<'a>, String> {
    let (sort, conjuncts) = match disjunct {
        Pattern::Equals { .. } => (None, vec![disjunct]),
        Pattern::And { sort, .. } => (Some(sort), conjuncts_at(disjunct, sort)),
        Pattern::Bottom { .. } => {
            return Err("a \\bottom inside a disjunction is no solution".to_owned());
        }
        other => {
            return Err(format!(
                "{} is neither a binding of {variable} (\\equals) nor a conjunction (\\and) holding one",
                constructor(other)
            ));
        }
    };
    let mut binding = None;
    let mut predicates = Vec::new();
    for (index, conjunct) in conjuncts.into_iter().enumerate() {
        if let Some(configuration) = bound_value(conjunct, variable)? {
            if binding.replace(configuration).is_some() {
                return Err(format!("two conjuncts bind {variable}"));
            }
            continue;
        }
        if let Some(offending) = non_predicate(conjunct) {
            return Err(format!(
                "conjunct {} is no predicate: it holds {} outside the operands of \\ceil, \\floor, \\equals and \\in",
                index + 1,
                constructor(offending)
            ));
        }
        if holds_free(conjunct, variable) {
            return Err(format!(
                "conjunct {} holds {variable} free, so it is no condition on the configuration alone",
                index + 1
            ));
        }
        predicates.push(conjunct);
    }
    let Some(configuration) = binding else {
        return Err(match (sort, disjunct) {
            (None, Pattern::Equals { left, .. }) => format!(
                "the \\equals binds no {variable}: its left operand is {}",
                constructor(left)
            ),
            _ => format!("no conjunct binds {variable}"),
        });
    };
    if holds_free(configuration, variable) {
        return Err(format!(
            "the configuration bound to {variable} holds {variable} free"
        ));
    }
    let predicate = match (predicates.as_slice(), sort) {
        ([], _) => None,
        ([one], _) => Some(Cow::Borrowed(*one)),
        (several, Some(sort)) => Some(Cow::Owned(Pattern::And {
            sort: sort.clone(),
            arguments: several.iter().map(|&conjunct| conjunct.clone()).collect(),
        })),
        (_, None) => unreachable!("a bare binding has no predicate"),
    };
    Ok(Solution {
        configuration,
        predicate,
    })
}

/// The conjuncts of `pattern`, an `\and` at `sort`: its operands, each `\and` at `sort` among
/// them replaced by its own conjuncts, in written order, and each `\top{sort}` among them, the
/// unit of the conjunction, left out.
fn conjuncts_at<'a>(pattern: &'a Pattern, sort: &Sort) -> Vec<&'a Pattern> {
    let mut found = Vec::new();
    let mut pending = vec![pattern];
    // Invariant: `found` holds, in written order, the conjuncts left of those in `pending`, which
    // holds the unread operands in reverse written order; each node is popped once.
    while let Some(pattern) = pending.pop() {
        match pattern {
            Pattern::And {
                sort: node_sort,
                arguments,
            } if node_sort == sort => pending.extend(arguments.iter().rev()),
            Pattern::Top { sort: node_sort } if node_sort == sort => {}
            _ => found.push(pattern),
        }
    }
    found
}

/// The configuration a conjunct binds `variable` to, where it is the binding
/// `\equals(variable, C)`; `None` where it binds nothing.
///
/// # Errors
///
/// Where it is `\equals(C, variable)` with `C` no variable: a binding written the other way.
fn bound_value<'a>(conjunct: &'a Pattern, variable: &str) -> Result<Option<&'a Pattern>, String> {
    let Pattern::Equals { left, right, .. } = conjunct else {
        return Ok(None);
    };
    if is_variable(left, variable) {
        return Ok(Some(right));
    }
    if is_variable(right, variable) && !matches!(left.as_ref(), Pattern::Variable(_)) {
        return Err(format!(
            "{variable} stands on the right of \\equals, where a binding writes it on the left"
        ));
    }
    Ok(None)
}

fn is_variable(pattern: &Pattern, name: &str) -> bool {
    matches!(pattern, Pattern::Variable(variable)
        if variable.kind == VariableKind::Element && variable.name == name)
}

/// Whether the element variable named `name` occurs free in `pattern`.
fn holds_free(pattern: &Pattern, name: &str) -> bool {
    pattern
        .free_variables()
        .iter()
        .any(|variable| variable.kind == VariableKind::Element && variable.name == name)
}

/// The first node of `pattern`, in pre-order, that makes it no predicate (module documentation),
/// or `None` where it is one.
fn non_predicate(pattern: &Pattern) -> Option<&Pattern> {
    let mut pending = vec![pattern];
    // Invariant: every node popped so far is a predicate constructor whose operands are pushed
    // (or a predicate whatever its operands, whose operands are not), and `pending` holds the
    // operands still to judge; each node is popped at most once.
    while let Some(pattern) = pending.pop() {
        match pattern {
            Pattern::Top { .. }
            | Pattern::Bottom { .. }
            | Pattern::Ceil { .. }
            | Pattern::Floor { .. }
            | Pattern::Equals { .. }
            | Pattern::In { .. } => {}
            Pattern::Not { argument, .. } => pending.push(argument),
            Pattern::And { arguments, .. } | Pattern::Or { arguments, .. } => {
                pending.extend(arguments.iter().rev());
            }
            Pattern::Implies { left, right, .. } | Pattern::Iff { left, right, .. } => {
                pending.push(right);
                pending.push(left);
            }
            Pattern::Exists { body, .. } | Pattern::Forall { body, .. } => pending.push(body),
            Pattern::String(_)
            | Pattern::Variable(_)
            | Pattern::Application { .. }
            | Pattern::AssociativeApplication { .. }
            | Pattern::DomainValue { .. }
            | Pattern::Next { .. }
            | Pattern::Rewrites { .. }
            | Pattern::Mu { .. }
            | Pattern::Nu { .. } => return Some(pattern),
        }
    }
    None
}

/// The constructor of `pattern`, as a refusal names it.
fn constructor(pattern: &Pattern) -> String {
    match pattern {
        Pattern::String(_) => "a string literal".to_owned(),
        Pattern::Variable(variable) => format!("the variable {}", variable.name),
        Pattern::Application { symbol, .. } => format!("an application of {}", symbol.name),
        Pattern::AssociativeApplication { symbol, .. } => {
            format!("an associative application of {}", symbol.name)
        }
        Pattern::DomainValue { .. } => "a domain value (\\dv)".to_owned(),
        Pattern::Top { .. } => "\\top".to_owned(),
        Pattern::Bottom { .. } => "\\bottom".to_owned(),
        Pattern::And { .. } => "\\and".to_owned(),
        Pattern::Or { .. } => "\\or".to_owned(),
        Pattern::Not { .. } => "\\not".to_owned(),
        Pattern::Next { .. } => "\\next".to_owned(),
        Pattern::Implies { .. } => "\\implies".to_owned(),
        Pattern::Iff { .. } => "\\iff".to_owned(),
        Pattern::Rewrites { .. } => "\\rewrites".to_owned(),
        Pattern::Exists { .. } => "\\exists".to_owned(),
        Pattern::Forall { .. } => "\\forall".to_owned(),
        Pattern::Mu { .. } => "\\mu".to_owned(),
        Pattern::Nu { .. } => "\\nu".to_owned(),
        Pattern::Ceil { .. } => "\\ceil".to_owned(),
        Pattern::Floor { .. } => "\\floor".to_owned(),
        Pattern::Equals { .. } => "\\equals".to_owned(),
        Pattern::In { .. } => "\\in".to_owned(),
    }
}

/// The JSON of `solutions`: a list of objects, each its `configuration`, a KORE JSON v1 document,
/// and its `predicate`, a KORE JSON v1 document or `null`.
#[must_use]
pub fn solutions_node(solutions: &[Solution<'_>]) -> Node {
    Node::Array(
        solutions
            .iter()
            .map(|solution| {
                Node::Object(vec![
                    (
                        "configuration".to_owned(),
                        json::to_node_source(solution.configuration),
                    ),
                    (
                        "predicate".to_owned(),
                        solution
                            .predicate
                            .as_deref()
                            .map_or(Node::Null, json::to_node_source),
                    ),
                ])
            })
            .collect(),
    )
}
