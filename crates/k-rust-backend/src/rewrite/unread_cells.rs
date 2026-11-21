//! Unread cells: the cells of a configuration whose content no step of the definition reads, so
//! that the step of a state is a function of the state with those contents blanked (`probe`,
//! "Cycles").
//!
//! # Meaning
//!
//! A cell position is named by its path of cell symbols from the configuration's top cell down,
//! as a probe names a cell ([`super::ProbeState::cell`]). The analysis names it also by the
//! argument each symbol is of the one above it: the one argument of the parent's signature whose
//! sort is the child's result sort, which must be unique, so the path names one position. Every
//! symbol on the path is a free constructor ([`HeadRole::FreeConstructor`]): applications with
//! different roots or different arguments denote different values, so a state rooted at the top
//! symbol decomposes along the path in one way only.
//!
//! An *unread cell* is such a position `p` whose content is of a `List` collection sort and which
//! every rewrite rule of the definition leaves unread, as follows. Walking a rule's left-hand side
//! along the path, every node is an application of the path's symbol, until the walk reaches
//! either
//! - a variable `V` standing for the cell or for one of its ancestors (a frame), or
//! - the cell's content, which is a variable `X`.
//!
//! Anything else on the way (a conjunction, an injection, another symbol, a list pattern at the
//! content) disqualifies the cell. So does a left-hand side whose root is not a free constructor;
//! one rooted at another free constructor than the path's top symbol never matches a state rooted
//! at it, and is no concern. The variable reached (`V` or `X`) then
//! - occurs exactly once in the left-hand side: a second occurrence tests an equality;
//! - occurs nowhere in the rule's `requires`, `ensures`, an alternative's `ensures` or its
//!   existentials;
//! - occurs exactly once in each alternative of the right-hand side (which is a term or a
//!   disjunction of terms), at the same position: `V` itself where `V` stood, and at the content
//!   either `X` or a list whose middle is `X`, `heads ++ X ++ tails`, the heads and tails free of
//!   `X` (`[..log, e]` in KRS, `_List_(X, ListItem(e))` in KORE).
//!
//! No equation may be tried at a node on the path either: a function, simplification or ceil
//! equation whose left-hand side is rooted at a symbol of the path, or has no symbol at its root,
//! disqualifies the cell, and so does a predicate equation whose left-hand side names a symbol of
//! the path.
//!
//! The candidates are the positions where some rule's left-hand side, walked from its root
//! through free constructors, holds a cell of one argument of a `List` sort. A cell no left-hand
//! side names this way is rewritten by no rule (a rule that rewrites it holds it on its left-hand
//! side), so it never changes along a path, and blanking it gains nothing.
//!
//! The analysis is static, conservative and run once per definition, on its first use
//! ([`BackendDefinition::unread_cells`]); what it cannot classify disqualifies the cell.
//!
//! # Soundness
//!
//! Let `s` be a state whose configuration is rooted at the path's top symbol and whose cell at `p`
//! holds `C`, and let `s[D]` be `s` with `D` in its place, for any list `D` that is the content of
//! a defined state. The step of `s` is the set of the instances of rules that match `s`, whose
//! conditions hold, together with their right-hand sides. Take a rule:
//! - Its left-hand side matches `s` exactly when it matches `s[D]`: the path's symbols are free
//!   constructors, so a match decomposes the spine of `s` and of `s[D]` alike and binds the
//!   variable reached to `C` (or to the subtree holding `C`) and to `D` (or the subtree holding
//!   `D`), and every other position of the left-hand side lies apart from `p` and is matched
//!   against the same subterm of both. The variable occurs once, so no other part of the match
//!   compares it with anything.
//! - Its conditions are the same predicates under both matches: they do not mention the
//!   variable. So they hold of one exactly where they hold of the other, and the rules of a
//!   higher priority match and hold alike too.
//! - Its successors agree outside `p`: the variable occurs in a right-hand side only at its own
//!   position, so the successor of `s[D]` is the successor of `s` with `heads ++ D ++ tails` (or
//!   `D`) in place of `heads ++ C ++ tails` (or `C`), and the `ensures` does not mention it. They
//!   agree on definedness: list concatenation is total, and `C` and `D` are each the content of a
//!   defined state, so the content at `p` is defined exactly where `heads` and `tails` are, which
//!   do not depend on it. (A `Map` or `Set` concatenation is partial, so a repeated key or element
//!   could make one undefined and not the other: such cells are never unread cells.)
//! - No equation of the definition is applied to a term holding `C`: a step's normalization tries
//!   equations at the nodes of the successor, and the nodes holding `C` are the spine nodes, where
//!   no equation is rooted, and `C` and its parts, whose values the equations do not change. A
//!   function application holding `C` would need a rule that hands the variable to the function,
//!   which the rule check refuses, or a function application on the spine of a ground state, which
//!   the spine's constructors exclude. So an equation that takes a cell as an argument (K's
//!   `getGeneratedCounterCell`) or builds one (`initLogCell`) is no concern.
//!
//! So the step of a state is a function of the state with each unread cell's content blanked, and
//! along the path the content only changes as the rules write it. A return of the blanked state,
//! with every other condition of a return (`probe`, "Cycles"), proves that the path runs forever:
//! each state from the later one on has the steps, the successors' number and the blanked
//! successors of the corresponding state from the earlier one on.
//!
//! The spec this implements accepts a function applied to `X` whose result goes only into `p`.
//! The analysis does not: a partial function makes the successor's definedness depend on `C`.
//!
//! # What else reads a cell
//!
//! The definition is not the only reader of a state: a probe reads cells at its points
//! ([`super::Probe::read_cells`]) and a stop condition at arrivals
//! ([`super::StopCondition::read_cells`]). The run protects what they read (`probe`, "Cycles");
//! this module answers only for the definition.

use std::{collections::BTreeMap, sync::Arc};

use crate::{
    definition::BackendDefinition,
    rule::{Predicate, RewriteRule, RuleRhs, TermIndex},
    term::{HeadRole, Name, Symbol, Term, TermKind, Variable},
};

/// A cell no step of the definition reads ([module documentation](self)).
#[derive(Clone, Debug)]
pub(crate) struct UnreadCell {
    /// The cell symbols from the configuration's top cell down to the cell.
    symbols: Box<[Arc<Symbol>]>,
    /// For each symbol but the last, the argument of it that holds the next one.
    indices: Box<[usize]>,
    /// The content a blanked state's cell holds: the empty list of the cell's `List` sort.
    blank: Term,
}

impl UnreadCell {
    /// The cell's path of cell symbols, by name.
    pub(crate) fn path(&self) -> impl Iterator<Item = &str> {
        self.symbols.iter().map(|symbol| &*symbol.name)
    }

    /// `term` with this cell's content replaced by the blank, or `None` where `term` holds no
    /// such cell. Only the applications on the path are rebuilt; every other subterm is shared,
    /// and each rebuilt node's hash is computed from its children's stored hashes.
    pub(crate) fn blanked(&self, term: &Term) -> Option<Term> {
        self.rebuild(term, 0)
    }

    fn rebuild(&self, node: &Term, depth: usize) -> Option<Term> {
        let TermKind::Application {
            symbol,
            sort_arguments,
            arguments,
        } = node.kind()
        else {
            return None;
        };
        if symbol.name != self.symbols[depth].name {
            return None;
        }
        let (index, replacement) = if depth + 1 == self.symbols.len() {
            if arguments.len() != 1 {
                return None;
            }
            (0, self.blank.clone())
        } else {
            let index = self.indices[depth];
            (index, self.rebuild(arguments.get(index)?, depth + 1)?)
        };
        let mut arguments = arguments.clone();
        arguments[index] = replacement;
        Some(Term::application(
            symbol.clone(),
            *sort_arguments,
            arguments,
        ))
    }
}

/// The unread cells of a definition ([module documentation](self)), in path order.
#[derive(Clone, Debug, Default)]
pub(crate) struct UnreadCells(Vec<UnreadCell>);

impl UnreadCells {
    /// Every unread cell.
    pub(crate) fn cells(&self) -> &[UnreadCell] {
        &self.0
    }

    /// The unread cells none of `read` reads: a read path that is a prefix of a cell's path reads
    /// it (an ancestor holds it), and so does one its path is a prefix of (a part of it).
    pub(crate) fn unread_by(&self, read: &[Vec<String>]) -> Vec<UnreadCell> {
        self.0
            .iter()
            .filter(|cell| {
                !read.iter().any(|read| {
                    read.iter()
                        .map(String::as_str)
                        .zip(cell.path())
                        .all(|(read, cell)| read == cell)
                })
            })
            .cloned()
            .collect()
    }
}

/// A candidate position: its symbols, and the argument each but the last holds the next one at.
type Position = (Vec<Arc<Symbol>>, Vec<usize>);

/// The unread cells of `definition` ([module documentation](self)).
pub(crate) fn analyze(definition: &BackendDefinition) -> UnreadCells {
    let rules = definition
        .rewrite_theory()
        .values()
        .flat_map(BTreeMap::values)
        .flatten()
        .map(|stored| &*stored.rule)
        .collect::<Vec<_>>();
    let mut candidates = BTreeMap::<Vec<Name>, Position>::new();
    for rule in &rules {
        collect_candidates(
            definition,
            &rule.lhs,
            &mut Vec::new(),
            &mut Vec::new(),
            &mut candidates,
        );
    }
    let cells = candidates
        .into_values()
        .filter_map(|(symbols, indices)| {
            let content = symbols.last()?.argument_sorts.first()?;
            let list = definition.list_collection(*content)?;
            let cell = Candidate {
                symbols: &symbols,
                indices: &indices,
            };
            (equations_leave_unread(definition, &cell)
                && rules.iter().all(|rule| rule_leaves_unread(rule, &cell)))
            .then(|| UnreadCell {
                symbols: symbols.clone().into_boxed_slice(),
                indices: indices.clone().into_boxed_slice(),
                blank: Term::list(list, Vec::new(), None),
            })
        })
        .collect();
    UnreadCells(cells)
}

/// Record in `out` every position of `term`, reached from its root through free constructors at
/// unique argument positions, that holds a cell of one argument of a `List` sort. `symbols` and
/// `indices` are the position of `term`.
fn collect_candidates(
    definition: &BackendDefinition,
    term: &Term,
    symbols: &mut Vec<Arc<Symbol>>,
    indices: &mut Vec<usize>,
    out: &mut BTreeMap<Vec<Name>, Position>,
) {
    let TermKind::Application {
        symbol, arguments, ..
    } = term.kind()
    else {
        return;
    };
    if symbol.attributes.head_role() != HeadRole::FreeConstructor {
        return;
    }
    symbols.push(symbol.clone());
    if let [_] = arguments.as_slice()
        && definition
            .list_collection(symbol.argument_sorts[0])
            .is_some()
    {
        let names = symbols.iter().map(|symbol| symbol.name.clone()).collect();
        out.entry(names)
            .or_insert_with(|| (symbols.clone(), indices.clone()));
    }
    for (index, argument) in arguments.iter().enumerate() {
        if let TermKind::Application { symbol: child, .. } = argument.kind()
            && unique_position(symbol, child) == Some(index)
        {
            indices.push(index);
            collect_candidates(definition, argument, symbols, indices, out);
            indices.pop();
        }
    }
    symbols.pop();
}

/// The one argument of `parent`'s signature whose sort is `child`'s result sort, if exactly one.
fn unique_position(parent: &Symbol, child: &Symbol) -> Option<usize> {
    let mut positions = parent
        .argument_sorts
        .iter()
        .enumerate()
        .filter(|(_, sort)| **sort == child.result_sort)
        .map(|(index, _)| index);
    let first = positions.next()?;
    positions.next().is_none().then_some(first)
}

/// A candidate cell as the checks read it.
struct Candidate<'c> {
    symbols: &'c [Arc<Symbol>],
    indices: &'c [usize],
}

impl Candidate<'_> {
    /// The number of positions on the path: one per symbol, and the content's, the last.
    fn content(&self) -> usize {
        self.symbols.len()
    }

    fn on_path(&self, name: &Name) -> bool {
        self.symbols.iter().any(|symbol| symbol.name == *name)
    }

    /// The subterm of `term` at position `depth` (the node of `symbols[depth]`, or the content at
    /// [`Self::content`]), walking through applications of the path's symbols; `None` where the
    /// walk meets anything else before it.
    fn at<'t>(&self, term: &'t Term, depth: usize) -> Option<&'t Term> {
        let mut node = term;
        for level in 0..depth {
            let TermKind::Application {
                symbol, arguments, ..
            } = node.kind()
            else {
                return None;
            };
            if symbol.name != self.symbols[level].name {
                return None;
            }
            let index = if level + 1 == self.symbols.len() {
                if arguments.len() != 1 {
                    return None;
                }
                0
            } else {
                self.indices[level]
            };
            node = arguments.get(index)?;
        }
        Some(node)
    }
}

/// What a rule's left-hand side holds on a candidate's path.
enum Reach<'t> {
    /// The variable at that position: a frame at the cell or an ancestor, or the content.
    Variable(&'t Variable, usize),
    /// A root at another free constructor: the rule never matches a state rooted at the path's
    /// top symbol.
    Elsewhere,
    /// Anything else, which the analysis does not classify.
    Unknown,
}

fn reach<'t>(lhs: &'t Term, cell: &Candidate<'_>) -> Reach<'t> {
    if let TermKind::Application { symbol, .. } = lhs.kind()
        && symbol.name != cell.symbols[0].name
    {
        return if symbol.attributes.head_role() == HeadRole::FreeConstructor {
            Reach::Elsewhere
        } else {
            Reach::Unknown
        };
    }
    for depth in 1..=cell.content() {
        match cell.at(lhs, depth).map(Term::kind) {
            Some(TermKind::Variable(variable)) => return Reach::Variable(variable, depth),
            Some(TermKind::Application { symbol, .. })
                if depth < cell.content() && symbol.name == cell.symbols[depth].name => {}
            _ => return Reach::Unknown,
        }
    }
    Reach::Unknown
}

/// Whether `rule` leaves the candidate's content unread ([module documentation](self)).
fn rule_leaves_unread(rule: &RewriteRule, cell: &Candidate<'_>) -> bool {
    let (variable, depth) = match reach(&rule.lhs, cell) {
        Reach::Elsewhere => return true,
        Reach::Unknown => return false,
        Reach::Variable(variable, depth) => (variable, depth),
    };
    if occurrences(&rule.lhs, variable) != 1
        || rule.existentials.contains(variable)
        || mentions(rule.requires.iter(), variable)
        || mentions(rule.ensures.iter(), variable)
    {
        return false;
    }
    let keeps = |term: &Term| {
        occurrences(term, variable) == 1
            && cell
                .at(term, depth)
                .is_some_and(|kept| holds_in_place(kept, variable, depth == cell.content()))
    };
    match &rule.rhs {
        RuleRhs::Term(term) => keeps(term),
        RuleRhs::Disjunction(alternatives) => alternatives.iter().all(|alternative| {
            keeps(&alternative.term) && !mentions(alternative.ensures.iter(), variable)
        }),
        RuleRhs::Top | RuleRhs::Bottom | RuleRhs::Predicates(_) => false,
    }
}

/// Whether `kept`, a right-hand side's subterm at the variable's position, keeps it there: the
/// variable itself, or at the content a list whose middle it is.
fn holds_in_place(kept: &Term, variable: &Variable, content: bool) -> bool {
    let is_variable =
        |term: &Term| matches!(term.kind(), TermKind::Variable(held) if held == variable);
    is_variable(kept)
        || (content
            && matches!(
                kept.kind(),
                TermKind::List { rest: Some((middle, _)), .. } if is_variable(middle)
            ))
}

/// Whether no equation can be tried at a node of the candidate's path ([module
/// documentation](self)).
fn equations_leave_unread(definition: &BackendDefinition, cell: &Candidate<'_>) -> bool {
    let rooted_on_path = [
        definition.function_theory(),
        definition.simplification_theory(),
        definition.ceil_theory(),
    ]
    .into_iter()
    .flat_map(|theory| theory.keys())
    .any(|index| match index {
        TermIndex::Symbol(name) => cell.on_path(name),
        TermIndex::Variable | TermIndex::And => true,
        TermIndex::Injection
        | TermIndex::Map
        | TermIndex::List
        | TermIndex::Set
        | TermIndex::DomainValue => false,
    });
    if rooted_on_path {
        return false;
    }
    !definition
        .predicate_simplification_theory()
        .values()
        .flatten()
        .any(|rule| {
            let mut named = false;
            rule.lhs.visit_terms(&mut |term| {
                term.visit_symbols(&mut |symbol| named |= cell.on_path(&symbol.name));
            });
            named
        })
}

/// Whether some term of `predicates` has `variable` free, or binds it: a predicate that
/// quantifies a variable of the same name is counted as mentioning it.
fn mentions<'p>(predicates: impl IntoIterator<Item = &'p Predicate>, variable: &Variable) -> bool {
    predicates.into_iter().any(|predicate| {
        let mut mentioned = matches!(
            predicate,
            Predicate::Exists(bound, _) | Predicate::Forall(bound, _) if bound == variable
        );
        predicate.visit_terms(&mut |term| {
            mentioned |= term.attributes().variables.contains(variable);
        });
        mentioned
    })
}

/// The number of occurrences of `variable` in `term`, walking only the subterms that hold it.
fn occurrences(term: &Term, variable: &Variable) -> usize {
    let mut count = 0;
    let mut pending = vec![term];
    while let Some(node) = pending.pop() {
        if !node.attributes().variables.contains(variable) {
            continue;
        }
        if let TermKind::Variable(held) = node.kind() {
            count += usize::from(held == variable);
            continue;
        }
        pending.extend(crate::term::immediate_children(node.kind()));
    }
    count
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

    use crate::{
        definition::BackendDefinition,
        rewrite::{
            ExecutionOptions, ExecutionResult, HaltReason, Pattern, Probe, ProbeArrival,
            ProbeCycle, ProbeDecision, ProbeLeaf, StopArrival, StopDecision,
        },
    };

    /// A machine whose `<log>` the rules only append to: `step` moves the counter in `<pc>` from
    /// 0 to 3 and appends each value it leaves; `back` returns from 3 to 0 and holds the log as a
    /// frame at the cell; `idle`, which no run from mode 0 takes, holds the whole `<cpu>` as a
    /// frame at an ancestor; `<seen>` is a list no rule names. With `extra` besides.
    fn machine(extra: &[&str]) -> BackendDefinition {
        machine_looping(0, 3, extra)
    }

    /// [`machine`], whose counter goes up to `last` and back to `to`.
    fn machine_looping(to: u64, last: u64, extra: &[&str]) -> BackendDefinition {
        let rules = [
            rewrite(
                "step",
                "top{}(cpu{}(pc{}(P:SortInt{}), log{}(L:SortList{})), M:SortMode{}, S:SortSeen{})",
                Some(&format!(
                    r#"ltInt{{}}(P:SortInt{{}}, \dv{{SortInt{{}}}}("{last}"))"#
                )),
                r#"top{}(cpu{}(pc{}(addInt{}(P:SortInt{}, \dv{SortInt{}}("1"))), log{}(listConcat{}(L:SortList{}, listItem{}(P:SortInt{})))), M:SortMode{}, S:SortSeen{})"#,
            ),
            rewrite(
                "back",
                &format!(
                    r#"top{{}}(cpu{{}}(pc{{}}(\dv{{SortInt{{}}}}("{last}")), G:SortLog{{}}), M:SortMode{{}}, S:SortSeen{{}})"#
                ),
                None,
                &format!(
                    r#"top{{}}(cpu{{}}(pc{{}}(\dv{{SortInt{{}}}}("{to}")), G:SortLog{{}}), M:SortMode{{}}, S:SortSeen{{}})"#
                ),
            ),
            rewrite(
                "idle",
                r#"top{}(C:SortCpu{}, mode{}(\dv{SortInt{}}("1")), S:SortSeen{})"#,
                None,
                r#"top{}(C:SortCpu{}, mode{}(\dv{SortInt{}}("0")), S:SortSeen{})"#,
            ),
        ];
        let source = format!(
            r#"[] module MAIN
                hooked-sort SortInt{{}} [hook{{}}("INT.Int"), hasDomainValues{{}}()]
                hooked-sort SortBool{{}} [hook{{}}("BOOL.Bool"), hasDomainValues{{}}()]
                hooked-sort SortList{{}}
                    [hook{{}}("LIST.List"), unit{{}}(listUnit{{}}()), element{{}}(listItem{{}}()), concat{{}}(listConcat{{}}())]
                hooked-symbol listUnit{{}}() : SortList{{}} [function{{}}(), total{{}}(), hook{{}}("LIST.unit")]
                hooked-symbol listItem{{}}(SortInt{{}}) : SortList{{}} [function{{}}(), total{{}}(), hook{{}}("LIST.element")]
                hooked-symbol listConcat{{}}(SortList{{}}, SortList{{}}) : SortList{{}}
                    [function{{}}(), total{{}}(), hook{{}}("LIST.concat"), assoc{{}}(), unit{{}}(listUnit{{}}())]
                hooked-symbol listSize{{}}(SortList{{}}) : SortInt{{}} [function{{}}(), total{{}}(), hook{{}}("LIST.size")]
                hooked-symbol addInt{{}}(SortInt{{}}, SortInt{{}}) : SortInt{{}}
                    [function{{}}(), total{{}}(), hook{{}}("INT.add"), smt-hook{{}}("+")]
                hooked-symbol ltInt{{}}(SortInt{{}}, SortInt{{}}) : SortBool{{}}
                    [function{{}}(), total{{}}(), hook{{}}("INT.lt"), smt-hook{{}}("<")]
                sort SortTop{{}} []
                sort SortCpu{{}} []
                sort SortPc{{}} []
                sort SortLog{{}} []
                sort SortMode{{}} []
                sort SortSeen{{}} []
                symbol top{{}}(SortCpu{{}}, SortMode{{}}, SortSeen{{}}) : SortTop{{}} [constructor{{}}()]
                symbol cpu{{}}(SortPc{{}}, SortLog{{}}) : SortCpu{{}} [constructor{{}}()]
                symbol pc{{}}(SortInt{{}}) : SortPc{{}} [constructor{{}}()]
                symbol log{{}}(SortList{{}}) : SortLog{{}} [constructor{{}}()]
                symbol mode{{}}(SortInt{{}}) : SortMode{{}} [constructor{{}}()]
                symbol seen{{}}(SortList{{}}) : SortSeen{{}} [constructor{{}}()]
                symbol peek{{}}(SortCpu{{}}) : SortInt{{}} [function{{}}()]
                symbol norm{{}}(SortList{{}}) : SortList{{}} [function{{}}()]
                {}
            endmodule []"#,
            rules
                .iter()
                .map(String::as_str)
                .chain(extra.iter().copied())
                .collect::<Vec<_>>()
                .join("\n")
        );
        let syntax = parse_definition(&source).expect("the definition parses");
        BackendDefinition::internalize(&syntax, "MAIN").expect("the definition internalizes")
    }

    /// The rewrite rule `label`: `lhs` where `requires` holds, to `rhs`.
    fn rewrite(label: &str, lhs: &str, requires: Option<&str>, rhs: &str) -> String {
        let requires = requires.map_or_else(
            || r"\top{SortTop{}}()".to_owned(),
            |condition| {
                format!(r#"\equals{{SortBool{{}}, SortTop{{}}}}({condition}, \dv{{SortBool{{}}}}("true"))"#)
            },
        );
        format!(
            r#"axiom{{}} \rewrites{{SortTop{{}}}}(\and{{SortTop{{}}}}({lhs}, {requires}), {rhs}) [label{{}}("{label}")]"#
        )
    }

    const LOG: [&str; 3] = ["top", "cpu", "log"];

    fn paths(definition: &BackendDefinition) -> Vec<Vec<String>> {
        definition.unread_cell_paths()
    }

    fn log() -> Vec<Vec<String>> {
        vec![LOG.iter().map(|symbol| (*symbol).to_owned()).collect()]
    }

    /// Rules that never fire from mode 0 and counter 0 to 3, each of which reads the log.
    const READERS: [(&str, &str); 6] = [
        // A pattern into the log on the left-hand side.
        (
            "pattern",
            r#"axiom{} \rewrites{SortTop{}}(\and{SortTop{}}(top{}(cpu{}(pc{}(\dv{SortInt{}}("7")), log{}(listConcat{}(L:SortList{}, listItem{}(E:SortInt{})))), M:SortMode{}, S:SortSeen{}), \top{SortTop{}}()), top{}(cpu{}(pc{}(E:SortInt{}), log{}(L:SortList{})), M:SortMode{}, S:SortSeen{})) [label{}("pattern")]"#,
        ),
        // The log in a condition.
        (
            "condition",
            r#"axiom{} \rewrites{SortTop{}}(\and{SortTop{}}(top{}(cpu{}(pc{}(P:SortInt{}), log{}(L:SortList{})), M:SortMode{}, S:SortSeen{}), \equals{SortBool{}, SortTop{}}(ltInt{}(\dv{SortInt{}}("100"), listSize{}(L:SortList{})), \dv{SortBool{}}("true"))), top{}(cpu{}(pc{}(\dv{SortInt{}}("9")), log{}(L:SortList{})), M:SortMode{}, S:SortSeen{})) [label{}("condition")]"#,
        ),
        // The log as a function's argument, whose result goes to `<pc>`.
        (
            "function",
            r#"axiom{} \rewrites{SortTop{}}(\and{SortTop{}}(top{}(cpu{}(pc{}(\dv{SortInt{}}("8")), log{}(L:SortList{})), M:SortMode{}, S:SortSeen{}), \top{SortTop{}}()), top{}(cpu{}(pc{}(listSize{}(L:SortList{})), log{}(L:SortList{})), M:SortMode{}, S:SortSeen{})) [label{}("function")]"#,
        ),
        // A frame at an ancestor handed to a function.
        (
            "frame",
            r#"axiom{} \rewrites{SortTop{}}(\and{SortTop{}}(top{}(C:SortCpu{}, mode{}(\dv{SortInt{}}("2")), S:SortSeen{}), \top{SortTop{}}()), top{}(C:SortCpu{}, mode{}(peek{}(C:SortCpu{})), S:SortSeen{})) [label{}("frame")]"#,
        ),
        // The log compared with another cell: two occurrences on the left-hand side.
        (
            "twice",
            r#"axiom{} \rewrites{SortTop{}}(\and{SortTop{}}(top{}(cpu{}(pc{}(\dv{SortInt{}}("5")), log{}(L:SortList{})), M:SortMode{}, seen{}(L:SortList{})), \top{SortTop{}}()), top{}(cpu{}(pc{}(\dv{SortInt{}}("6")), log{}(L:SortList{})), M:SortMode{}, seen{}(L:SortList{}))) [label{}("twice")]"#,
        ),
        // A partial function of the log into the log itself: whether the step is defined rests on
        // the log.
        (
            "into",
            r#"axiom{} \rewrites{SortTop{}}(\and{SortTop{}}(top{}(cpu{}(pc{}(\dv{SortInt{}}("6")), log{}(L:SortList{})), M:SortMode{}, S:SortSeen{}), \top{SortTop{}}()), top{}(cpu{}(pc{}(\dv{SortInt{}}("6")), log{}(norm{}(L:SortList{}))), M:SortMode{}, S:SortSeen{})) [label{}("into")]"#,
        ),
    ];

    /// The log is the machine's one unread cell: `step` appends to it, `back` and `idle` hold it
    /// in frames at the cell and at an ancestor, which they put back in place, and `<seen>`, which
    /// no rule names, is no candidate. Each rule of [`READERS`] makes it read, and so does a
    /// simplification or a ceil equation rooted at the cell's symbol, or a predicate equation
    /// that names it.
    #[test]
    fn a_cell_the_rules_only_append_to_is_unread_and_any_reader_makes_it_read() {
        assert_eq!(paths(&machine(&[])), log());
        for (name, rule) in READERS {
            assert_eq!(
                paths(&machine(&[rule])),
                Vec::<Vec<String>>::new(),
                "{name}"
            );
        }
        let simplification = r#"axiom{R} \implies{R}(\top{R}(), \equals{SortLog{}, R}(log{}(listConcat{}(L:SortList{}, listItem{}(\dv{SortInt{}}("99")))), \and{SortLog{}}(log{}(L:SortList{}), \top{SortLog{}}()))) [simplification{}()]"#;
        let ceil = r#"axiom{R} \implies{R}(\top{R}(), \equals{R, R}(\ceil{SortLog{}, R}(log{}(L:SortList{})), \equals{SortBool{}, R}(ltInt{}(listSize{}(L:SortList{}), \dv{SortInt{}}("100")), \dv{SortBool{}}("true")))) []"#;
        let predicate = r"axiom{R, Q} \implies{R}(\top{R}(), \equals{Q, R}(\equals{SortLog{}, Q}(log{}(L:SortList{}), log{}(M:SortList{})), \and{Q}(\equals{SortList{}, Q}(L:SortList{}, M:SortList{}), \top{Q}()))) [simplification{}()]";
        for (name, equation) in [
            ("simplification", simplification),
            ("ceil", ceil),
            ("predicate", predicate),
        ] {
            let definition = machine(&[equation]);
            let filed = match name {
                "simplification" => !definition.simplification_theory().is_empty(),
                "ceil" => !definition.ceil_theory().is_empty(),
                _ => !definition.predicate_simplification_theory().is_empty(),
            };
            assert!(filed, "{name}: the equation is filed in its theory");
            assert_eq!(paths(&definition), Vec::<Vec<String>>::new(), "{name}");
        }
    }

    /// What a probe was told of a return: the earlier state's depth, the state's and the rule.
    type Told = Option<(u64, u64, String)>;

    /// A probe that keeps 16 states, names `read` as the cells it reads, and ends the path at a
    /// return.
    struct Watching {
        read: Vec<Vec<String>>,
        told: Told,
    }

    impl Probe for Watching {
        fn observe(&mut self, _: &ProbeArrival<'_>) -> ProbeDecision {
            ProbeDecision::Continue
        }

        fn ended(&mut self, _: &ProbeLeaf<'_>) {}

        fn cycle_states(&self) -> usize {
            16
        }

        fn read_cells(&self) -> Vec<Vec<String>> {
            self.read.clone()
        }

        fn cycled(&mut self, cycle: &ProbeCycle<'_>) -> ProbeDecision {
            self.told = Some((cycle.first(), cycle.depth(), cycle.rule().to_owned()));
            ProbeDecision::Done
        }
    }

    /// A stop condition that always holds and declares it reads `cells`
    /// ([`StopCondition::read_cells`]: `None`, it may read anything).
    struct Declaring(Option<Vec<Vec<String>>>);

    impl crate::rewrite::StopCondition for Declaring {
        fn decide(&mut self, _: &StopArrival<'_>) -> StopDecision {
            StopDecision::Holds
        }

        fn read_cells(&self) -> Option<Vec<Vec<String>>> {
            self.0.clone()
        }
    }

    /// A run of `definition` from counter 0 and an empty log to depth 20, under `options`, with a
    /// probe reading `read` and, where `condition` is given, a stop condition that always holds and
    /// declares the cells it holds; also what the probe was told.
    #[allow(
        clippy::option_option,
        reason = "no condition, or one declaring no cells, or one declaring these"
    )]
    fn watch(
        definition: &BackendDefinition,
        read: Vec<Vec<String>>,
        options: ExecutionOptions,
        condition: Option<Option<Vec<Vec<String>>>>,
    ) -> (ExecutionResult, Told) {
        let initial = r#"top{}(cpu{}(pc{}(\dv{SortInt{}}("0")), log{}(listUnit{}())), mode{}(\dv{SortInt{}}("0")), seen{}(listUnit{}()))"#;
        let pattern = Pattern {
            term: definition
                .internalize_term(&parse_pattern(initial).unwrap(), &[])
                .unwrap(),
            constraints: Vec::new(),
        };
        let mut probe = Watching { read, told: None };
        let mut condition = condition.map(Declaring);
        let result = crate::rewrite::execute_with_probe(
            definition,
            pattern,
            ExecutionOptions {
                max_depth: 20,
                ..options
            },
            &crate::smt::NoSolver,
            None,
            condition
                .as_mut()
                .map(|condition| condition as &mut dyn crate::rewrite::StopCondition),
            &mut probe,
        )
        .unwrap();
        (result, probe.told)
    }

    fn told(first: u64, depth: u64, rule: &str) -> (u64, u64, String) {
        (first, depth, rule.to_owned())
    }

    fn halts(result: &ExecutionResult) -> Vec<(u64, &HaltReason)> {
        result
            .leaves
            .iter()
            .map(|leaf| (leaf.depth, &leaf.halt_reason))
            .collect()
    }

    /// The counter goes 0, 1, 2, 3, 0, ... while the log grows by one item a step, so no state
    /// recurs. Blanked, the log no rule reads leaves the state at depth 5 equal to the one at
    /// depth 1 (the initial input is not kept): the probe is told of the return there, and its
    /// `Done` ends the path. A rule of [`READERS`] that reads the log, though it never fires,
    /// leaves the log as it is, and the run goes to its depth bound with no return claimed.
    #[test]
    fn a_loop_that_only_appends_to_an_unread_log_is_a_return() {
        let (result, told_) = watch(&machine(&[]), Vec::new(), ExecutionOptions::default(), None);
        assert_eq!(told_, Some(told(1, 5, "step")));
        assert!(matches!(
            halts(&result).as_slice(),
            [(5, HaltReason::ProbeDone { rule, .. })] if rule == "step"
        ));
        for (name, rule) in READERS {
            let (result, told_) = watch(
                &machine(&[rule]),
                Vec::new(),
                ExecutionOptions::default(),
                None,
            );
            assert_eq!(told_, None, "{name}");
            assert_eq!(halts(&result), [(20, &HaltReason::DepthBound)], "{name}");
        }
    }

    /// A probe that reads the log, the `<cpu>` holding it or the whole configuration keeps the
    /// log as it is, and no return is claimed; one that reads only `<mode>` does not, and is told
    /// of the return. A stop condition that declares nothing it reads keeps every cell where it
    /// is asked, at the arrivals of a stop rule (here `idle`, which the run never takes, so the
    /// condition is never asked and no arrival is counted); one that declares the cells it reads
    /// keeps those (the log: no return) and lets the rest be blanked (`<mode>`: the return); without
    /// a stop rule it is never asked and changes nothing.
    #[test]
    fn a_cell_the_probe_or_a_stop_condition_reads_is_never_blanked() {
        let definition = machine(&[]);
        let read = |path: &[&str]| vec![path.iter().map(|symbol| (*symbol).to_owned()).collect()];
        for path in [&LOG[..], &LOG[..2], &LOG[..1]] {
            let (result, told_) = watch(&definition, read(path), ExecutionOptions::default(), None);
            assert_eq!(told_, None, "{path:?}");
            assert_eq!(halts(&result), [(20, &HaltReason::DepthBound)], "{path:?}");
        }
        let (_, told_) = watch(
            &definition,
            read(&["top", "mode"]),
            ExecutionOptions::default(),
            None,
        );
        assert_eq!(told_, Some(told(1, 5, "step")));
        let stopping = ExecutionOptions {
            cut_point_rules: BTreeSet::from(["idle".to_owned()]),
            ..ExecutionOptions::default()
        };
        let (result, told_) = watch(&definition, Vec::new(), stopping.clone(), Some(None));
        assert_eq!(told_, None);
        assert_eq!(halts(&result), [(20, &HaltReason::DepthBound)]);
        let (result, told_) = watch(
            &definition,
            Vec::new(),
            stopping.clone(),
            Some(Some(read(&LOG))),
        );
        assert_eq!(told_, None);
        assert_eq!(halts(&result), [(20, &HaltReason::DepthBound)]);
        let (_, told_) = watch(
            &definition,
            Vec::new(),
            stopping.clone(),
            Some(Some(read(&["top", "mode"]))),
        );
        assert_eq!(told_, Some(told(1, 5, "step")));
        let (_, told_) = watch(&definition, Vec::new(), stopping, None);
        assert_eq!(told_, Some(told(1, 5, "step")));
        let (_, told_) = watch(
            &definition,
            Vec::new(),
            ExecutionOptions::default(),
            Some(None),
        );
        assert_eq!(told_, Some(told(1, 5, "step")));
    }

    /// The states a run of `definition` from counter 0 reaches up to `depth`, in order: the
    /// successor of each step, as a probe at every rule's after point sees it.
    fn reached(definition: &BackendDefinition, depth: u64) -> Vec<crate::term::Term> {
        struct Recording(Vec<crate::term::Term>);
        impl Probe for Recording {
            fn observe(&mut self, point: &ProbeArrival<'_>) -> ProbeDecision {
                self.0.push(point.state().term.clone());
                ProbeDecision::Continue
            }

            fn ended(&mut self, _: &ProbeLeaf<'_>) {}
        }
        let initial = r#"top{}(cpu{}(pc{}(\dv{SortInt{}}("0")), log{}(listUnit{}())), mode{}(\dv{SortInt{}}("0")), seen{}(listUnit{}()))"#;
        let pattern = Pattern {
            term: definition
                .internalize_term(&parse_pattern(initial).unwrap(), &[])
                .unwrap(),
            constraints: Vec::new(),
        };
        let mut recording = Recording(Vec::new());
        crate::rewrite::execute_with_probe(
            definition,
            pattern,
            ExecutionOptions {
                max_depth: depth,
                probe_rules: crate::rewrite::ProbeRules {
                    before: BTreeSet::new(),
                    after: BTreeSet::from(["step".to_owned(), "back".to_owned()]),
                },
                ..ExecutionOptions::default()
            },
            &crate::smt::NoSolver,
            None,
            None,
            &mut recording,
        )
        .unwrap();
        recording.0
    }

    /// The resident set of the process, in KiB.
    fn resident_kib() -> u64 {
        std::fs::read_to_string("/proc/self/status")
            .ok()
            .and_then(|status| {
                status
                    .lines()
                    .find_map(|line| line.strip_prefix("VmRSS:"))
                    .and_then(|rest| rest.trim().trim_end_matches("kB").trim().parse().ok())
            })
            .unwrap_or(0)
    }

    /// Brent's algorithm (one saved state, renewed at power-of-two distances) against the table
    /// of `probe::CycleWatch` (4096 states), on paths of `lead` states before a loop of `length`
    /// states, the log blanked: where each recognizes the return, its time per state and the
    /// memory the table keeps. Run alone, single-threaded, with `--ignored --nocapture
    /// --test-threads=1`.
    #[test]
    #[ignore = "a measurement, recorded in the decision on Brent's algorithm (`probe`, \"Cycles\")"]
    fn brent_against_the_table() {
        use crate::rewrite::probe::{CycleWatch, Watched};
        let effects = crate::transition::EffectJournal::default();
        for (lead, length) in [(1, 4), (100, 41), (4000, 41), (10, 5000), (5000, 5000)] {
            // The counter's states 1 .. lead - 1 lead in; lead ..= last loop.
            let last = lead + length - 1;
            let definition = machine_looping(lead, last, &[]);
            let blank = definition.unread_cells().cells().to_vec();
            let states = reached(&definition, 4 * (lead + length) + 16);
            let watched = |index: usize| Watched {
                depth: index as u64 + 1,
                term: &states[index],
                stops: (0, 0),
                effects: &effects,
                io: None,
            };
            let before = resident_kib();
            let mut table = CycleWatch::new(4096, blank.clone()).unwrap();
            let start = std::time::Instant::now();
            let found =
                (0..states.len()).find(|&index| table.returns(&watched(index), 0).is_some());
            let table_time = start.elapsed();
            let table_kib = resident_kib().saturating_sub(before);
            let table_seen = found.map_or(states.len(), |index| index + 1);
            drop(table);
            let start = std::time::Instant::now();
            let mut saved: Option<crate::term::Term> = None;
            let (mut power, mut distance) = (1_usize, 0_usize);
            let mut brent = None;
            for (index, state) in states.iter().enumerate() {
                let key = blank
                    .iter()
                    .fold(state.clone(), |key, cell| cell.blanked(&key).unwrap_or(key));
                if saved.as_ref() == Some(&key) {
                    brent = Some(index);
                    break;
                }
                distance += 1;
                if saved.is_none() || distance == power {
                    saved = Some(key);
                    power *= 2;
                    distance = 0;
                }
            }
            let brent_time = start.elapsed();
            let brent_seen = brent.map_or(states.len(), |index| index + 1);
            // The loop's first state is the `lead`th reached (index lead - 1).
            let entry = usize::try_from(lead).unwrap() - 1;
            eprintln!(
                "lead {lead} length {length}: table found at {:?} (latency {:?}), {} ns/state, \
                 {table_kib} KiB resident for {} kept; brent found at {:?} (latency {:?}), \
                 {} ns/state",
                found.map(|index| index + 1),
                found.map(|index| index - entry),
                table_time.as_nanos() / u128::try_from(table_seen).unwrap(),
                table_seen.min(4096),
                brent.map(|index| index + 1),
                brent.map(|index| index - entry),
                brent_time.as_nanos() / u128::try_from(brent_seen).unwrap(),
            );
        }
    }
}
