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
//! along the path, every node is an application of the path's symbol or a conjunction, each of
//! whose conjuncts is walked at the conjunction's position, until each branch of the walk reaches
//! either
//! - a variable `V` standing for the cell or for one of its ancestors (a frame), or
//! - the cell's content, which is a variable `X`.
//!
//! A conjunction on the path is an alias, `P #as V` in K: k-rust's frontend writes one where a
//! rule puts a subterm of its left-hand side back unchanged, a cell group the rule reads a cell of
//! and writes none of, say (`kompile.terms.minimize`, `minimize_term_construction`), so the cell
//! is reached twice, as a frame `V` at the group and inside `P`.
//!
//! Anything else on the way (an injection, another symbol, a list pattern at the content)
//! disqualifies the cell. So does a left-hand side whose root is not a free constructor; one rooted
//! at another free constructor than the path's top symbol never matches a state rooted at it, and
//! is no concern, nor is a conjunction one of whose conjuncts is so rooted. The variables reached
//! (each a `V` or an `X`) then
//! - each occur exactly once in the left-hand side: a second occurrence tests an equality;
//! - each occur nowhere in the rule's `requires`, `ensures`, an alternative's `ensures` or its
//!   existentials;
//! - are such that in each alternative of the right-hand side (which is a term or a disjunction
//!   of terms) exactly one of them occurs, exactly once, at its own position: `V` itself where `V`
//!   stood, and at the content either `X` or a list whose middle is `X`, `heads ++ X ++ tails`,
//!   the heads and tails free of `X` (`[..log, e]` in KRS, `_List_(X, ListItem(e))` in KORE); the
//!   others occur nowhere in it.
//!
//! No equation may be tried at a node on the path either: a function, simplification or ceil
//! equation whose left-hand side is rooted at a symbol of the path, or has no symbol at its root,
//! disqualifies the cell, and so does a predicate equation whose left-hand side names a symbol of
//! the path.
//!
//! The candidates are the positions where some rule's left-hand side, walked from its root
//! through free constructors and conjunctions, holds a cell of one argument of a `List` sort. A cell no left-hand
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
//!   constructors, so a match decomposes the spine of `s` and of `s[D]` alike. A conjunction
//!   matches a term where each of its conjuncts matches that term under the one substitution, and
//!   its conjuncts share no variable reached (each occurs once in the left-hand side), so each
//!   conjunct decomposes alike too. Each variable reached is bound to `C` (or to the subtree at its
//!   position, which holds `C`) and to `D` (or the subtree holding `D`), and every other position
//!   of the left-hand side lies apart from `p` and is matched against the same subterm of both.
//!   Each variable reached occurs once, so no other part of the match compares it with anything.
//! - Its conditions are the same predicates under both matches: they do not mention the
//!   variables reached. So they hold of one exactly where they hold of the other, and the rules of a
//!   higher priority match and hold alike too.
//! - Its successors agree outside `p`: of the variables reached, a right-hand side holds one,
//!   once and at its own position, and no other, so the successor of `s[D]` is the successor of `s`
//!   with `heads ++ D ++ tails` (or `D`) in place of `heads ++ C ++ tails` (or `C`), and the
//!   `ensures` mentions none of them. They
//!   agree on definedness: list concatenation is total, and `C` and `D` are each the content of a
//!   defined state, so the content at `p` is defined exactly where `heads` and `tails` are, which
//!   do not depend on it. (A `Map` or `Set` concatenation is partial, so a repeated key or element
//!   could make one undefined and not the other: such cells are never unread cells.)
//! - No equation of the definition is applied to a term holding `C`: a step's normalization tries
//!   equations at the nodes of the successor, and the nodes holding `C` are the spine nodes, where
//!   no equation is rooted, and `C` and its parts, whose values the equations do not change. A
//!   function application holding `C` would need a rule that hands a variable reached to the function,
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
//! # Explanation
//!
//! The analysis records what it decided of every candidate of a `List` sort
//! ([`BackendDefinition::unread_cell_candidates`]): that no step reads it, or the first sentence
//! found to read it. Rules are tried before equations, each in the theory's order. A rule is named
//! by its label (or `UNIQUE_ID`) and written position, with the clause of the rule check above it
//! breaks ([`RuleClause`]); an equation by its theory, its key and its label (or `UNIQUE_ID`) and
//! position ([`CellReader::Equation`]). So an author can see why a cell they expect a return to be
//! recognized up to is kept, and which rule to change.
//!
//! # What else reads a cell
//!
//! The definition is not the only reader of a state: a probe reads cells at its points
//! ([`super::Probe::read_cells`]) and a stop condition at arrivals
//! ([`super::StopCondition::read_cells`]). The run protects what they read (`probe`, "Cycles");
//! this module answers only for the definition.

use std::{collections::BTreeMap, sync::Arc};

use crate::{
    condition::Condition,
    definition::BackendDefinition,
    rule::{Predicate, RewriteRule, RuleOrigin, RuleRhs, TermIndex},
    term::{
        HeadRole, Name, Symbol, Term, TermKind, Variable, names::rule_variable_definition_name,
    },
};

/// A cell no step of the definition reads ([module documentation](self)).
#[derive(Clone, Debug, Eq, PartialEq)]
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

/// The unread cells of a definition ([module documentation](self)), in path order, and what the
/// analysis decided of every candidate.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct UnreadCells {
    cells: Vec<UnreadCell>,
    candidates: Vec<CandidateCell>,
}

impl UnreadCells {
    /// Every unread cell.
    pub(crate) fn cells(&self) -> &[UnreadCell] {
        &self.cells
    }

    /// Every candidate cell of a `List` sort, in path order, with what the analysis decided of
    /// it ([module documentation](self), "Explanation").
    pub(crate) fn candidates(&self) -> &[CandidateCell] {
        &self.candidates
    }

    /// The unread cells none of `read` reads: a read path that is a prefix of a cell's path reads
    /// it (an ancestor holds it), and so does one its path is a prefix of (a part of it).
    pub(crate) fn unread_by(&self, read: &[Vec<String>]) -> Vec<UnreadCell> {
        self.cells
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

/// The unread cells of `definition` a run compares states up to: those neither the probe reads
/// (`probe_reads`) nor, where the run asks a stop condition (`condition_reads` is `Some`), the
/// condition reads; a condition that declares nothing it reads (`Some(None)`) may read anything,
/// so nothing is blanked (`probe`, "Cells no step reads"). Every run's cycle watch blanks these
/// (`Execution::seed`), and [`BackendDefinition::blanked_cell_paths`] reports them.
pub(crate) fn blanked_cells(
    definition: &BackendDefinition,
    probe_reads: &[Vec<String>],
    condition_reads: Option<Option<&[Vec<String>]>>,
) -> Vec<UnreadCell> {
    match condition_reads {
        Some(None) => Vec::new(),
        reads => {
            let mut read = probe_reads.to_vec();
            read.extend(reads.flatten().into_iter().flatten().cloned());
            definition.unread_cells().unread_by(&read)
        }
    }
}

/// A candidate cell of a `List` sort ([module documentation](self), "Explanation"): its path of
/// cell symbols from the configuration's top cell down, and the first reader the analysis found,
/// `None` where it found none, so that the cell is unread.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CandidateCell {
    pub path: Vec<String>,
    pub reader: Option<CellReader>,
}

/// The first sentence of the definition found to read a candidate cell, and how.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CellReader {
    /// A rewrite rule, by label (or `UNIQUE_ID`), at its written position where it has one,
    /// with the clause of the rule check it breaks.
    Rule {
        rule: String,
        position: Option<String>,
        clause: RuleClause,
    },
    /// An equation that can be tried at a node of the cell's path, by its theory, its key, its
    /// label (or `UNIQUE_ID`) and its written position.
    Equation {
        theory: EquationTheory,
        key: EquationKey,
        equation: String,
        position: Option<String>,
    },
}

/// The clause of the rule check ([module documentation](self), "Meaning") a rule breaks. The
/// variable is the one the left-hand side holds at the cell's content, at the cell or at one of
/// its ancestors.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RuleClause {
    /// The left-hand side's root is no free constructor.
    Root,
    /// Walked along the cell's path, the left-hand side holds neither the path's symbol nor a
    /// variable at this position (a cell symbol's name, or `content`): a pattern into the cell,
    /// an injection or another symbol.
    Pattern { at: String },
    /// The variable occurs more than once in the left-hand side, which tests an equality.
    Repeated { variable: String },
    /// The variable is an existential of the rule.
    Existential { variable: String },
    /// The rule's `requires` mentions the variable.
    Requires { variable: String },
    /// The rule's `ensures`, or an alternative's, mentions one of these variables.
    Ensures { variables: Vec<String> },
    /// A right-hand side alternative does not hold exactly one of these variables, once, at its
    /// own position (itself, or at the content a list whose middle it is), and none of the others.
    RightSide { variables: Vec<String> },
    /// The right-hand side is no term or disjunction of terms.
    RightSideShape,
}

/// The theory of an equation that reads a candidate cell.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EquationTheory {
    Function,
    Simplification,
    Ceil,
    Predicate,
}

/// How an equation reads a candidate cell: it is keyed at a symbol of the path, or at a variable
/// or a conjunction (no symbol at its root, so it may be tried at any node), or, for a predicate
/// equation, its left-hand side names a symbol of the path.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum EquationKey {
    Symbol(String),
    Variable,
    And,
    Names(String),
}

impl std::fmt::Display for CellReader {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let at = |position: &Option<String>| {
            position
                .as_ref()
                .map_or_else(String::new, |position| format!(" ({position})"))
        };
        match self {
            Self::Rule {
                rule,
                position,
                clause,
            } => write!(f, "rule `{rule}`{}: {clause}", at(position)),
            Self::Equation {
                theory,
                key,
                equation,
                position,
            } => {
                let theory = match theory {
                    EquationTheory::Function => "function",
                    EquationTheory::Simplification => "simplification",
                    EquationTheory::Ceil => "ceil",
                    EquationTheory::Predicate => "predicate",
                };
                let key = match key {
                    EquationKey::Symbol(symbol) => format!("is keyed at `{symbol}` on the path"),
                    EquationKey::Variable => {
                        "is keyed at a variable, so it may be tried at any node".to_owned()
                    }
                    EquationKey::And => {
                        "is keyed at a conjunction, so it may be tried at any node".to_owned()
                    }
                    EquationKey::Names(symbol) => format!("names `{symbol}` on the path"),
                };
                write!(f, "{theory} equation `{equation}`{} {key}", at(position))
            }
        }
    }
}

impl std::fmt::Display for RuleClause {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Root => write!(f, "its left-hand side's root is no constructor"),
            Self::Pattern { at } => write!(
                f,
                "its left-hand side holds neither a cell nor a variable at `{at}` (a pattern into it, an injection or another symbol)"
            ),
            Self::Repeated { variable } => {
                write!(
                    f,
                    "`{variable}` occurs more than once in its left-hand side"
                )
            }
            Self::Existential { variable } => write!(f, "`{variable}` is an existential"),
            Self::Requires { variable } => write!(f, "its `requires` mentions `{variable}`"),
            Self::Ensures { variables } => {
                write!(f, "its `ensures` mentions `{}`", variables.join("` or `"))
            }
            Self::RightSide { variables } => write!(
                f,
                "its right-hand side does not put exactly one of `{}` back, once and in place (it moves, drops, copies or hands it to a function)",
                variables.join("`, `")
            ),
            Self::RightSideShape => write!(f, "its right-hand side is no term"),
        }
    }
}

/// A candidate position: its symbols, and the argument each but the last holds the next one at.
type Position = (Vec<Arc<Symbol>>, Vec<usize>);

/// The unread cells of `definition` ([module documentation](self)), and the decision on every
/// candidate.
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
    let mut analysis = UnreadCells::default();
    for (symbols, indices) in candidates.into_values() {
        let Some(list) = symbols
            .last()
            .and_then(|symbol| symbol.argument_sorts.first())
            .and_then(|content| definition.list_collection(*content))
        else {
            continue;
        };
        let cell = Candidate {
            symbols: &symbols,
            indices: &indices,
        };
        let reader = rules
            .iter()
            .find_map(|rule| rule_reader(rule, &cell))
            .or_else(|| equation_reader(definition, &cell));
        if reader.is_none() {
            analysis.cells.push(UnreadCell {
                symbols: symbols.clone().into_boxed_slice(),
                indices: indices.clone().into_boxed_slice(),
                blank: Term::list(list, Vec::new(), None),
            });
        }
        analysis.candidates.push(CandidateCell {
            path: symbols
                .iter()
                .map(|symbol| symbol.name.to_string())
                .collect(),
            reader,
        });
    }
    analysis
}

/// Record in `out` every position of `term`, reached from its root through free constructors at
/// unique argument positions and through conjunctions, that holds a cell of one argument of a
/// `List` sort. `symbols` and `indices` are the position of `term`.
fn collect_candidates(
    definition: &BackendDefinition,
    term: &Term,
    symbols: &mut Vec<Arc<Symbol>>,
    indices: &mut Vec<usize>,
    out: &mut BTreeMap<Vec<Name>, Position>,
) {
    if let TermKind::And(left, right) = term.kind() {
        collect_candidates(definition, left, symbols, indices, out);
        collect_candidates(definition, right, symbols, indices, out);
        return;
    }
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
        if let Some(child) = head_through_conjunctions(argument)
            && unique_position(symbol, child) == Some(index)
        {
            indices.push(index);
            collect_candidates(definition, argument, symbols, indices, out);
            indices.pop();
        }
    }
    symbols.pop();
}

/// The symbol of the first application `term` is, or is a conjunct of.
fn head_through_conjunctions(term: &Term) -> Option<&Symbol> {
    match term.kind() {
        TermKind::Application { symbol, .. } => Some(symbol),
        TermKind::And(left, right) => {
            head_through_conjunctions(left).or_else(|| head_through_conjunctions(right))
        }
        _ => None,
    }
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

    /// The name of position `depth`: its cell symbol's, or `content` for the content.
    fn position_name(&self, depth: usize) -> String {
        self.symbols
            .get(depth)
            .map_or_else(|| "content".to_owned(), |symbol| symbol.name.to_string())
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

/// Where a rule's left-hand side, walked along a candidate's path, stops being classified.
enum Unclassified {
    /// A root at another free constructor: the rule never matches a state rooted at the path's
    /// top symbol.
    Elsewhere,
    /// A root that is no free constructor.
    Root,
    /// Anything else at that position, which the analysis does not classify.
    At(usize),
}

/// The variables a rule's left-hand side holds on the candidate's path, each with its position:
/// a frame at the cell or an ancestor, or the content. Each conjunct of a conjunction on the path
/// is walked at the conjunction's position.
fn reach<'t>(
    node: &'t Term,
    depth: usize,
    cell: &Candidate<'_>,
    out: &mut Vec<(&'t Variable, usize)>,
) -> Result<(), Unclassified> {
    match node.kind() {
        TermKind::Variable(variable) => {
            out.push((variable, depth));
            Ok(())
        }
        TermKind::And(left, right) => {
            let left = reach(left, depth, cell, out);
            let right = reach(right, depth, cell, out);
            // A conjunct that never matches a state rooted at the top symbol makes the whole
            // conjunction never match one.
            match (left, right) {
                (Err(Unclassified::Elsewhere), _) | (_, Err(Unclassified::Elsewhere)) => {
                    Err(Unclassified::Elsewhere)
                }
                (Err(stop), _) | (_, Err(stop)) => Err(stop),
                (Ok(()), Ok(())) => Ok(()),
            }
        }
        TermKind::Application {
            symbol, arguments, ..
        } if depth < cell.content() && symbol.name == cell.symbols[depth].name => {
            let index = if depth + 1 == cell.content() {
                if arguments.len() != 1 {
                    return Err(Unclassified::At(depth));
                }
                0
            } else {
                cell.indices[depth]
            };
            let child = arguments.get(index).ok_or(Unclassified::At(depth))?;
            reach(child, depth + 1, cell, out)
        }
        TermKind::Application { symbol, .. }
            if depth == 0 && symbol.attributes.head_role() == HeadRole::FreeConstructor =>
        {
            Err(Unclassified::Elsewhere)
        }
        _ if depth == 0 => Err(Unclassified::Root),
        _ => Err(Unclassified::At(depth)),
    }
}

/// Where `rule` reads the candidate's content, how ([module documentation](self)); `None` where
/// it leaves it unread.
fn rule_reader(rule: &RewriteRule, cell: &Candidate<'_>) -> Option<CellReader> {
    rule_clause(rule, cell).map(|clause| CellReader::Rule {
        rule: rule
            .attributes
            .label
            .clone()
            .unwrap_or_else(|| rule.attributes.unique_id.clone()),
        position: written_position(&rule.attributes.origins),
        clause,
    })
}

/// The first clause of the rule check `rule` breaks for the candidate, if any.
fn rule_clause(rule: &RewriteRule, cell: &Candidate<'_>) -> Option<RuleClause> {
    let mut reached = Vec::new();
    match reach(&rule.lhs, 0, cell, &mut reached) {
        Ok(()) => {}
        Err(Unclassified::Elsewhere) => return None,
        Err(Unclassified::Root) => return Some(RuleClause::Root),
        Err(Unclassified::At(depth)) => {
            return Some(RuleClause::Pattern {
                at: cell.position_name(depth),
            });
        }
    }
    for &(variable, _) in &reached {
        let variable_name = || rule_variable_definition_name(&variable.name);
        if occurrences(&rule.lhs, variable) != 1 {
            return Some(RuleClause::Repeated {
                variable: variable_name(),
            });
        }
        if rule.existentials.contains(variable) {
            return Some(RuleClause::Existential {
                variable: variable_name(),
            });
        }
        if mentions(rule.requires.iter(), variable) {
            return Some(RuleClause::Requires {
                variable: variable_name(),
            });
        }
        if mentions(rule.ensures.iter(), variable) {
            return Some(RuleClause::Ensures {
                variables: vec![variable_name()],
            });
        }
    }
    let named = || {
        reached
            .iter()
            .map(|(variable, _)| rule_variable_definition_name(&variable.name))
            .collect::<Vec<_>>()
    };
    // Exactly one of the variables reached occurs in the alternative, once, at its own position.
    let keeps = |term: &Term| {
        let mut occurring = reached
            .iter()
            .filter(|(variable, _)| occurrences(term, variable) > 0);
        match (occurring.next(), occurring.next()) {
            (Some(&(variable, depth)), None) => {
                occurrences(term, variable) == 1
                    && cell
                        .at(term, depth)
                        .is_some_and(|kept| holds_in_place(kept, variable, depth == cell.content()))
            }
            _ => false,
        }
    };
    let ensures_mentions = |predicates: &Condition| {
        reached
            .iter()
            .any(|(variable, _)| mentions(predicates.iter(), variable))
    };
    match &rule.rhs {
        RuleRhs::Term(term) => (!keeps(term)).then(|| RuleClause::RightSide { variables: named() }),
        RuleRhs::Disjunction(alternatives) => alternatives.iter().find_map(|alternative| {
            if !keeps(&alternative.term) {
                Some(RuleClause::RightSide { variables: named() })
            } else if ensures_mentions(&alternative.ensures) {
                Some(RuleClause::Ensures { variables: named() })
            } else {
                None
            }
        }),
        RuleRhs::Top | RuleRhs::Bottom | RuleRhs::Predicates(_) => Some(RuleClause::RightSideShape),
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

/// The first equation that can be tried at a node of the candidate's path ([module
/// documentation](self)), if any.
fn equation_reader(definition: &BackendDefinition, cell: &Candidate<'_>) -> Option<CellReader> {
    let theories = [
        (EquationTheory::Function, definition.function_theory()),
        (
            EquationTheory::Simplification,
            definition.simplification_theory(),
        ),
        (EquationTheory::Ceil, definition.ceil_theory()),
    ];
    for (theory, equations) in theories {
        for (index, by_priority) in equations {
            let key = match index {
                TermIndex::Symbol(name) if cell.on_path(name) => {
                    EquationKey::Symbol(name.to_string())
                }
                TermIndex::Variable => EquationKey::Variable,
                TermIndex::And => EquationKey::And,
                _ => continue,
            };
            if let Some(equation) = by_priority.values().flatten().next() {
                return Some(CellReader::Equation {
                    theory,
                    key,
                    equation: equation
                        .attributes
                        .label
                        .clone()
                        .unwrap_or_else(|| equation.attributes.unique_id.clone()),
                    position: written_position(&equation.attributes.origins),
                });
            }
        }
    }
    definition
        .predicate_simplification_theory()
        .values()
        .flatten()
        .find_map(|rule| {
            let mut named = None;
            rule.lhs.visit_terms(&mut |term| {
                term.visit_symbols(&mut |symbol| {
                    if named.is_none() && cell.on_path(&symbol.name) {
                        named = Some(symbol.name.to_string());
                    }
                });
            });
            named.map(|name| CellReader::Equation {
                theory: EquationTheory::Predicate,
                key: EquationKey::Names(name),
                equation: rule
                    .attributes
                    .label
                    .clone()
                    .unwrap_or_else(|| rule.attributes.unique_id.clone()),
                position: written_position(&rule.attributes.origins),
            })
        })
}

/// The written position of a sentence's first origin, where it carries one.
fn written_position(origins: &[RuleOrigin]) -> Option<String> {
    origins.first().and_then(RuleOrigin::written_position)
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

    use super::{CandidateCell, CellReader, EquationKey, EquationTheory, RuleClause};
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

    /// A rule that never fires from mode 0 and counter 0 to 3 and holds `<cpu>` by an alias, as
    /// k-rust's frontend writes a rule that reads `<pc>` and puts the whole `<cpu>` back unchanged
    /// (`P #as C`): the log is reached twice, as the frame `C` at `<cpu>` and as `G` (or the content
    /// `L`) inside `P`. `lhs_cpu` is `P`'s `<log>` argument, `requires` the condition and `rhs` the
    /// right-hand side's `<cpu>`, `<mode>` and `<seen>`.
    fn aliased(label: &str, log: &str, requires: Option<&str>, rhs: &str) -> String {
        rewrite(
            label,
            &format!(
                r#"top{{}}(\and{{SortCpu{{}}}}(cpu{{}}(pc{{}}(\dv{{SortInt{{}}}}("7")), {log}), C:SortCpu{{}}), M:SortMode{{}}, S:SortSeen{{}})"#
            ),
            requires,
            &format!("top{{}}({rhs})"),
        )
    }

    /// The alias rule of [`aliased`] that leaves the log unread: `<cpu>` put back as `C`, with the
    /// log held as a frame at the cell inside `P`.
    fn alias_keeping() -> String {
        aliased(
            "keeps",
            "G:SortLog{}",
            None,
            r#"C:SortCpu{}, mode{}(\dv{SortInt{}}("0")), S:SortSeen{}"#,
        )
    }

    /// Alias rules of [`aliased`] that each read the log.
    fn alias_readers() -> Vec<(&'static str, String, RuleClause)> {
        let variable = |name: &str| name.to_owned();
        vec![
            // The alias in a condition.
            (
                "requires",
                aliased(
                    "requires",
                    "G:SortLog{}",
                    Some(r#"ltInt{}(peek{}(C:SortCpu{}), \dv{SortInt{}}("100"))"#),
                    r#"C:SortCpu{}, M:SortMode{}, S:SortSeen{}"#,
                ),
                RuleClause::Requires {
                    variable: variable("C"),
                },
            ),
            // The alias handed to a function besides being put back.
            (
                "function",
                aliased(
                    "function",
                    "G:SortLog{}",
                    None,
                    r#"C:SortCpu{}, mode{}(peek{}(C:SortCpu{})), S:SortSeen{}"#,
                ),
                RuleClause::RightSide {
                    variables: vec!["G".to_owned(), "C".to_owned()],
                },
            ),
            // Both reached variables on the right: the alias in place, the content copied into
            // `<seen>`.
            (
                "both",
                aliased(
                    "both",
                    "log{}(L:SortList{})",
                    None,
                    r#"C:SortCpu{}, M:SortMode{}, seen{}(L:SortList{})"#,
                ),
                RuleClause::RightSide {
                    variables: vec!["L".to_owned(), "C".to_owned()],
                },
            ),
            // The same with the alias as the first conjunct, so the variable in place is reached
            // first.
            (
                "both-alias-first",
                rewrite(
                    "both-alias-first",
                    r#"top{}(\and{SortCpu{}}(C:SortCpu{}, cpu{}(pc{}(\dv{SortInt{}}("7")), log{}(L:SortList{}))), M:SortMode{}, S:SortSeen{})"#,
                    None,
                    r#"top{}(C:SortCpu{}, M:SortMode{}, seen{}(L:SortList{}))"#,
                ),
                RuleClause::RightSide {
                    variables: vec!["C".to_owned(), "L".to_owned()],
                },
            ),
            // A list pattern into the log under a conjunct.
            (
                "pattern",
                aliased(
                    "pattern",
                    "log{}(listConcat{}(L:SortList{}, listItem{}(E:SortInt{})))",
                    None,
                    r#"C:SortCpu{}, M:SortMode{}, S:SortSeen{}"#,
                ),
                RuleClause::Pattern {
                    at: "content".to_owned(),
                },
            ),
        ]
    }

    /// A rule that holds `<cpu>` by an alias, puts it back unchanged and holds the log inside it
    /// as a frame, leaves the log unread (Foldiboy round 4, R4-1: such a rule disqualified every
    /// cell inside the group); one that puts the alias in a condition, hands it to a function,
    /// copies the content elsewhere or matches a pattern into the log under a conjunct reads it,
    /// and the explanation names the rule and the clause it breaks.
    #[test]
    fn a_rule_holding_the_cell_group_by_an_alias_leaves_the_log_unread_unless_it_reads_it() {
        let keeping = alias_keeping();
        assert_eq!(paths(&machine(&[&keeping])), log());
        let (_, told_) = watch(
            &machine(&[&keeping]),
            Vec::new(),
            ExecutionOptions::default(),
            None,
        );
        assert_eq!(told_, Some(told(1, 5, "step")));
        for (name, rule, clause) in alias_readers() {
            let definition = machine(&[&rule]);
            assert_eq!(paths(&definition), Vec::<Vec<String>>::new(), "{name}");
            let candidates = definition.unread_cell_candidates();
            let log = candidates
                .iter()
                .find(|candidate| candidate.path == LOG)
                .expect("the log is a candidate");
            assert!(
                matches!(
                    &log.reader,
                    Some(CellReader::Rule { rule, clause: found, .. })
                        if rule == name && *found == clause
                ),
                "{name}: {:?}",
                log.reader
            );
            let (_, told_) = watch(&definition, Vec::new(), ExecutionOptions::default(), None);
            assert_eq!(told_, None, "{name}");
        }
    }

    /// The explanation lists every candidate of a `List` sort in path order, the log with no
    /// reader where nothing reads it and with the first reader where something does: a rule by
    /// its label and clause, an equation by its theory and key. `<seen>`, which no rule's
    /// left-hand side names, is no candidate.
    #[test]
    fn the_explanation_names_the_first_reader_of_each_candidate() {
        let candidates = machine(&[]).unread_cell_candidates();
        assert_eq!(
            candidates,
            vec![CandidateCell {
                path: log().remove(0),
                reader: None,
            }]
        );
        let condition = READERS
            .iter()
            .find(|(name, _)| *name == "condition")
            .unwrap()
            .1;
        let reader = machine(&[condition]).unread_cell_candidates()[0]
            .reader
            .clone();
        assert!(
            matches!(
                &reader,
                Some(CellReader::Rule { rule, clause: RuleClause::Requires { variable }, .. })
                    if rule == "condition" && variable == "L"
            ),
            "{reader:?}"
        );
        assert_eq!(
            reader.unwrap().to_string(),
            "rule `condition`: its `requires` mentions `L`"
        );
        let simplification = r#"axiom{R} \implies{R}(\top{R}(), \equals{SortLog{}, R}(log{}(listConcat{}(L:SortList{}, listItem{}(\dv{SortInt{}}("99")))), \and{SortLog{}}(log{}(L:SortList{}), \top{SortLog{}}()))) [simplification{}()]"#;
        let reader = machine(&[simplification]).unread_cell_candidates()[0]
            .reader
            .clone();
        assert!(
            matches!(
                &reader,
                Some(CellReader::Equation {
                    theory: EquationTheory::Simplification,
                    key: EquationKey::Symbol(symbol),
                    ..
                }) if symbol == "log"
            ),
            "{reader:?}"
        );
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
            assert_eq!(
                halts(&result),
                [(20, &HaltReason::DepthBound { open: None })],
                "{name}"
            );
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
            assert_eq!(
                halts(&result),
                [(20, &HaltReason::DepthBound { open: None })],
                "{path:?}"
            );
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
        assert_eq!(
            halts(&result),
            [(20, &HaltReason::DepthBound { open: None })]
        );
        let (result, told_) = watch(
            &definition,
            Vec::new(),
            stopping.clone(),
            Some(Some(read(&LOG))),
        );
        assert_eq!(told_, None);
        assert_eq!(
            halts(&result),
            [(20, &HaltReason::DepthBound { open: None })]
        );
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
