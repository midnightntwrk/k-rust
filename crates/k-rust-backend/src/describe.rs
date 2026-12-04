//! Every reason the backend gives for an outcome, in words.
//!
//! A reason is a fact about the request, the definition, the solver or the backend's limits, and
//! a reader is told that fact, never the Rust value that carries it. Each reason type has one
//! description: `Display` when the reason carries everything its words need, and `at(sort)` when
//! it names a predicate, which is printed as a pattern of the sort of the state it constrains.
//! Every description is an exhaustive `match` without a catch-all arm, so a new variant does not
//! compile until it is given words.

use std::fmt::{self, Display};

use k_rust_kore::kore::printer::Printer;

use crate::{
    builtin::BuiltinError,
    externalize,
    matching::{MissingFact, SortError, UndecidedReason},
    proof::{ClaimIndeterminateReason, ProofIndeterminateReason},
    rewrite::{AppliedRule, HaltReason, IndeterminateReason},
    rule::Predicate,
    search::{IncompleteSearch, PatternMatchError},
    simplify::{ConditionIndeterminacy, SimplificationError},
    smt::{Satisfiability, SmtError, TranslationError},
    term::{Sort, Term, Variable},
};

/// A reason together with the sort of the state it concerns, which its predicates are printed
/// at: the value of [`HaltReason::at`], [`IndeterminateReason::at`] and
/// [`SimplificationError::at`].
pub struct AtSort<'a, T> {
    reason: &'a T,
    sort: &'a Sort,
}

impl HaltReason {
    /// Why a leaf halted; a predicate it names is printed at `sort`, the sort of the leaf's term.
    pub fn at<'a>(&'a self, sort: &'a Sort) -> AtSort<'a, Self> {
        AtSort { reason: self, sort }
    }
}

impl IndeterminateReason {
    /// Why a step could not decide its successors; a predicate it names is printed at `sort`,
    /// the sort of the state.
    pub fn at<'a>(&'a self, sort: &'a Sort) -> AtSort<'a, Self> {
        AtSort { reason: self, sort }
    }
}

impl SimplificationError {
    /// The failure with the term or predicate it names printed below it; a predicate is
    /// printed at `sort`, the sort of the pattern it constrains. `Display` gives the sentence
    /// alone.
    pub fn at<'a>(&'a self, sort: &'a Sort) -> AtSort<'a, Self> {
        AtSort { reason: self, sort }
    }
}

impl ProofIndeterminateReason {
    /// Why a proof state was left undecided; a predicate it names is printed at `sort`, the sort
    /// of the state's term.
    pub fn at<'a>(&'a self, sort: &'a Sort) -> AtSort<'a, Self> {
        AtSort { reason: self, sort }
    }
}

impl PatternMatchError {
    /// Why a match against a target pattern was not decided; a predicate it names is printed
    /// at `sort`, the sort of the target's term.
    pub fn at<'a>(&'a self, sort: &'a Sort) -> AtSort<'a, Self> {
        AtSort { reason: self, sort }
    }
}

fn pretty_term(term: &Term) -> String {
    Printer::pretty(100).print_pattern(&externalize::term(term))
}

fn compact_term(term: &Term) -> String {
    Printer::compact().print_pattern(&externalize::term(term))
}

fn pretty_predicate(predicate: &Predicate, sort: &Sort) -> String {
    Printer::pretty(100).print_pattern(&externalize::ml_pattern(predicate, sort))
}

fn printed_sort(sort: &Sort) -> String {
    externalize::sort(sort).to_string()
}

fn printed_variable(variable: &Variable) -> String {
    externalize::external_variable_name(&variable.name)
}

/// Each predicate on its own line, after a line break.
fn predicate_lines(predicates: &[Predicate], sort: &Sort) -> String {
    predicates
        .iter()
        .map(|predicate| format!("\n{}", pretty_predicate(predicate, sort)))
        .collect()
}

/// Each equation `left = right` of a match remainder on its own line, after a line break.
fn equality_lines(equalities: &[(Term, Term)]) -> String {
    equalities
        .iter()
        .map(|(left, right)| format!("\n{} = {}", compact_term(left), compact_term(right)))
        .collect()
}

/// `items` joined as an English list: `A`, `A and B`, `A, B and C`.
fn english_list(items: &[String]) -> String {
    match items {
        [] => String::new(),
        [only] => only.clone(),
        [init @ .., last] => format!("{} and {last}", init.join(", ")),
    }
}

/// A rule as a reader knows it: its label, or its unique id when it has none.
fn rule_name<'a>(label: Option<&'a str>, unique_id: &'a str) -> &'a str {
    label.unwrap_or(unique_id)
}

fn applied_rule_names(applied: &[AppliedRule]) -> String {
    english_list(
        &applied
            .iter()
            .map(|rule| rule_name(rule.label.as_deref(), &rule.unique_id).to_owned())
            .collect::<Vec<_>>(),
    )
}

fn plural(count: usize, one: &str, many: &str) -> String {
    format!("{count} {}", if count == 1 { one } else { many })
}

impl Display for AtSort<'_, HaltReason> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.reason {
            HaltReason::Stopped(cause) => write!(formatter, "{cause}"),
            HaltReason::Stuck => formatter.write_str("no rule rewrites the state"),
            HaltReason::Trivial {
                depth,
                rule_id,
                label,
                ..
            } => match rule_id {
                Some(rule_id) => write!(
                    formatter,
                    "rule {} applies and gives the state no defined successor at depth {depth}",
                    rule_name(label.as_deref(), rule_id)
                ),
                None => write!(
                    formatter,
                    "the step gives the state no defined successor at depth {depth}"
                ),
            },
            HaltReason::Vacuous {
                depth,
                rule_id,
                label,
                ..
            } => match rule_id {
                Some(rule_id) => write!(
                    formatter,
                    "the path condition became unsatisfiable at depth {depth}, after rule {}",
                    rule_name(label.as_deref(), rule_id)
                ),
                None => write!(
                    formatter,
                    "the path condition became unsatisfiable at depth {depth}"
                ),
            },
            HaltReason::Branch {
                branches,
                remainder,
                open,
            } => {
                let remainder = remainder.as_ref().map(|remainder| {
                    format!(
                        "the remainder where none of rules {} applies",
                        english_list(&remainder.rule_ids)
                    )
                });
                match (branches.as_slice(), remainder) {
                    ([], Some(remainder)) => {
                        write!(formatter, "the step leaves only {remainder}")
                    }
                    ([], None) => formatter.write_str("the step branches into no successor"),
                    (branches, remainder) => {
                        write!(
                            formatter,
                            "the step branches into {} by rules {}",
                            plural(branches.len(), "successor", "successors"),
                            applied_rule_names(branches)
                        )?;
                        match remainder {
                            Some(remainder) => write!(formatter, ", and {remainder}"),
                            None => Ok(()),
                        }
                    }
                }?;
                // The stop at the branch, and the open point the state's claim rests on where a
                // strict run stopped that claim there.
                match open {
                    Some(reason) => write!(
                        formatter,
                        "; the state reached rests on an open point: {}",
                        reason.at(self.sort)
                    ),
                    None => Ok(()),
                }
            }
            HaltReason::CutPointRule {
                rule,
                next_states,
                open,
            } => {
                write!(
                    formatter,
                    "the cut-point rule {rule} applies, with {}",
                    plural(next_states.len(), "next state", "next states")
                )?;
                // The user's stop, and the open point the state's claim rests on where a strict
                // run stopped that claim there.
                match open {
                    Some(reason) => write!(
                        formatter,
                        "; the state reached rests on an open point: {}",
                        reason.at(self.sort)
                    ),
                    None => Ok(()),
                }
            }
            HaltReason::TerminalRule { rule, open: None } => {
                write!(formatter, "the terminal rule {rule} applied")
            }
            // The user's stop, and the open point the state's claim rests on where a strict run
            // stopped that claim there.
            HaltReason::TerminalRule {
                rule,
                open: Some(reason),
            } => write!(
                formatter,
                "the terminal rule {rule} applied; the state reached rests on an open point: {}",
                reason.at(self.sort)
            ),
            HaltReason::StopUndecided { rule, reason } => write!(
                formatter,
                "the stop condition is undecided at the arrival at {rule}: {reason}"
            ),
            // The probe's stop, and the open point the state's claim rests on where a strict run
            // stopped that claim there.
            HaltReason::ProbeDifference {
                rule,
                side,
                reason,
                open,
            } => {
                write!(
                    formatter,
                    "the probe found a difference at the point {} {rule}: {reason}",
                    side_word(*side)
                )?;
                match open {
                    Some(open) => write!(
                        formatter,
                        "; the state reached rests on an open point: {}",
                        open.at(self.sort)
                    ),
                    None => Ok(()),
                }
            }
            HaltReason::ProbeDone { rule, side, open } => {
                write!(
                    formatter,
                    "the probe needs nothing more of the path at the point {} {rule}",
                    side_word(*side)
                )?;
                match open {
                    Some(open) => write!(
                        formatter,
                        "; the state reached rests on an open point: {}",
                        open.at(self.sort)
                    ),
                    None => Ok(()),
                }
            }
            HaltReason::ProbeMark {
                rule,
                side,
                reason,
                open,
            } => {
                write!(
                    formatter,
                    "the probe latched a difference at the point {} {rule}: {reason}",
                    side_word(*side)
                )?;
                match open {
                    Some(open) => write!(
                        formatter,
                        "; the state reached rests on an open point: {}",
                        open.at(self.sort)
                    ),
                    None => Ok(()),
                }
            }
            HaltReason::DepthBound { open: None } => {
                formatter.write_str("the depth bound was reached")
            }
            // The user's limit, and the open point the state's claim rests on where a strict run
            // stopped that claim there.
            HaltReason::DepthBound { open: Some(reason) } => write!(
                formatter,
                "the depth bound was reached; the state reached rests on an open point: {}",
                reason.at(self.sort)
            ),
            HaltReason::BreadthBound => formatter.write_str("the breadth bound was exceeded"),
            HaltReason::WorkBound => formatter.write_str("the work budget was reached"),
            HaltReason::Indeterminate(reason) => write!(formatter, "{}", reason.at(self.sort)),
            HaltReason::Simplification(error) => write!(formatter, "{}", error.at(self.sort)),
        }
    }
}

/// The side of a rule's step a probe's point is on, as a word before the rule's name.
const fn side_word(side: crate::rewrite::StopSide) -> &'static str {
    match side {
        crate::rewrite::StopSide::Before => "before",
        crate::rewrite::StopSide::After => "after",
    }
}

impl Display for AtSort<'_, IndeterminateReason> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.reason {
            IndeterminateReason::SurvivingMacroOrAlias { symbol } => write!(
                formatter,
                "the macro or alias symbol {symbol} survived into an executable term"
            ),
            IndeterminateReason::Match {
                rule_id, remainder, ..
            } => write!(
                formatter,
                "rule {rule_id} matched with an undecided remainder:{}",
                equality_lines(remainder)
            ),
            IndeterminateReason::Instantiation {
                rule_id,
                missing_variables,
            } => write!(
                formatter,
                "rule {rule_id} leaves {} uninstantiated on a variable-free configuration",
                missing_variables
                    .iter()
                    .map(printed_variable)
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            IndeterminateReason::Requires {
                rule_id,
                predicates,
            } => write!(
                formatter,
                "the requires clause of rule {rule_id} is undecided:{}",
                predicate_lines(predicates, self.sort)
            ),
            IndeterminateReason::Smt { rule_id, error } => {
                write!(formatter, "the solver failed on rule {rule_id}: {error}")
            }
            IndeterminateReason::Remainder {
                rule_ids,
                predicates,
                satisfiability,
            } => {
                write!(
                    formatter,
                    "the remainder of rules {} is undecided (",
                    rule_ids.join(", ")
                )?;
                match satisfiability {
                    Ok(satisfiability) => write!(formatter, "{satisfiability}")?,
                    Err(error) => write!(formatter, "{error}")?,
                }
                write!(formatter, "):{}", predicate_lines(predicates, self.sort))
            }
            // At an end the state is reached and kept; only its claim to be reached is open.
            IndeterminateReason::OpenPoint {
                rule_id,
                points,
                at: crate::rewrite::OpenPointAt::End,
            } => write!(
                formatter,
                "the state reached through rule {rule_id} is claimed reached only by reading {}, so the run does not claim it",
                open_halt(*points)
            ),
            IndeterminateReason::OpenPoint {
                rule_id,
                points,
                at: crate::rewrite::OpenPointAt::Step,
            } => write!(
                formatter,
                "rule {rule_id} stopped at a step depending on {}, so the step gives no successors",
                open_halt(*points)
            ),
            IndeterminateReason::UnstatedFact {
                rule_id,
                fact: fact @ MissingFact::Injectivity(_),
            } => write!(
                formatter,
                "rule {rule_id} applies by one instance, but deciding where it does not, or that its successors are all of them, needs {fact}, which no sentence states (the named silence {})",
                fact.silence()
            ),
            IndeterminateReason::UnstatedFact { rule_id, fact } => write!(
                formatter,
                "whether rule {rule_id} applies is unsupported: its match needs {fact}, which no sentence states (the named silence {}), so the step gives no successors",
                fact.silence()
            ),
        }
    }
}

impl Display for AtSort<'_, ProofIndeterminateReason> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.reason {
            ProofIndeterminateReason::Implication => formatter
                .write_str("whether the state implies the claim's right-hand side was not decided"),
            ProofIndeterminateReason::EmptinessOpenPoint { points } => write!(
                formatter,
                "whether the state has an instance depends on {}, so the branch ends at the state",
                open_halt(*points)
            ),
            ProofIndeterminateReason::Emptiness(error) => write!(
                formatter,
                "whether the state has an instance was not decided: {error}"
            ),
            ProofIndeterminateReason::Rewrite(reason) => {
                write!(formatter, "{}", reason.at(self.sort))
            }
            ProofIndeterminateReason::Simplification(error) => {
                write!(formatter, "{}", error.at(self.sort))
            }
            ProofIndeterminateReason::Claim { claim_id, reason } => match reason {
                ClaimIndeterminateReason::Simplification(error) => write!(
                    formatter,
                    "whether claim {claim_id} applies to the state was not decided: {}",
                    error.at(self.sort)
                ),
                ClaimIndeterminateReason::Match { remainder, .. } => write!(
                    formatter,
                    "claim {claim_id} matched the state with an undecided remainder:{}",
                    equality_lines(remainder)
                ),
                ClaimIndeterminateReason::Smt(error) => write!(
                    formatter,
                    "the solver failed on whether claim {claim_id} applies to the state: {error}"
                ),
                ClaimIndeterminateReason::UnstatedFact(fact) => write!(
                    formatter,
                    "claim {claim_id} matched the state by one instance and does not apply there, but deciding that it applies at no other instance needs {fact}, which no sentence states (the named silence {})",
                    fact.silence()
                ),
            },
        }
    }
}

impl Display for SimplificationError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnstatedDefinedness { reason } => write!(
                formatter,
                "condition has no faithful definedness form: {reason}"
            ),
            Self::Builtin(error) => write!(formatter, "{error}"),
            Self::DisjunctiveResult {
                rule_id,
                alternatives,
            } => write!(
                formatter,
                "equation {rule_id} gives {alternatives} alternative results where simplification needs one"
            ),
            Self::Smt { rule_id, error } => {
                write!(formatter, "the solver failed on rule {rule_id}: {error}")
            }
            Self::SmtPredicate { error, .. } => {
                write!(formatter, "the solver failed ({error}) on a predicate")
            }
            Self::IterationLimit { limit, .. } => write!(
                formatter,
                "simplification reached its limit of {limit} iterations on a term"
            ),
            Self::PredicateIterationLimit { limit, .. } => write!(
                formatter,
                "simplification reached its limit of {limit} iterations on a predicate"
            ),
            Self::EvaluationCycle { steps, .. } => write!(
                formatter,
                "the evaluation of a term reached it again after {steps} equation steps, so it has no end"
            ),
            Self::InvalidBuiltinResultSymbol { hook, symbol } => write!(
                formatter,
                "the result of hook {hook} is the symbol {symbol}, which the definition does not declare as a constant"
            ),
            Self::UnsupportedHook { hook, reason, .. } => write!(
                formatter,
                "unsupported hook '{hook}' on constructor-like arguments: {}",
                crate::registry_rows::refusal_text(hook, reason)
            ),
            Self::OpenPoint { points, .. } => {
                write!(
                    formatter,
                    "stopped at a step depending on {}: {}",
                    open_halt(*points),
                    open_point_what(*points)
                )
            }
            Self::UndecidedPremise { .. } => formatter.write_str(
                "stopped at a ground application whose owise equation's premise is undecided \
                 there (an equation it waits on, or the premise itself, is neither shown to \
                 apply nor refuted); krust takes no reading of it",
            ),
        }
    }
}

impl Display for AtSort<'_, SimplificationError> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let error = self.reason;
        match error {
            SimplificationError::UnsupportedHook { term, .. }
            | SimplificationError::OpenPoint { term, .. }
            | SimplificationError::UndecidedPremise { term } => {
                write!(formatter, "{error}\n{}", pretty_term(term))
            }
            SimplificationError::IterationLimit { limit, term } => write!(
                formatter,
                "simplification reached its limit of {limit} iterations on\n{}",
                pretty_term(term)
            ),
            SimplificationError::EvaluationCycle { steps, term } => write!(
                formatter,
                "the evaluation of a term reached it again after {steps} equation steps, so it has no end:\n{}",
                pretty_term(term)
            ),
            SimplificationError::PredicateIterationLimit { limit, predicate } => write!(
                formatter,
                "simplification reached its limit of {limit} iterations on the predicate\n{}",
                pretty_predicate(predicate, self.sort)
            ),
            SimplificationError::SmtPredicate { predicate, error } => write!(
                formatter,
                "the solver failed ({error}) on the predicate\n{}",
                pretty_predicate(predicate, self.sort)
            ),
            SimplificationError::Builtin(_)
            | SimplificationError::UnstatedDefinedness { .. }
            | SimplificationError::DisjunctiveResult { .. }
            | SimplificationError::Smt { .. }
            | SimplificationError::InvalidBuiltinResultSymbol { .. } => {
                write!(formatter, "{error}")
            }
        }
    }
}

impl Display for BuiltinError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::WrongArity {
                hook,
                expected,
                actual,
            } => write!(
                formatter,
                "hook {hook} takes {} and was given {actual}",
                plural(*expected, "argument", "arguments")
            ),
            Self::UnexpectedSort {
                hook,
                expected,
                actual,
            } => write!(
                formatter,
                "hook {hook} takes an argument of sort {} and was given one of sort {}",
                printed_sort(expected),
                printed_sort(actual)
            ),
            Self::AlternativeSortsDiffer {
                then_sort,
                else_sort,
            } => write!(
                formatter,
                "the alternatives of a conditional have different sorts, {} and {}",
                printed_sort(then_sort),
                printed_sort(else_sort)
            ),
            Self::IncompatibleMapSorts { left, right } => write!(
                formatter,
                "maps of the sorts {} and {} cannot be combined",
                printed_sort(left),
                printed_sort(right)
            ),
            Self::InvalidFloatToken { hook, token } => write!(
                formatter,
                "hook {hook} cannot read {token} as a floating-point number"
            ),
            Self::HookFailed {
                hook,
                provider,
                message,
            } => write!(
                formatter,
                "hook {hook} failed in its provider {provider}: {message}"
            ),
            Self::OpenPoint { points, .. } => {
                write!(
                    formatter,
                    "stopped at a step depending on {}: {}",
                    open_halt(*points),
                    open_point_what(*points)
                )
            }
        }
    }
}

/// What a stop open at `points` depends on, and its halt: at one point, the point, taking no
/// reading of it (`open(<point>)`); at alternatives, all of them together, since the answer
/// there parts only if every one takes another reading than the one that restores it
/// (`open_point::answer_either`); at a joint stop, every one of them, since the step needs a
/// reading of each (`OpenPoints::joint`); at a conditional one, those it needs outright, and
/// each other one where the point it bears under takes another reading than the one named
/// (`OpenPoints::conditions`), so that it reads neither as alternatives nor as needing every
/// one. The halt is open at the set.
fn open_halt(points: crate::open_point::OpenPoints) -> String {
    use crate::open_point::OpenPointsKind;
    match points.single() {
        Some(point) => {
            format!("{point}, taking no reading of it (open-point halt open({point}))")
        }
        None if points.kind() == Some(OpenPointsKind::Conditional) => {
            let outright = points
                .needed_outright()
                .map(|point| point.to_string())
                .collect::<Vec<_>>()
                .join(", ");
            let conditions: String = points
                .conditions()
                .map(|(dependent, under, reading)| {
                    format!("; and {dependent} where {under} is not {reading}")
                })
                .collect();
            format!(
                "{points} (the step needs {outright}{conditions}), taking no reading of any \
                 (open-point halt open({points}))"
            )
        }
        None if points.is_joint() => format!(
            "every one of {points} (the step needs a reading of each, and a reading of some \
             alone leaves it open), taking no reading of any (open-point halt open({points}))"
        ),
        None => format!(
            "each of {points} together (the answer parts only if every one of them takes \
             another reading), taking no reading of any (open-point halt open({points}))"
        ),
    }
}

/// What an evaluation that stopped at a step depending on `points` met there: at one point, what
/// that point is; at alternatives, the step whose successors depend on them; at a joint stop,
/// the step that needs each; at a conditional one, the step that needs some only under some
/// readings of another. The arms name the point constants, so a renamed row fails the build
/// here too.
fn open_point_what(points: crate::open_point::OpenPoints) -> &'static str {
    use crate::open_point::OpenPoint;
    let Some(point) = points.single() else {
        if points.kind() == Some(crate::open_point::OpenPointsKind::Conditional) {
            return "a step that needs some of the parameters only under some readings of \
                    another";
        }
        if points.is_joint() {
            return "a step that needs a reading of each of the parameters";
        }
        return "a step whose successors depend on the parameters";
    };
    match point {
        OpenPoint::HOOK_AT_DECLARED_SORT => {
            "a hooked symbol at a sort not its hook's own (a collection hook at a collection sort \
             K's text does not state it at, a set holding an element twice there)"
        }
        OpenPoint::MINT_LITERAL_OUT_OF_RANGE => {
            "an equation holding a machine-integer literal its width cannot hold may apply here"
        }
        OpenPoint::EQUATION_NONEXECUTABLE_BESIDE_OWISE => {
            "an owise equation applies here where a non-executable equation of its function may \
             apply (its matching and its requires are not refuted), and whether that equation \
             takes part in the order of the function's equations is kk:t214-eq-nonexec-owise's \
             open point"
        }
        _ => "a step whose successors depend on the parameter",
    }
}

impl Display for ConditionIndeterminacy {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NoSolver => formatter.write_str("no solver was asked to decide it"),
            Self::ImplicationIndeterminate => formatter
                .write_str("the path condition neither implies it nor refutes it"),
            Self::SmtUnknown(reason) => {
                write!(formatter, "the solver did not decide it ({reason})")
            }
            Self::InconsistentPathCondition => formatter
                .write_str("the solver found the path condition it was decided under unsatisfiable"),
            Self::Untranslatable(error) => {
                write!(formatter, "the solver's encoding cannot pose it: {error}")
            }
            Self::NonFunctionalBinding => formatter.write_str(
                "the match binds an element variable to a pattern not known to denote a single value (one containing a set variable, or one the instance uses twice or in a predicate)",
            ),
            Self::UnboundResultVariables(variables) => write!(
                formatter,
                "the right-hand side or ensures uses {}, which the left-hand side does not bind",
                english_list(variables)
            ),
        }
    }
}

/// Why a subsort question has no answer: an open sort stands for every one of its instances,
/// and a sort that is not declared has no place in the order.
impl Display for SortError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::FoundSortVariable(name) => write!(
                formatter,
                "whether one sort is a subsort of another depends on the sort variable {name}"
            ),
            Self::FoundUnknownSort(sort) => {
                write!(formatter, "the sort {} is not declared", printed_sort(sort))
            }
        }
    }
}

/// Why a match was left undecided: a question one-way matching does not answer, whose answer
/// may make the pattern match.
impl Display for UndecidedReason {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::SharedVariables(variables) => write!(
                formatter,
                "the pattern and the subject share {}, which matching does not bind",
                english_list(&variables.iter().map(printed_variable).collect::<Vec<_>>())
            ),
            Self::Subsorting(error) => write!(formatter, "{error}"),
            Self::OpenSorts(pattern, subject) => write!(
                formatter,
                "the sorts of {} and {} are one sort only on some instances of their sort variables",
                compact_term(pattern),
                compact_term(subject)
            ),
            Self::HooklessLiteral => formatter.write_str(
                "the match rests on what a domain value of a sort with no hook denotes \
                 (hookless-token-literal), and no reading of it was taken",
            ),
            Self::ReadingPair(point) => write!(
                formatter,
                "the match fails only at two Float values whose separation rests on {point}, \
                 and no reading of it separating them was taken"
            ),
            Self::ConstructorAttribute => formatter.write_str(
                "the match fails only through a free constructor's no confusion that the \
                 constructor attribute alone states (constructor-attribute-meaning), and no \
                 reading of it was taken",
            ),
            Self::UnstatedApartness => formatter.write_str(
                "the match fails only at a free constructor against a root that no sentence \
                 states apart from it and no reading of the constructor attribute reaches",
            ),
            Self::RangeMapWriting(pattern, subject) => write!(
                formatter,
                "the range map writings {} and {} may denote one map, which was neither shown \
                 nor refuted",
                compact_term(pattern),
                compact_term(subject)
            ),
            Self::UnstatedFact(fact) => write!(
                formatter,
                "the match needs {fact}, which no sentence states (the named silence {})",
                fact.silence()
            ),
        }
    }
}

impl Display for MissingFact {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::OneValue(symbol) => write!(
                formatter,
                "that {symbol} has at most one value, as a variable written twice binds one element"
            ),
            Self::Injectivity(symbol) => write!(
                formatter,
                "that {symbol} is injective, as its match binds the arguments of one instance of the left-hand side"
            ),
            Self::Apartness {
                head,
                ground,
                constructor,
            } => write!(
                formatter,
                "that an application of {head} at which no equation applies is not one of the constructor {constructor} (its value there is governed by {})",
                ground.entry()
            ),
        }
    }
}

impl Display for Satisfiability {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Sat => formatter.write_str("the solver found a model"),
            Self::Unsat => formatter.write_str("the solver found it unsatisfiable"),
            Self::Unknown(reason) => write!(formatter, "the solver did not decide it ({reason})"),
        }
    }
}

impl Display for SmtError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Translation(error) => write!(formatter, "{error}"),
            Self::Unavailable => formatter.write_str("no solver is available"),
            Self::Unknown(reason) => write!(formatter, "the solver did not decide it ({reason})"),
            Self::InconsistentGroundTruth => {
                formatter.write_str("the solver found the path condition unsatisfiable")
            }
            Self::SolverFault(reason) => write!(
                formatter,
                "the solver met an internal error and answered nothing ({reason}); this is a \
                 defect of the solver"
            ),
            Self::MalformedScript {
                message,
                translation_blamed,
            } => {
                write!(
                    formatter,
                    "the solver rejected the query as malformed ({message})"
                )?;
                if *translation_blamed {
                    formatter.write_str(
                        "; the script holds only text k-rust's translation wrote, so this is a \
                         defect of k-rust",
                    )?;
                }
                Ok(())
            }
            Self::MissingModel => formatter.write_str("the solver gave no model"),
            Self::MissingModelValue(variable) => write!(
                formatter,
                "the solver's model gives no value to {}",
                printed_variable(variable)
            ),
            Self::InvalidModelValue { variable, value } => write!(
                formatter,
                "the solver's model gives {} the value {value}, which is not a value of its sort",
                printed_variable(variable)
            ),
        }
    }
}

impl Display for TranslationError {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MayDenoteSeveral(term) => write!(
                formatter,
                "a term holding a set variable (outside a term conjunction with a side that holds none) may denote several values and cannot be translated: {}",
                compact_term(term)
            ),
            Self::PlaceholderOutOfBounds {
                placeholder,
                arguments,
            } => write!(
                formatter,
                "an SMT hook names its argument #{placeholder} on an application of {}",
                plural(*arguments, "argument", "arguments")
            ),
            Self::UnsupportedPredicate(connective) => {
                write!(formatter, "the encoding has no translation of {connective}")
            }
            Self::ParametricSort(sort) => write!(
                formatter,
                "the encoding has no translation of the parametric sort {}",
                printed_sort(sort)
            ),
            Self::SmtLemmaSurplusMappings { rule_id, terms } => write!(
                formatter,
                "the smt-lemma {rule_id} maps surplus terms: {}",
                terms
                    .iter()
                    .map(compact_term)
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Self::SmtLemmaSurplusPredicates {
                rule_id,
                predicates,
            } => write!(
                formatter,
                "the smt-lemma {rule_id} has surplus predicates: {}",
                predicates.len()
            ),
            Self::MissingSmtLemmaVariable { rule_id, variable } => write!(
                formatter,
                "the smt-lemma {rule_id} gives its variable {} no translation of its own",
                printed_variable(variable)
            ),
        }
    }
}

impl Display for AtSort<'_, PatternMatchError> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.reason {
            PatternMatchError::Indeterminate { remainder, .. } => write!(
                formatter,
                "the match left an undecided remainder:{}",
                equality_lines(remainder)
            ),
            PatternMatchError::PlacementBound { bound } => write!(
                formatter,
                "the match placed a list pattern's items on the subject's list and stopped at its \
                 bound of {bound} placements tried"
            ),
            PatternMatchError::Simplification(error) => {
                write!(formatter, "{}", error.at(self.sort))
            }
            PatternMatchError::Smt(error) => write!(formatter, "the solver failed: {error}"),
        }
    }
}

/// A reader's account of a search entry left incomplete: the reason, the terms it names and the
/// state's configuration, each term printed in KORE, and the state's depth.
impl Display for IncompleteSearch {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (state, reason) = match self {
            // The user's limit, and the open point its state's term rests on where a strict
            // search stopped that claim there.
            Self::DepthBound { state, open } => (
                state,
                match open {
                    None => "the depth bound was reached".to_owned(),
                    Some(reason) => format!(
                        "the depth bound was reached; the term the state reached rests on an \
                         open point: {}",
                        reason.at(&state.pattern.term.sort())
                    ),
                },
            ),
            Self::BreadthBound { states, open } => {
                write!(
                    formatter,
                    "the breadth bound was exceeded with {} states at the frontier",
                    states.len()
                )?;
                for (index, reason) in open {
                    if let Some(state) = states.get(*index) {
                        write!(
                            formatter,
                            "\nthe term frontier state {index} reached rests on an open point: {}",
                            reason.at(&state.pattern.term.sort())
                        )?;
                    }
                }
                return Ok(());
            }
            Self::Indeterminate { state, reason } => {
                (state, reason.at(&state.pattern.term.sort()).to_string())
            }
            Self::Stopped { state, cause } => (state, cause.to_string()),
            Self::Simplification { state, error } => {
                (state, error.at(&state.pattern.term.sort()).to_string())
            }
            Self::Match {
                state, remainder, ..
            } => (
                state,
                format!(
                    "the match of the target pattern left an undecided remainder:{}",
                    equality_lines(remainder)
                ),
            ),
            Self::PlacementBound { state, bound } => (
                state,
                format!(
                    "the match of the target pattern placed a list pattern's items on the \
                     state's list and stopped at its bound of {bound} placements tried"
                ),
            ),
            Self::Smt { state, error } => (state, format!("the solver failed: {error}")),
        };
        write!(
            formatter,
            "{reason}\nin the state at depth {}:\n{}",
            state.depth,
            Printer::pretty(100).print_pattern(&externalize::constrained_pattern(&state.pattern))
        )
    }
}

#[cfg(test)]
mod tests {
    use super::{open_halt, open_point_what};
    use crate::open_point::{OpenPoint, OpenPoints};

    /// A conditional stop's text says what the step needs outright and under which reading it
    /// needs the other point, and reads neither as alternatives ("together ... every one of them
    /// takes another reading") nor as needing every one; the same points as alternatives, and a
    /// joint stop at points neither bears under, keep their own texts (contrast).
    #[test]
    fn a_conditional_stop_says_under_which_reading_it_needs_its_dependent_point() {
        let hook = OpenPoint::HOOK_AT_DECLARED_SORT;
        let blocks = OpenPoint::RULE_BLOCKS_WITH_UNDEFINED_RESULT;
        let conditional = open_halt(OpenPoints::joint([hook, blocks]).unwrap());
        assert!(
            conditional.contains(
                "needs hook-at-declared-sort; and rule-blocks-with-undefined-result where \
                 hook-at-declared-sort is not hook-carries"
            ),
            "{conditional}"
        );
        assert!(!conditional.contains("together") && !conditional.contains("every one"));
        assert_eq!(
            open_point_what(OpenPoints::joint([hook, blocks]).unwrap()),
            "a step that needs some of the parameters only under some readings of another"
        );
        let alternatives = open_halt(OpenPoints::of([hook, blocks]).unwrap());
        assert!(alternatives.contains("together"), "{alternatives}");
        assert!(!alternatives.contains("where hook-at-declared-sort is not"));
        let signedness = OpenPoint::BYTES_MINT_ARGUMENT_SIGNEDNESS;
        let joint = open_halt(OpenPoints::joint([signedness, blocks]).unwrap());
        assert!(joint.starts_with("every one of"), "{joint}");
    }
}
