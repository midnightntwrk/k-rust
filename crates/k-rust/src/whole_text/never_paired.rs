//! What krust decides of a simplification equation at a hooked symbol, which no critical-pair
//! check pairs with the hook's meaning ([`UndecidedForm::HookNeverPaired`]): true of the hooks'
//! values at every valuation of its variables, false at one, or neither.
//!
//! A simplification equation `l = r requires R` is a sentence of the theory: at every valuation
//! of its variables at which `R` holds, `l` and `r` denote one element
//! (introduction-to-matching-logic.tex:767-768). Where every symbol it applies is hooked, the
//! hook attributes give each application its value (kk:t405-hook-attribute A), so the sentence
//! is decided by those values alone, under every reading. Three deciders show it true:
//!
//! - **A law of the hook.** An equation of the form of an associativity, commutativity,
//!   idempotency or unit law at its hooked head, where the hook's operation satisfies that law at
//!   every argument ([`super::hooked_law_holds`], its table `HOOK_LAWS`), holds at every
//!   valuation, whatever `R` and the axiom's marks narrow.
//! - **The Bool carrier.** A sort hooked `BOOL.Bool` has exactly two elements, `true` and `false`
//!   (kk:t405-hook-attribute D). An unconditional equation whose variables are all of such sorts
//!   holds exactly where it holds at each of the finitely many valuations at those two literals;
//!   at each, both sides are ground and the evaluation gives each its value in every model by the
//!   hooks' values and the text's own equations, applying no claim ([`super::ground_value`]; the
//!   connectives' values are kk:t714-bool-andthen-orelse-implies-xor-ne's and t405 A's).
//! - **Linear forms over the integers.** A sort hooked `INT.Int` is the integers (t405 D), and a
//!   symbol hooked `INT.add` or `INT.sub` at `(S, S) : S`, `S` such a sort, denotes their sum and
//!   difference (t405 A, domains.md:1238, 1266). A side built from such applications, Int
//!   variables and Int literals alone denotes, at every valuation, the value of one polynomial of
//!   degree at most one in the variables, with integer coefficients ([`LinearForm`]). Two sides
//!   of one polynomial are equal at every valuation, whatever `R` and the axiom's `concrete` or
//!   `symbolic` marks narrow. Only variables are atoms: a subterm that is no sum, difference,
//!   variable or literal may have no value, and cancelling it would be unsound, so its side has
//!   no form.
//!
//! It is shown false where, at a valuation of its variables at two literals of their sorts' hooks
//! each, both sides have values every model gives them and the backend proves them different
//! ([`super::hooked_sentence_false`]): the equation is then false of every model, and the text has
//! no model (kk:t340-hook-eq-values, settled, form no-model). Only an equation whose premise is
//! `\top` and that carries no `concrete` or `symbolic` mark is read so: its sentence holds at
//! every valuation, the witness's included.

use std::collections::{BTreeSet, HashMap};

use k_rust_backend::definition::BackendDefinition;
use k_rust_backend::rule::{Concreteness, RuleAttributes};
use k_rust_backend::term::{Sort as BackendSort, SortNode, Term, TermKind, Variable};
use k_rust_kore::kore::ast::Pattern;
use num_bigint::BigInt;

use super::{HOOK_VARIABLES, ground_value, hook_literals, hooked_law_holds, hooked_sentence_false};

/// What krust reads of a simplification equation at a hooked symbol.
pub(super) enum NeverPaired {
    /// True of the hooks' values at every valuation: it adds nothing.
    Holds,
    /// False at the valuation described: the text has no model.
    False(String),
    /// Neither shown.
    Open,
}

/// The decision of the simplification equation `lhs = rhs requires requires` (module
/// documentation). `claims` are the ids of the text's claims, which an evaluation read as every
/// model's value must not apply.
pub(super) fn decide(
    loaded: &BackendDefinition,
    claims: &BTreeSet<&str>,
    requires: &Pattern,
    lhs: &Pattern,
    rhs: &Pattern,
    attributes: &RuleAttributes,
) -> NeverPaired {
    // A side `\and(t, \top)` is `t`; any other conjunct is an `ensures` this does not read.
    let (Some(lhs), Some(rhs)) = (without_top(lhs), without_top(rhs)) else {
        return NeverPaired::Open;
    };
    let (Ok(left), Ok(right)) = (
        loaded.admit_unverified(lhs, &[]).internalize_term(),
        loaded.admit_unverified(rhs, &[]).internalize_term(),
    ) else {
        return NeverPaired::Open;
    };
    // A law of the hook's operation holds at every argument, so the equation holds at every
    // valuation, whatever `requires` and the axiom's marks narrow.
    if let Pattern::Application { symbol, .. } = lhs
        && hooked_law_holds(loaded, claims, &symbol.name, lhs, rhs)
    {
        return NeverPaired::Holds;
    }
    if LinearForm::of(loaded, &left)
        .is_some_and(|form| Some(form) == LinearForm::of(loaded, &right))
    {
        return NeverPaired::Holds;
    }
    if !matches!(requires, Pattern::Top { .. }) {
        return NeverPaired::Open;
    }
    if holds_over_bool_carrier(loaded, claims, &left, &right) {
        return NeverPaired::Holds;
    }
    if attributes.concreteness == Concreteness::Unconstrained
        && let Some(witness) = hooked_sentence_false(loaded, claims, lhs, rhs)
    {
        return NeverPaired::False(witness);
    }
    NeverPaired::Open
}

/// `pattern` without a conjunct `\top` beside it: `None` where it is a conjunction of another
/// form.
fn without_top(pattern: &Pattern) -> Option<&Pattern> {
    match pattern {
        Pattern::And { arguments, .. } => match arguments.as_slice() {
            [Pattern::Top { .. }, term] | [term, Pattern::Top { .. }] => without_top(term),
            _ => None,
        },
        pattern => Some(pattern),
    }
}

/// The hook of the sort `sort` is declared with, where it has one.
fn sort_hook<'a>(loaded: &'a BackendDefinition, sort: &BackendSort) -> Option<&'a str> {
    let SortNode::Application { name, .. } = sort.node() else {
        return None;
    };
    loaded.sorts().get(name)?.hook.as_deref()
}

/// Whether `left = right` holds at every valuation of its variables, each of a sort hooked
/// `BOOL.Bool` (at most [`HOOK_VARIABLES`]): at each, both sides have one value every model gives
/// them, and the two are one literal.
fn holds_over_bool_carrier(
    loaded: &BackendDefinition,
    claims: &BTreeSet<&str>,
    left: &Term,
    right: &Term,
) -> bool {
    let mut variables: Vec<(Variable, [Term; 2])> = Vec::new();
    for variable in left
        .attributes()
        .variables
        .union(&right.attributes().variables)
        .iter()
    {
        if sort_hook(loaded, &variable.sort) != Some("BOOL.Bool") {
            return false;
        }
        let Some(literals) = hook_literals(loaded, &variable.sort) else {
            return false;
        };
        variables.push((variable.clone(), literals));
    }
    if variables.len() > HOOK_VARIABLES {
        return false;
    }
    (0..1_u32 << variables.len()).all(|bits| {
        let valuation: k_rust_backend::substitution::Substitution = variables
            .iter()
            .enumerate()
            .map(|(index, (variable, literals))| {
                (
                    variable.clone(),
                    literals[usize::from((bits >> index) & 1 == 1)].clone(),
                )
            })
            .collect();
        let value = |term: &Term| {
            ground_value(
                loaded,
                claims,
                &k_rust_backend::substitution::substitute(term, &valuation),
            )
        };
        matches!((value(left), value(right)), (Some(one), Some(other)) if one == other)
    })
}

/// A polynomial of degree at most one in Int variables, with integer coefficients: the constant
/// and each variable's nonzero coefficient.
#[derive(Debug, Default, Eq, PartialEq)]
struct LinearForm {
    constant: BigInt,
    coefficients: HashMap<Variable, BigInt>,
}

impl LinearForm {
    /// The polynomial `term` denotes at every valuation, where it is built from applications of
    /// symbols hooked `INT.add` or `INT.sub` at an Int sort's signature, Int variables and Int
    /// literals alone (module documentation).
    fn of(loaded: &BackendDefinition, term: &Term) -> Option<Self> {
        match term.kind() {
            TermKind::DomainValue { sort, value } if sort_hook(loaded, sort) == Some("INT.Int") => {
                Some(Self {
                    constant: integer(value.as_utf8().ok()?)?,
                    coefficients: HashMap::new(),
                })
            }
            TermKind::Variable(variable)
                if sort_hook(loaded, &variable.sort) == Some("INT.Int") =>
            {
                Some(Self {
                    constant: BigInt::default(),
                    coefficients: HashMap::from([(variable.clone(), BigInt::from(1))]),
                })
            }
            TermKind::Application {
                symbol, arguments, ..
            } => {
                let sign = match symbol.attributes.hook.as_deref() {
                    Some("INT.add") => 1,
                    Some("INT.sub") => -1,
                    _ => return None,
                };
                let sort = &symbol.result_sort;
                if !symbol.sort_variables.is_empty()
                    || symbol.argument_sorts.as_slice() != [*sort, *sort]
                    || sort_hook(loaded, sort) != Some("INT.Int")
                {
                    return None;
                }
                let [first, second] = arguments.as_slice() else {
                    return None;
                };
                let mut form = Self::of(loaded, first)?;
                let other = Self::of(loaded, second)?;
                form.constant += BigInt::from(sign) * other.constant;
                for (variable, coefficient) in other.coefficients {
                    let entry = form.coefficients.entry(variable).or_default();
                    *entry += BigInt::from(sign) * coefficient;
                }
                form.coefficients
                    .retain(|_, coefficient| *coefficient != BigInt::default());
                Some(form)
            }
            _ => None,
        }
    }
}

/// The integer an Int literal writes: an optional sign `+` or `-` and one or more decimal digits
/// (kk:t405-hook-attribute D).
fn integer(text: &str) -> Option<BigInt> {
    let (negative, digits) = match text.as_bytes().first() {
        Some(b'-') => (true, &text[1..]),
        Some(b'+') => (false, &text[1..]),
        _ => (false, text),
    };
    if digits.is_empty() || !digits.bytes().all(|byte| byte.is_ascii_digit()) {
        return None;
    }
    let magnitude = BigInt::parse_bytes(digits.as_bytes(), 10)?;
    Some(if negative { -magnitude } else { magnitude })
}
