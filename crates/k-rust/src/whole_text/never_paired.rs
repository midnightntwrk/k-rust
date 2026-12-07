//! What krust decides of a simplification equation at a hooked symbol, which no critical-pair
//! check pairs with the hook's meaning ([`UndecidedForm::HookNeverPaired`]): true of the hooks'
//! values at every valuation of its variables, false at one, or neither.
//!
//! A simplification equation `l = r requires R` is a sentence of the theory: at every valuation
//! of its variables at which `R` holds, `l` and `r` denote one element
//! (introduction-to-matching-logic.tex:767-768). Where every symbol it applies is hooked, the
//! hook attributes give each application its value (kk:t405-hook-attribute A), so the sentence
//! is decided by those values alone, under every reading. These deciders show it true:
//!
//! - **A law of the hook.** An equation of the form of an associativity, commutativity,
//!   idempotency or unit law at its hooked head, where the hook's operation satisfies that law at
//!   every argument ([`super::hooked_law_holds`], its table `HOOK_LAWS`), holds at every
//!   valuation, whatever `R` and the axiom's marks narrow.
//! - **A value law under its premise.** An equation of the form of a value law of an integer
//!   hook that holds where a premise over its arguments does (`X modInt N = X` where
//!   `0 <= X < N`, `0 <<Int Y = 0` where `Y >= 0`, ...: [`super::conditional_value_law_holds`],
//!   its table `CONDITIONAL_VALUE_LAWS`), whose premise the integer readers show from `R`, holds
//!   at every valuation at which `R` does.
//! - **A value law at every argument.** An equation of the form of a hook's value law that is
//!   no algebraic law (`#logToFile(N, V) = .K`, kk:t740-io-logtofile-trace-unit;
//!   `c *Int K ==Int c *Int K' = K ==Int K'` for a literal `c` other than 0,
//!   kk:t237-hook-eq-owed: [`super::hook_value_law_holds`], its table `HOOK_VALUE_LAWS`) holds at
//!   every valuation, whatever `R` narrows.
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
//! - **K equality of wrapped values.** `W[X] ==K W'[Y] = X ==S Y`, the two wrappings differing
//!   only at `X` and `Y`, through constructors and injections, holds where `==K` is the equality
//!   of K's elements and each step of the wrappings is one-to-one, on one basis for every domain,
//!   the Bool carrier's included ([`k_equality_of_wrapped_values`]: kk:t32-keq-ite,
//!   kk:t399-inj-coherence-convention, kk:t104-kseq-attributes with
//!   kk:t396-ctor-attribute-alone's side condition).
//!
//! It is shown false where, at a valuation of its variables at two literals of their sorts' hooks
//! each, both sides have values every model gives them and the backend proves them different
//! ([`super::hooked_sentence_false`]): the equation is then false of every model, and the text has
//! no model (kk:t340-hook-eq-values, settled, form no-model). Only an equation whose premise is
//! `\top` and that carries no `concrete` or `symbolic` mark is read so: its sentence holds at
//! every valuation, the witness's included.

use std::collections::{BTreeMap, BTreeSet};

use k_rust_backend::definition::BackendDefinition;
use k_rust_backend::rule::{Concreteness, RuleAttributes};
use k_rust_backend::term::{Name, Sort as BackendSort, SortNode, Term, TermKind, Variable};
use k_rust_kore::kore::ast::Pattern;
use num_bigint::BigInt;

use super::{
    HOOK_VARIABLES, conditional_value_law_holds, ground_value, hook_literals, hook_value_law_holds,
    hooked_law_holds, hooked_sentence_false,
};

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
/// model's value must not apply. `sort_parameters` are the axiom's sort variables, which
/// `requires` may name (the sort of its `\equals`).
pub(super) fn decide(
    loaded: &BackendDefinition,
    claims: &BTreeSet<&str>,
    sort_parameters: &[Name],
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
    // A `==K` of two wrappings of one domain's values said equal to that domain's equality is
    // decided by its one basis at every sort, the Bool carrier's included, and by nothing else.
    let k_equality = k_equality_of_wrapped_values(loaded, claims, &left, &right);
    if k_equality == Some(true) {
        return NeverPaired::Holds;
    }
    // A value law of the hook's operation holds wherever its premise does, so the equation holds
    // at every valuation at which `requires` implies that premise.
    if conditional_value_law_holds(loaded, sort_parameters, requires, &left, &right).is_some() {
        return NeverPaired::Holds;
    }
    // A value law of the head's hook that holds at every argument (`IO.log`'s `.K`, `INT.mul`'s
    // cancellation by a non-zero literal), whatever `requires` narrows.
    if hook_value_law_holds(loaded, &left, &right).is_some() {
        return NeverPaired::Holds;
    }
    if !matches!(requires, Pattern::Top { .. }) {
        return NeverPaired::Open;
    }
    if k_equality.is_none() && holds_over_bool_carrier(loaded, claims, &left, &right) {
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

/// The equality hooks of the builtin domains whose values a K equality of wrapped values is
/// compared with, each with the sort hook of its domain.
const DOMAIN_EQUALITIES: [(&str, &str); 3] = [
    ("INT.eq", "INT.Int"),
    ("STRING.eq", "STRING.String"),
    ("BOOL.eq", "BOOL.Bool"),
];

/// Whether `left = right` is `W[X] ==K W'[Y] = X ==S Y`, `==K` hooked `KEQUAL.eq`, `==S` hooked
/// the equality of the domain of `S` ([`DOMAIN_EQUALITIES`]) at `(S, S)`, and `X`, `Y` two
/// variables of `S`, the one variable of each wrapping, at the one position where the two
/// wrappings differ, reached through applications of one symbol and through injections of one
/// source and target: `Some(true)` where that holds at every valuation, `Some(false)` where the
/// sentence has the form and its basis is not shown, `None` where it is of another form.
///
/// The basis, one for every domain, the Bool carrier's included (a8 Q33, 2026-12-04):
/// - `==K` is the equality of K's elements (kk:t32-keq-ite): `true` where its operands are one
///   element and `false` where they are two.
/// - An injection is one-to-one along the subsort relation the text writes (its subsort pairs
///   closed under transitivity): kk:t399-inj-coherence-convention [ruling] (3), settled, a
///   convention of the theory that takes no reading, with its scope [ruling.kore] (3), (4). So an
///   injection whose pair the text writes no subsort axiom for is not read here.
/// - A free constructor is one-to-one where kk:t396-ctor-attribute-alone's readings agree, no
///   sentence of the theory that is no claim equating two of its terms (its reason (4)): `kseq`
///   under every reading of t396 in a text that writes no such sentence
///   (kk:t104-kseq-attributes [ruling.kore], second bullet; simplifications are claims and equate
///   nothing). Where one is written, the readings part, and no decision rests on either.
///   That side condition holds by construction of `loaded`, not by a check here: the load
///   refuses a sentence that equates two terms headed by a constructor, as a function equation
///   at the constructor (the verifier's "Expected function symbol, but found constructor
///   symbol") or as `X = c(..)` under `\forall` (`AxiomError::TheorySentence`); an equation the load
///   keeps at a constructor is read by the evaluation as the equation it is (an `assoc`, `comm`,
///   `idem` or `unit` tag denies the symbol's structural freeness; an `overload` makes the
///   difference a ruled overload family's row; an `anywhere` equation headed by the symbol puts
///   its terms in kk:t818-kore-anywhere-apart's congruence classes, which the separation reads as
///   that row's ground, `ConstructorGround::AnywhereCongruence`), so no decision below rests on
///   a free constructor's injectivity there (the refusals are pinned by whole_text's
///   `a_text_equating_kseq_terms_by_a_sentence_is_refused_at_the_load`). No cheap check exists
///   here: the refused sentences never reach `loaded`.
///
/// So the wrappings are one element exactly where `X` and `Y` are, and the left side is true
/// exactly where the right is (kk:t405-hook-attribute A gives the domain's equality its value).
/// Which of those grounds the wrapping's symbols have is the evaluation's to say: it separates
/// two constructor-like terms only on the ground its route has, asking t396 where its readings
/// part (`Term::constructor_like_terms_separate`, withheld here, outside a run), and identifies
/// two equal ones only where their one element is read. So the sentence is decided where, at two
/// literals `a` and `b` of the domain ([`hook_literals`]), the evaluation, applying no claim,
/// gives `W[a] ==K W'[b]` false and `W[a] ==K W'[a]` true, and the right side the same two values
/// ([`ground_value`]). Two literals suffice: both answers rest on the route through the
/// wrappings' symbols, which is the same at every pair of values, and on the leaves, two
/// domain values that are one element or two in every reading.
fn k_equality_of_wrapped_values(
    loaded: &BackendDefinition,
    claims: &BTreeSet<&str>,
    left: &Term,
    right: &Term,
) -> Option<bool> {
    let TermKind::Application {
        symbol, arguments, ..
    } = left.kind()
    else {
        return None;
    };
    let [first, second] = arguments.as_slice() else {
        return None;
    };
    if symbol.attributes.hook.as_deref() != Some("KEQUAL.eq") {
        return None;
    }
    let TermKind::Application {
        symbol: equality,
        arguments: compared,
        ..
    } = right.kind()
    else {
        return None;
    };
    let [one, other] = compared.as_slice() else {
        return None;
    };
    let domain = DOMAIN_EQUALITIES
        .iter()
        .find(|(hook, _)| equality.attributes.hook.as_deref() == Some(*hook))?
        .1;
    let (TermKind::Variable(x), TermKind::Variable(y)) = (one.kind(), other.kind()) else {
        return None;
    };
    if x == y
        || x.sort != y.sort
        || sort_hook(loaded, &x.sort) != Some(domain)
        || !equality.sort_variables.is_empty()
        || equality.argument_sorts.as_slice() != [x.sort, x.sort]
    {
        return None;
    }
    // The one position where the wrappings differ, through decompositions only.
    let mut leaves = Vec::new();
    let mut pending = vec![(first, second)];
    while let Some((one, other)) = pending.pop() {
        if one == other {
            continue;
        }
        match (one.kind(), other.kind()) {
            (
                TermKind::Application {
                    symbol: one_symbol,
                    sort_arguments: one_sorts,
                    arguments: one_arguments,
                },
                TermKind::Application {
                    symbol: other_symbol,
                    sort_arguments: other_sorts,
                    arguments: other_arguments,
                },
            ) if one_symbol.name == other_symbol.name
                && one_sorts == other_sorts
                && one_arguments.len() == other_arguments.len() =>
            {
                pending.extend(one_arguments.iter().zip(other_arguments.iter()));
            }
            (
                TermKind::Injection {
                    source: one_source,
                    target: one_target,
                    term: one_operand,
                },
                TermKind::Injection {
                    source: other_source,
                    target: other_target,
                    term: other_operand,
                },
            ) if one_source == other_source && one_target == other_target => {
                if one_source == one_target
                    || !matches!(
                        loaded.sort_graph().check_subsort(one_source, one_target),
                        Ok(true)
                    )
                {
                    return Some(false);
                }
                pending.push((one_operand, other_operand));
            }
            _ => leaves.push((one, other)),
        }
    }
    let [(leaf, other_leaf)] = leaves.as_slice() else {
        return None;
    };
    let only = |term: &Term, variable: &Variable| matches!(term.kind(), TermKind::Variable(found) if found == variable);
    let in_order = only(leaf, x) && only(other_leaf, y);
    if !(in_order || only(leaf, y) && only(other_leaf, x))
        || first.attributes().variables.len() != 1
        || second.attributes().variables.len() != 1
    {
        return None;
    }
    let Some([a, b]) = hook_literals(loaded, &x.sort) else {
        return Some(false);
    };
    let values = |at_y: &Term| {
        let valuation: k_rust_backend::substitution::Substitution =
            [(x.clone(), a.clone()), (y.clone(), at_y.clone())]
                .into_iter()
                .collect();
        let value = |term: &Term| {
            ground_value(
                loaded,
                claims,
                &k_rust_backend::substitution::substitute(term, &valuation),
            )
        };
        (value(left), value(right))
    };
    let (Some(apart), Some(apart_right)) = values(&b) else {
        return Some(false);
    };
    let (Some(same), Some(same_right)) = values(&a) else {
        return Some(false);
    };
    Some(apart == apart_right && same == same_right && apart != same)
}

/// A polynomial of degree at most one in Int variables, with integer coefficients: the constant
/// and each variable's nonzero coefficient.
#[derive(Debug, Default, Eq, PartialEq)]
struct LinearForm {
    constant: BigInt,
    coefficients: BTreeMap<Variable, BigInt>,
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
                    coefficients: BTreeMap::new(),
                })
            }
            TermKind::Variable(variable)
                if sort_hook(loaded, &variable.sort) == Some("INT.Int") =>
            {
                Some(Self {
                    constant: BigInt::default(),
                    coefficients: BTreeMap::from([(variable.clone(), BigInt::from(1))]),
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
pub(super) fn integer(text: &str) -> Option<BigInt> {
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
