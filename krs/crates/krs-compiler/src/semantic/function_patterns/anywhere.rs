//! An application of a constructor an `anywhere` rule rewrites, where a pattern matches a term
//! (`krs::analysis::function-in-pattern`).
//!
//! An `anywhere` rule `l => r` states the equation `l = r`: every instance of its subject `l` is
//! the term its result writes, and the rule rewrites such a term wherever it occurs. So a term a
//! configuration holds, an equation's argument and a value a `let` or a `k::matches!` tests are
//! never instances of `l`, at their root or below it, unless the rule gives the instance back
//! (`lθ = rθ`, a fixed point of the rule). Whether a head is rewritten so is a fact of the whole
//! definition, not of the head's declaration: the catalog lists each constructor's anywhere
//! subjects ([`collect`]).
//!
//! A pattern's application of such a head relates to each of the head's anywhere rules in one of
//! four ways ([`Relation`]): it shares no term with the rule's subject; every term they share is
//! one the rule gives back (fixed); every term the application describes is an instance of the
//! subject (instance); or some are and others are not (overlap). Each place's meaning decides
//! which it refuses:
//!
//! - **A step** (a transition other than an anywhere rule, a context, a context alias) denotes a
//!   step from every configuration equal to one its left side matches. An instance or an overlap
//!   makes some term the pattern describes equal to what the anywhere rule writes, so the step
//!   would also apply there, which a run, matching the evaluated terms, never does: refused.
//! - **An equation-like sentence** (a function's equation, its function context, an anywhere
//!   rule) states an equality. An instance describes only terms that never occur, so the sentence
//!   never applies, as a function application there would (refused). An overlap is a critical
//!   pair between two equations, which states nothing new when it joins (`reassociate` beside
//!   `drop_a`) and makes the equations disagree when it does not: a fact of the whole set of
//!   equations, not of one pattern, so it is admitted here. The root is the meaning: an
//!   equation's is the function it defines, and an anywhere rule's own subject root is the head
//!   it rewrites.
//! - **A `let` or a `k::matches!` pattern** tests whether a computed value has a shape. An
//!   instance or an overlap describes values a computed value never is, which the anywhere rule
//!   makes equal to values it is, so the test means one thing in the definition's equations and
//!   another in a run: refused.
//!
//! The relation is decided by syntactic unification over the descriptor terms, which reports no
//! shared term only on a clash: two different constructors, two different literals, a literal
//! and a constructor, or a constructor whose result sort is not below a binder's declared sort.
//! Every other construct may meet anything: a name, `_`, a function (below it the term is built,
//! not matched), a collection, alternatives. Neither the pattern's condition nor the anywhere
//! rule's `requires` is read; a guarded anywhere rule's subject covers only some of its
//! instances, so it never makes an application an instance, only an overlap.

use std::collections::{BTreeMap, BTreeSet};

use krs_ir::{
    Descriptor, DescriptorApplicationRef, DescriptorLiteral, DescriptorPayload, DescriptorTerm,
    ProtocolRuleBindingKind, ProtocolRuleCells, ProtocolRuleStateTerm, ProvenanceKey, SentenceKind,
    StableItemId, TermArgumentRef,
};
use krs_ir_levels::SemanticSortRef;

use super::super::catalog::{ProductionSignature, semantic_sort_ref};
use super::super::error::DescriptorLoweringError;
use super::super::origin::key_range;
use super::{Applied, applied_function, matches_evaluated_sentence};

/// The subject of one `anywhere` rule, rooted at a constructor, which the catalog lists under
/// that constructor.
#[derive(Clone, Debug)]
pub(in crate::semantic) struct AnywhereSubject {
    /// The rule.
    rule: StableItemId,
    /// One alternative of the rule's subject, its rewrites' left sides read as the subject
    /// and their right sides as the result when the rule is single-body.
    subject: DescriptorTerm,
    /// The rule's result; absent for a single-body rule.
    result: Option<DescriptorTerm>,
    /// Whether the rule has a `requires`, so that its subject covers only some of its instances.
    guarded: bool,
    /// The sorts the rule declares its binders at.
    sorts: BTreeMap<String, SemanticSortRef>,
}

/// Lists, under each constructor an anywhere rule's subject is rooted at, that subject.
pub(in crate::semantic) fn collect(
    descriptors: &[&Descriptor],
    catalog: &mut BTreeMap<StableItemId, ProductionSignature>,
) {
    for descriptor in descriptors {
        let DescriptorPayload::StructuredRule(rule) = descriptor.payload() else {
            continue;
        };
        if rule.anywhere.is_none() || rule.sentence_kind != SentenceKind::Transition {
            continue;
        }
        let sorts = rule
            .typed_bindings
            .iter()
            .map(|binding| (binding.name.clone(), semantic_sort_ref(&binding.sort.sort)))
            .collect::<BTreeMap<_, _>>();
        let mut alternatives = Vec::new();
        root_alternatives(&rule.subject, &mut alternatives);
        for alternative in alternatives {
            let Some(head) = root_head(alternative) else {
                continue;
            };
            let Some(signature) = catalog.get_mut(head) else {
                continue;
            };
            if signature.function {
                continue;
            }
            signature.anywhere.push(AnywhereSubject {
                rule: descriptor.id().clone(),
                subject: alternative.clone(),
                result: rule.result.clone(),
                guarded: rule.requires.is_some(),
                sorts: sorts.clone(),
            });
        }
    }
}

/// The alternatives of a subject's root, aliases peeled.
fn root_alternatives<'t>(subject: &'t DescriptorTerm, out: &mut Vec<&'t DescriptorTerm>) {
    match subject {
        DescriptorTerm::As { pattern, .. } => root_alternatives(pattern, out),
        DescriptorTerm::Or { alternatives, .. } => {
            for alternative in alternatives {
                root_alternatives(alternative, out);
            }
        }
        _ => out.push(subject),
    }
}

/// The declared head a subject's root applies, through a rewrite's left side.
fn root_head(subject: &DescriptorTerm) -> Option<&StableItemId> {
    match subject {
        DescriptorTerm::Application { reference, .. } => match &reference.application {
            DescriptorApplicationRef::Declared(id) => Some(id),
            _ => None,
        },
        DescriptorTerm::As { pattern, .. } => root_head(pattern),
        DescriptorTerm::Rewrite { from, .. } => root_head(from),
        _ => None,
    }
}

/// What a sentence's patterns are matched as, which decides what is refused.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Place {
    /// A step's pattern: an instance and an overlap are refused.
    Step,
    /// An equation-like sentence's pattern: an instance is refused.
    Equation,
    /// A `let` or `k::matches!` pattern: an instance and an overlap are refused.
    Local,
}

/// How a pattern's application relates to one anywhere rule's subject.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Relation {
    /// They share no term, or every term they share the rule gives back.
    Apart,
    /// Some terms the application describes are instances of the subject, others not.
    Overlap,
    /// Every term the application describes is an instance of the subject.
    Instance,
}

/// The judge of one sentence's patterns.
struct Judge<'a> {
    catalog: &'a BTreeMap<StableItemId, ProductionSignature>,
    parents: &'a BTreeMap<SemanticSortRef, BTreeSet<SemanticSortRef>>,
    /// The sorts the sentence declares its binders at.
    sorts: BTreeMap<String, SemanticSortRef>,
    place: Place,
}

/// An application refused, with the rule that rewrites its head.
struct Found<'t> {
    key: &'t ProvenanceKey,
    head: &'t StableItemId,
    rule: StableItemId,
    relation: Relation,
    place: Place,
}

/// Refuses the first application of a head an anywhere rule rewrites where the descriptor's
/// patterns match a term and its meaning there differs from a run's ([`Place`]).
///
/// # Errors
///
/// Returns [`DescriptorLoweringError::FunctionInPattern`] at the application's head.
pub(in crate::semantic) fn check(
    descriptor: &Descriptor,
    catalog: &BTreeMap<StableItemId, ProductionSignature>,
    parents: &BTreeMap<SemanticSortRef, BTreeSet<SemanticSortRef>>,
) -> Result<(), DescriptorLoweringError> {
    let payload = descriptor.payload();
    if !matches_evaluated_sentence(payload) {
        return Ok(());
    }
    let judge = |sorts, place| Judge {
        catalog,
        parents,
        sorts,
        place,
    };
    let found = match payload {
        DescriptorPayload::StructuredRule(rule) => {
            let sorts = rule
                .typed_bindings
                .iter()
                .map(|binding| (binding.name.clone(), semantic_sort_ref(&binding.sort.sort)))
                .collect();
            let equation_like =
                rule.sentence_kind == SentenceKind::Equation || rule.anywhere.is_some();
            let place = if equation_like {
                Place::Equation
            } else {
                Place::Step
            };
            let judge = judge(sorts, place);
            judge.term(&rule.subject, equation_like).or_else(|| {
                rule.function_context
                    .iter()
                    .find_map(|context| judge.cells(&context.cells))
            })
        }
        DescriptorPayload::ConfigurationRule(rule) => {
            let sorts = rule
                .bindings
                .iter()
                .filter_map(|binding| match &binding.kind {
                    ProtocolRuleBindingKind::Term { sort } => {
                        Some((binding.name.clone(), semantic_sort_ref(&sort.sort)))
                    }
                    _ => None,
                })
                .collect();
            let place = if rule.sentence_kind.sentence_kind() == SentenceKind::Equation {
                Place::Equation
            } else {
                Place::Step
            };
            judge(sorts, place).cells(&rule.subject)
        }
        DescriptorPayload::ContextAlias(alias) => {
            judge(BTreeMap::new(), Place::Step).cells(&alias.pattern)
        }
        _ => None,
    };
    found.map_or(Ok(()), |found| Err(refusal(descriptor, &found)))
}

/// Refuses the first application of a head an anywhere rule rewrites in `pattern`, a `let` or
/// `k::matches!` pattern of `descriptor`'s sentence, that may describe a value an anywhere rule
/// rewrites.
///
/// # Errors
///
/// Returns [`DescriptorLoweringError::FunctionInPattern`] at the application's head.
pub(in crate::semantic) fn check_local(
    descriptor: &Descriptor,
    pattern: &DescriptorTerm,
    catalog: &BTreeMap<StableItemId, ProductionSignature>,
    parents: &BTreeMap<SemanticSortRef, BTreeSet<SemanticSortRef>>,
) -> Result<(), DescriptorLoweringError> {
    let judge = Judge {
        catalog,
        parents,
        sorts: BTreeMap::new(),
        place: Place::Local,
    };
    judge
        .term(pattern, false)
        .map_or(Ok(()), |found| Err(refusal(descriptor, &found)))
}

impl Judge<'_> {
    /// The first refused application in the states of `cells`.
    fn cells<'t, C>(&self, cells: &'t ProtocolRuleCells<C, DescriptorTerm>) -> Option<Found<'t>> {
        cells.cells.iter().find_map(|cell| self.state(&cell.value))
    }

    fn state<'t>(&self, state: &'t ProtocolRuleStateTerm<DescriptorTerm>) -> Option<Found<'t>> {
        state
            .terms()
            .into_iter()
            .find_map(|term| self.term(term, false))
    }

    /// The first refused application in `term`, matched from its root down; at a `root` the
    /// sentence defines or rewrites, the root's own head is the meaning.
    fn term<'t>(&self, term: &'t DescriptorTerm, root: bool) -> Option<Found<'t>> {
        match term {
            DescriptorTerm::Application {
                reference,
                arguments,
                ..
            } => {
                let applied = applied_function(&reference.application, self.catalog);
                if !root {
                    // Below a function the term is built, not matched.
                    if matches!(applied, Applied::Function(_)) {
                        return None;
                    }
                    if let Some(found) = self.application(term) {
                        return Some(found);
                    }
                }
                arguments.into_iter().find_map(|argument| {
                    let (TermArgumentRef::Positional { value }
                    | TermArgumentRef::Named { value, .. }) = argument;
                    self.term(value, false)
                })
            }
            DescriptorTerm::As { pattern, .. } => self.term(pattern, root),
            DescriptorTerm::Or { alternatives, .. } => alternatives
                .iter()
                .find_map(|alternative| self.term(alternative, root)),
            DescriptorTerm::Rewrite { from, .. } => self.term(from, root),
            DescriptorTerm::Cell { fields, .. } => fields
                .iter()
                .find_map(|field| self.term(&field.value, false)),
            DescriptorTerm::MapEntries { entries, .. } => entries.iter().find_map(|entry| {
                self.term(&entry.key, false)
                    .or_else(|| self.term(&entry.value, false))
            }),
            _ => None,
        }
    }

    /// The application `term` refused, when its head is rewritten by an anywhere rule whose
    /// relation to it this place refuses.
    fn application<'t>(&self, term: &'t DescriptorTerm) -> Option<Found<'t>> {
        let DescriptorTerm::Application { reference, .. } = term else {
            return None;
        };
        let DescriptorApplicationRef::Declared(head) = &reference.application else {
            return None;
        };
        let subjects = &self.catalog.get(head)?.anywhere;
        let (relation, rule) = subjects
            .iter()
            .map(|subject| (self.relation(term, subject), &subject.rule))
            .max_by_key(|(relation, _)| *relation)?;
        let refused = match self.place {
            Place::Step | Place::Local => relation != Relation::Apart,
            Place::Equation => relation == Relation::Instance,
        };
        refused.then(|| Found {
            key: &reference.key,
            head,
            rule: rule.clone(),
            relation,
            place: self.place,
        })
    }

    /// How the pattern's application `term` relates to `subject`.
    fn relation(&self, term: &DescriptorTerm, subject: &AnywhereSubject) -> Relation {
        let mut terms = Terms {
            catalog: self.catalog,
            sorts: Vec::new(),
            names: BTreeMap::new(),
        };
        let pattern = terms.convert(term, Side::Pattern, &self.sorts);
        let left = terms.convert(&subject.subject, Side::Left, &subject.sorts);
        let right = match &subject.result {
            Some(result) => terms.convert(result, Side::Right, &subject.sorts),
            None => terms.convert(&subject.subject, Side::Right, &subject.sorts),
        };
        let unifier = Unifier {
            judge: self,
            sorts: &terms.sorts,
        };
        let mut shared = vec![None; terms.sorts.len()];
        if !unifier.unify(&pattern, &left, &mut shared) {
            return Relation::Apart;
        }
        if equal(&left, &right, &shared) {
            return Relation::Apart;
        }
        let mut matched = vec![None; terms.sorts.len()];
        if !subject.guarded && unifier.matches(&left, &pattern, &mut matched) {
            Relation::Instance
        } else {
            Relation::Overlap
        }
    }

    /// Whether `sort` is `bound` or below it, or may be: an undeclared or framework bound
    /// admits every sort.
    fn below(&self, sort: &SemanticSortRef, bound: &SemanticSortRef) -> bool {
        let (SemanticSortRef::Declared(_), SemanticSortRef::Declared(bound_id)) = (sort, bound)
        else {
            return true;
        };
        if sort == bound || bound_id.package().k_namespace() == "KRS-FRAMEWORK" {
            return true;
        }
        let mut seen = BTreeSet::new();
        let mut pending = vec![sort];
        while let Some(next) = pending.pop() {
            if next == bound {
                return true;
            }
            if seen.insert(next) {
                pending.extend(self.parents.get(next).into_iter().flatten());
            }
        }
        false
    }
}

/// Which term a name of a conversion belongs to: the pattern, or the anywhere rule's subject
/// and result, which share their names.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Side {
    Pattern,
    Left,
    Right,
}

/// A term for unification.
#[derive(Clone, Debug)]
enum Term {
    /// A name, by its index.
    Var(usize),
    /// A constructor's application, its arguments in the production's field order.
    App(StableItemId, Vec<Term>),
    /// A literal or a token.
    Literal(Literal),
    /// A construct that may be any term: a function, a collection, alternatives.
    Opaque,
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum Literal {
    Literal(DescriptorLiteral),
    Token(String, String),
}

/// The conversion of descriptor terms, which gives each name an index.
struct Terms<'a> {
    catalog: &'a BTreeMap<StableItemId, ProductionSignature>,
    /// Each name's declared sort.
    sorts: Vec<Option<SemanticSortRef>>,
    /// The names met: a rule binder by its side and name, a wildcard by its key, which the
    /// subject and the result of a single-body rule share.
    names: BTreeMap<(bool, String), usize>,
}

impl Terms<'_> {
    fn name(&mut self, key: (bool, String), sort: Option<SemanticSortRef>) -> Term {
        let next = self.sorts.len();
        let index = *self.names.entry(key).or_insert(next);
        if index == next {
            self.sorts.push(sort);
        }
        Term::Var(index)
    }

    fn fresh(&mut self, sort: Option<SemanticSortRef>) -> Term {
        self.sorts.push(sort);
        Term::Var(self.sorts.len() - 1)
    }

    fn convert(
        &mut self,
        term: &DescriptorTerm,
        side: Side,
        sorts: &BTreeMap<String, SemanticSortRef>,
    ) -> Term {
        let pattern = side == Side::Pattern;
        match term {
            DescriptorTerm::Variable { name, .. } => {
                self.name((pattern, name.clone()), sorts.get(name).cloned())
            }
            DescriptorTerm::Wildcard { key } | DescriptorTerm::KeptRest { key } => {
                self.name((pattern, format!("_ {key:?}")), None)
            }
            DescriptorTerm::Anonymous { sort, .. } => {
                self.fresh(Some(semantic_sort_ref(&sort.sort)))
            }
            DescriptorTerm::Literal { literal, .. } => {
                Term::Literal(Literal::Literal(literal.clone()))
            }
            DescriptorTerm::BuiltinToken { sort, value, .. } => {
                Term::Literal(Literal::Token(format!("{sort:?}"), value.clone()))
            }
            DescriptorTerm::Lexeme { sort, text, .. } => {
                Term::Literal(Literal::Token(format!("{:?}", sort.sort), text.clone()))
            }
            DescriptorTerm::As { pattern, .. } => self.convert(pattern, side, sorts),
            DescriptorTerm::Rewrite { from, to, .. } => {
                if side == Side::Right {
                    to.as_deref()
                        .map_or(Term::Opaque, |to| self.convert(to, side, sorts))
                } else {
                    self.convert(from, side, sorts)
                }
            }
            DescriptorTerm::Application {
                reference,
                arguments,
                update: None,
                ..
            } => self
                .application(&reference.application, arguments, side, sorts)
                .unwrap_or(Term::Opaque),
            _ => Term::Opaque,
        }
    }

    /// A constructor's application, its arguments in field order, a field an open record
    /// leaves out a fresh name; `None` for any other application.
    fn application(
        &mut self,
        application: &DescriptorApplicationRef,
        arguments: &krs_ir::Arguments<krs_ir::DescriptorStage>,
        side: Side,
        sorts: &BTreeMap<String, SemanticSortRef>,
    ) -> Option<Term> {
        let DescriptorApplicationRef::Declared(id) = application else {
            return None;
        };
        let signature = self.catalog.get(id)?;
        if signature.function {
            return None;
        }
        let mut fields = vec![None; signature.fields.len()];
        let mut position = 0;
        for argument in arguments {
            match argument {
                TermArgumentRef::Positional { value } => {
                    *fields.get_mut(position)? = Some(value);
                    position += 1;
                }
                TermArgumentRef::Named { field, value, .. } => {
                    let index = signature
                        .fields
                        .iter()
                        .position(|(declared, _)| declared == field)?;
                    fields[index] = Some(value);
                }
            }
        }
        let arguments = fields
            .into_iter()
            .map(|value| match value {
                Some(value) => self.convert(value, side, sorts),
                None => self.fresh(None),
            })
            .collect();
        Some(Term::App(id.clone(), arguments))
    }
}

/// Syntactic unification and matching over converted terms.
struct Unifier<'a> {
    judge: &'a Judge<'a>,
    sorts: &'a [Option<SemanticSortRef>],
}

type Substitution = Vec<Option<Term>>;

/// `term` with its bound names followed.
fn resolve<'t>(term: &'t Term, substitution: &'t Substitution) -> &'t Term {
    let mut term = term;
    while let Term::Var(index) = term {
        match &substitution[*index] {
            Some(bound) => term = bound,
            None => break,
        }
    }
    term
}

/// Whether the name `index` occurs in `term`.
fn occurs(index: usize, term: &Term, substitution: &Substitution) -> bool {
    match resolve(term, substitution) {
        Term::Var(other) => *other == index,
        Term::App(_, arguments) => arguments
            .iter()
            .any(|argument| occurs(index, argument, substitution)),
        Term::Literal(_) | Term::Opaque => false,
    }
}

impl Unifier<'_> {
    /// Whether the name `index` may stand for `term` by its declared sort.
    fn admits(&self, index: usize, term: &Term) -> bool {
        let (Some(bound), Term::App(head, _)) = (&self.sorts[index], term) else {
            return true;
        };
        self.judge
            .catalog
            .get(head)
            .is_none_or(|signature| self.judge.below(&signature.result_sort, bound))
    }

    /// Whether `left` and `right` may have a common instance, extending `substitution`.
    fn unify(&self, left: &Term, right: &Term, substitution: &mut Substitution) -> bool {
        let left = resolve(left, substitution).clone();
        let right = resolve(right, substitution).clone();
        match (&left, &right) {
            (Term::Var(a), Term::Var(b)) if a == b => true,
            (Term::Var(index), other) | (other, Term::Var(index)) => {
                if occurs(*index, other, substitution) || !self.admits(*index, other) {
                    return false;
                }
                substitution[*index] = Some(other.clone());
                true
            }
            (Term::Opaque, _) | (_, Term::Opaque) => true,
            (Term::Literal(a), Term::Literal(b)) => a == b,
            (Term::App(a, left), Term::App(b, right)) => {
                a == b
                    && left.len() == right.len()
                    && left
                        .iter()
                        .zip(right)
                        .all(|(left, right)| self.unify(left, right, substitution))
            }
            (Term::Literal(_), Term::App(..)) | (Term::App(..), Term::Literal(_)) => false,
        }
    }

    /// Whether `general` matches `specific`, every name of `specific` held fixed.
    fn matches(&self, general: &Term, specific: &Term, substitution: &mut Substitution) -> bool {
        match general {
            Term::Var(index) => {
                if let Some(bound) = substitution[*index].clone() {
                    return equal(&bound, specific, &vec![None; self.sorts.len()]);
                }
                let admitted = match specific {
                    Term::Var(other) => match (&self.sorts[*index], &self.sorts[*other]) {
                        (None, _) => true,
                        (Some(bound), Some(sort)) => self.judge.below(sort, bound),
                        (Some(_), None) => false,
                    },
                    Term::App(..) => self.admits(*index, specific),
                    Term::Literal(_) => true,
                    Term::Opaque => self.sorts[*index].is_none(),
                };
                if admitted {
                    substitution[*index] = Some(specific.clone());
                }
                admitted
            }
            Term::App(head, arguments) => match specific {
                Term::App(other, values) => {
                    head == other
                        && arguments.len() == values.len()
                        && arguments
                            .iter()
                            .zip(values)
                            .all(|(argument, value)| self.matches(argument, value, substitution))
                }
                _ => false,
            },
            Term::Literal(literal) => matches!(specific, Term::Literal(other) if other == literal),
            Term::Opaque => false,
        }
    }
}

/// Whether `left` and `right` are one term under `substitution`; an opaque construct is
/// equal to nothing.
fn equal(left: &Term, right: &Term, substitution: &Substitution) -> bool {
    match (resolve(left, substitution), resolve(right, substitution)) {
        (Term::Var(a), Term::Var(b)) => a == b,
        (Term::App(a, left), Term::App(b, right)) => {
            a == b
                && left.len() == right.len()
                && left
                    .iter()
                    .zip(right)
                    .all(|(left, right)| equal(left, right, substitution))
        }
        (Term::Literal(a), Term::Literal(b)) => a == b,
        _ => false,
    }
}

/// The refusal of the application `found` names.
fn refusal(descriptor: &Descriptor, found: &Found<'_>) -> DescriptorLoweringError {
    let head = found.head.item_name();
    let rule = found.rule.item_name();
    let reason = match (found.relation, found.place) {
        (Relation::Instance, Place::Local) => format!(
            "the constructor `{head}` stands in a `let` or `k::matches!` pattern, which matches the value its term computed, and every value this application describes is an instance of the subject of the `anywhere` rule `{rule}`, which rewrites such a term wherever it occurs, as an equation gives an application its value: a computed value has it rewritten, so this pattern describes a value that never occurs and never matches: match the term `{rule}` writes instead, or match a variable here and compare it with the term (`==`)"
        ),
        (Relation::Instance, _) => format!(
            "the constructor `{head}` stands where the pattern matches a term, and every term this application describes is an instance of the subject of the `anywhere` rule `{rule}`, which rewrites such a term wherever it occurs, as an equation gives an application its value: every term a rule, an equation or a context is applied to has it rewritten, so this pattern describes a term that never occurs and the sentence never applies: match the term `{rule}` writes instead, or match a variable here and relate it to the term in a guard (`requires`)"
        ),
        (_, Place::Local) => format!(
            "the constructor `{head}` stands in a `let` or `k::matches!` pattern, and some values this application describes are instances of the subject of the `anywhere` rule `{rule}`, which states that each equals the term it writes and rewrites it wherever it occurs, so a computed value is never one of them; the pattern holds of every value equal to one it matches, so by `{rule}`'s equation it holds of what `{rule}` writes there too, which the computed value, matched as it is, never shows: {instead}, or match a variable here and compare it with a term (`==`)",
            instead = instead(rule),
        ),
        _ => format!(
            "the constructor `{head}` stands where a step's pattern matches a term, and some terms this application describes are instances of the subject of the `anywhere` rule `{rule}`, which states that each equals the term it writes and rewrites it wherever it occurs, so a configuration never holds them; a step applies to every configuration equal to one its pattern matches, so by `{rule}`'s equation it would also apply where `{rule}` has rewritten such a term, which a run, matching the evaluated terms, never does: {instead}, or match a variable here and relate it to the term in a guard (`requires`)",
            instead = instead(rule),
        ),
    };
    DescriptorLoweringError::FunctionInPattern {
        item: Box::new(descriptor.id().clone()),
        reason,
        range: key_range(descriptor, found.key).map(Box::new),
    }
}

/// How a pattern leaves out the terms `rule` rewrites.
fn instead(rule: &str) -> String {
    format!(
        "write a constructor or a literal here where `{rule}`'s subject has another, or a binder declared at a sort no term `{rule}`'s subject has there is of, so that no term this application describes is one `{rule}` rewrites (a condition is not read for this)"
    )
}
