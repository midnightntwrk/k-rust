//! Deferred definedness of the operands that `KEQUAL.ite`, `BOOL.andThen` and `BOOL.orElse`
//! do not evaluate.
//!
//! `#if C #then T #else E #fi`, `B1 andThenBool B2` and `B1 orElseBool B2` are applications of
//! hooked function symbols, and every symbol application in matching logic is strict: it is
//! undefined wherever one of its arguments is. So `#if true #then 1 #else u #fi` denotes
//! `1 /\ \ceil(u)`, and the definedness of the operand the condition discards is part of the
//! value. Evaluating that operand to decide its definedness would make recursion guarded by the
//! conditional diverge and would perform the operand's effects, which the conditional is there
//! to avoid. The backend therefore keeps the following invariant.
//!
//! Every statement of the definedness of (i) the operand a literal deciding operand discards, or
//! (ii) an operand other than the deciding one while the deciding operand is not a literal (such
//! operands are left unsimplified), exists only as [`Predicate::Defined`] atoms, created only by
//! `deferred_obligations`. Such an operand is not evaluated beyond the bounded steps that decide
//! its atoms: an atom is decided only by `decide_defined` (folding by pure builtin hooks on
//! ground constructor-like arguments, collections included, with the value of one equation step on
//! literal arguments whose right-hand side those hooks fold to a literal; ceil equations whose
//! instantiated condition that folding decides, or whose instance is stated in the atom's place
//! over hook arithmetic; the key condition of a collection of literal keys; one equation step
//! selected by matching alone, whose instance's atoms are then decided in the atom's place) and
//! by a known fact or the solver. The solver reads `\ceil(t)`
//! through its domain reading (`smt::functional`): the stated condition of the ceil equation of
//! each partial head, never simplified (`definedness::with_stated_ceil_conditions`), the domains
//! of the strict children, and the finite summaries of pure, non-recursive functions
//! (`smt::summary`), whose construction is explicitly bounded, reads ceil conditions as stated
//! and decides a guard's definedness, and the conjuncts of a body's domain that hold on every
//! input, by builtin hooks alone; where that reading does not reach,
//! `\ceil(t)` is an opaque atom. Preparing the query applies no equation of the definition, to
//! `t` or to the definition's own terms. Each of these steps is bounded by
//! the size of the atom's subject, by one selection scan per application, or by the summary
//! limits. Only the equation step leads to further steps: its instance's atoms may hold an
//! application the definition's equations reach again (a recursive function), and the predicate
//! simplifier decides them in turn within one step budget shared by every atom the first one
//! leads to (`crate::simplify`, `StepChain`); a spent budget gives the whole chain up and keeps
//! the first atom open. So deciding an atom terminates whatever the definition's equations do.
//!
//! One more decision is taken where those steps leave an atom open: a ground subject is
//! evaluated, isolated from the run but counted in its polls, within the run's bounds and bounds
//! of its own, and the atom holds where it
//! reaches a function-free value that owes no obligation, which witnesses its definedness
//! (`crate::simplify`, `ground_value_defined`). It decides only `true`, never refutes, and a
//! spent bound keeps the atom open, so deciding still terminates whatever the equations do; an
//! operand that may perform an effect is never evaluated.
//!
//! An operand whose definedness depends on an impure application (a console read, or a function
//! whose equations perform an effect) cannot be decided without performing it, and a constraint
//! must never hold an impure application: `deferred_obligations` returns that case as a
//! [`DeferredOutcome`], which its callers turn into the step's unsupported-hook stop.

use std::{cell::RefCell, collections::VecDeque, marker::PhantomData, sync::Arc};

use crate::{
    builtin::{
        BuiltinError, BuiltinResult, UnsupportedHookReason, evaluate_in_definition,
        implementation_chosen,
    },
    definition::BackendDefinition,
    evaluation::EvaluationMode,
    path_facts::FactSet,
    rule::{Predicate, RewriteRule, RuleRhs, applicable_groups, term_index},
    simplify::{EquationInstances, Instance, SimplificationError, equation_instances},
    stop::{self, Stoppable},
    substitution::{Substitution, substitute},
    term::{DomainKind, NodeIdentity, Sorts, Symbol, Term, TermKind, VariableKind},
};

/// The three hooked symbols whose deciding operand selects the operand that is evaluated.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ShortCircuit {
    /// `KEQUAL.ite`: `ite(C, T, E)`.
    Ite,
    /// `BOOL.andThen`: `B1 andThenBool B2`.
    AndThen,
    /// `BOOL.orElse`: `B1 orElseBool B2`.
    OrElse,
}

impl ShortCircuit {
    /// The kind of `term` and its arguments, when `term` is an application of one of the three
    /// hooks at its declared arity.
    pub(crate) fn of(term: &Term) -> Option<(Self, &[Term])> {
        let TermKind::Application {
            symbol, arguments, ..
        } = term.kind()
        else {
            return None;
        };
        let kind = match symbol.attributes.hook.as_deref()? {
            "KEQUAL.ite" if arguments.len() == 3 => Self::Ite,
            "BOOL.andThen" if arguments.len() == 2 => Self::AndThen,
            "BOOL.orElse" if arguments.len() == 2 => Self::OrElse,
            _ => return None,
        };
        Some((kind, arguments.as_slice()))
    }

    /// The operand evaluated and the operand discarded, as argument positions, once the deciding
    /// operand (position 0) is the literal `value`.
    pub(crate) fn select(self, value: bool) -> (Option<usize>, Option<usize>) {
        match (self, value) {
            (Self::Ite, true) => (Some(1), Some(2)),
            (Self::Ite, false) => (Some(2), Some(1)),
            (Self::AndThen, false) | (Self::OrElse, true) => (None, Some(1)),
            (Self::AndThen, true) | (Self::OrElse, false) => (Some(1), None),
        }
    }
}

/// The literal value of a Boolean domain value: `true` or `false` of a sort the definition gives
/// the Booleans' kind by its hook ([`BackendDefinition::has_domain`]), `SortBool` or a sort
/// hooked `BOOL.Bool` under another name. The same text at a sort without the hook `BOOL.Bool`,
/// whatever its name, is no Boolean (kk:t405-hook-attribute D), so it decides no short circuit:
/// every other operand stays deferred.
///
/// The hooks of the short circuits and connectives read their deciding operand at every such
/// sort (`builtin::reads_as_builtin`), so this reads it there too: the operand a literal
/// condition discards, and the effects and definedness of the operand a deciding literal skips,
/// which `simplify` marks, are those of the evaluation this describes. A reader that declined
/// `\dv{SortB{}}("false")` while the hook decides `false andBool B` by it would leave unmarked
/// a path that rests on `B`'s console effects not happening.
pub(crate) fn bool_literal(definition: &BackendDefinition, term: &Term) -> Option<bool> {
    let TermKind::DomainValue { sort, value } = term.kind() else {
        return None;
    };
    if !definition.has_domain(sort, DomainKind::Bool) {
        return None;
    }
    match value.as_utf8().ok()? {
        "true" => Some(true),
        "false" => Some(false),
        _ => None,
    }
}

/// The argument positions of `term` whose definedness is deferred: when `term` is a short-circuit
/// application, the operand a literal deciding operand discards, or every operand but the
/// deciding one while that is not a literal. Empty for any other term.
pub(crate) fn deferred_positions(definition: &BackendDefinition, term: &Term) -> Vec<usize> {
    let Some((kind, arguments)) = ShortCircuit::of(term) else {
        return Vec::new();
    };
    match bool_literal(definition, &arguments[0]) {
        Some(value) => kind.select(value).1.into_iter().collect(),
        None => (1..arguments.len()).collect(),
    }
}

/// An operand whose definedness depends on an impure application: the unsupported outcome at
/// the point where the operand's definedness is stated. Nothing is performed and nothing is
/// kept as a constraint.
#[derive(Clone, Debug)]
pub struct DeferredOutcome {
    hook: String,
    reason: UnsupportedHookReason,
    term: Term,
}

impl DeferredOutcome {
    fn new(application: &Term, detail: &str) -> Self {
        let TermKind::Application { symbol, .. } = application.kind() else {
            unreachable!("an impure subterm is an application");
        };
        let outcome = Self {
            hook: symbol
                .attributes
                .hook
                .as_deref()
                .map_or_else(|| symbol.name.to_string(), str::to_owned),
            reason: UnsupportedHookReason::ArgumentOutOfRange {
                detail: detail.to_owned(),
            },
            term: application.clone(),
        };
        // The run record keeps it whatever becomes of the work that met it
        // (`crate::path_facts`).
        crate::path_facts::note_unevaluated_hook(&outcome.hook, &outcome.reason, false);
        outcome
    }

    /// A map or set two of whose keys (elements) no step shows apart, one of which applies
    /// `application`, an unhooked symbol with an algebraic fact
    /// ([`crate::definedness::AlgebraicPair`]): whether the two denote one element rests on a
    /// law the backend reads by syntactic identity alone, so the collection's definedness is
    /// neither stated nor conditioned on, and the step that needs it stops here.
    pub(crate) fn algebraic_pair(application: &Term) -> Self {
        Self::new(application, ALGEBRAIC_PAIR)
    }

    /// The hook of the impure application, or its symbol's name when it has none.
    pub(crate) fn hook(&self) -> &str {
        &self.hook
    }

    /// Why the application is not performed.
    pub(crate) fn reason(&self) -> &UnsupportedHookReason {
        &self.reason
    }
}

impl From<DeferredOutcome> for SimplificationError {
    fn from(outcome: DeferredOutcome) -> Self {
        SimplificationError::UnsupportedHook {
            hook: outcome.hook,
            reason: outcome.reason,
            term: outcome.term,
        }
    }
}

const IMPURE_UNDER_OBLIGATION: &str = "the definedness of an operand that #if, andThenBool or \
     orElseBool does not evaluate depends on this impure application, which is not performed";

const ALGEBRAIC_PAIR: &str = "two keys of a map or set, one applying this unhooked symbol with \
     an algebraic law, are neither shown apart nor equal under the law, so the collection's \
     definedness is not decided";

const CONSOLE_OUTSIDE_DOMAIN: &str = "a console operation in an operand that #if, andThenBool or \
     orElseBool does not evaluate, on arguments outside the console's domain; it is not performed";

/// Whether `application`'s symbol performs an effect: declared `impure` (which the frontend
/// sets on every function whose equations reach an impure symbol), or an `IO.` hook.
pub(crate) fn is_impure_application(definition: &BackendDefinition, application: &Term) -> bool {
    let TermKind::Application { symbol, .. } = application.kind() else {
        return false;
    };
    is_impure_symbol(definition, symbol)
}

/// Whether an application of `symbol` performs an effect ([`is_impure_application`]).
pub(crate) fn is_impure_symbol(definition: &BackendDefinition, symbol: &Symbol) -> bool {
    definition.is_impure(&symbol.name)
        || symbol
            .attributes
            .hook
            .as_deref()
            .is_some_and(|hook| hook.starts_with("IO."))
}

/// The symbols of a definition whose applications may perform a console effect when they are
/// evaluated, closed over the definition's own equations; computed once at load
/// (`BackendDefinition::internalize`) and read by [`holds_console_effect`].
///
/// It holds every symbol with an `IO.` hook or declared `impure`, and every head of a function
/// equation, an anywhere rule or a simplification (every equation that can rewrite an
/// application) whose right-hand side, requires or ensures mentions a symbol it holds: such an
/// application may be rewritten into one that performs the effect. The frontend declares `impure`
/// by the same closure, from the same seeds over the same rules and rule parts, so on compiled
/// KORE the load adds no symbol; hand-written KORE without the attribute is covered here too.
///
/// `unindexed` holds when an equation whose left-hand side has no symbol at its root (a
/// collection, an injection, a variable) mentions such a symbol: it can rewrite terms the walk
/// cannot attribute to a head, so every term may then perform an effect.
///
/// The cost is one visit per node of those equations' right-hand sides, requires and ensures,
/// and one edge per (mentioned symbol, head) pair, followed once each: linear in the size of
/// the definition's equations.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct ConsoleReach {
    symbols: rustc_hash::FxHashSet<crate::term::Name>,
    unindexed: bool,
}

impl ConsoleReach {
    pub(crate) fn of(definition: &BackendDefinition) -> Self {
        use crate::rule::{RuleRhs, TermIndex};
        let mut callers: rustc_hash::FxHashMap<crate::term::Name, Vec<crate::term::Name>> =
            rustc_hash::FxHashMap::default();
        let mut unindexed_mentions: Vec<crate::term::Name> = Vec::new();
        let theories = [
            definition.function_theory(),
            definition.simplification_theory(),
            // A partial function's existence can itself demand an effect through its
            // domain equations. Pure value/domain readings must exclude that dependency.
            definition.ceil_theory(),
        ];
        for (index, groups) in theories.into_iter().flatten() {
            for rule in groups.values().flatten() {
                let mut mentioned = Vec::new();
                let mut symbols = |term: &Term| {
                    term.visit_symbols(&mut |symbol: &Symbol| mentioned.push(symbol.name.clone()))
                };
                match &rule.rhs {
                    RuleRhs::Term(term) => symbols(term),
                    RuleRhs::Disjunction(alternatives) => {
                        for alternative in alternatives {
                            symbols(&alternative.term);
                            for predicate in alternative.ensures.iter() {
                                predicate.visit_terms(&mut symbols);
                            }
                        }
                    }
                    RuleRhs::Predicates(predicates) => {
                        for predicate in predicates {
                            predicate.visit_terms(&mut symbols);
                        }
                    }
                    RuleRhs::Top | RuleRhs::Bottom => {}
                }
                for predicate in rule.requires.iter().chain(rule.ensures.iter()) {
                    predicate.visit_terms(&mut symbols);
                }
                match index {
                    TermIndex::Symbol(head) => {
                        for symbol in mentioned {
                            callers.entry(symbol).or_default().push(head.clone());
                        }
                    }
                    _ => unindexed_mentions.extend(mentioned),
                }
            }
        }
        let mut symbols = rustc_hash::FxHashSet::default();
        let mut pending: Vec<crate::term::Name> = definition
            .symbols()
            .values()
            .filter(|symbol| is_impure_symbol(definition, symbol))
            .map(|symbol| symbol.name.clone())
            .collect();
        while let Some(symbol) = pending.pop() {
            if symbols.insert(symbol.clone())
                && let Some(heads) = callers.get(&symbol)
            {
                pending.extend(heads.iter().cloned());
            }
        }
        let unindexed = unindexed_mentions
            .iter()
            .any(|symbol| symbols.contains(symbol));
        Self { symbols, unindexed }
    }

    /// Whether an application of `symbol` may perform a console effect.
    pub(crate) fn may_reach(&self, symbol: &Symbol) -> bool {
        self.symbols.contains(&symbol.name)
    }

    /// Whether an unindexed equation mentions a symbol that may perform a console effect.
    pub(crate) const fn is_unindexed(&self) -> bool {
        self.unindexed
    }

    /// The symbols that may perform a console effect.
    pub(crate) fn symbols(&self) -> &rustc_hash::FxHashSet<crate::term::Name> {
        &self.symbols
    }

    /// The names of the symbols held, sorted; `None` when `unindexed` holds.
    pub(crate) fn symbol_names(&self) -> Option<std::collections::BTreeSet<String>> {
        (!self.unindexed).then(|| self.symbols.iter().map(|name| name.to_string()).collect())
    }
}

/// Whether every distinct node denotes at most one value and cannot perform an effect.
/// Unlike a tree walk, this visits a shared operand DAG once. Partial functions are admitted:
/// the consuming hook retains their definedness through its original strict arguments.
///
/// ```toml algorithm-site
/// id = "backend.simplify.term"
/// role = "part"
/// sites = ["pure_functional_term"]
/// ```
pub(crate) fn pure_functional_term(definition: &BackendDefinition, term: &Term) -> bool {
    let reach = definition.console_reach();
    if reach.unindexed {
        return false;
    }
    let mut seen = rustc_hash::FxHashSet::default();
    let mut pending = vec![term];
    // A constructor's reading is asked once the term is otherwise pure, so that a decline
    // records nothing (ruling a8, which sites ask t400 (3)).
    let mut owed = crate::term::ConstructorCountAsks::default();
    while let Some(term) = pending.pop() {
        if !seen.insert(term.clone()) {
            continue;
        }
        let Some(node) = crate::rewrite::functional_pattern_node_owing(term) else {
            return false;
        };
        owed = owed.join(node);
        if let TermKind::Application { symbol, .. } = term.kind()
            && (symbol.attributes.binder
                || symbol.attributes.macro_or_alias
                || reach.may_reach(symbol))
        {
            return false;
        }
        pending.extend(children(term));
    }
    owed.read()
}

/// Whether every root is a functional pattern without console effects, with the same
/// eligibility as `is_functional_pattern(root) && !holds_console_effect(definition, root)`.
/// Literal candidates use this at application time, where stops can propagate. The visited
/// set spans all roots, so shared subterms and shared remainder subjects are scanned once.
/// Unlike `pure_functional_term`, this does not add binder or macro/alias exclusions.
///
/// ```toml algorithm-site
/// id = "backend.simplify.term"
/// role = "part"
/// sites = ["functional_without_console_effects"]
/// ```
pub(crate) fn functional_without_console_effects<'a>(
    definition: &BackendDefinition,
    roots: impl IntoIterator<Item = &'a Term>,
) -> Stoppable<bool> {
    let reach = definition.console_reach();
    if reach.unindexed {
        return Ok(false);
    }
    let mut seen = rustc_hash::FxHashSet::default();
    let mut pending: Vec<_> = roots.into_iter().collect();
    // Asked once every root is otherwise eligible ([`pure_functional_term`]).
    let mut owed = crate::term::ConstructorCountAsks::default();
    while let Some(term) = pending.pop() {
        if !seen.insert(term) {
            continue;
        }
        crate::stop::check()?;
        let Some(node) = crate::rewrite::functional_pattern_node_owing(term) else {
            return Ok(false);
        };
        owed = owed.join(node);
        // Constructor-likeness is hereditary; the old effect scan skips these subtrees.
        // Functionality still has to be checked, including element versus set variables.
        if !term.attributes().constructor_like
            && let TermKind::Application { symbol, .. } = term.kind()
            && reach.may_reach(symbol)
        {
            return Ok(false);
        }
        pending.extend(children(term));
    }
    Ok(owed.read())
}

/// Whether `term` holds an application that may perform a console effect when it is
/// evaluated: of a symbol [`ConsoleReach`] holds, which over-approximates the console effects
/// (every `IO.` hook is `impure`, and so is a symbol only declared so), as is sound for the marks
/// it decides.
///
/// The walk stops at every constructor-like subterm (a domain value, a free-constructor
/// application, a collection of them), which holds no application a function equation, an
/// anywhere rule or a simplification heads (such a head is no free constructor), so it visits
/// only the subterms that may hold one: a large evaluated state is one node. It keeps one work
/// list per call, which allocates only when a node has children to visit, and none per node.
pub(crate) fn holds_console_effect(definition: &BackendDefinition, term: &Term) -> bool {
    let reach = definition.console_reach();
    if reach.unindexed {
        return true;
    }
    let mut pending: Vec<&Term> = Vec::new();
    let mut next = Some(term);
    while let Some(term) = next.take().or_else(|| pending.pop()) {
        #[cfg(test)]
        tests::CONSOLE_SCAN_NODES.with(|count| count.set(count.get() + 1));
        if term.attributes().constructor_like {
            continue;
        }
        match term.kind() {
            TermKind::Application {
                symbol, arguments, ..
            } => {
                if reach.may_reach(symbol) {
                    return true;
                }
                pending.extend(arguments.iter());
            }
            TermKind::And(left, right) => pending.extend([left, right]),
            TermKind::Injection { term, .. } => next = Some(term),
            TermKind::Map { entries, rest, .. } => {
                pending.extend(entries.iter().flat_map(|(key, value)| [key, value]));
                pending.extend(rest);
            }
            TermKind::List { heads, rest, .. } => {
                pending.extend(heads.iter());
                if let Some((middle, tails)) = rest {
                    pending.push(middle);
                    pending.extend(tails.iter());
                }
            }
            TermKind::Set { elements, rest, .. } => {
                pending.extend(elements.iter());
                pending.extend(rest);
            }
            TermKind::DomainValue { .. } | TermKind::Variable(_) => {}
        }
    }
    false
}

/// Whether `application`, a console hook application, has arguments in the console's domain,
/// where it denotes an element whatever the console holds (domains.md: an IO operation returns
/// its result or an `IOError`): `#write`/`#putc` on descriptor 1 or 2 with code points in
/// 0..=255, `#getc` on descriptor 0, `#read` on descriptor 0 with a non-negative length. `None`
/// for a hook that is not a console hook.
fn console_domain(definition: &BackendDefinition, application: &Term) -> Option<bool> {
    let TermKind::Application {
        symbol, arguments, ..
    } = application.kind()
    else {
        return None;
    };
    let hook = symbol.attributes.hook.as_deref()?;
    // The console hooks read a descriptor, a length and a code point at every sort the
    // definition gives the integers (`builtin::reads_as_builtin`), and the text `#write` writes
    // only at `SortString`: the domain stated here is the one they compute on.
    let int = |term: &Term| match term.kind() {
        TermKind::DomainValue { sort, value } if definition.has_domain(sort, DomainKind::Int) => {
            value.as_utf8().ok()?.parse::<i128>().ok()
        }
        _ => None,
    };
    let string = |term: &Term| match term.kind() {
        TermKind::DomainValue { sort, value } if definition.reads_as(sort, DomainKind::String) => {
            value.as_utf8().ok().map(str::to_owned)
        }
        _ => None,
    };
    let output = |descriptor: &Term| matches!(int(descriptor), Some(1 | 2));
    Some(match (hook, arguments.as_slice()) {
        ("IO.getc", [descriptor]) => int(descriptor) == Some(0),
        ("IO.read", [descriptor, length]) => {
            int(descriptor) == Some(0) && int(length).is_some_and(|length| length >= 0)
        }
        ("IO.putc", [descriptor, byte]) => {
            output(descriptor) && int(byte).is_some_and(|byte| (0..=255).contains(&byte))
        }
        ("IO.write", [descriptor, text]) => {
            output(descriptor)
                && string(text).is_some_and(|text| text.chars().all(|c| u32::from(c) <= 0xFF))
        }
        ("IO.getc" | "IO.read" | "IO.putc" | "IO.write", _) => false,
        _ => return None,
    })
}

/// The immediate subterms of `term`.
/// The immediate subterms of `term`.
pub(crate) fn children(term: &Term) -> Vec<&Term> {
    match term.kind() {
        TermKind::Application { arguments, .. } => arguments.iter().collect(),
        TermKind::And(left, right) => vec![left, right],
        TermKind::Injection { term, .. } => vec![term],
        TermKind::Map { entries, rest, .. } => entries
            .iter()
            .flat_map(|(key, value)| [key, value])
            .chain(rest)
            .collect(),
        TermKind::List { heads, rest, .. } => heads
            .iter()
            .chain(
                rest.iter()
                    .flat_map(|(middle, tails)| std::iter::once(middle).chain(tails)),
            )
            .collect(),
        TermKind::Set { elements, rest, .. } => elements.iter().chain(rest).collect(),
        TermKind::DomainValue { .. } | TermKind::Variable(_) => Vec::new(),
    }
}

/// The outcome of an atom over `subject` when `subject` holds an impure application.
pub(crate) fn impure_outcome(
    definition: &BackendDefinition,
    subject: &Term,
) -> Option<DeferredOutcome> {
    impure_subterm(definition, subject)
        .map(|impure| DeferredOutcome::new(&impure, IMPURE_UNDER_OBLIGATION))
}

/// Whether `term` holds an impure application, without noting it anywhere: unlike
/// [`impure_outcome`], which builds the outcome a step reports and notes it in the run record.
pub(crate) fn holds_impure_application(definition: &BackendDefinition, term: &Term) -> bool {
    impure_subterm(definition, term).is_some()
}

/// The first impure application in `term`, if any.
fn impure_subterm(definition: &BackendDefinition, term: &Term) -> Option<Term> {
    let mut pending = vec![term];
    while let Some(term) = pending.pop() {
        if is_impure_application(definition, term) {
            return Some(term.clone());
        }
        pending.extend(children(term));
    }
    None
}

/// The definedness of `term`, an operand that is not evaluated, as [`Predicate::Defined`]
/// atoms, without calling `ceil_term`, a ceil equation or the simplifier.
///
/// One walk in pre-order: a domain value or an element variable gives nothing (a set variable
/// gives its atom, since it ranges over every pattern); an injection, an application of a
/// constructor or of a symbol declared total (an `impure` one included: the attribute states its
/// definedness, so nothing is performed) gives its arguments' atoms, by strictness; an
/// application of any other symbol gives its own atom, then its arguments'; a term-level `\and`
/// gives its own atom, then its sides', since it is defined only where its sides share an
/// element; a map or a set gives its own atom (the distinctness of its keys or elements) when it
/// is not `ceil_free`, then its parts'; a list gives its items'. A console hook application on
/// arguments in the console's domain ([`console_domain`]) is defined and gives only its
/// arguments' atoms.
///
/// An atom is kept only if its subject holds no impure application: its truth would depend on
/// an effect that is not performed, which no later step can decide. A partial impure
/// application, a console hook outside its domain, and an atom whose subject holds an impure
/// application are the [`DeferredOutcome`].
pub(crate) fn deferred_obligations(
    definition: &BackendDefinition,
    term: &Term,
) -> Result<Vec<Predicate>, DeferredOutcome> {
    let mut atoms = Vec::new();
    let mut pending = vec![term];
    while let Some(term) = pending.pop() {
        if term.ceil_free() {
            continue;
        }
        let mut children: Vec<&Term> = Vec::new();
        match term.kind() {
            TermKind::DomainValue { .. } => {}
            TermKind::Variable(variable) => {
                if variable.kind != VariableKind::Element {
                    atoms.push(Predicate::Defined(term.clone()));
                }
            }
            TermKind::Injection { term: inner, .. } => children.push(inner),
            // `l /\ r` denotes what both sides denote: without a set variable, their common
            // element where both are defined and equal, and nothing elsewhere. So it is a
            // partial operation of its sides, and their definedness does not imply its own
            // (`X /\ 0` is undefined wherever `X` is not 0). It gives its own atom, which the
            // solver reads by the conjunction's domain plan, then its sides'.
            TermKind::And(left, right) => {
                atoms.push(Predicate::Defined(term.clone()));
                children.extend([left, right]);
            }
            TermKind::Application {
                symbol,
                sort_arguments,
                arguments,
            } => {
                children.extend(arguments);
                if !symbol
                    .attributes
                    .has_one_value_at(crate::term::OneValue::Exactly, sort_arguments)
                {
                    match console_domain(definition, term) {
                        Some(true) => {}
                        Some(false) => {
                            return Err(DeferredOutcome::new(term, CONSOLE_OUTSIDE_DOMAIN));
                        }
                        None if is_impure_application(definition, term) => {
                            return Err(DeferredOutcome::new(term, IMPURE_UNDER_OBLIGATION));
                        }
                        None => atoms.push(Predicate::Defined(term.clone())),
                    }
                } else {
                    symbol.note_definedness_trusted();
                }
            }
            TermKind::Map { entries, rest, .. } => {
                atoms.push(Predicate::Defined(term.clone()));
                for (key, value) in entries {
                    children.extend([key, value]);
                }
                children.extend(rest);
            }
            TermKind::Set { elements, rest, .. } => {
                atoms.push(Predicate::Defined(term.clone()));
                children.extend(elements);
                children.extend(rest);
            }
            TermKind::List { heads, rest, .. } => {
                children.extend(heads);
                if let Some((middle, tails)) = rest {
                    children.push(middle);
                    children.extend(tails);
                }
            }
        }
        pending.extend(children.into_iter().rev());
    }
    let mut unique = Vec::with_capacity(atoms.len());
    for atom in atoms {
        let Predicate::Defined(subject) = &atom else {
            unreachable!("the walk creates only deferred atoms");
        };
        if let Some(impure) = impure_subterm(definition, subject) {
            return Err(DeferredOutcome::new(&impure, IMPURE_UNDER_OBLIGATION));
        }
        if !unique.contains(&atom) {
            unique.push(atom);
        }
    }
    Ok(unique)
}

/// The result of folding a term by pure builtin hooks on ground values ([`fold_hooks`]).
pub(crate) enum Folded {
    /// The folded term, the input itself when nothing folded.
    Term(Term),
    /// A hooked application in the term is undefined on its ground arguments, so the term is.
    Bottom(Term),
}

/// `term` with every application of a pure builtin hook whose arguments fold to ground
/// constructor-like terms (domain values, constructor applications, closed collections of such
/// items; [`pure_hook_on_values`]) replaced by its value, innermost first: no function or
/// simplification equation, no `impure` or `IO.` hook, no `evaluated` mark and no entry in the
/// simplifier's caches. A hook's result is read from and kept in the open [`HookValueScope`]
/// ([`evaluate_pure_hook`]). A hook that is undefined on its arguments makes the whole term
/// undefined ([`Folded::Bottom`]), since every application is strict. The walk enters
/// applications and injections only, so a collection is read as it stands: a hook inside one of
/// its items is not folded.
///
/// A value only an execution chooses is not computed outside one, as in term simplification
/// (`crate::evaluation`). A builtin failure leaves its application as it is.
///
/// The folded term's value is read, so every value the definition leaves open that the fold takes
/// marks the paths that read it (`crate::path_facts`); [`fold_hooks_for_definedness`] is the fold
/// whose result decides a definedness only.
pub(crate) fn fold_hooks(definition: &BackendDefinition, term: &Term) -> Stoppable<Folded> {
    fold(definition, term, false, false)
}

/// [`fold_hooks`] of a term whose definedness alone is read: the operand a decided `#if`,
/// `andThenBool` or `orElseBool` discards, or the subject of a deferred atom.
///
/// A value the definition leaves open is a defined value in every model (`builtin::chosen_value`),
/// and an application of a `total` symbol or a constructor over defined arguments is defined in
/// every model. So where every application enclosing such a value in `term` is of a `total`
/// symbol or a constructor, which admitted value the fold took cannot change the definedness
/// read, and its evaluation marks no path. Under any other application (a partial hook such as
/// `/Int` or `_[_]`, a function not declared `total`) the value can decide whether that
/// application is defined, and it marks the paths as [`fold_hooks`] does:
/// `10 /Int (#if keys_list(M)[0] ==K 1 #then 1 #else 0 #fi)` on two keys is defined in one
/// listing order and undefined in the other.
pub(crate) fn fold_hooks_for_definedness(
    definition: &BackendDefinition,
    term: &Term,
) -> Stoppable<Folded> {
    fold(definition, term, false, true)
}

/// Whether an application of `symbol` is defined wherever its arguments are: a constructor, or a
/// function declared `total` (one whose one value rests on `functional{}()` alone where the
/// scope takes kk:t397's reading, `term::SymbolAttributes::has_one_value`).
fn preserves_definedness(symbol: &Symbol) -> bool {
    let ok = symbol
        .attributes
        .has_one_value(crate::term::OneValue::Exactly);
    if ok {
        symbol.note_definedness_trusted();
    }
    ok
}

/// [`fold_hooks`], where a ground application of a function that no hook folds also takes the
/// value of its one equation step ([`step_value`]): the step [`single_step`] selects, whose
/// instantiated right-hand side `fold_hooks` folds to a domain value. One step per application,
/// on literal arguments, with a right-hand side folded by hooks alone and never stepped again: no
/// recursion of the definition's equations, no effect, and a bound of one selection scan per
/// node of the term (F5 of the fix round; docs/compatibility.md).
///
/// It folds a deferred atom's subject, whose definedness alone is read, as
/// [`fold_hooks_for_definedness`] does.
fn fold_with_values(definition: &BackendDefinition, term: &Term) -> Stoppable<Folded> {
    fold(definition, term, true, true)
}

/// `definedness_only`: the definedness of `term` alone is read, and every application above it
/// in the folded term preserves definedness ([`fold_hooks_for_definedness`]).
fn fold(
    definition: &BackendDefinition,
    term: &Term,
    values: bool,
    definedness_only: bool,
) -> Stoppable<Folded> {
    stop::with_stack_headroom(|| {
        let (symbol, sort_arguments, arguments) = match term.kind() {
            TermKind::Application {
                symbol,
                sort_arguments,
                arguments,
            } => (symbol, sort_arguments, arguments),
            TermKind::Injection {
                source,
                target,
                term: inner,
            } => {
                return Ok(match fold(definition, inner, values, definedness_only)? {
                    Folded::Term(folded) if folded.ptr_eq(inner) => Folded::Term(term.clone()),
                    Folded::Term(folded) => Folded::Term(Term::injection(*source, *target, folded)),
                    bottom @ Folded::Bottom(_) => bottom,
                });
            }
            _ => return Ok(Folded::Term(term.clone())),
        };
        if term.ceil_free() && term.attributes().constructor_like {
            return Ok(Folded::Term(term.clone()));
        }
        let mut changed = false;
        let mut folded_arguments = Vec::with_capacity(arguments.len());
        let arguments_definedness_only = definedness_only && preserves_definedness(symbol);
        for argument in arguments {
            match fold(definition, argument, values, arguments_definedness_only)? {
                Folded::Term(folded) => {
                    changed |= !folded.ptr_eq(argument);
                    folded_arguments.push(folded);
                }
                bottom @ Folded::Bottom(_) => return Ok(bottom),
            }
        }
        let node = if changed {
            Term::application(symbol.clone(), *sort_arguments, folded_arguments)
        } else {
            term.clone()
        };
        let TermKind::Application {
            symbol, arguments, ..
        } = node.kind()
        else {
            return Ok(Folded::Term(node));
        };
        // The one equation step is taken on literal arguments only; a hook is evaluated on any
        // ground constructor-like ones (`pure_hook_on_values`).
        let literal_arguments = arguments
            .iter()
            .all(|argument| matches!(argument.kind(), TermKind::DomainValue { .. }));
        let values = values && literal_arguments && !is_impure_application(definition, &node);
        if symbol.attributes.hook.is_none() {
            if values && let Some(value) = step_value(definition, &node)? {
                return Ok(Folded::Term(value));
            }
            return Ok(Folded::Term(node));
        }
        if !pure_hook_on_values(definition, &node) {
            return Ok(Folded::Term(node));
        }
        let evaluated = if definedness_only {
            crate::path_facts::suspend(|| evaluate_pure_hook(definition, &node))
        } else {
            evaluate_pure_hook(definition, &node)
        };
        Ok(match evaluated? {
            // Outside an execution the entry leaves a value only an execution chooses
            // unevaluated (`builtin::evaluate_declared`); no equation step stands in for it.
            Ok(BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified { .. }))
                if crate::evaluation::current() == EvaluationMode::Proof
                    && implementation_chosen(&node).is_some() =>
            {
                Folded::Term(node)
            }
            Ok(BuiltinResult::Value(value)) => Folded::Term(value),
            Ok(BuiltinResult::Bottom(_)) => Folded::Bottom(node),
            Ok(BuiltinResult::NotApplicable | BuiltinResult::Unsupported(_)) if values => {
                match step_value(definition, &node)? {
                    Some(value) => Folded::Term(value),
                    None => Folded::Term(node),
                }
            }
            // The application is the normal form that denotes its value.
            Ok(BuiltinResult::Stands) => Folded::Term(node),
            Ok(
                BuiltinResult::NotApplicable
                | BuiltinResult::Effect(_)
                | BuiltinResult::Unsupported(_),
            )
            | Err(_) => Folded::Term(node),
        })
    })
}

/// Whether `application` applies a pure builtin hook (its symbol is not `impure` and its hook is
/// no `IO.` operation) to ground constructor-like arguments: domain values, constructor
/// applications and closed collections of such items (`TermAttributes::constructor_like`, which
/// no term holding a variable or a function application has).
///
/// The hook's evaluator reads those arguments only: it applies no equation of the definition,
/// performs no effect, and refuses a result above its own size bounds, so evaluating it is one
/// bounded step, whatever the definition's equations do.
fn pure_hook_on_values(definition: &BackendDefinition, application: &Term) -> bool {
    let TermKind::Application {
        symbol, arguments, ..
    } = application.kind()
    else {
        return false;
    };
    symbol.attributes.hook.is_some()
        && !is_impure_application(definition, application)
        && arguments
            .iter()
            .all(|argument| argument.attributes().constructor_like)
}

/// Whether `term`, which [`fold_with_values`] left as it is, is a pure builtin hook application
/// on ground constructor-like arguments that its evaluator shows defined although this
/// evaluation does not take its value: a value only an execution chooses
/// (`implementation_chosen`, which the fold withholds on a proof route), one of several values
/// the definition admits (`Unspecified` with `defined`), or the application itself as the normal
/// form that denotes its value (`Stands`, a range map's writing). The application has a value in
/// every model, whichever it is, so its atom holds and no value is chosen. A result above a size
/// bound decides nothing here.
fn defined_without_value(definition: &BackendDefinition, term: &Term) -> Stoppable<bool> {
    if !pure_hook_on_values(definition, term) {
        return Ok(false);
    }
    // Only the application's own definedness is read, which a value the definition leaves open
    // has in every model: the evaluation marks no path (`crate::path_facts`).
    Ok(matches!(
        crate::path_facts::suspend(|| evaluate_pure_hook(definition, term))?,
        Ok(BuiltinResult::Value(_)
            | BuiltinResult::Stands
            | BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified { defined: true, .. }))
    ))
}

/// The evaluator's result on `application`, a pure builtin hook application on ground
/// constructor-like arguments ([`pure_hook_on_values`]), read from the open [`HookValueScope`]
/// of `definition` when that scope keeps it.
///
/// Such an evaluator reads its arguments only, so its result is a function of the application,
/// the definition (the sorts and kinds it checks its constructions against) and the evaluation
/// mode: no path condition, console, step or other state enters it. A kept result is read for an
/// application of the same symbol at the same sort arguments whose arguments are the very term
/// nodes the result was computed from, in the same mode, under the same definition. The entry
/// holds those nodes' identities ([`NodeIdentity`]), so no other node can take their addresses
/// while it exists, and the same nodes are equal terms: the key is exact. Comparing identities
/// costs one pointer comparison per argument, never a walk of a collection. An equal argument
/// that is another node (a copy, or a collection a step rebuilt) is not recognised, and the
/// application is evaluated, as it would be without the scope.
///
/// A result is kept the second time its application is read: the first read records only the
/// identities, which hold no term alive. So a collection that a step rebuilds, whose
/// applications are read once each, leaves nothing alive behind it, and one that stays the same
/// node is evaluated at most twice.
///
/// An application whose arguments are all domain values is evaluated each time, since its
/// evaluation costs no more than the lookup would; one with a collection or constructor argument
/// is the work that grows with its argument. A stop is never kept.
fn evaluate_pure_hook(
    definition: &BackendDefinition,
    application: &Term,
) -> Stoppable<Result<BuiltinResult, BuiltinError>> {
    let TermKind::Application { arguments, .. } = application.kind() else {
        return evaluate_in_definition(application, definition);
    };
    if arguments
        .iter()
        .all(|argument| matches!(argument.kind(), TermKind::DomainValue { .. }))
    {
        return evaluate_in_definition(application, definition);
    }
    let mode = crate::evaluation::current();
    let seen = HOOK_VALUES.with_borrow(|values| {
        values
            .as_ref()
            .filter(|values| std::ptr::eq(values.definition, definition))
            .and_then(|values| values.entry(mode, application))
            .and_then(|entry| {
                let cached = entry.result.as_ref()?;
                if !cached.coverage_open && crate::coverage::collecting_telemetry() {
                    return None;
                }
                Some(cached.clone())
            })
    });
    if let Some(cached) = seen {
        // The served read took the value the evaluation took: its path read it too, and it read
        // the provided hooks and definedness/tie claims the evaluation read.
        crate::path_facts::replay(&cached.facts);
        crate::provided_hooks::replay(&cached.hooks);
        crate::coverage::note_tie_matched_many(&cached.tie_matched);
        crate::coverage::note_definedness_trusted_many(&cached.definedness_trusted);
        return Ok(cached.result);
    }
    #[cfg(test)]
    tests::HOOK_EVALUATIONS.with(|count| count.set(count.get() + 1));
    let marker = crate::path_facts::marker();
    let answered = crate::open_point::answered();
    let telemetry = crate::coverage::TelemetryCapture::start();
    let (result, hooks) =
        crate::provided_hooks::capture(|| evaluate_in_definition(application, definition));
    let (coverage_open, tie_matched, definedness_trusted) = telemetry.finish();
    let result = result?;
    // An evaluation that answered an open point is not kept: its answer is the reading scope's,
    // which a read it served in another scope would not take or stop at (`crate::open_point`).
    if crate::open_point::answered() != answered {
        return Ok(result);
    }
    let facts = crate::path_facts::since(marker);
    // `SUBSTITUTION.substOne` is `impure` (substitution.md), so it is never kept here: each
    // application is evaluated, and noted, where it is read.
    debug_assert!(
        !matches!(application.kind(), TermKind::Application { symbol, .. }
            if symbol.attributes.hook.as_deref() == Some("SUBSTITUTION.substOne")),
        "substOne is never served from the hook memo"
    );
    HOOK_VALUES.with_borrow_mut(|values| {
        let Some(values) = values
            .as_mut()
            .filter(|values| std::ptr::eq(values.definition, definition))
        else {
            return;
        };
        if let Some(entry) = values
            .entries
            .iter_mut()
            .find(|entry| entry.names(mode, application))
        {
            entry.result = Some(CachedHookValue {
                result: result.clone(),
                facts,
                hooks,
                tie_matched,
                definedness_trusted,
                coverage_open,
            });
            return;
        }
        if values.entries.len() >= HOOK_VALUES_CAPACITY {
            values.entries.pop_front();
        }
        if let Some(entry) = HookValue::first_read(mode, application) {
            values.entries.push_back(entry);
        }
    });
    Ok(result)
}

/// Cached outcome of a pure hook evaluation, including replayed path facts, provided hooks, and
/// definedness-trusted symbols.
#[derive(Clone)]
struct CachedHookValue {
    result: Result<BuiltinResult, BuiltinError>,
    facts: FactSet,
    hooks: crate::provided_hooks::ProvidedHooks,
    tie_matched: Vec<String>,
    definedness_trusted: Vec<String>,
    coverage_open: bool,
}

/// How many applications a [`HookValueScope`] remembers; past it, the oldest is forgotten. Each
/// kept result can be as large as a collection argument, so the count bounds what the scope
/// holds alive to a few collections. A step reads at most two applications of one discarded
/// operand (a listing and its size), and the following steps read them again while the
/// collection is the same node.
const HOOK_VALUES_CAPACITY: usize = 4;

/// One application [`evaluate_pure_hook`] read, by the identity of its argument nodes.
struct HookValue {
    mode: EvaluationMode,
    symbol: Arc<Symbol>,
    sort_arguments: Sorts,
    arguments: Vec<NodeIdentity>,
    /// The evaluator's result, kept from the second read on, with the path facts its evaluation
    /// noted (`crate::path_facts`), the provided hooks it read (`crate::provided_hooks`), and the
    /// symbols whose definedness it trusted, which every read it serves notes and records again.
    result: Option<CachedHookValue>,
}

impl HookValue {
    /// The entry of a first read of `application`, which keeps no result.
    fn first_read(mode: EvaluationMode, application: &Term) -> Option<Self> {
        let TermKind::Application {
            symbol,
            sort_arguments,
            arguments,
        } = application.kind()
        else {
            return None;
        };
        Some(Self {
            mode,
            symbol: Arc::clone(symbol),
            sort_arguments: *sort_arguments,
            arguments: arguments.iter().map(Term::identity).collect(),
            result: None,
        })
    }

    /// Whether `application`, in `mode`, applies this entry's symbol at its sort arguments to
    /// the very argument nodes it names.
    fn names(&self, mode: EvaluationMode, application: &Term) -> bool {
        let TermKind::Application {
            symbol,
            sort_arguments,
            arguments,
        } = application.kind()
        else {
            return false;
        };
        self.mode == mode
            && self.arguments.len() == arguments.len()
            && self
                .arguments
                .iter()
                .zip(arguments)
                .all(|(identity, argument)| identity.is(argument))
            && (Arc::ptr_eq(&self.symbol, symbol) || self.symbol == *symbol)
            && self.sort_arguments == *sort_arguments
    }
}

/// The applications [`evaluate_pure_hook`] read under the innermost open [`HookValueScope`],
/// oldest first.
struct HookValues {
    /// The scope's definition, which the scope borrows, so it is alive and unmoved while these
    /// results are reachable.
    definition: *const BackendDefinition,
    entries: VecDeque<HookValue>,
}

impl HookValues {
    fn entry(&self, mode: EvaluationMode, application: &Term) -> Option<&HookValue> {
        self.entries
            .iter()
            .find(|entry| entry.names(mode, application))
    }
}

thread_local! {
    /// The results of the innermost open [`HookValueScope`] on this thread.
    static HOOK_VALUES: RefCell<Option<HookValues>> = const { RefCell::new(None) };
}

/// Run `action` with this thread's results of pure builtin hooks ([`HookValueScope`]) set aside:
/// a scope opened inside holds its own results, which are dropped when `action` ends, and the
/// enclosing results come back unchanged, also when `action` unwinds. Work done only to describe
/// a run (`coverage::isolated`) thus fills no entry the run would later be served from.
pub(crate) fn hook_values_aside<T>(action: impl FnOnce() -> T) -> T {
    struct Restore(Option<Option<HookValues>>);
    impl Drop for Restore {
        fn drop(&mut self) {
            if let Some(values) = self.0.take() {
                HOOK_VALUES.set(values);
            }
        }
    }
    let _restore = Restore(Some(HOOK_VALUES.take()));
    action()
}

/// A backend entry point's scope for the results of pure builtin hooks that the deferred
/// definedness steps evaluate ([`evaluate_pure_hook`]): within it, an application to the same
/// argument nodes under the same definition and evaluation mode is evaluated at most twice
/// while it is among the last [`HOOK_VALUES_CAPACITY`] read, however many steps, hook sites,
/// constraint simplifications and atom decisions read it. Opened beside
/// `term::domain::DomainScope` by the simplification, rewrite-step, execution and proof entry
/// points.
///
/// A scope entered with the definition of the innermost open scope shares that scope's results,
/// so a proof's or an execution's simplifications share its results; one entered with another
/// definition holds its own until it closes, and the enclosing results come back then. Scopes
/// close innermost first, as local guards do; the guard is not `Send`.
#[must_use = "the results are kept only while the scope is alive"]
pub(crate) struct HookValueScope<'a> {
    /// The enclosing results this scope replaced, restored when it closes; `None` when it
    /// shares them.
    replaced: Option<Option<HookValues>>,
    _definition: PhantomData<&'a BackendDefinition>,
    /// Not `Send` or `Sync`: the scope restores this thread's results.
    _thread: PhantomData<*const ()>,
}

impl<'a> HookValueScope<'a> {
    /// Out of line: the predicate simplifier enters a scope at every level of a recursion
    /// through an equation's `requires`, whose frames would otherwise hold its temporaries.
    #[inline(never)]
    pub(crate) fn enter(definition: &'a BackendDefinition) -> Self {
        let shares = HOOK_VALUES.with_borrow(|values| {
            values
                .as_ref()
                .is_some_and(|values| std::ptr::eq(values.definition, definition))
        });
        let replaced = (!shares).then(|| {
            HOOK_VALUES.replace(Some(HookValues {
                definition,
                entries: VecDeque::with_capacity(HOOK_VALUES_CAPACITY),
            }))
        });
        Self {
            replaced,
            _definition: PhantomData,
            _thread: PhantomData,
        }
    }
}

impl Drop for HookValueScope<'_> {
    fn drop(&mut self) {
        if self.replaced.is_some() {
            self.restore();
        }
    }
}

impl HookValueScope<'_> {
    /// The results this scope replaced, restored ([`HookValueScope::enter`]).
    #[inline(never)]
    fn restore(&mut self) {
        if let Some(previous) = self.replaced.take() {
            HOOK_VALUES.set(previous);
        }
    }
}

/// The value of `application`, a ground application with literal arguments, by its one equation
/// step: the instance [`single_step`] selects, whose instantiated right-hand side [`fold_hooks`]
/// folds to a domain value (which is defined, so the step's instance has an obligation-free
/// result). `None` otherwise.
fn step_value(definition: &BackendDefinition, application: &Term) -> Stoppable<Option<Term>> {
    let Some((rule, substitution)) = select_single_step(definition, application)? else {
        return Ok(None);
    };
    let RuleRhs::Term(rhs) = &rule.rhs else {
        return Ok(None);
    };
    Ok(
        match fold_hooks(definition, &substitute(rhs, &substitution))? {
            Folded::Term(value) if matches!(value.kind(), TermKind::DomainValue { .. }) => {
                // The step's value replaces the application: the equation is used, and its
                // instance fired (`coverage::note_fired`).
                crate::coverage::note_applied(&rule.attributes.unique_id);
                crate::coverage::note_fired(definition, &rule, &substitution);
                Some(value)
            }
            Folded::Term(_) | Folded::Bottom(_) => None,
        },
    )
}

/// [`fold_hooks`] where a stop only forgoes the fold: the term is kept as it is, which is sound,
/// and a stop of the request stays raised for its owner's next poll.
///
/// `definedness_only`: as [`fold_hooks_for_definedness`].
pub(crate) fn fold_hooks_or_keep(
    definition: &BackendDefinition,
    term: &Term,
    definedness_only: bool,
) -> Folded {
    match fold(definition, term, false, definedness_only) {
        Ok(folded) => folded,
        Err(stop) => {
            stop.forgo_refinement();
            Folded::Term(term.clone())
        }
    }
}

/// Whether [`fold_hooks`] of their terms decides every one of `predicates` true
/// ([`fold_predicate`]), applying no equation of the definition: the `\ceil` of one of `siblings`
/// counts as holding, so a caller passes only terms whose definedness it establishes otherwise.
#[cfg(any(feature = "z3", test))]
pub(crate) fn hooks_establish(
    definition: &BackendDefinition,
    predicates: &[Predicate],
    siblings: &[Term],
) -> Stoppable<bool> {
    for predicate in predicates {
        if fold_predicate(definition, predicate, siblings)? != Some(true) {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The truth of `predicate`, an instantiated condition, when [`fold_hooks`] of its terms decides
/// it; `None` otherwise. Only Boolean literals, and domain values of the sorts the definition
/// gives the Bool, Int and String domains by their hooks, under the builtin's name or another
/// (which have one text per value, the canonical text the load and the hooks write;
/// [`BackendDefinition::has_domain`]), are compared, two of one sort. A term as a predicate is
/// its equality with the Boolean `true` of the builtin's name
/// ([`BackendDefinition::reads_as`]), and is decided only there. The `\ceil` of a `ceil_free`
/// term holds, and so does that of one of `siblings`, the arguments of the atom's subject, whose
/// definedness the atom's sibling atoms state ([`deferred_obligations`] states every argument's).
fn fold_predicate(
    definition: &BackendDefinition,
    predicate: &Predicate,
    siblings: &[Term],
) -> Stoppable<Option<bool>> {
    let fold = |term: &Term| -> Stoppable<Option<Term>> {
        Ok(match fold_hooks(definition, term)? {
            Folded::Term(folded) => Some(folded),
            Folded::Bottom(_) => None,
        })
    };
    let comparable = |term: &Term| match term.kind() {
        TermKind::DomainValue { sort, .. } => {
            definition.has_domain(sort, DomainKind::Bool)
                || definition.has_domain(sort, DomainKind::Int)
                || definition.has_domain(sort, DomainKind::String)
        }
        _ => false,
    };
    Ok(match predicate {
        Predicate::True => Some(true),
        Predicate::False => Some(false),
        Predicate::Term(term) => fold(term)?
            .as_ref()
            .filter(|term| definition.reads_as(&term.sort(), DomainKind::Bool))
            .and_then(|term| bool_literal(definition, term)),
        Predicate::Equals(left, right) => match (fold(left)?, fold(right)?) {
            (Some(left), Some(right)) if comparable(&left) && comparable(&right) => {
                (left.sort() == right.sort()).then_some(left == right)
            }
            _ => None,
        },
        Predicate::Not(inner) => fold_predicate(definition, inner, siblings)?.map(|value| !value),
        Predicate::And(conjuncts) => {
            let mut all = Some(true);
            for conjunct in conjuncts.iter() {
                match fold_predicate(definition, conjunct, siblings)? {
                    Some(false) => return Ok(Some(false)),
                    Some(true) => {}
                    None => all = None,
                }
            }
            all
        }
        Predicate::Ceil(term) | Predicate::Defined(term)
            if term.ceil_free() || siblings.contains(term) =>
        {
            Some(true)
        }
        _ => None,
    })
}

/// What [`decide_defined`] made of an atom `Defined(t)`.
pub(crate) enum DeferredDecision {
    /// `t` is defined.
    Established,
    /// `t` is undefined.
    Refuted,
    /// `t` folded to another term: these atoms state its definedness instead.
    Replaced(Vec<Predicate>),
    /// `t` is the instance of the one equation step [`single_step`] selects for it, and these
    /// atoms, never empty, state the instance's definedness. They may hold an application the
    /// definition's equations reach again, so the predicate simplifier decides them within a
    /// step budget, and keeps `Defined(t)` open when it is spent.
    Stepped(Vec<Predicate>),
    /// Undecided: the atom stays.
    Open,
}

/// Decide `Defined(t)` by bounded steps, which take at most one equation instance per application
/// and never evaluate its result here, in order:
/// - D1, fold `t` by pure builtin hooks on ground constructor-like arguments, a ground function
///   application on literal arguments also taking the value of its one equation step when hooks
///   fold that step's right-hand side to a literal ([`fold_with_values`]): an undefined hook
///   refutes the atom, and a changed term replaces it by the [`deferred_obligations`] of the
///   result; a hook application the evaluator shows defined without this evaluation taking its
///   value establishes the atom ([`defined_without_value`]);
/// - D3, a map or set without a rest whose keys or elements fold to domain values: pairwise
///   distinct ones establish its own condition, a repeated one refutes it (the atoms of its
///   values and elements are its siblings);
/// - D2, an unconditional ceil equation of `t`'s root, used when hooks decide every conjunct of
///   its instantiated condition, or, when `t`'s arguments and what is left of the condition are
///   hook arithmetic over variables and literals, stated in the atom's place (D2');
/// - D4, one function equation step selected by matching alone ([`single_step`]), whose
///   instance's atoms the predicate simplifier decides in the atom's place, within its step
///   budget ([`DeferredDecision::Stepped`]).
///
/// Known facts (D6) and the solver (D7) are read by the predicate simplifier and the solver
/// around this decision.
pub(crate) fn decide_defined(
    definition: &BackendDefinition,
    term: &Term,
) -> Stoppable<Result<DeferredDecision, DeferredOutcome>> {
    if term.ceil_free() {
        return Ok(Ok(DeferredDecision::Established));
    }
    // An atom whose subject holds an impure application is never kept: it is the outcome.
    if let Some(outcome) = impure_outcome(definition, term) {
        return Ok(Err(outcome));
    }
    match fold_with_values(definition, term)? {
        Folded::Bottom(_) => return Ok(Ok(DeferredDecision::Refuted)),
        Folded::Term(folded) if !folded.ptr_eq(term) && folded != *term => {
            return Ok(deferred_obligations(definition, &folded).map(DeferredDecision::Replaced));
        }
        Folded::Term(_) => {}
    }
    if defined_without_value(definition, term)? {
        return Ok(Ok(DeferredDecision::Established));
    }
    if let Some(decision) = literal_collection(definition, term)? {
        return Ok(Ok(decision));
    }
    if let Some(decision) = ceil_equation(definition, term)? {
        return Ok(Ok(decision));
    }
    if let Some(decision) = single_step(definition, term)? {
        return Ok(Ok(decision));
    }
    Ok(Ok(DeferredDecision::Open))
}

/// D3: the key condition of a map or set without a rest whose keys or elements fold to domain
/// values.
fn literal_collection(
    definition: &BackendDefinition,
    term: &Term,
) -> Stoppable<Option<DeferredDecision>> {
    let keys: Vec<&Term> = match term.kind() {
        TermKind::Map {
            entries,
            rest: None,
            ..
        } => entries.iter().map(|(key, _)| key).collect(),
        TermKind::Set {
            elements,
            rest: None,
            ..
        } => {
            let elements: Vec<&Term> = elements.iter().collect();
            let mut folded = Vec::with_capacity(elements.len());
            for element in &elements {
                match fold_hooks(definition, element)? {
                    Folded::Term(element) => folded.push(element),
                    // An undefined element is stated by the element's own atom.
                    Folded::Bottom(_) => return Ok(None),
                }
            }
            if !folded
                .iter()
                .all(|element| matches!(element.kind(), TermKind::DomainValue { .. }))
            {
                return Ok(set_items_decision(definition, &folded));
            }
            elements
        }
        _ => return Ok(None),
    };
    let mut folded = Vec::with_capacity(keys.len());
    for key in keys {
        match fold_hooks(definition, key)? {
            Folded::Term(key) if matches!(key.kind(), TermKind::DomainValue { .. }) => {
                if folded.contains(&key) {
                    // A repeated hookless literal makes the collection `\bottom` only where it
                    // denotes at most one element (kk:t440-hookless-token-dv, sentence (b)).
                    if key.holds_hookless_literal() && crate::hookless::decides().is_none() {
                        return Ok(None);
                    }
                    return Ok(Some(DeferredDecision::Refuted));
                }
                folded.push(key);
            }
            // An undefined key is stated by the key's own atom, and a key that is not a literal
            // leaves the condition undecided.
            Folded::Term(_) | Folded::Bottom(_) => return Ok(None),
        }
    }
    // Pairwise different literals are pairwise apart, except a pair whose separation rests on a
    // reading (`head::ReadingPair`: hookless literals, apart only under
    // kk:t440-hookless-token-dv's sentence (a), and the two zero tokens of a Float format, apart
    // only under `written-sign`), which is apart only where the work takes it.
    let reading_keys: Vec<&Term> = folded
        .iter()
        .filter(|key| key.holds_reading_pair_value())
        .collect();
    if reading_keys.iter().enumerate().any(|(index, left)| {
        reading_keys[index + 1..].iter().any(|right| {
            crate::term::head::ReadingPair::of_domain_values(left, right)
                .is_some_and(|pair| pair.separates().is_none())
        })
    }) {
        return Ok(None);
    }
    Ok(Some(DeferredDecision::Established))
}

/// D3 at a set without a rest whose elements, folded by hooks, are not all domain values: its
/// own condition, that no two elements share an element (set concatenation is defined exactly
/// where its operands are disjoint), decided pair by pair (ruling a8).
///
/// - Two elements that are one ground term each denoting at most one element share it, so
///   the set is `\bottom` ([`at_most_one_element`]: a hooked domain value needs no reading, a
///   hookless literal reads kk:t440-hookless-token-dv's sentence (b), a constructor no
///   sentence gives one value reads kk:t400-ctor-functional's `one-value`, and a `function{}()`
///   application needs none of its own, kk:t244's bound giving it at most one value at each
///   element of its arguments).
/// - Otherwise the condition holds where every pair is apart (`definedness::elements_apart`,
///   which reads sentence (a) of kk:t440 where a pair is apart only at two hookless literals).
///   Where a pair's route rests on a free constructor's clash or decomposition that only
///   `constructor{}()` states, no written sentence (`head::ConstructorGround::AttributeOnly`),
///   it reads kk:t396-ctor-attribute-alone's `constructors-unless-equated`
///   (`open_point::rests_on_constructors_unless_equated`); a route through written
///   no-confusion sentences, through `kseq` and `dotk`, or by sorts, injections, domain values
///   or a reading pair reads nothing of kk:t396. The search reports the first route it finds,
///   so a pair it separates through the attribute where another route exists still asks. Two
///   certified normal forms apart only by failing to match carry the failures' ground
///   (`definedness::match_failure_ground`): a bound on the matcher's path by the
///   decompositions of the two terms' free constructors, and the leaf's clash; only a failure
///   in a collection's contents, whose element comparisons it does not report, asks wherever a
///   free constructor's application is in the pair: over-asking, never a decision without the
///   reading.
/// - Elsewhere it stays open.
///
/// Every point is asked only once the decision is settled (`builtin::asked_once_settled`): a
/// pair left undecided after others took a reading records nothing and stops no strict run,
/// and where the scope does not take them all the work runs again in it, so a strict run stops
/// at the first, and work that must hold in every reading withholds and leaves the atom open.
fn set_items_decision(
    definition: &BackendDefinition,
    elements: &[Term],
) -> Option<DeferredDecision> {
    // An open answer that rests on the default of kk:t396 (`no-confusion` would establish the
    // set) is settled too: its reading is asked (ruling a8 2026-12-01).
    crate::builtin::asked_once_settled(
        |(decision, default_silent): &(Option<DeferredDecision>, bool)| {
            decision.is_some() || *default_silent
        },
        || set_items_decision_in_scope(definition, elements),
    )
    .0
}

/// [`set_items_decision`]'s work, asking each point as it meets it, and whether an open answer
/// rests on a pair the default `constructors-unless-equated` states nothing of, every pair being
/// apart otherwise (`head::ConstructorGround::DefaultStatesNothing`).
fn set_items_decision_in_scope(
    definition: &BackendDefinition,
    elements: &[Term],
) -> (Option<DeferredDecision>, bool) {
    for (index, left) in elements.iter().enumerate() {
        if elements[index + 1..].contains(left) {
            return (
                at_most_one_element(left).then_some(DeferredDecision::Refuted),
                false,
            );
        }
    }
    use crate::term::head::ConstructorGround;
    // The weakest ground of every pair's route, asked once all are apart
    // (`ConstructorGround::separates`): a pair on the attribute alone asks the default, and one
    // the default states nothing of leaves the set open after the same ask.
    let mut weakest = None;
    for (index, left) in elements.iter().enumerate() {
        for right in &elements[index + 1..] {
            let Some(apart) = crate::definedness::elements_apart(definition, left, right) else {
                return (None, false);
            };
            weakest = ConstructorGround::weakest(weakest, apart.constructor_ground());
        }
    }
    (
        ConstructorGround::separates(weakest).then_some(DeferredDecision::Established),
        weakest == Some(ConstructorGround::DefaultStatesNothing),
    )
}

/// The definedness of a ground map or set without a rest, decided by its own row; `None` where
/// it stays open (a variable anywhere in it, a rest, a pair of keys not shown apart).
///
/// A map without a rest is the concatenation of its one-entry maps, and `MAP.element` has a
/// value at every key and value, so it is defined exactly where its keys are pairwise distinct
/// and its keys and values are defined (kk:t36-map-concat [ruling.kore] (3), the row
/// `DisjointMapKeys` of `builtin::HOST_HOOK_DOMAINS`); a set likewise where its elements are
/// pairwise distinct and defined (kk:t35-set-concat-overlap, the row `DisjointSetOperands`),
/// at the library's sorts. At a cell Map or Set collection's sort kk:t405-hook-attribute
/// [ruling] A and [ruling.kore] (5) state the same at the collection's own sorts, the element
/// one element and the concatenation of collections with no instance or key in common their
/// union, with no reading; a shared Map key has no value there, and a repeated Set instance is
/// no value only under the reading `hook-carries` (kk:t207-hook-result-sort (5);
/// `SetSortKind::repeat_open_point`). At another Map or Set sort K's text states neither the
/// element (where no F1 sentence is written) nor the concatenation (t207 (7)): the decision
/// rests on the reading `hook-carries` (`term::element_open_point`), asked as the walk asks it
/// (`definedness::repeat_reading_stated`), and work that does not take it leaves the decision
/// open. The keys' and values' own definedness is not
/// this decision's: the caller states them as their own atoms. Only the distinctness is decided
/// here, by [`set_items_decision`] over the keys (elements): a repeated key that denotes at most
/// one element refutes, pairwise apart keys establish, each pair through the apartness that
/// reads the points it rests on (kk:t440-hookless-token-dv's sentence (a) for two hookless
/// literals, kk:t396-ctor-attribute-alone for a constructor's clash or decomposition that only
/// `constructor{}()` states), asked once the decision is settled. A ground collection's keys
/// have no instance but themselves, so the decision holds of the term as it stands; a
/// collection with a variable keeps its atom.
pub(crate) fn ground_collection_defined(
    definition: &BackendDefinition,
    term: &Term,
) -> Option<bool> {
    if !term.attributes().variables.is_empty() {
        return None;
    }
    let (keys, repeat_point): (Vec<Term>, _) = match term.kind() {
        TermKind::Map {
            entries,
            rest: None,
            ..
        } => (entries.iter().map(|(key, _)| key.clone()).collect(), None),
        TermKind::Set {
            definition: set,
            elements,
            rest: None,
        } => (
            elements.iter().cloned().collect(),
            set.set_kind.repeat_open_point(),
        ),
        _ => return None,
    };
    if let Some(point) = crate::term::element_open_point(term.kind())
        && !crate::definedness::repeat_reading_stated(point)
    {
        return None;
    }
    match set_items_decision(definition, &keys)? {
        DeferredDecision::Established => Some(true),
        // A repeated element at a set sort other than the library's is no value only under the
        // reading `hook-carries` of the point (`SetSortKind::repeat_open_point`), asked as the
        // walk asks it there; work that does not take it leaves the decision open.
        DeferredDecision::Refuted => match repeat_point {
            Some(point) if !crate::definedness::repeat_reading_stated(point) => None,
            _ => Some(false),
        },
        DeferredDecision::Replaced(_) | DeferredDecision::Stepped(_) | DeferredDecision::Open => {
            None
        }
    }
}

/// Whether `term` is ground and denotes at most one element, asking the readings that state it
/// where it rests on them: a domain value of a hooked sort needs none; a hookless literal reads
/// kk:t440-hookless-token-dv's sentence (b) (`hookless::decides`); a sort injection of such a
/// term is one; an application at such arguments is one where the symbol's attributes give it
/// at most one value (`SymbolAttributes::has_one_value`, which reads kk:t400-ctor-functional's
/// `one-value` at a constructor no sentence gives one value, and kk:t397's `functional-axiom`
/// where the attribute alone states it). A `function{}()` symbol needs no reading of its own:
/// its at most one value at each element of its arguments is the attribute's convention, the
/// bound of kk:t244-eq-many-valued-no-functional (ruling a8), so as for a hooked domain value
/// only its arguments may ask one. A partial function changes nothing: an application that
/// denotes no element empties its `SetItem`, and the set is `\bottom` as where it denotes one.
/// A variable, a collection and a conjunction are left out. `false` where any part is not so:
/// the caller leaves its decision open.
fn at_most_one_element(term: &Term) -> bool {
    match term.kind() {
        TermKind::DomainValue { .. } => {
            !term.holds_hookless_literal() || crate::hookless::decides().is_some()
        }
        TermKind::Injection { term, .. } => at_most_one_element(term),
        TermKind::Application {
            symbol,
            sort_arguments,
            arguments,
        } => {
            let ok = arguments.iter().all(at_most_one_element)
                && symbol
                    .attributes
                    .has_one_value_at(crate::term::OneValue::AtMost, sort_arguments);
            if ok {
                symbol.note_definedness_trusted();
            }
            ok
        }
        TermKind::Variable(_)
        | TermKind::And(..)
        | TermKind::Map { .. }
        | TermKind::List { .. }
        | TermKind::Set { .. } => false,
    }
}

/// D2: the first unconditional ceil equation of `term`'s root whose instantiated condition
/// [`fold_predicate`] decides.
fn ceil_equation(
    definition: &BackendDefinition,
    term: &Term,
) -> Stoppable<Option<DeferredDecision>> {
    let arguments = match term.kind() {
        TermKind::Application { arguments, .. } => arguments.as_slice(),
        _ => &[],
    };
    let groups = applicable_groups(definition.ceil_theory(), &term_index(term));
    // A decision ends the selection: the unconditional ceil equations after the one that
    // decided are offered (`crate::coverage::Selection`).
    let selection = crate::coverage::Selection::new(
        crate::coverage::by_priority(&groups),
        unconditional_ceil,
        crate::simplify::scan::equation_probe(definition, term),
    );
    for (_, rules) in selection.groups() {
        for rule in rules {
            // A withheld ceil claim (`definedness::ceil_claim_gate`: a claim at an unhooked head,
            // or at a hooked head no row decides) is no sentence of the theory: it decides
            // nothing. It is set aside before anything of it is read, so a literal it holds takes
            // no reading (kk:t217-simp-ens). A validated claim decides as an axiom does, where
            // the scope takes what its induction rests on (`CeilClaimGate::withheld_in_scope`).
            if crate::definedness::ceil_claim_gate(definition, rule).withheld_in_scope() {
                continue;
            }
            // A ceil equation holding an out-of-range machine-integer literal is used with the
            // reading `residue` in a default-mode run, which records it, and not used otherwise
            // (`crate::literal`): the definedness stays a condition of the state, which states
            // it under every reading. Each ceil equation is an axiom of its own.
            if crate::literal::withheld(&rule.computed_attributes.open_literals) {
                continue;
            }
            // k-rust's own ceil equation of a power states an open point's reading, read only
            // where the scope takes it (`builtin::ceil_equation_may_state`).
            if !crate::builtin::ceil_equation_may_state(definition, rule, term) {
                continue;
            }
            if let Some(decision) = ceil_equation_decision(definition, term, arguments, rule)? {
                return Ok(Some(decision));
            }
        }
    }
    Ok(None)
}

/// Whether D2 uses `rule`: a ceil equation with no `requires`, no unbound result variable and a
/// predicate right-hand side.
fn unconditional_ceil(rule: &RewriteRule) -> bool {
    rule.requires.is_empty()
        && rule.computed_attributes.unbound_result_variables.is_empty()
        && matches!(rule.rhs, RuleRhs::Predicates(_))
}

/// The decision of [`ceil_equation`] from `rule`, an [`unconditional_ceil`] equation: from the
/// first of its usable instances at `term` whose condition decides one.
fn ceil_equation_decision(
    definition: &BackendDefinition,
    term: &Term,
    arguments: &[Term],
    rule: &RewriteRule,
) -> Stoppable<Option<DeferredDecision>> {
    let (rule, instances) = equation_instances(definition, rule, term, &[]);
    let instances = match instances {
        EquationInstances::NotMatched(_) => return Ok(None),
        EquationInstances::Undecided | EquationInstances::LiteralCandidate(_) => {
            // The matching is undecided: the equation competed here (`crate::coverage`).
            crate::coverage::note_offered(&rule.attributes.unique_id);
            return Ok(None);
        }
        EquationInstances::Matched(instances) => instances,
    };
    // The left-hand side matched: whatever its instances give, the equation competed at this
    // operand (`crate::coverage`).
    crate::coverage::note_offered(&rule.attributes.unique_id);
    let RuleRhs::Predicates(predicates) = &rule.rhs else {
        unreachable!("renaming keeps the kind of the right-hand side");
    };
    for instance in instances {
        let Instance::Usable(substitution) = instance else {
            continue;
        };
        // The instance is what the equation states of the K text only under the readings it
        // rests on (`RuleAttributes::frontend_readings`), asked where it applies: elsewhere than
        // in a default-mode run the equation decides nothing.
        if rule.attributes.readings_withheld() {
            return Ok(None);
        }
        // The instance's condition is decided below (`crate::coverage`); an outcome from
        // it uses the equation.
        // A ceil claim at a hooked symbol, in a definedness decision's walk, is used only at an
        // instance binding each set variable to at most one element
        // (`definedness::check_ceil_claim_instance`), recorded where it decides.
        let claim = crate::definedness::check_ceil_claim_instance(&rule, &substitution);
        if matches!(claim, crate::definedness::ClaimInstanceCheck::NotAdmitted) {
            return Ok(None);
        }
        let rule_id = rule.attributes.unique_id.as_str();
        crate::coverage::note_matched(rule_id);
        let mut conjuncts = Vec::new();
        for predicate in predicates {
            flatten_conjuncts(
                substitute_predicate(predicate, &substitution),
                &mut conjuncts,
            );
        }
        let mut residual = Vec::new();
        for conjunct in conjuncts {
            match fold_predicate(definition, &conjunct, arguments)? {
                Some(false) => {
                    claim.note();
                    crate::coverage::note_applied(rule_id);
                    return Ok(Some(DeferredDecision::Refuted));
                }
                Some(true) => {}
                None => residual.push(conjunct),
            }
        }
        if residual.is_empty() {
            claim.note();
            crate::coverage::note_applied(rule_id);
            return Ok(Some(DeferredDecision::Established));
        }
        // D2': over hook arithmetic the instance of the ceil axiom is stated instead of
        // the opaque atom (`W1 =/=Int 0` for `W0 /Int W1`). It is an equivalence, and its
        // terms hold no part of the operand but variables and literals, so no definition
        // equation can reach the operand through it.
        if arguments
            .iter()
            .all(|argument| hook_arithmetic(definition, argument))
            && residual.iter().all(|predicate| {
                let mut arithmetic = true;
                predicate.visit_terms(&mut |term| {
                    arithmetic &= hook_arithmetic(definition, term);
                });
                arithmetic
            })
        {
            claim.note();
            crate::coverage::note_applied(rule_id);
            return Ok(Some(DeferredDecision::Replaced(residual)));
        }
    }
    Ok(None)
}

/// The conjuncts of `predicate`, nested conjunctions flattened, `\top` left out.
fn flatten_conjuncts(predicate: Predicate, into: &mut Vec<Predicate>) {
    match predicate {
        Predicate::And(conjuncts) => {
            for conjunct in conjuncts.iter().cloned() {
                flatten_conjuncts(conjunct, into);
            }
        }
        Predicate::True => {}
        predicate => into.push(predicate),
    }
}

/// Whether `term` is built from element variables, domain values and applications of pure
/// `total` builtin hooks only: deciding a predicate over it applies no equation of the
/// definition to anything but hooks, and evaluates no function and performs no effect.
fn hook_arithmetic(definition: &BackendDefinition, term: &Term) -> bool {
    let mut pending = vec![term];
    while let Some(term) = pending.pop() {
        match term.kind() {
            TermKind::DomainValue { .. } => {}
            TermKind::Variable(variable) if variable.kind == VariableKind::Element => {}
            TermKind::Injection { term, .. } => pending.push(term),
            // The one value is read last, at the application's instance: where the symbol is no
            // pure hooked function the answer does not depend on it (kk:t400's rule).
            TermKind::Application {
                symbol,
                sort_arguments,
                arguments,
            } if symbol.attributes.is_computed()
                && symbol
                    .attributes
                    .hook
                    .as_deref()
                    .is_some_and(|hook| !hook.starts_with("IO."))
                && !definition.is_impure(&symbol.name)
                && symbol
                    .attributes
                    .has_one_value_at(crate::term::OneValue::Exactly, sort_arguments) =>
            {
                symbol.note_definedness_trusted();
                pending.extend(arguments);
            }
            _ => return false,
        }
    }
    true
}

fn substitute_predicate(predicate: &Predicate, substitution: &Substitution) -> Predicate {
    #[expect(
        clippy::disallowed_methods,
        reason = "an instantiated ceil-equation or equation condition that is only folded by hooks; the definedness of the bindings is stated by the sibling atoms of the subject's arguments"
    )]
    let mut instantiated =
        crate::rewrite::substitute_predicates(std::slice::from_ref(predicate), substitution);
    instantiated.pop().expect("one predicate in, one out")
}

/// Whether `term`, below its root, has a function symbol (the hooked collection constructors
/// included, as a map, set or list pattern).
fn function_below_root(term: &Term) -> bool {
    let has_function = |term: &Term| {
        let mut pending = vec![term];
        while let Some(term) = pending.pop() {
            match term.kind() {
                TermKind::Application { symbol, .. } if symbol.attributes.is_computed() => {
                    return true;
                }
                TermKind::Map { .. } | TermKind::Set { .. } | TermKind::List { .. } => return true,
                _ => pending.extend(children(term)),
            }
        }
        false
    };
    children(term).into_iter().any(has_function)
}

/// D4: decide `Defined(term)` by one function equation step whose selection is decided by
/// matching alone, without evaluating its right-hand side.
///
/// The step is an instance of an equation `term = r`, an axiom: an instantiated right-hand side
/// `\bottom` refutes the atom, one whose [`deferred_obligations`] are empty establishes it (the
/// definedness of the arguments the instance binds is stated by the atom's siblings), and
/// otherwise those obligations state the atom's definedness ([`DeferredDecision::Stepped`]):
/// `term` and the instance are one element wherever either is defined, since the equation is the
/// only one that applies to `term` and its `requires` holds. An instance whose obligations state
/// `Defined(term)` again decides nothing. The selection is stricter than the evaluator's:
/// - function-theory equations only; simplification lemmas are neither competitors nor
///   selected;
/// - every higher-priority group is refuted by a failed match of every equation in it, and the
///   selected group has one equation with one usable instance, every other equation of it
///   failing to match;
/// - when a left-hand side it consults has a function symbol below its root, every argument of
///   `term` must be instance-normal, since a failed match against an unevaluated argument is a
///   refutation only of that argument's syntax;
/// - an `owise` equation's premise that states that no executable sibling applies is discharged
///   by that refutation and is not among its `requires` (`owise_premise`); the whole `requires`
///   of every equation must fold to `true` by hooks;
/// - no `ensures`, and no right-hand-side variable the left-hand side does not bind.
///
/// Otherwise it decides nothing. It is one selection scan, so it terminates.
fn single_step(definition: &BackendDefinition, term: &Term) -> Stoppable<Option<DeferredDecision>> {
    let Some((rule, substitution)) = select_single_step(definition, term)? else {
        return Ok(None);
    };
    let decision = match &rule.rhs {
        RuleRhs::Bottom => Some(DeferredDecision::Refuted),
        RuleRhs::Term(rhs) => {
            let instantiated = substitute(rhs, &substitution);
            match deferred_obligations(definition, &instantiated) {
                Ok(atoms) if atoms.is_empty() => Some(DeferredDecision::Established),
                Ok(atoms) if atoms.contains(&Predicate::Defined(term.clone())) => None,
                Ok(atoms) => Some(DeferredDecision::Stepped(atoms)),
                // The instance's definedness depends on an impure application: the step decides
                // nothing, and the atom stays open as it would without it.
                Err(_) => None,
            }
        }
        _ => None,
    };
    // A decision comes from the step's instance: the equation is used, and its instance fired
    // (`coverage::note_fired`).
    if decision.is_some() {
        crate::coverage::note_applied(&rule.attributes.unique_id);
        crate::coverage::note_fired(definition, &rule, &substitution);
    }
    Ok(decision)
}

/// The equation instance [`single_step`] selects for `term`, with its `requires` folded to
/// `true` by hooks; `None` when the selection does not decide one.
fn select_single_step(
    definition: &BackendDefinition,
    term: &Term,
) -> Stoppable<Option<(RewriteRule, Substitution)>> {
    let TermKind::Application {
        symbol, arguments, ..
    } = term.kind()
    else {
        return Ok(None);
    };
    // A function with an equation marked owise beside another number, or with one whose number
    // priority-not-a-numeral's as-integer read: which of its equations states the value may rest
    // on that parameter (`rule_order`), which this selection, taking no reading, does not answer,
    // so it decides nothing.
    if !symbol.attributes.is_computed() || definition.has_equation_order_point(&symbol.name) {
        return Ok(None);
    }
    let groups = applicable_groups(definition.function_theory(), &term_index(term));
    let mut arguments_normal = None;
    // The selection stops in some group before trying the rest of it (and every later group):
    // those equations are offered (`crate::coverage::Selection`); the held candidate, whose
    // left-hand side matched, is offered where it matched.
    let selection = crate::coverage::Selection::new(
        crate::coverage::by_priority(&groups),
        crate::coverage::every,
        crate::simplify::scan::equation_probe(definition, term),
    );
    let mut selected = None;
    for (_, rules) in selection.groups() {
        let mut candidate: Option<(RewriteRule, Substitution)> = None;
        for rule in rules {
            if function_below_root(&rule.lhs)
                && !*arguments_normal.get_or_insert_with(|| {
                    arguments
                        .iter()
                        .all(|argument| definition.instance_normal(argument).is_some())
                })
            {
                // The selection gives up before trying this equation.
                crate::coverage::note_tie_matched(&rule.attributes.unique_id);
                if let Some((prev, _)) = &candidate {
                    crate::coverage::note_tie_matched(&prev.attributes.unique_id);
                }
                selection.give_back();
                return Ok(None);
            }
            // A function equation holding an out-of-range machine-integer literal: taken with the
            // reading `residue` in a default-mode run, which records it; otherwise this single
            // step of a deferred atom gives up, as for an undecided matching, and the atom stays a
            // condition every reading states (`crate::literal`).
            let facts_before = crate::path_facts::marker();
            let answered_before = crate::open_point::answered();
            if crate::literal::withheld(&rule.computed_attributes.open_literals) {
                crate::coverage::note_tie_matched(&rule.attributes.unique_id);
                if let Some((prev, _)) = &candidate {
                    crate::coverage::note_tie_matched(&prev.attributes.unique_id);
                }
                return Ok(None);
            }
            let (renamed, instances) = equation_instances(definition, rule, term, &[]);
            match instances {
                EquationInstances::NotMatched(_) => {
                    if crate::path_facts::noted_since(facts_before)
                        || crate::open_point::answered() != answered_before
                    {
                        crate::coverage::note_tie_matched(&rule.attributes.unique_id);
                    }
                }
                EquationInstances::Undecided | EquationInstances::LiteralCandidate(_) => {
                    // An undecided matching counts as a match of its left-hand side.
                    crate::coverage::note_offered(&rule.attributes.unique_id);
                    crate::coverage::note_tie_matched(&rule.attributes.unique_id);
                    if let Some((prev, _)) = &candidate {
                        crate::coverage::note_tie_matched(&prev.attributes.unique_id);
                    }
                    return Ok(None);
                }
                EquationInstances::Matched(mut instances) => {
                    crate::coverage::note_offered(&rule.attributes.unique_id);
                    if candidate.is_some() || instances.len() != 1 {
                        crate::coverage::note_tie_matched(&rule.attributes.unique_id);
                        if let Some((prev, _)) = &candidate {
                            crate::coverage::note_tie_matched(&prev.attributes.unique_id);
                        }
                        return Ok(None);
                    }
                    let Some(Instance::Usable(substitution)) = instances.pop() else {
                        crate::coverage::note_tie_matched(&rule.attributes.unique_id);
                        return Ok(None);
                    };
                    candidate = Some((renamed.into_owned(), substitution));
                }
            }
        }
        if candidate.is_some() {
            selected = candidate;
            break;
        }
    }
    // The groups after the selected equation's are never tried; they are offered here, before
    // the selected instance's check.
    drop(selection);
    let Some((rule, substitution)) = selected else {
        return Ok(None);
    };
    // An `owise` equation where a non-executable sibling its premise does not exclude may match:
    // whether it states its value here rests on equation-nonexecutable-beside-owise
    // (kk:t214-eq-nonexec-owise), so the selection decides nothing.
    if let Some(siblings) = rule.computed_attributes.nonexecutable_siblings.as_ref()
        && siblings.may_match(definition, term)
    {
        crate::coverage::note_tie_matched(&rule.attributes.unique_id);
        for sibling in &siblings.rules {
            crate::coverage::note_tie_matched(&sibling.attributes.unique_id);
        }
        return Ok(None);
    }
    // The instance applies, and gives what the equation states of the K text only under the
    // readings it rests on (`RuleAttributes::frontend_readings`): taken and recorded in a
    // default-mode run; elsewhere the step gives up and the atom stays a condition.
    Ok(
        (selected_instance_applies(definition, &rule, &substitution, arguments)?
            && !rule.attributes.readings_withheld())
        .then_some((rule, substitution)),
    )
}

/// Whether the selected instance of [`single_step`] applies: no `ensures`, no unbound result
/// variable, and a `requires` folded to `true` by hooks. An `owise` equation's premise the load
/// discharged by the function's order holds here: the selection reaches its group only after
/// every earlier group's left-hand sides failed to match.
fn selected_instance_applies(
    definition: &BackendDefinition,
    rule: &RewriteRule,
    substitution: &Substitution,
    arguments: &[Term],
) -> Stoppable<bool> {
    // The selected instance matched, and its condition is decided here (`crate::coverage`).
    crate::coverage::note_matched(&rule.attributes.unique_id);
    if !rule.ensures.is_empty() || !rule.computed_attributes.unbound_result_variables.is_empty() {
        return Ok(false);
    }
    let guard = if crate::coverage::records_guards() {
        crate::coverage::enter_equation_condition(
            definition,
            &rule.attributes,
            rule.requires.conjuncts(),
            substitution,
            &[],
            &[],
            crate::simplify::SimplificationOptions::default(),
        )
    } else {
        None
    };
    let folded = fold_selected_requires(definition, rule, substitution, arguments);
    if guard.is_some() {
        use crate::coverage::{AttemptCause, Decided};
        crate::coverage::guard_verdict(
            guard,
            match &folded {
                Ok(Some(true)) => Decided::Held,
                Ok(Some(false)) => Decided::Refuted,
                Ok(None) => Decided::Undecided(AttemptCause::Open),
                Err(_) => Decided::Stopped,
            },
        );
    }
    Ok(folded? == Some(true))
}

/// The selected instance's `requires` folded by hooks ([`selected_instance_applies`]): `true`
/// when every conjunct folds to `true`, `false` at the first that folds to `false`, and open at
/// the first left open.
fn fold_selected_requires(
    definition: &BackendDefinition,
    rule: &RewriteRule,
    substitution: &Substitution,
    arguments: &[Term],
) -> Stoppable<Option<bool>> {
    // Every conjunct is folded, an `owise` equation's included: a premise the load discharged by
    // the function's order is not among them (`owise_premise`), and one it kept is a conjunct
    // like any other.
    for predicate in rule.requires.iter() {
        let instantiated = substitute_predicate(predicate, substitution);
        match fold_predicate(definition, &instantiated, arguments)? {
            Some(true) => {}
            other => return Ok(other),
        }
    }
    Ok(Some(true))
}

/// The constraints of a state given to an execution, with each `\ceil(t)` read as the deferred
/// atoms of `t` ([`deferred_obligations`]).
///
/// A state a run reports prints its open deferred atoms as `\ceil(t)`, and a client resumes
/// from such states. Read back as an ordinary `\ceil`, the obligation would be decided by
/// evaluating `t`, the operand the conditional never evaluated; read back as a lone atom,
/// `Defined(1 |-> f())` would lose the sibling `Defined(f())` its decision relies on. The input
/// cannot tell an ordinary `\ceil` from a deferred one, so every one over a term that holds a
/// function application is read this way, which can only leave open an obligation a continuous
/// run would have decided by evaluation; one over a term without a function application is kept,
/// since deciding it evaluates nothing. A `\ceil` whose deferred reading would hold an impure
/// application is the [`DeferredOutcome`].
pub(crate) fn resumed_constraints(
    definition: &BackendDefinition,
    constraints: Vec<Predicate>,
) -> Result<Vec<Predicate>, DeferredOutcome> {
    let mut read = Vec::with_capacity(constraints.len());
    for constraint in constraints {
        match resumed_predicate(definition, constraint)? {
            Predicate::And(conjuncts) => {
                for conjunct in conjuncts.iter().cloned() {
                    if !read.contains(&conjunct) {
                        read.push(conjunct);
                    }
                }
            }
            Predicate::True => {}
            predicate if !read.contains(&predicate) => read.push(predicate),
            _ => {}
        }
    }
    Ok(read)
}

/// Whether `term` holds an application of a function symbol.
pub(crate) fn has_function_application(term: &Term) -> bool {
    let mut pending = vec![term];
    while let Some(term) = pending.pop() {
        if let TermKind::Application { symbol, .. } = term.kind()
            && symbol.attributes.is_computed()
        {
            return true;
        }
        pending.extend(children(term));
    }
    false
}

fn resumed_predicate(
    definition: &BackendDefinition,
    predicate: Predicate,
) -> Result<Predicate, DeferredOutcome> {
    let recurse = |inner: Arc<Predicate>| {
        resumed_predicate(definition, Arc::unwrap_or_clone(inner)).map(Arc::new)
    };
    Ok(match predicate {
        // A subject without a function application has nothing to evaluate: its ordinary
        // `\ceil` is decided by its collections' key conditions over constructors and values
        // alone, and keeps what it states about them (the absence of a key from a rest).
        Predicate::Ceil(term) if !has_function_application(&term) => Predicate::Ceil(term),
        Predicate::Ceil(term) => {
            let mut atoms = deferred_obligations(definition, &term)?;
            match atoms.len() {
                0 => Predicate::True,
                1 => atoms.pop().expect("one atom"),
                _ => Predicate::And(atoms.into()),
            }
        }
        Predicate::Not(inner) => Predicate::Not(recurse(inner)?),
        Predicate::And(inner) => Predicate::And(
            inner
                .iter()
                .cloned()
                .map(|inner| resumed_predicate(definition, inner))
                .collect::<Result<_, _>>()?,
        ),
        Predicate::Or(inner) => Predicate::Or(
            inner
                .iter()
                .cloned()
                .map(|inner| resumed_predicate(definition, inner))
                .collect::<Result<_, _>>()?,
        ),
        Predicate::Implies(left, right) => Predicate::Implies(recurse(left)?, recurse(right)?),
        Predicate::Iff(left, right) => Predicate::Iff(recurse(left)?, recurse(right)?),
        Predicate::Exists(variable, inner) => Predicate::Exists(variable, recurse(inner)?),
        Predicate::Forall(variable, inner) => Predicate::Forall(variable, recurse(inner)?),
        predicate @ (Predicate::True
        | Predicate::False
        | Predicate::Term(_)
        | Predicate::Equals(..)
        | Predicate::Defined(_)
        | Predicate::Floor(_)
        | Predicate::In(..)
        | Predicate::Absent(_)) => predicate,
    })
}

/// What the result of a short-circuit hook states about the operands it evaluated: the deciding
/// operand and, when its value is a literal, the selected one (the positions other than the
/// deferred ones).
///
/// The result is taken under the conditions of the deciding operand's simplification, which
/// state that operand defined and equal to its value, and is the selected operand's value, which
/// is defined wherever the result is and equal to the selected operand there. So on the result's
/// instances each evaluated operand is defined and equal to its simplified form, and two facts
/// follow without evaluating the discarded operand:
/// - an occurrence of an evaluated operand in the discarded one denotes its value, so it is read
///   as that value (`#if X ==K none #then M[N] #else X and {M[N]}:>Pred #fi` states the
///   definedness of `{v}:>Pred` for the value `v` of `M[N]`);
/// - every subterm of an evaluated operand is defined (application is strict), so no atom is
///   stated over one (`findChar`'s equation discards an operand that holds the very call its
///   condition evaluates).
///
/// An operand that holds an impure application is no such fact: two occurrences of a console
/// read are two reads. Operands are compared after the folding by builtin hooks on literals that
/// the discarded operand had.
pub(crate) struct EvaluatedOperands {
    /// Each evaluated operand as it was, folded, and its value.
    values: Vec<(Term, Term)>,
    /// The subterms of the evaluated operands as they were, folded.
    subterms: rustc_hash::FxHashSet<Term>,
}

impl EvaluatedOperands {
    /// The facts of `application`, a short-circuit hook's application with its operands
    /// simplified as the hook saw them, given `before`, the application before its operands were
    /// simplified, and the `deferred` positions. Nothing when `before` is not the same hook's.
    pub(crate) fn of(
        definition: &BackendDefinition,
        application: &Term,
        before: &Term,
        deferred: &[usize],
    ) -> Self {
        let mut facts = Self {
            values: Vec::new(),
            subterms: rustc_hash::FxHashSet::default(),
        };
        let (Some((kind, values)), Some((before_kind, operands))) =
            (ShortCircuit::of(application), ShortCircuit::of(before))
        else {
            return facts;
        };
        if kind != before_kind {
            return facts;
        }
        for (position, (operand, value)) in operands.iter().zip(values).enumerate() {
            if deferred.contains(&position) || impure_subterm(definition, operand).is_some() {
                continue;
            }
            let Folded::Term(folded) = fold_hooks_or_keep(definition, operand, false) else {
                continue;
            };
            if folded != *value && !folded.ceil_free() {
                facts.values.push((folded.clone(), value.clone()));
            }
            let mut pending = vec![folded];
            while let Some(term) = pending.pop() {
                if term.ceil_free() || !facts.subterms.insert(term.clone()) {
                    continue;
                }
                pending.extend(children(&term).into_iter().cloned());
            }
        }
        facts
    }

    /// The deferred atoms of `operand`, a discarded operand already folded by hooks, with the
    /// evaluated operands read as their values and the atoms over their subterms left out.
    pub(crate) fn discarded_obligations(
        &self,
        definition: &BackendDefinition,
        operand: &Term,
    ) -> Result<Vec<Predicate>, DeferredOutcome> {
        let replaced = self.replace(operand);
        let operand = if replaced.ptr_eq(operand) {
            replaced
        } else {
            match fold_hooks_or_keep(definition, &replaced, true) {
                Folded::Term(folded) => folded,
                Folded::Bottom(_) => return Ok(vec![Predicate::False]),
            }
        };
        let mut atoms = deferred_obligations(definition, &operand)?;
        atoms.retain(
            |atom| !matches!(atom, Predicate::Defined(subject) if self.subterms.contains(subject)),
        );
        Ok(atoms)
    }

    /// `term` with each occurrence of an evaluated operand replaced by its value, through
    /// applications, injections and conjunctions.
    fn replace(&self, term: &Term) -> Term {
        if self.values.is_empty() {
            return term.clone();
        }
        if let Some((_, value)) = self.values.iter().find(|(operand, _)| operand == term) {
            return value.clone();
        }
        match term.kind() {
            TermKind::Application {
                symbol,
                sort_arguments,
                arguments,
            } => {
                let replaced = arguments
                    .iter()
                    .map(|argument| self.replace(argument))
                    .collect::<Vec<_>>();
                if replaced
                    .iter()
                    .zip(arguments)
                    .all(|(new, old)| new.ptr_eq(old))
                {
                    term.clone()
                } else {
                    Term::application(symbol.clone(), *sort_arguments, replaced)
                }
            }
            TermKind::Injection {
                source,
                target,
                term: inner,
            } => {
                let replaced = self.replace(inner);
                if replaced.ptr_eq(inner) {
                    term.clone()
                } else {
                    Term::injection(*source, *target, replaced)
                }
            }
            TermKind::And(left, right) => {
                let (new_left, new_right) = (self.replace(left), self.replace(right));
                if new_left.ptr_eq(left) && new_right.ptr_eq(right) {
                    term.clone()
                } else {
                    Term::and(new_left, new_right)
                }
            }
            _ => term.clone(),
        }
    }
}

#[cfg(test)]
mod tests {
    use std::cell::Cell;

    use k_rust_kore::kore::parser::{parse_definition, parse_pattern};

    use super::{HOOK_VALUES_CAPACITY, HookValueScope, evaluate_pure_hook};
    use crate::{
        builtin::BuiltinResult,
        definition::BackendDefinition,
        evaluation::EvaluationMode,
        proof::{ProofOptions, ProofStatus, prove_claim},
        rewrite::{ExecutionOptions, Pattern, execute, execute_with_io_state},
        smt::NoSolver,
        stop::{CancellationToken, StopCause},
        term::{Sort, Symbol, Term, TermKind},
        transition::ExecutionIoState,
    };
    use std::sync::Arc;

    thread_local! {
        /// Test builds: the evaluator calls [`super::evaluate_pure_hook`] made on this thread.
        pub(super) static HOOK_EVALUATIONS: Cell<usize> = const { Cell::new(0) };
        /// Test builds: the nodes [`super::holds_console_effect`] visited on this thread.
        pub(super) static CONSOLE_SCAN_NODES: Cell<usize> = const { Cell::new(0) };
    }

    fn hook_evaluations() -> usize {
        HOOK_EVALUATIONS.with(Cell::get)
    }

    /// `ground_collection_defined` at a ground set holding the integer `1` twice. At the
    /// library's Set sort such a set has no value (kk:t35-set-concat-overlap): refuted in every
    /// mode, recording nothing. At a cell Set collection's sort the concatenation of collections
    /// with an instance in common is the one point K's text leaves open there
    /// (kk:t207-hook-result-sort (5); kk:t405-hook-attribute [ruling.kore] (5)'s last item), and
    /// at another `SET.Set` sort the hook is not stated at all (t207 (7)): a default-mode scope
    /// takes `hook-carries` of hook-at-declared-sort and refutes, recording it; a strict scope
    /// leaves the decision open. The set of `1` and `2` at a cell collection's sort is
    /// established in every mode with no reading: its element is stated one element (t405
    /// [ruling] A, [ruling.kore] (2), (5)), the contrast that differs only in the elements; at
    /// another `SET.Set` sort it is established only under `hook-carries` (t207 (7): no
    /// concatenation is stated there, of distinct elements either). Maps alike: a shared key is
    /// refuted and apart keys established with no reading at the library's and a cell
    /// collection's Map sort (kk:t36-map-concat; t405 [ruling] A), and only under
    /// `hook-carries` at another.
    #[test]
    fn a_ground_set_holding_an_element_twice_is_refuted_only_where_the_text_states_it() {
        use crate::open_point::{ReadingMode, ReadingScope};
        use crate::term::{CollectionSortKind, CollectionSymbols, ListDefinition, MapDefinition};
        let definition =
            BackendDefinition::internalize(&parse_definition(MAIN_ONLY).unwrap(), "MAIN").unwrap();
        let set = |kind: CollectionSortKind, values: &[&str]| {
            let shape = Arc::new(ListDefinition {
                symbols: CollectionSymbols {
                    unit: "unit".into(),
                    element: "element".into(),
                    concat: "concat".into(),
                },
                element_sort: Sort::simple("SortInt"),
                list_sort: "SortS".into(),
                set_kind: kind,
            });
            let elements = values
                .iter()
                .map(|value| Term::raw_domain_value(Sort::simple("SortInt"), *value))
                .collect();
            Term::set(shape, elements, None)
        };
        let decided = |term: &Term, mode: ReadingMode| {
            let scope = ReadingScope::enter(mode);
            let decision = super::ground_collection_defined(&definition, term);
            let readings = scope
                .readings()
                .iter()
                .map(|reading| (reading.parameter, reading.reading))
                .collect::<Vec<_>>();
            (decision, readings)
        };
        let carried = vec![("hook-at-declared-sort", "hook-carries")];
        let library = set(CollectionSortKind::Library, &["1", "1"]);
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            assert_eq!(decided(&library, mode), (Some(false), vec![]), "{mode:?}");
        }
        for kind in [
            CollectionSortKind::CellCollection,
            CollectionSortKind::Other {
                element_value_written: true,
            },
        ] {
            let repeated = set(kind, &["1", "1"]);
            assert_eq!(
                decided(&repeated, ReadingMode::Default),
                (Some(false), carried.clone()),
                "{kind:?}"
            );
            assert_eq!(
                decided(&repeated, ReadingMode::Strict),
                (None, vec![]),
                "{kind:?}"
            );
        }
        let apart = set(CollectionSortKind::CellCollection, &["1", "2"]);
        for mode in [ReadingMode::Default, ReadingMode::Strict] {
            assert_eq!(decided(&apart, mode), (Some(true), vec![]), "{mode:?}");
        }
        // At another `SET.Set` sort K's text states no concatenation of distinct elements
        // either (kk:t207-hook-result-sort (7)), the element's F1 sentence written or not: the
        // set of `1` and `2` is established only under `hook-carries`.
        let other = CollectionSortKind::Other {
            element_value_written: true,
        };
        let other_apart = set(other, &["1", "2"]);
        assert_eq!(
            decided(&other_apart, ReadingMode::Default),
            (Some(true), carried.clone())
        );
        assert_eq!(decided(&other_apart, ReadingMode::Strict), (None, vec![]));

        // Maps keyed on the integers. A shared key has no value at the library's Map
        // (kk:t36-map-concat) and at a cell Map collection's sort (kk:t405-hook-attribute
        // [ruling] A, [ruling.kore] (5)), and apart keys give a value there: no reading in
        // either mode. At another `MAP.Map` sort neither is stated (t207 (7)): both rest on
        // `hook-carries`, which a default-mode scope takes and records and a strict one leaves
        // open.
        let map = |kind: CollectionSortKind, keys: &[&str]| {
            let shape = Arc::new(MapDefinition {
                symbols: CollectionSymbols {
                    unit: "unit".into(),
                    element: "element".into(),
                    concat: "concat".into(),
                },
                key_sort: Sort::simple("SortInt"),
                value_sort: Sort::simple("SortInt"),
                map_sort: "SortM".into(),
                map_kind: kind,
            });
            let entries = keys
                .iter()
                .map(|key| {
                    (
                        Term::raw_domain_value(Sort::simple("SortInt"), *key),
                        Term::raw_domain_value(Sort::simple("SortInt"), "0"),
                    )
                })
                .collect();
            Term::map(shape, entries, None)
        };
        for kind in [
            CollectionSortKind::Library,
            CollectionSortKind::CellCollection,
        ] {
            for mode in [ReadingMode::Default, ReadingMode::Strict] {
                assert_eq!(
                    decided(&map(kind, &["1", "1"]), mode),
                    (Some(false), vec![]),
                    "{kind:?} {mode:?}"
                );
                assert_eq!(
                    decided(&map(kind, &["1", "2"]), mode),
                    (Some(true), vec![]),
                    "{kind:?} {mode:?}"
                );
            }
        }
        for (keys, value) in [(["1", "1"], false), (["1", "2"], true)] {
            let other_map = map(other, &keys);
            assert_eq!(
                decided(&other_map, ReadingMode::Default),
                (Some(value), carried.clone()),
                "{keys:?}"
            );
            assert_eq!(
                decided(&other_map, ReadingMode::Strict),
                (None, vec![]),
                "{keys:?}"
            );
        }
    }

    const MAIN_ONLY: &str = r#"[]
        module MAIN
            hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
        endmodule []"#;

    /// `loop(I, M, _) => loop(I -Int 1, M, #if true #then I #else choice(M) #fi)` while `I > 0`,
    /// and `loop(0, _, _) => done()`; the claim runs it six steps from a one-binding map, so
    /// every step discards the same `choice(M)`, whose value is that binding's key. (Moved: the
    /// map had two bindings, whose `choice` is now the open point collection-member-order
    /// (kk:t451-collection-member-order), which every evaluation answers again, so the hook
    /// memo the claim's test counts no longer keeps it.) The map is at keys and values `Int`.
    fn definition() -> BackendDefinition {
        loop_definition(false)
    }

    /// [`definition`]'s loop at the map's keys and values: `Int` (`library` false), or the
    /// library's `KItem` with the `Int`s injected (`library` true), whose one-binding map K's
    /// text defines reading nothing. At `Int` the map's value rests on `hook-carries`
    /// (kk:t207-hook-result-sort (7)), an open point each evaluation of `choice(M)` answers.
    fn loop_definition(library: bool) -> BackendDefinition {
        let (value, lift, prelude): (&str, fn(&str) -> String, &str) = if library {
            (
                "SortKItem{}",
                |x: &str| format!("inj{{SortInt{{}}, SortKItem{{}}}}({x})"),
                r#"sort SortKItem{} []
                symbol inj{From, To}(From) : To [sortInjection{}()]
                axiom{R} \exists{R}(Y:SortKItem{}, \equals{SortKItem{}, R}(Y:SortKItem{}, inj{SortInt{}, SortKItem{}}(X:SortInt{})))
                    [subsort{SortInt{}, SortKItem{}}()]"#,
            )
        } else {
            ("SortInt{}", |x: &str| x.to_owned(), "")
        };
        let text = r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                @PRELUDE@
                hooked-sort SortMap{}
                    [hook{}("MAP.Map"), unit{}(mapUnit{}()), element{}(mapItem{}()), concat{}(mapConcat{}())]
                hooked-symbol mapUnit{}() : SortMap{} [function{}(), total{}(), hook{}("MAP.unit")]
                hooked-symbol mapItem{}(@V@, @V@) : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.element")]
                hooked-symbol mapConcat{}(SortMap{}, SortMap{}) : SortMap{}
                    [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
                hooked-symbol choice{}(SortMap{}) : @V@ [function{}(), hook{}("MAP.choice")]
                hooked-symbol sizeMap{}(SortMap{}) : SortInt{}
                    [function{}(), total{}(), hook{}("MAP.size")]
                hooked-symbol iteP{S}(SortBool{}, S, S) : S
                    [function{}(), total{}(), hook{}("KEQUAL.ite")]
                hooked-symbol subInt{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), total{}(), hook{}("INT.sub"), smt-hook{}("-")]
                hooked-symbol gtInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.gt"), smt-hook{}(">")]
                hooked-symbol ite{}(SortBool{}, @V@, @V@) : @V@
                    [function{}(), total{}(), hook{}("KEQUAL.ite")]
                sort SortState{} []
                symbol loop{}(SortInt{}, SortMap{}, @V@) : SortState{} [constructor{}()]
                symbol done{}() : SortState{} [constructor{}()]
                alias weakAlwaysFinally{S}(S) : S
                    where weakAlwaysFinally{S}(@X:S) := @X:S []
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(
                        loop{}(I:SortInt{}, M:SortMap{}, X:@V@),
                        \equals{SortBool{}, SortState{}}(
                            gtInt{}(I:SortInt{}, \dv{SortInt{}}("0")),
                            \dv{SortBool{}}("true")
                        )
                    ),
                    loop{}(
                        subInt{}(I:SortInt{}, \dv{SortInt{}}("1")),
                        M:SortMap{},
                        ite{}(\dv{SortBool{}}("true"), @I@, choice{}(M:SortMap{}))
                    )
                ) [label{}("step")]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(
                        loop{}(\dv{SortInt{}}("0"), M:SortMap{}, X:@V@),
                        \top{SortState{}}()
                    ),
                    done{}()
                ) [label{}("stop")]
                claim{} \implies{SortState{}}(
                    \and{SortState{}}(
                        loop{}(
                            \dv{SortInt{}}("6"),
                            mapItem{}(@ONE@, @TEN@),
                            @ZERO@
                        ),
                        \top{SortState{}}()
                    ),
                    weakAlwaysFinally{SortState{}}(done{}())
                ) [label{}("loop")]
            endmodule []"#
            .replace("@PRELUDE@", prelude)
            .replace("@V@", value)
            .replace("@I@", &lift("I:SortInt{}"))
            .replace("@ONE@", &lift(r#"\dv{SortInt{}}("1")"#))
            .replace("@TEN@", &lift(r#"\dv{SortInt{}}("10")"#))
            .replace("@ZERO@", &lift(r#"\dv{SortInt{}}("0")"#));
        let syntax = parse_definition(&text).expect("the definition parses");
        BackendDefinition::internalize(&syntax, "MAIN").expect("the definition internalizes")
    }

    /// The library's Map (keys and values at `KItem`, `Int`s injected) and its `choice`.
    fn library_choice_definition() -> BackendDefinition {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                sort SortKItem{} []
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                symbol inj{From, To}(From) : To [sortInjection{}()]
                axiom{R} \exists{R}(Y:SortKItem{}, \equals{SortKItem{}, R}(Y:SortKItem{}, inj{SortInt{}, SortKItem{}}(X:SortInt{})))
                    [subsort{SortInt{}, SortKItem{}}()]
                hooked-sort SortMap{}
                    [hook{}("MAP.Map"), unit{}(mapUnit{}()), element{}(mapItem{}()), concat{}(mapConcat{}())]
                hooked-symbol mapUnit{}() : SortMap{} [function{}(), total{}(), hook{}("MAP.unit")]
                hooked-symbol mapItem{}(SortKItem{}, SortKItem{}) : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.element")]
                hooked-symbol mapConcat{}(SortMap{}, SortMap{}) : SortMap{}
                    [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
                hooked-symbol choice{}(SortMap{}) : SortKItem{} [function{}(), hook{}("MAP.choice")]
                hooked-symbol sizeMap{}(SortMap{}) : SortInt{}
                    [function{}(), total{}(), hook{}("MAP.size")]
            endmodule []"#,
        )
        .expect("the definition parses");
        BackendDefinition::internalize(&syntax, "MAIN").expect("the definition internalizes")
    }

    fn term(definition: &BackendDefinition, source: &str) -> Term {
        let syntax = parse_pattern(source).expect("the term parses");
        definition
            .internalize_term(&syntax, &[])
            .expect("the term internalizes")
    }

    /// Every conjunct of the `requires` is folded, whatever the equation's marks: a leading
    /// `\not` of an `owise` equation is a conjunct the author wrote, folded like that of an
    /// equation stated 200.
    #[test]
    fn an_owise_equation_folds_its_leading_not() {
        use std::collections::BTreeSet;

        use crate::rule::{
            Concreteness, Predicate, RuleAttributes, RuleNumbers, RuleRhs, make_rule,
        };

        let definition = definition();
        let lhs = term(&definition, "done{}()");
        let rule = |numbers: RuleNumbers| {
            make_rule(
                lhs.clone(),
                RuleRhs::Term(lhs.clone()),
                vec![Predicate::Not(Arc::new(Predicate::True))],
                Vec::new(),
                RuleAttributes {
                    priority: 200,
                    label: None,
                    unique_id: "equation".into(),
                    simplification: false,
                    preserves_definedness: false,
                    concreteness: Concreteness::Unconstrained,
                    smt_lemma: false,
                    executable: true,
                    origins: Vec::new(),
                    overload: None,
                    numbers,
                    frontend_readings: Vec::new(),
                },
                BTreeSet::new(),
                None,
            )
        };
        let folded = |numbers: RuleNumbers| {
            super::fold_selected_requires(
                &definition,
                &rule(numbers),
                &crate::substitution::Substitution::new(),
                &[],
            )
            .expect("no stop is armed")
        };
        let owise = RuleNumbers {
            stated: BTreeSet::new(),
            owise: true,
            as_integer: false,
        };
        let stated = RuleNumbers {
            stated: BTreeSet::from([200]),
            owise: false,
            as_integer: false,
        };
        assert_eq!(folded(owise), Some(false));
        assert_eq!(folded(stated), Some(false));
    }

    #[test]
    fn a_discarded_operand_is_evaluated_at_most_twice_whatever_the_steps_and_sites_that_read_it() {
        // Six steps each discard `choice(M)` over the same map node. Its evaluator's result
        // depends on the application, the definition and the evaluation mode alone, so it is
        // computed on the first read and on the second, which keeps it: on the proof route the
        // hook site, the state's constraints and the undefined-step check each read it, and on
        // the execution route each step's hook site. The map is the library's (keys and values
        // `KItem`), whose value rests on no reading. Contrast: at keys and values `Int` the
        // map's value rests on `hook-carries` (kk:t207-hook-result-sort (7)), so each
        // evaluation answers an open point and its result is never kept: every read evaluates.
        let routes = |library: bool| {
            let definition = loop_definition(library);
            let claim = &definition.reachability_claims()[0];
            let before = hook_evaluations();
            let proof = prove_claim(&definition, claim, &[], ProofOptions::default(), &NoSolver)
                .expect("the proof runs");
            assert_eq!(proof.status, ProofStatus::Proven, "{proof:#?}");
            let proof_route = hook_evaluations() - before;

            let before = hook_evaluations();
            let result = execute(
                &definition,
                Pattern {
                    term: claim.lhs.term.clone(),
                    constraints: Vec::new(),
                },
                ExecutionOptions {
                    evaluation: EvaluationMode::Execution,
                    ..ExecutionOptions::default()
                },
            );
            let [leaf] = result.leaves.as_slice() else {
                panic!("{:?}", result.leaves);
            };
            assert_eq!(leaf.pattern.term, term(&definition, "done{}()"));
            (proof_route, hook_evaluations() - before)
        };
        assert_eq!(
            routes(true),
            (2, 2),
            "evaluations of the discarded choice(M) on the proof and execution routes"
        );
        assert_eq!(
            routes(false),
            (6, 6),
            "at Int each of the six reads evaluates"
        );
    }

    /// `choice(1 |-> 10 2 |-> 20)` in [`library_choice_definition`]: the library's Map, whose
    /// concatenation K's text states (kk:t36-map-concat), so the two-binding map is defined
    /// reading nothing and the evaluator's result is kept. These tests are about the scope that
    /// keeps hook results; at [`definition`]'s `SortMap`, keys at `SortInt`, the map's value
    /// rests on `hook-carries` (kk:t207-hook-result-sort (7)), which work outside a run takes
    /// no reading of.
    fn choice(definition: &BackendDefinition) -> Term {
        term(
            definition,
            r#"choice{}(mapConcat{}(mapItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1")), inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("10"))), mapItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("2")), inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("20")))))"#,
        )
    }

    /// The evaluator calls `read` makes, and the value it read.
    fn evaluations(definition: &BackendDefinition, application: &Term) -> (usize, BuiltinResult) {
        let before = hook_evaluations();
        let result = evaluate_pure_hook(definition, application)
            .expect("no stop is armed")
            .expect("the hook evaluates");
        (hook_evaluations() - before, result)
    }

    /// The evaluator calls of `reads` successive reads of `application`.
    fn reads(definition: &BackendDefinition, application: &Term, reads: usize) -> Vec<usize> {
        (0..reads)
            .map(|_| evaluations(definition, application).0)
            .collect()
    }

    #[test]
    fn a_result_is_read_for_the_same_argument_nodes_under_the_innermost_scope_of_its_definition() {
        // The first read records the argument nodes, the second keeps the result, and later
        // reads take it, with the same value. An equal copy is other nodes and is evaluated. The
        // scope's results are its definition's only: the same nodes under another definition
        // are neither read nor kept, a nested scope of another definition reads none of the
        // enclosing results and keeps none for them, and they come back when it closes.
        let first = library_choice_definition();
        let second = library_choice_definition();
        let application = choice(&first);
        let _outer = HookValueScope::enter(&first);
        let (count, value) = evaluations(&first, &application);
        assert_eq!(count, 1);
        assert_eq!(evaluations(&first, &application), (1, value.clone()));
        assert_eq!(evaluations(&first, &application), (0, value.clone()));
        assert_eq!(
            evaluations(&first, &application.unshared_copy()),
            (1, value.clone())
        );
        assert_eq!(reads(&second, &application, 3), [1, 1, 1]);
        {
            let _inner = HookValueScope::enter(&second);
            assert_eq!(reads(&second, &choice(&second), 3), [1, 1, 0]);
            assert_eq!(reads(&first, &application, 3), [1, 1, 1]);
        }
        assert_eq!(evaluations(&first, &application), (0, value));
    }

    /// kk:t451-collection-member-order: `choice` of two bindings is the application itself in
    /// every model (ruling a8, 2026-11-30), so a read that only checks its definedness
    /// (`crate::path_facts::suspend`) and a later read of its value get the same outcome, the
    /// application left unevaluated as defined, taking no reading. (Moved: a definedness read
    /// got the evaluator's member, and counted as answering the point so that the later read of
    /// the value was evaluated again rather than served it. Moved again: the map is the
    /// library's, [`library_choice_definition`]; at [`definition`]'s `SortMap`, keys at `SortInt`,
    /// K's text states no concatenation (kk:t207-hook-result-sort (7)), so the two-binding
    /// argument is no longer known defined with no reading.)
    #[test]
    fn a_definedness_read_at_collection_member_order_reads_the_unevaluated_application() {
        use crate::builtin::UnsupportedHookReason;
        use crate::open_point::{ReadingMode, ReadingScope};
        let definition = library_choice_definition();
        let application = term(
            &definition,
            r#"choice{}(mapConcat{}(mapItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("1")), inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("10"))), mapItem{}(inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("2")), inj{SortInt{}, SortKItem{}}(\dv{SortInt{}}("20")))))"#,
        );
        let _scope = HookValueScope::enter(&definition);
        let unevaluated = |value: &BuiltinResult| {
            matches!(
                value,
                BuiltinResult::Unsupported(UnsupportedHookReason::Unspecified {
                    defined: true,
                    ..
                })
            )
        };
        crate::evaluation::with_evaluation(EvaluationMode::Execution, || {
            let reading = ReadingScope::enter(ReadingMode::Default);
            let suspended = (0..2)
                .map(|_| crate::path_facts::suspend(|| evaluations(&definition, &application)))
                .collect::<Vec<_>>();
            assert!(
                suspended.iter().all(|(_, value)| unevaluated(value)),
                "{suspended:?}"
            );
            let (_, value) = evaluations(&definition, &application);
            assert!(unevaluated(&value), "{value:?}");
            assert_eq!(reading.readings(), []);
        });
    }

    /// A served read notes the path facts its evaluation noted (`crate::path_facts`): each of
    /// three reads, the third served from the scope, of a BN128 sum whose second operand is no
    /// curve point (`outside-domain`: the default hook table's undescribed `\bottom`) marks the
    /// value open around it. (Moved: the example was `choice` of a two-binding map, whose member
    /// is now the open point collection-member-order (kk:t451-collection-member-order), which
    /// an execution with no reading scope leaves unevaluated and marks nothing for.)
    #[test]
    fn a_served_read_notes_the_facts_of_its_evaluation() {
        let definition = bn128_definition();
        let application = term(
            &definition,
            r#"add{}(g1{}(\dv{SortInt{}}("0"), \dv{SortInt{}}("0")), g1{}(\dv{SortInt{}}("1"), \dv{SortInt{}}("3")))"#,
        );
        let _scope = HookValueScope::enter(&definition);
        crate::evaluation::with_evaluation(EvaluationMode::Execution, || {
            let counts = (0..3)
                .map(|_| {
                    let ((count, value), facts) =
                        crate::path_facts::collect(|| evaluations(&definition, &application));
                    assert!(matches!(value, BuiltinResult::Bottom(_)), "{value:?}");
                    assert_eq!(
                        format!("{:?}", facts.shared),
                        r#"{ChosenValue(ChosenValue { hook: "KRYPTO.bn128add", class: OutsideDomain, withheld_in_proof: true, defined: false })}"#
                    );
                    count
                })
                .collect::<Vec<_>>();
            assert_eq!(counts, [1, 1, 0], "the third read is served");
        });
    }

    /// A definition of `add`, the BN128 sum the default hook table serves, over `g1` points.
    fn bn128_definition() -> BackendDefinition {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                sort SortG1Point{} []
                symbol g1{}(SortInt{}, SortInt{}) : SortG1Point{} [constructor{}()]
                hooked-symbol add{}(SortG1Point{}, SortG1Point{}) : SortG1Point{}
                    [function{}(), hook{}("KRYPTO.bn128add")]
            endmodule []"#,
        )
        .expect("the definition parses");
        BackendDefinition::internalize(&syntax, "MAIN").expect("the definition internalizes")
    }

    /// A served read records the provided hooks its evaluation read (`crate::provided_hooks`):
    /// each of three reads of a BN128 sum of two curve points, the third served from the scope,
    /// is captured reading `KRYPTO.bn128add`. Without that, a capture opened after the entry was
    /// kept (a solver query's preparation, whose answer outlives the proof) would miss the hook.
    #[test]
    fn a_served_read_records_the_provided_hooks_of_its_evaluation() {
        let definition = bn128_definition();
        let generator = r#"g1{}(\dv{SortInt{}}("1"), \dv{SortInt{}}("2"))"#;
        let application = term(&definition, &format!("add{{}}({generator}, {generator})"));
        let bn128add: crate::provided_hooks::ProvidedHooks =
            ["KRYPTO.bn128add".to_owned()].into_iter().collect();
        let _scope = HookValueScope::enter(&definition);
        let counts = (0..3)
            .map(|_| {
                let ((count, value), hooks) =
                    crate::provided_hooks::capture(|| evaluations(&definition, &application));
                assert!(matches!(value, BuiltinResult::Value(_)), "{value:?}");
                assert_eq!(hooks, bn128add);
                count
            })
            .collect::<Vec<_>>();
        assert_eq!(counts, [1, 1, 0], "the third read is served");
    }

    #[test]
    fn a_stopped_evaluation_is_not_kept() {
        // A read that stops records nothing: the next reads are a first and a second read.
        let definition = library_choice_definition();
        let application = choice(&definition);
        let _scope = HookValueScope::enter(&definition);
        let token = CancellationToken::new();
        token.cancel();
        for _ in 0..2 {
            match token.scope(|| evaluate_pure_hook(&definition, &application)) {
                Err(stop) => assert_eq!(stop.into_cause(), StopCause::Cancelled),
                Ok(result) => panic!("the cancelled request evaluated {result:?}"),
            }
        }
        assert_eq!(reads(&definition, &application, 3), [1, 1, 0]);
    }

    #[test]
    fn a_scope_keeps_its_last_applications_only() {
        // Past the capacity the oldest application is forgotten, which bounds the results a
        // scope holds alive.
        let definition = library_choice_definition();
        let _scope = HookValueScope::enter(&definition);
        let applications: Vec<Term> = (0..=HOOK_VALUES_CAPACITY)
            .map(|_| choice(&definition).unshared_copy())
            .collect();
        for application in &applications {
            assert_eq!(reads(&definition, application, 2), [1, 1]);
        }
        assert_eq!(
            reads(&definition, &applications[HOOK_VALUES_CAPACITY], 1),
            [0]
        );
        assert_eq!(reads(&definition, &applications[1], 1), [0]);
        assert_eq!(reads(&definition, &applications[0], 1), [1]);
    }

    /// The evaluator calls of one read of `application`, whatever its result.
    fn one_read(definition: &BackendDefinition, application: &Term) -> usize {
        let before = hook_evaluations();
        let _ = evaluate_pure_hook(definition, application).expect("no stop is armed");
        hook_evaluations() - before
    }

    /// `application`'s symbol, sort arguments and argument nodes.
    fn parts(application: &Term) -> (Arc<Symbol>, crate::term::Sorts, Vec<Term>) {
        let TermKind::Application {
            symbol,
            sort_arguments,
            arguments,
        } = application.kind()
        else {
            panic!("{application:?} is no application");
        };
        (symbol.clone(), *sort_arguments, arguments.clone())
    }

    #[test]
    fn another_hook_on_the_same_argument_nodes_takes_its_own_value() {
        // `choice(M)` is kept; `size(M)` on the very same map node is another application and
        // is evaluated: its value is the map's size, not the kept choice.
        let definition = library_choice_definition();
        let chosen = choice(&definition);
        let (_, _, map) = parts(&chosen);
        let (size, _, _) = parts(&term(&definition, r#"sizeMap{}(mapUnit{}())"#));
        let sized = Term::application(size, Vec::new(), map);
        let _scope = HookValueScope::enter(&definition);
        assert_eq!(reads(&definition, &chosen, 3), [1, 1, 0]);
        assert_eq!(
            evaluations(&definition, &sized),
            (
                1,
                BuiltinResult::Value(term(&definition, r#"\dv{SortInt{}}("2")"#))
            )
        );
    }

    #[test]
    fn the_same_symbol_at_other_sort_arguments_is_another_application() {
        // `iteP{SortMap}(true, M, M)` is kept; the application of `iteP` at `SortState` to the
        // very same argument nodes differs in its sort arguments only, which fix its result
        // sort, and is evaluated.
        let definition = definition();
        let map = r#"mapConcat{}(mapItem{}(\dv{SortInt{}}("1"), \dv{SortInt{}}("10")), mapItem{}(\dv{SortInt{}}("2"), \dv{SortInt{}}("20")))"#;
        let at_map = term(
            &definition,
            &format!(r#"iteP{{SortMap{{}}}}(\dv{{SortBool{{}}}}("true"), {map}, {map})"#),
        );
        let (ite, _, arguments) = parts(&at_map);
        let at_state = Term::application(ite, vec![Sort::simple("SortState")], arguments);
        let _scope = HookValueScope::enter(&definition);
        assert_eq!(
            [
                one_read(&definition, &at_map),
                one_read(&definition, &at_map),
                one_read(&definition, &at_map)
            ],
            [1, 1, 0]
        );
        assert_eq!(one_read(&definition, &at_state), 1);
    }

    /// `loop(I, M) => loop(I -Int 1, #if true #then M #else M #fi)` while `I > 0`: every step
    /// decides an `#if` whose discarded operand is the map `M`.
    fn map_loop_definition() -> BackendDefinition {
        let syntax = parse_definition(
            r#"[]
            module MAIN
                hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
                hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
                hooked-sort SortMap{}
                    [hook{}("MAP.Map"), unit{}(mapUnit{}()), element{}(mapItem{}()), concat{}(mapConcat{}())]
                hooked-symbol mapUnit{}() : SortMap{} [function{}(), total{}(), hook{}("MAP.unit")]
                hooked-symbol mapItem{}(SortInt{}, SortInt{}) : SortMap{}
                    [function{}(), total{}(), hook{}("MAP.element")]
                hooked-symbol mapConcat{}(SortMap{}, SortMap{}) : SortMap{}
                    [function{}(), hook{}("MAP.concat"), assoc{}(), comm{}()]
                hooked-symbol subInt{}(SortInt{}, SortInt{}) : SortInt{}
                    [function{}(), total{}(), hook{}("INT.sub"), smt-hook{}("-")]
                hooked-symbol gtInt{}(SortInt{}, SortInt{}) : SortBool{}
                    [function{}(), total{}(), hook{}("INT.gt"), smt-hook{}(">")]
                hooked-symbol ite{}(SortBool{}, SortMap{}, SortMap{}) : SortMap{}
                    [function{}(), total{}(), hook{}("KEQUAL.ite")]
                sort SortState{} []
                symbol loop{}(SortInt{}, SortMap{}) : SortState{} [constructor{}()]
                axiom{} \rewrites{SortState{}}(
                    \and{SortState{}}(
                        loop{}(I:SortInt{}, M:SortMap{}),
                        \equals{SortBool{}, SortState{}}(
                            gtInt{}(I:SortInt{}, \dv{SortInt{}}("0")),
                            \dv{SortBool{}}("true")
                        )
                    ),
                    loop{}(
                        subInt{}(I:SortInt{}, \dv{SortInt{}}("1")),
                        ite{}(\dv{SortBool{}}("true"), M:SortMap{}, M:SortMap{})
                    )
                ) [label{}("step")]
            endmodule []"#,
        )
        .expect("the definition parses");
        BackendDefinition::internalize(&syntax, "MAIN").expect("the definition internalizes")
    }

    #[test]
    fn the_effect_scan_of_a_decided_if_stops_at_a_constructor_like_operand() {
        // In a run with a console, each step scans the discarded `M`, a map of 20000 bindings of
        // literals, for a console effect (`super::holds_console_effect`). `M` is constructor-like
        // and so holds no function application: the scan visits its root alone, one node per
        // step, rather than the 40001 nodes of the map.
        const STEPS: usize = 50;
        const BINDINGS: usize = 20_000;
        let definition = map_loop_definition();
        let small = term(
            &definition,
            r#"mapItem{}(\dv{SortInt{}}("0"), \dv{SortInt{}}("0"))"#,
        );
        let TermKind::Map {
            definition: map_definition,
            ..
        } = small.kind()
        else {
            panic!("{small:?} is no map");
        };
        let map = Term::map(
            map_definition.clone(),
            (0..BINDINGS)
                .map(|index| (Term::int(index), Term::int(index)))
                .collect(),
            None,
        );
        assert!(map.attributes().constructor_like);
        let TermKind::Application { symbol, .. } =
            term(&definition, r#"loop{}(\dv{SortInt{}}("0"), mapUnit{}())"#)
                .kind()
                .clone()
        else {
            panic!("loop is an application");
        };
        let initial = |steps: usize| {
            Term::application(
                symbol.clone(),
                Vec::new(),
                vec![Term::int(steps), map.clone()],
            )
        };
        let before = CONSOLE_SCAN_NODES.with(Cell::get);
        let result = execute_with_io_state(
            &definition,
            Pattern {
                term: initial(STEPS),
                constraints: Vec::new(),
            },
            ExecutionOptions {
                evaluation: EvaluationMode::Execution,
                ..ExecutionOptions::default()
            },
            ExecutionIoState::new(Vec::new()),
        );
        let scanned = CONSOLE_SCAN_NODES.with(Cell::get) - before;
        let [leaf] = result.leaves.as_slice() else {
            panic!("{:?}", result.leaves);
        };
        assert_eq!(leaf.pattern.term, initial(0));
        assert!(result.implementation_chosen_values.is_empty());
        assert_eq!(
            scanned, STEPS,
            "nodes the effect scans visited over {STEPS} steps"
        );
    }
}
