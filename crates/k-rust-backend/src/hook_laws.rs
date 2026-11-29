//! The equation checker: evidence that a definition's hook providers satisfy the equations the
//! definition states about their hooks (FnLaws).
//!
//! A hook a table provider serves is a parameter `H` of the semantics, and a proof on the
//! definition holds for every `H` that meets the definition's obligations. One obligation is that
//! the provider satisfies every equation the definition states about its hooks: a lemma such as
//! `keccak(A) ==Int keccak(B) = A ==K B` is a claim about `H`, which the proof reads as true. A
//! provider of which it is false makes the proof's verdict unfounded.
//!
//! [`check`] samples that obligation. It takes every equation of the definition (function
//! equations, term and predicate simplifications, ceil equations) one of whose parts (left-hand
//! side, right-hand side, `requires` or `ensures`) applies a *provided* hook: a hook the
//! definition's table serves, never a host namespace (`BOOL`, `INT`, the collections, ...), whose
//! meaning is the semantics'. It instantiates the equation's variables with generated values of
//! their sorts (edge values of the builtin sorts, small constructor terms), evaluates both sides
//! of each instance with the definition itself (so with its own hook table), and reports the
//! instances where they differ.
//!
//! # What an instance says
//!
//! An equation `l = r requires R ensures E` states, of every assignment σ of its variables, that
//! `Rσ` implies `lσ = rσ` and `Eσ`. An instance is evaluated in a [`Proof`] evaluation scope, so
//! only values the definition and the provider determine are computed, and its outcome is one of:
//!
//! - **agreed**: `Rσ` holds, both sides evaluate to the same value (or both to `\bottom`, or two
//!   predicates to the same truth value), and `Eσ` holds;
//! - **refuted**: `Rσ` holds, both sides are decided and differ, or they agree and `Eσ` is false:
//!   a [`Counterexample`];
//! - **failed**: the provider failed on the instance (`BuiltinError::HookFailed`), a defect of
//!   the provider, reported apart ([`ProviderFailure`]);
//! - **skipped**, with its reason ([`Skipped`]): an assignment that falsifies `Rσ` says nothing;
//!   so does one whose `Rσ` is undecided, one whose `Rσ` is decided only as the load reads a
//!   condition encoding `\equals{Bool, S}(P, true)`, `P` not a term, as "`P` holds"
//!   (`requires-predicate-at-bool`, `requires-of-several-values-or`, of which the checker takes
//!   no reading), a side or `Eσ` the backend leaves unevaluated (a hook
//!   without a value there, a chosen value a proof withholds, a result under conditions, an
//!   exhausted budget), an instance whose evaluation applied the equation under check (both sides
//!   then agree by construction), and, for a function equation, an instance whose left-hand side
//!   a higher-priority equation of the same symbol rewrote (the equation states nothing where a
//!   higher-priority one applies).
//!
//! A side's value is read off the backend's simplification of the instantiated side: the
//! simplifier evaluates the arguments of an application before its root, and evaluates a hooked
//! root by its builtin or provider before any equation, so a lemma about a provided hook is not
//! used to evaluate its own ground instances. A predicate is decided here, from the values of its
//! terms, by the meaning of its connectives (`\equals(⊥, ⊥)` holds, `\ceil(t)` holds exactly where
//! `t` has a value), never by the predicate simplifier, which could apply the predicate lemma
//! under check.
//!
//! # What the result is
//!
//! Sampling cannot find a collision of a real hash, nor any other rare disagreement: for a real
//! provider the result is evidence, "no counterexample in N instances", never a proof. Each
//! [`Sampling`] therefore counts the assignments tried, those that agreed and those skipped, by
//! reason; only agreed instances are evidence. Laws a definition states by attribute (`injective`,
//! read by unification and matching, and the theory meaning `smt-hook` or `smtlib` text gives a
//! symbol in the solver) are not equations of its theories and are not sampled; an `smt-lemma`
//! axiom is an equation of its theory and is sampled like the others. Rewrite rules state
//! transitions, not equations, and are listed as [`NotChecked::NotAnEquation`] when they mention
//! a provided hook.
//!
//! [`Proof`]: crate::evaluation::EvaluationMode::Proof

use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};

use crate::{
    builtin::{BuiltinError, read_bool},
    condition::{Condition, instantiate_constraints},
    definition::BackendDefinition,
    evaluation::{EvaluationMode, with_evaluation},
    rule::{
        Predicate, PredicateRewriteRule, RequiresReads, RewriteRule, RuleOrigin, RuleRhs, Theory,
    },
    simplify::{SimplificationError, SimplificationOptions, simplify},
    stop::Stoppable,
    substitution::{Substitution, substitute},
    term::{
        DomainKind, HeadRole, Sort, Symbol, Term, TermKind, Variable, VariableKind,
        names::{HookName, HookNamespace, rule_variable_definition_name},
    },
};
use k_rust_kore::{kore::ast::KoreString, names::BuiltinSort as KoreBuiltinSort};

/// How many instances [`check`] tries, and how much of what it finds it keeps.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct LawCheckOptions {
    /// The most assignments tried per equation. When the product of its variables' generated
    /// values is no larger, every assignment is tried ([`Sampling::exhaustive`]); otherwise the
    /// assignments that give variables of one sort equal values first, then pseudorandom ones.
    pub max_assignments: usize,
    /// The most counterexamples kept per equation ([`Sampling::refuted`] counts them all).
    pub max_counterexamples: usize,
    /// The seed of the pseudorandom assignments: the same seed gives the same report.
    pub seed: u64,
}

impl Default for LawCheckOptions {
    fn default() -> Self {
        Self {
            max_assignments: 512,
            max_counterexamples: 8,
            seed: 0x4b52_5553_545f_4c41,
        }
    }
}

/// Which theory an equation belongs to.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum LawKind {
    /// A function equation (`BackendDefinition::function_theory`).
    Function,
    /// A term simplification (`BackendDefinition::simplification_theory`).
    Simplification,
    /// A ceil equation, `\ceil(l) = r` (`BackendDefinition::ceil_theory`).
    Ceil,
    /// A predicate simplification (`BackendDefinition::predicate_simplification_theory`).
    Predicate,
    /// A rewrite rule (`BackendDefinition::rewrite_theory`): no equation.
    Rewrite,
}

/// The equation a finding is about, as the definition names it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LawIdentity {
    /// Its theory.
    pub kind: LawKind,
    /// Its `UNIQUE_ID` (or label), `None` when it carries neither.
    pub unique_id: Option<String>,
    /// Its label.
    pub label: Option<String>,
    /// Its priority.
    pub priority: u64,
    /// Every written sentence it was internalized from, with its `Source` and `Location`.
    pub origins: Vec<RuleOrigin>,
    /// Its position among the rules its axiom gave, when the axiom gave several.
    pub lhs_alternative: Option<usize>,
}

impl LawIdentity {
    /// The written positions of its sentences, `path:line:column` where the definition carries
    /// them ([`RuleOrigin::written_position`]).
    #[must_use]
    pub fn positions(&self) -> Vec<String> {
        self.origins
            .iter()
            .filter_map(RuleOrigin::written_position)
            .collect()
    }
}

/// What [`check`] found of one equation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LawEvidence {
    /// The equation.
    pub law: LawIdentity,
    /// The provided hooks it mentions, with the provider serving each, in order.
    pub hooks: BTreeMap<String, String>,
    /// Whether it was sampled, and what the sampling found.
    pub verdict: LawVerdict,
}

/// Whether an equation was sampled.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum LawVerdict {
    /// It was not: why.
    NotChecked(NotChecked),
    /// It was: what the instances gave.
    Sampled(Sampling),
}

/// Why an equation that mentions a provided hook was not sampled.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NotChecked {
    /// A rewrite rule: it states a transition, not an equality the provider could falsify.
    NotAnEquation,
    /// A variable of a sort no value is generated for (a collection, a sort without constructors
    /// or domain values the generator reaches, a sort with parameters).
    UngeneratedSort {
        /// The variable, as the definition writes it.
        variable: String,
        /// Its sort.
        sort: Sort,
    },
    /// A set variable, which ranges over sets of elements rather than elements.
    SetVariable {
        /// The variable, as the definition writes it.
        variable: String,
    },
    /// A right-hand side of a form the checker does not evaluate (a disjunction, `\top` of a term
    /// equation).
    RightSideForm,
}

/// What the instances of one equation gave.
///
/// `tried = agreed + skipped.total() + refuted + failed`. Only `agreed` is evidence: "no
/// counterexample in `agreed` instances", never a proof of the equation.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Sampling {
    /// The assignments tried.
    pub tried: usize,
    /// Whether they were every assignment of the generated values.
    pub exhaustive: bool,
    /// The instances where `requires` held and both sides (and `ensures`) agreed.
    pub agreed: usize,
    /// The instances that say nothing, by reason.
    pub skipped: Skipped,
    /// The instances that refute the equation.
    pub refuted: usize,
    /// The first [`LawCheckOptions::max_counterexamples`] of them.
    pub counterexamples: Vec<Counterexample>,
    /// The instances on which a provider failed.
    pub failed: usize,
    /// The first [`LawCheckOptions::max_counterexamples`] of them.
    pub failures: Vec<ProviderFailure>,
}

/// The instances that say nothing of an equation, by reason.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Skipped {
    /// The assignment falsifies `requires`.
    pub requires_false: usize,
    /// `requires` was not decided on the assignment.
    pub requires_undecided: usize,
    /// `requires` was decided on the assignment only as the load reads a condition encoding
    /// `\equals{Bool, S}(P, true)` with `P` not a term, as "`P` holds", where the written equality
    /// states that `P` denotes `true` alone: the registry rows `requires-predicate-at-bool` and
    /// `requires-of-several-values-or` (`rule::RequiresReads::decision_rests_on_rows`), which the
    /// checker takes no reading of; or `requires` held on the assignment of an equation resting on
    /// a reading of its K text (`rule::RuleAttributes::frontend_readings`), which it takes none
    /// of either.
    pub requires_reading: usize,
    /// A higher-priority equation of the same symbol rewrote the left-hand side (function
    /// equations only).
    pub preempted: usize,
    /// The evaluation of a side applied the equation under check.
    pub self_applied: usize,
    /// A side, or `ensures`, was left without a decided value.
    pub unevaluated: usize,
}

impl Skipped {
    /// Every skipped instance.
    #[must_use]
    pub fn total(&self) -> usize {
        self.requires_false
            + self.requires_undecided
            + self.requires_reading
            + self.preempted
            + self.self_applied
            + self.unevaluated
    }
}

/// A variable of an equation and the value an instance gives it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Binding {
    /// The variable as the definition writes it (the load's renaming removed).
    pub written: String,
    /// The variable as the loaded equation holds it.
    pub variable: Variable,
    /// Its value.
    pub value: Term,
}

/// What one side of an instance evaluated to.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Side {
    /// A value: a ground term of constructors and domain values.
    Value(Term),
    /// `\bottom`.
    Bottom,
    /// A predicate's truth value (a ceil or predicate equation).
    Holds(bool),
}

/// How an instance refutes its equation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Refutation {
    /// The two sides differ.
    Sides,
    /// The sides agree and `ensures` is false.
    Ensures,
}

/// An instance of an equation that is false of the definition's providers.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Counterexample {
    /// The assignment.
    pub assignment: Vec<Binding>,
    /// The left-hand side's result.
    pub left: Side,
    /// The right-hand side's result.
    pub right: Side,
    /// What is false.
    pub refutation: Refutation,
}

/// An instance on which a provider failed.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProviderFailure {
    /// The assignment.
    pub assignment: Vec<Binding>,
    /// The hook, as called.
    pub hook: String,
    /// The provider.
    pub provider: String,
    /// The provider's message.
    pub message: String,
}

/// What [`check`] found, equation by equation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LawReport {
    /// The options it ran with.
    pub options: LawCheckOptions,
    /// Every equation of the definition that mentions a provided hook, in theory order
    /// (function, simplification, ceil, predicate, rewrite), then by index and priority.
    pub laws: Vec<LawEvidence>,
}

impl LawReport {
    /// Every counterexample kept, with its equation.
    pub fn counterexamples(&self) -> impl Iterator<Item = (&LawEvidence, &Counterexample)> {
        self.laws.iter().flat_map(|evidence| {
            let found: &[Counterexample] = match &evidence.verdict {
                LawVerdict::Sampled(sampling) => &sampling.counterexamples,
                LawVerdict::NotChecked(_) => &[],
            };
            found
                .iter()
                .map(move |counterexample| (evidence, counterexample))
        })
    }

    /// Whether some instance refuted some equation, or a provider failed on one.
    #[must_use]
    pub fn refuted(&self) -> bool {
        self.laws.iter().any(|evidence| {
            matches!(&evidence.verdict, LawVerdict::Sampled(sampling)
                if sampling.refuted > 0 || sampling.failed > 0)
        })
    }
}

/// The provided hooks the definition's symbols carry, each with the provider serving it: hooks
/// its table serves, outside the host namespaces.
#[must_use]
pub fn provided_hooks(definition: &BackendDefinition) -> BTreeMap<String, String> {
    definition
        .symbols()
        .values()
        .filter_map(|symbol| provided_hook(definition, symbol))
        .collect()
}

/// The values [`check`] generates for a variable of `sort` in `definition` (the edge values of a
/// builtin sort's domain, applications of the sort's free constructors to generated arguments
/// nested at most two deep), in order; `None` when it generates none (a collection sort, a sort
/// without constructors or domain values it reaches, a sort with parameters).
#[must_use]
pub fn generated_values(definition: &BackendDefinition, sort: Sort) -> Option<Arc<[Term]>> {
    let options = LawCheckOptions::default();
    let mut checker = Checker {
        definition,
        options: &options,
        values: BTreeMap::new(),
    };
    checker.values_of(sort, CONSTRUCTOR_DEPTH)
}

/// Samples every equation of `definition` that mentions a provided hook against the
/// definition's providers (see the module documentation).
///
/// # Errors
///
/// A stop raised during an evaluation (a cancellation, a deadline, an exhausted stack, a module
/// runtime's limit): the report would be partial, so none is given.
pub fn check(definition: &BackendDefinition, options: &LawCheckOptions) -> Stoppable<LawReport> {
    with_evaluation(EvaluationMode::Proof, || {
        let mut checker = Checker {
            definition,
            options,
            values: BTreeMap::new(),
        };
        let mut laws = Vec::new();
        checker.term_theory(LawKind::Function, definition.function_theory(), &mut laws)?;
        checker.term_theory(
            LawKind::Simplification,
            definition.simplification_theory(),
            &mut laws,
        )?;
        checker.term_theory(LawKind::Ceil, definition.ceil_theory(), &mut laws)?;
        for rules in definition.predicate_simplification_theory().values() {
            for rule in rules {
                if let Some(evidence) = checker.predicate_law(rule)? {
                    laws.push(evidence);
                }
            }
        }
        for rules in definition
            .rewrite_theory()
            .values()
            .flat_map(BTreeMap::values)
        {
            for rule in rules {
                let hooks = checker.rule_hooks(rule);
                if !hooks.is_empty() {
                    laws.push(LawEvidence {
                        law: identity(LawKind::Rewrite, rule),
                        hooks,
                        verdict: LawVerdict::NotChecked(NotChecked::NotAnEquation),
                    });
                }
            }
        }
        Ok(LawReport {
            options: *options,
            laws,
        })
    })
}

/// The provided hook `symbol` carries, with its provider.
fn provided_hook(definition: &BackendDefinition, symbol: &Symbol) -> Option<(String, String)> {
    let hook = symbol.attributes.hook.as_deref()?;
    // A host namespace is never a table's (`hook_table::evaluate` does not consult a table for
    // one, however the table was built): its meaning is the semantics'.
    let host = HookName::parse(hook)
        .is_some_and(|name| !matches!(name.kind(), HookNamespace::Plugin | HookNamespace::Other));
    if host {
        return None;
    }
    let served = definition.hook_table().lookup(hook)?;
    Some((
        hook.to_owned(),
        served.provider().manifest().provider.clone(),
    ))
}

fn identity(kind: LawKind, rule: &RewriteRule) -> LawIdentity {
    LawIdentity {
        kind,
        unique_id: rule.attributes.identifier().map(str::to_owned),
        label: rule.attributes.label.clone(),
        priority: rule.attributes.priority,
        origins: rule.attributes.origins.clone(),
        lhs_alternative: rule.lhs_alternative,
    }
}

/// Integers at the edges of the hooks' arithmetic: signs, byte and word boundaries, and pairs
/// congruent modulo small powers of two (`0` and `256`, `1` and `257`), so that a function that
/// forgets high bits collides on them.
const INT_EDGES: [&str; 20] = [
    "0",
    "1",
    "-1",
    "2",
    "7",
    "255",
    "256",
    "257",
    "-256",
    "65536",
    "9223372036854775807",
    "-9223372036854775808",
    "18446744073709551615",
    "18446744073709551616",
    "340282366920938463463374607431768211456",
    "57896044618658097711785492504343953926634992332820282019728792003956564819968",
    "115792089237316195423570985008687907853269984665640564039457584007913129639935",
    "115792089237316195423570985008687907853269984665640564039457584007913129639936",
    "-115792089237316195423570985008687907853269984665640564039457584007913129639936",
    "3",
];

/// Strings: empty, one character, multibyte code points (two, three and four bytes), and texts a
/// hex or decimal reader treats specially.
const STRING_EDGES: [&str; 10] = [
    "",
    "a",
    "abc",
    "é",
    "日本",
    "\u{1F600}",
    "0x00",
    "ff",
    "00",
    "-1",
];

/// Byte strings: empty, single bytes at both ends, and lengths at the block boundaries of the
/// common digests (55/56/64 for SHA-256 and RIPEMD-160, 135/136 for Keccak-256).
fn bytes_edges() -> Vec<Vec<u8>> {
    let mut edges = vec![
        Vec::new(),
        vec![0],
        vec![1],
        vec![0xff],
        b"abc".to_vec(),
        vec![0; 32],
        vec![0xff; 32],
        (0..=255).collect(),
    ];
    for length in [55, 56, 64, 135, 136] {
        edges.push(vec![b'a'; length]);
    }
    edges
}

/// Constructor terms are generated to this depth.
const CONSTRUCTOR_DEPTH: usize = 2;
/// The most values generated for one sort.
const VALUES_PER_SORT: usize = 24;
/// The most terms generated with one constructor.
const VALUES_PER_CONSTRUCTOR: usize = 8;

struct Checker<'a> {
    definition: &'a BackendDefinition,
    options: &'a LawCheckOptions,
    /// The values generated for each sort at each depth; `None` when none is.
    values: BTreeMap<(Sort, usize), Option<Arc<[Term]>>>,
}

/// The parts of an equation an instance evaluates.
enum Sides<'a> {
    /// `l = r` of terms; `None` for a `\bottom` right-hand side.
    Term(&'a Term, Option<&'a Term>),
    /// `\ceil(l) = /\ r`.
    Ceil(&'a Term, &'a [Predicate]),
    /// `l = /\ r` of predicates.
    Predicate(&'a Predicate, &'a [Predicate]),
}

/// One equation, as the instance loop reads it.
struct Law<'a> {
    sides: Sides<'a>,
    requires: &'a Condition,
    /// The registry rows `requires` reads where it encodes a condition the load reads as "`P`
    /// holds" (`RewriteRule`'s `computed_attributes.requires_reads`,
    /// `PredicateRewriteRule::requires_reads`).
    requires_reads: RequiresReads,
    /// Whether the equation rests on a reading of its K text
    /// (`RuleAttributes::rests_on_readings`): an instance where its `requires` holds is what it
    /// states only under that reading, which the checker takes none of.
    rests_on_readings: bool,
    ensures: Option<&'a Condition>,
    /// Its `unique_id` (`UNKNOWN` when it has none, which is then matched conservatively: any
    /// unnamed equation applied counts as this one).
    unique_id: &'a str,
    /// The ids of the equations a step by which on the left-hand side preempts this one.
    preempting: BTreeSet<&'a str>,
}

impl<'a> Checker<'a> {
    fn term_theory(
        &mut self,
        kind: LawKind,
        theory: &'a Theory,
        laws: &mut Vec<LawEvidence>,
    ) -> Stoppable<()> {
        for by_priority in theory.values() {
            for (priority, rules) in by_priority {
                for rule in rules {
                    let hooks = self.rule_hooks(rule);
                    if hooks.is_empty() {
                        continue;
                    }
                    let sides = match (&rule.rhs, kind) {
                        (RuleRhs::Predicates(predicates), LawKind::Ceil) => {
                            Some(Sides::Ceil(&rule.lhs, predicates))
                        }
                        (RuleRhs::Term(rhs), LawKind::Function | LawKind::Simplification) => {
                            Some(Sides::Term(&rule.lhs, Some(rhs)))
                        }
                        (RuleRhs::Bottom, LawKind::Function | LawKind::Simplification) => {
                            Some(Sides::Term(&rule.lhs, None))
                        }
                        _ => None,
                    };
                    let law_identity = identity(kind, rule);
                    let Some(sides) = sides else {
                        laws.push(LawEvidence {
                            law: law_identity,
                            hooks,
                            verdict: LawVerdict::NotChecked(NotChecked::RightSideForm),
                        });
                        continue;
                    };
                    // A function equation states its equality only where no equation of the
                    // same symbol with a higher priority (a smaller number) applies; a lemma
                    // states its own wherever it matches.
                    let preempting = if kind == LawKind::Function {
                        by_priority
                            .range(..*priority)
                            .flat_map(|(_, higher)| higher)
                            .map(|higher| higher.attributes.unique_id.as_str())
                            .collect()
                    } else {
                        BTreeSet::new()
                    };
                    let law = Law {
                        sides,
                        requires: &rule.requires,
                        requires_reads: rule.computed_attributes.requires_reads,
                        rests_on_readings: rule.attributes.rests_on_readings(),
                        ensures: Some(&rule.ensures),
                        unique_id: &rule.attributes.unique_id,
                        preempting,
                    };
                    let verdict = self.sample(&law, free_variables_of_rule(rule))?;
                    laws.push(LawEvidence {
                        law: law_identity,
                        hooks,
                        verdict,
                    });
                }
            }
        }
        Ok(())
    }

    fn predicate_law(&mut self, rule: &PredicateRewriteRule) -> Stoppable<Option<LawEvidence>> {
        let mut hooks = BTreeMap::new();
        let mut visit = |term: &Term| self.term_hooks(term, &mut hooks);
        rule.lhs.visit_terms(&mut visit);
        for predicate in rule.rhs.iter().chain(rule.requires.iter()) {
            predicate.visit_terms(&mut visit);
        }
        if hooks.is_empty() {
            return Ok(None);
        }
        let mut variables = rule.lhs.free_variables();
        for predicate in rule.rhs.iter().chain(rule.requires.iter()) {
            variables.extend(predicate.free_variables());
        }
        let law = Law {
            sides: Sides::Predicate(&rule.lhs, &rule.rhs),
            requires: &rule.requires,
            requires_reads: rule.requires_reads,
            rests_on_readings: rule.attributes.rests_on_readings(),
            ensures: None,
            unique_id: &rule.attributes.unique_id,
            preempting: BTreeSet::new(),
        };
        let verdict = self.sample(&law, variables)?;
        Ok(Some(LawEvidence {
            law: LawIdentity {
                kind: LawKind::Predicate,
                unique_id: rule.attributes.identifier().map(str::to_owned),
                label: rule.attributes.label.clone(),
                priority: rule.attributes.priority,
                origins: rule.attributes.origins.clone(),
                lhs_alternative: None,
            },
            hooks,
            verdict,
        }))
    }

    /// The provided hooks the parts of `rule` mention.
    fn rule_hooks(&self, rule: &RewriteRule) -> BTreeMap<String, String> {
        let mut hooks = BTreeMap::new();
        self.term_hooks(&rule.lhs, &mut hooks);
        match &rule.rhs {
            RuleRhs::Term(term) => self.term_hooks(term, &mut hooks),
            RuleRhs::Disjunction(alternatives) => {
                for alternative in alternatives {
                    self.term_hooks(&alternative.term, &mut hooks);
                    for predicate in alternative.ensures.iter() {
                        predicate.visit_terms(&mut |term| self.term_hooks(term, &mut hooks));
                    }
                }
            }
            RuleRhs::Predicates(predicates) => {
                for predicate in predicates {
                    predicate.visit_terms(&mut |term| self.term_hooks(term, &mut hooks));
                }
            }
            RuleRhs::Top | RuleRhs::Bottom => {}
        }
        for predicate in rule.requires.iter().chain(rule.ensures.iter()) {
            predicate.visit_terms(&mut |term| self.term_hooks(term, &mut hooks));
        }
        hooks
    }

    fn term_hooks(&self, term: &Term, hooks: &mut BTreeMap<String, String>) {
        term.visit_symbols(&mut |symbol| {
            if let Some((hook, provider)) = provided_hook(self.definition, symbol) {
                hooks.insert(hook, provider);
            }
        });
    }

    /// The instances of `law` over generated values of `variables`.
    fn sample(&mut self, law: &Law<'_>, variables: BTreeSet<Variable>) -> Stoppable<LawVerdict> {
        let variables: Vec<Variable> = variables.into_iter().collect();
        let mut domains = Vec::with_capacity(variables.len());
        for variable in &variables {
            let written = rule_variable_definition_name(&variable.name);
            if variable.kind == VariableKind::Set {
                return Ok(LawVerdict::NotChecked(NotChecked::SetVariable {
                    variable: written,
                }));
            }
            match self.values_of(variable.sort, CONSTRUCTOR_DEPTH) {
                Some(values) => domains.push(values),
                None => {
                    return Ok(LawVerdict::NotChecked(NotChecked::UngeneratedSort {
                        variable: written,
                        sort: variable.sort,
                    }));
                }
            }
        }
        let (assignments, exhaustive) =
            assignments(&domains, self.options.max_assignments, self.options.seed);
        let mut sampling = Sampling {
            exhaustive,
            ..Sampling::default()
        };
        for indices in assignments {
            sampling.tried += 1;
            let valuation: Substitution = variables
                .iter()
                .zip(&indices)
                .zip(&domains)
                .map(|((variable, index), values)| (variable.clone(), values[*index].clone()))
                .collect();
            match self.instance(law, &valuation)? {
                Instance::Agreed => sampling.agreed += 1,
                Instance::Skipped(reason) => match reason {
                    Skip::RequiresFalse => sampling.skipped.requires_false += 1,
                    Skip::RequiresUndecided => sampling.skipped.requires_undecided += 1,
                    Skip::RequiresReading => sampling.skipped.requires_reading += 1,
                    Skip::Preempted => sampling.skipped.preempted += 1,
                    Skip::SelfApplied => sampling.skipped.self_applied += 1,
                    Skip::Unevaluated => sampling.skipped.unevaluated += 1,
                },
                Instance::Refuted {
                    left,
                    right,
                    refutation,
                } => {
                    sampling.refuted += 1;
                    if sampling.counterexamples.len() < self.options.max_counterexamples {
                        sampling.counterexamples.push(Counterexample {
                            assignment: bindings(&valuation),
                            left,
                            right,
                            refutation,
                        });
                    }
                }
                Instance::Failed(failure) => {
                    sampling.failed += 1;
                    if sampling.failures.len() < self.options.max_counterexamples {
                        sampling.failures.push(ProviderFailure {
                            assignment: bindings(&valuation),
                            hook: failure.hook,
                            provider: failure.provider,
                            message: failure.message,
                        });
                    }
                }
            }
        }
        Ok(LawVerdict::Sampled(sampling))
    }

    /// The outcome of the instance of `law` under `valuation`.
    fn instance(&self, law: &Law<'_>, valuation: &Substitution) -> Stoppable<Instance> {
        let requires = law.requires.instantiate(valuation);
        let mut condition = Evaluator::new(self.definition);
        let holds = condition.conjunction(requires.as_written())?;
        if let Some(failure) = condition.failure {
            return Ok(Instance::Failed(failure));
        }
        // A decision resting on the load's reading of a condition encoding as "`P` holds" says
        // nothing of the written `requires`: where it holds by the reading the written equality
        // may not, and where an encoding under a negation is refuted by it the written
        // `requires` may hold. The checker takes no reading, so such an instance is skipped.
        match holds {
            Some(holds) if law.requires_reads.decision_rests_on_rows(holds) => {
                return Ok(Instance::Skipped(Skip::RequiresReading));
            }
            // So is one where it holds of an equation resting on a reading of its K text: the
            // instance it states holds under that reading only.
            Some(true) if law.rests_on_readings => {
                return Ok(Instance::Skipped(Skip::RequiresReading));
            }
            Some(true) => {}
            Some(false) => return Ok(Instance::Skipped(Skip::RequiresFalse)),
            None => return Ok(Instance::Skipped(Skip::RequiresUndecided)),
        }
        let mut left = Evaluator::new(self.definition);
        let mut right = Evaluator::new(self.definition);
        let (left_side, right_side) = match law.sides {
            Sides::Term(lhs, rhs) => {
                let left_side = left.term(&substitute(lhs, valuation))?;
                let right_side = match rhs {
                    Some(rhs) => right.term(&substitute(rhs, valuation))?,
                    None => Some(Side::Bottom),
                };
                (left_side, right_side)
            }
            Sides::Ceil(lhs, rhs) => {
                let left_side = left
                    .term(&substitute(lhs, valuation))?
                    .map(|side| Side::Holds(matches!(side, Side::Value(_))));
                let rhs = instantiate_constraints(rhs, valuation);
                (
                    left_side,
                    right.conjunction(rhs.as_written())?.map(Side::Holds),
                )
            }
            Sides::Predicate(lhs, rhs) => {
                let lhs = instantiate_constraints(std::slice::from_ref(lhs), valuation);
                let rhs = instantiate_constraints(rhs, valuation);
                (
                    left.conjunction(lhs.as_written())?.map(Side::Holds),
                    right.conjunction(rhs.as_written())?.map(Side::Holds),
                )
            }
        };
        if let Some(failure) = left.failure.or(right.failure) {
            return Ok(Instance::Failed(failure));
        }
        if left
            .applied
            .iter()
            .any(|rule| law.preempting.contains(rule.as_str()))
        {
            return Ok(Instance::Skipped(Skip::Preempted));
        }
        if left.applied.contains(law.unique_id) || right.applied.contains(law.unique_id) {
            return Ok(Instance::Skipped(Skip::SelfApplied));
        }
        let (Some(left_side), Some(right_side)) = (left_side, right_side) else {
            return Ok(Instance::Skipped(Skip::Unevaluated));
        };
        match same(&left_side, &right_side) {
            Some(true) => {}
            Some(false) => {
                return Ok(Instance::Refuted {
                    left: left_side,
                    right: right_side,
                    refutation: Refutation::Sides,
                });
            }
            None => return Ok(Instance::Skipped(Skip::Unevaluated)),
        }
        let Some(ensures) = law.ensures.filter(|ensures| !ensures.is_empty()) else {
            return Ok(Instance::Agreed);
        };
        let ensures = ensures.instantiate(valuation);
        let mut after = Evaluator::new(self.definition);
        let holds = after.conjunction(ensures.as_written())?;
        if let Some(failure) = after.failure {
            return Ok(Instance::Failed(failure));
        }
        Ok(match holds {
            Some(true) => Instance::Agreed,
            Some(false) => Instance::Refuted {
                left: left_side,
                right: right_side,
                refutation: Refutation::Ensures,
            },
            None => Instance::Skipped(Skip::Unevaluated),
        })
    }

    /// The values generated for `sort`, constructor terms nested at most `depth` deep.
    fn values_of(&mut self, sort: Sort, depth: usize) -> Option<Arc<[Term]>> {
        if let Some(values) = self.values.get(&(sort, depth)) {
            return values.clone();
        }
        // A recursive sort reaches itself again only at a smaller depth, so the entry is final
        // before any recursion reads it.
        self.values.insert((sort, depth), None);
        let values = self.generate(sort, depth);
        let values = (!values.is_empty()).then(|| Arc::from(values));
        self.values.insert((sort, depth), values.clone());
        values
    }

    fn generate(&mut self, sort: Sort, depth: usize) -> Vec<Term> {
        let definition = self.definition;
        let texts = |texts: &mut dyn Iterator<Item = KoreString>| -> Vec<Term> {
            texts
                .filter_map(|text| definition.domain_value(sort, text).ok())
                .collect()
        };
        match definition.domain_kind(&sort) {
            Some(DomainKind::Int) => {
                texts(&mut INT_EDGES.iter().map(|text| KoreString::from(*text)))
            }
            Some(DomainKind::Bool) => {
                texts(&mut ["false", "true"].iter().map(|text| KoreString::from(*text)))
            }
            Some(DomainKind::String) => {
                texts(&mut STRING_EDGES.iter().map(|text| KoreString::from(*text)))
            }
            Some(DomainKind::Bytes) if sort.is_builtin(KoreBuiltinSort::Bytes) => {
                bytes_edges().into_iter().map(Term::bytes).collect()
            }
            // At another sort a byte string's payload is the UTF-8 of one code point per byte.
            Some(DomainKind::Bytes) => texts(&mut bytes_edges().into_iter().map(|bytes| {
                KoreString::from(bytes.into_iter().map(char::from).collect::<String>())
            })),
            Some(_) => Vec::new(),
            None => self.constructed(sort, depth),
        }
    }

    /// Applications of the free constructors of `sort` (without sort parameters) to generated
    /// arguments, nested at most `depth` deep.
    fn constructed(&mut self, sort: Sort, depth: usize) -> Vec<Term> {
        let constructors: Vec<Arc<Symbol>> = self
            .definition
            .symbols()
            .values()
            .filter(|symbol| {
                symbol.attributes.head_role() == HeadRole::FreeConstructor
                    && symbol.attributes.collection.is_none()
                    && symbol.sort_variables.is_empty()
                    && symbol.result_sort == sort
            })
            .cloned()
            .collect();
        let mut values = Vec::new();
        for constructor in constructors {
            if values.len() >= VALUES_PER_SORT {
                break;
            }
            if constructor.argument_sorts.is_empty() {
                values.push(Term::application(
                    constructor,
                    Vec::<Sort>::new(),
                    Vec::new(),
                ));
                continue;
            }
            let Some(below) = depth.checked_sub(1) else {
                continue;
            };
            let mut arguments = Vec::with_capacity(constructor.argument_sorts.len());
            for argument in &constructor.argument_sorts {
                match self.values_of(*argument, below) {
                    Some(domain) => arguments.push(domain),
                    None => break,
                }
            }
            if arguments.len() != constructor.argument_sorts.len() {
                continue;
            }
            // The diagonal (every argument at its i-th value) and its shifts (argument j at its
            // (i + j)-th), so that equal and distinct arguments both occur.
            let widest = arguments
                .iter()
                .map(|domain| domain.len())
                .max()
                .unwrap_or(0);
            let mut seen = BTreeSet::new();
            'combinations: for shift in [0, 1] {
                for index in 0..widest {
                    let choice: Vec<usize> = arguments
                        .iter()
                        .enumerate()
                        .map(|(position, domain)| (index + shift * position) % domain.len())
                        .collect();
                    if !seen.insert(choice.clone()) {
                        continue;
                    }
                    if seen.len() > VALUES_PER_CONSTRUCTOR || values.len() >= VALUES_PER_SORT {
                        break 'combinations;
                    }
                    let fields = choice
                        .iter()
                        .zip(&arguments)
                        .map(|(chosen, domain)| domain[*chosen].clone())
                        .collect();
                    values.push(Term::application(
                        Arc::clone(&constructor),
                        Vec::<Sort>::new(),
                        fields,
                    ));
                }
            }
        }
        values
    }
}

/// The free variables of a term equation: those of its left-hand side, right-hand side,
/// `requires` and `ensures`. Every one is universally quantified by the axiom.
fn free_variables_of_rule(rule: &RewriteRule) -> BTreeSet<Variable> {
    let mut variables = rule.lhs.attributes().variables.to_btree_set();
    match &rule.rhs {
        RuleRhs::Term(term) => variables.extend(term.attributes().variables.iter().cloned()),
        RuleRhs::Predicates(predicates) => {
            for predicate in predicates {
                variables.extend(predicate.free_variables());
            }
        }
        RuleRhs::Disjunction(_) | RuleRhs::Top | RuleRhs::Bottom => {}
    }
    for predicate in rule.requires.iter().chain(rule.ensures.iter()) {
        variables.extend(predicate.free_variables());
    }
    variables
}

fn bindings(valuation: &Substitution) -> Vec<Binding> {
    valuation
        .iter()
        .map(|(variable, value)| Binding {
            written: rule_variable_definition_name(&variable.name),
            variable: variable.clone(),
            value: value.clone(),
        })
        .collect()
}

/// The assignments tried: index vectors into `domains`, one index per variable, and whether they
/// are all of them.
fn assignments(domains: &[Arc<[Term]>], cap: usize, seed: u64) -> (Vec<Vec<usize>>, bool) {
    let lengths: Vec<usize> = domains.iter().map(|domain| domain.len()).collect();
    assignment_indices(&lengths, cap, seed)
}

/// The assignments [`check`] tries over domains of `lengths` values, at most `cap` of them under
/// `seed`, as index vectors (one index per domain), and whether they are every assignment: every
/// one when their number is at most `cap`; otherwise the diagonal (every domain at its i-th
/// value), then pseudorandom ones. Other samplers over generated values (`k_rust`'s `ParamsTotal`
/// evidence) take their assignments here, so that one seed means the same sample everywhere.
#[must_use]
pub fn assignment_indices(lengths: &[usize], cap: usize, seed: u64) -> (Vec<Vec<usize>>, bool) {
    let product = lengths
        .iter()
        .try_fold(1_usize, |product, length| product.checked_mul(*length));
    if let Some(product) = product
        && product <= cap
    {
        let all = (0..product)
            .map(|mut number| {
                // Mixed radix, the last variable fastest.
                let mut indices = vec![0; lengths.len()];
                for (index, length) in indices.iter_mut().zip(lengths).rev() {
                    *index = number % length;
                    number /= length;
                }
                indices
            })
            .collect();
        return (all, true);
    }
    let mut chosen = Vec::new();
    let mut seen = BTreeSet::new();
    // The diagonal: every variable at its i-th value, so that variables of one sort (which have
    // one domain) take equal values, the instances a relational law (injectivity, a
    // commutation) turns on.
    let widest = lengths.iter().copied().max().unwrap_or(0);
    for index in 0..widest {
        if chosen.len() >= cap {
            break;
        }
        let indices: Vec<usize> = lengths.iter().map(|length| index % length).collect();
        if seen.insert(indices.clone()) {
            chosen.push(indices);
        }
    }
    let mut state = seed;
    let mut attempts = cap.saturating_mul(8);
    while chosen.len() < cap && attempts > 0 {
        attempts -= 1;
        let indices: Vec<usize> = lengths
            .iter()
            .map(|length| {
                let draw = split_mix(&mut state);
                usize::try_from(draw % u64::try_from(*length).unwrap_or(u64::MAX)).unwrap_or(0)
            })
            .collect();
        if seen.insert(indices.clone()) {
            chosen.push(indices);
        }
    }
    (chosen, false)
}

/// SplitMix64: a small deterministic generator, so that a seed fixes the report.
fn split_mix(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut value = *state;
    value = (value ^ (value >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    value = (value ^ (value >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    value ^ (value >> 31)
}

enum Instance {
    Agreed,
    Skipped(Skip),
    Refuted {
        left: Side,
        right: Side,
        refutation: Refutation,
    },
    Failed(HookFailure),
}

#[derive(Clone, Copy)]
enum Skip {
    RequiresFalse,
    RequiresUndecided,
    RequiresReading,
    Preempted,
    SelfApplied,
    Unevaluated,
}

struct HookFailure {
    hook: String,
    provider: String,
    message: String,
}

/// Whether two decided sides are equal: `None` when the terms differ only in a way that need not
/// make them distinct elements (a map or set written in another order).
fn same(left: &Side, right: &Side) -> Option<bool> {
    Some(match (left, right) {
        (Side::Value(left), Side::Value(right)) if left == right => true,
        (Side::Value(left), Side::Value(right)) => {
            if holds_collection(left) || holds_collection(right) {
                return None;
            }
            false
        }
        (Side::Bottom, Side::Bottom) => true,
        (Side::Holds(left), Side::Holds(right)) => left == right,
        (Side::Value(_), Side::Bottom) | (Side::Bottom, Side::Value(_)) => false,
        // A term equation has term sides and a ceil or predicate equation truth values.
        (Side::Holds(_), _) | (_, Side::Holds(_)) => return None,
    })
}

/// Whether `term` holds a map or a set.
fn holds_collection(term: &Term) -> bool {
    match term.kind() {
        TermKind::Map { .. } | TermKind::Set { .. } => true,
        TermKind::Application { arguments, .. } => arguments.iter().any(holds_collection),
        TermKind::Injection { term, .. } => holds_collection(term),
        TermKind::List { .. } | TermKind::And(..) => true,
        TermKind::DomainValue { .. } | TermKind::Variable(_) => false,
    }
}

/// Whether `term` is a value: ground, built of free constructors and domain values.
fn is_value(term: &Term) -> bool {
    match term.kind() {
        TermKind::DomainValue { .. } => true,
        TermKind::Variable(_) | TermKind::And(..) => false,
        TermKind::Application {
            symbol, arguments, ..
        } => {
            symbol.attributes.head_role() == HeadRole::FreeConstructor
                && arguments.iter().all(is_value)
        }
        TermKind::Injection { term, .. } => is_value(term),
        TermKind::Map { .. } | TermKind::List { .. } | TermKind::Set { .. } => {
            let mut constructors = term.attributes().variables.is_empty();
            term.visit_symbols(&mut |symbol| {
                constructors &= symbol.attributes.head_role() == HeadRole::FreeConstructor;
            });
            constructors
        }
    }
}

/// The evaluation of one part of an instance: the rules its simplifications applied, and the
/// first provider failure it met.
struct Evaluator<'a> {
    definition: &'a BackendDefinition,
    applied: BTreeSet<String>,
    failure: Option<HookFailure>,
}

impl<'a> Evaluator<'a> {
    fn new(definition: &'a BackendDefinition) -> Self {
        Self {
            definition,
            applied: BTreeSet::new(),
            failure: None,
        }
    }

    /// What the ground `term` evaluates to, `None` when the backend leaves it without a value.
    fn term(&mut self, term: &Term) -> Stoppable<Option<Side>> {
        let result = match simplify(self.definition, term, SimplificationOptions::default())? {
            Ok(result) => result,
            Err(SimplificationError::Builtin(BuiltinError::HookFailed {
                hook,
                provider,
                message,
            })) => {
                self.failure.get_or_insert(HookFailure {
                    hook,
                    provider,
                    message,
                });
                return Ok(None);
            }
            Err(_) => return Ok(None),
        };
        self.applied.extend(result.applied_rules.iter().cloned());
        if result.undefined_term.is_some()
            || result
                .conjoined()
                .any(|predicate| *predicate == Predicate::False)
        {
            return Ok(Some(Side::Bottom));
        }
        if result.exhausted.is_some() || result.conjoined().len() > 0 || !is_value(&result.term) {
            return Ok(None);
        }
        Ok(Some(Side::Value(result.term)))
    }

    /// Whether every one of `predicates` holds, `None` when that is not decided.
    fn conjunction(&mut self, predicates: &[Predicate]) -> Stoppable<Option<bool>> {
        let mut all = Some(true);
        for predicate in predicates {
            all = and(all, self.truth(predicate)?);
            if all == Some(false) {
                break;
            }
        }
        Ok(all)
    }

    /// The truth value of the ground `predicate`, from the values of its terms and the meaning of
    /// its connectives; `None` when a term has no decided value or the connective ranges over the
    /// elements of a sort.
    fn truth(&mut self, predicate: &Predicate) -> Stoppable<Option<bool>> {
        Ok(match predicate {
            Predicate::True => Some(true),
            Predicate::False => Some(false),
            // A Boolean term as a predicate holds where it equals `true`.
            Predicate::Term(term) => match self.term(term)? {
                Some(Side::Value(value))
                    if self.definition.reads_as(&value.sort(), DomainKind::Bool) =>
                {
                    read_bool(&value)
                }
                Some(Side::Value(_)) => None,
                Some(Side::Bottom) => Some(false),
                Some(Side::Holds(_)) | None => None,
            },
            // `\equals(φ, ψ)` holds where both denote the same set: two equal values, or both
            // `\bottom`.
            Predicate::Equals(left, right) => {
                let left = self.term(left)?;
                let right = self.term(right)?;
                match (left, right) {
                    (Some(left), Some(right)) => same(&left, &right),
                    _ => None,
                }
            }
            // `\in(φ, ψ)` is `\ceil(φ ∧ ψ)`: both denote one and the same value.
            Predicate::In(left, right) => {
                let left = self.term(left)?;
                let right = self.term(right)?;
                match (left, right) {
                    (Some(Side::Bottom), _) | (_, Some(Side::Bottom)) => Some(false),
                    (Some(left), Some(right)) => same(&left, &right),
                    _ => None,
                }
            }
            Predicate::Ceil(term) | Predicate::Defined(term) => {
                self.term(term)?.map(|side| matches!(side, Side::Value(_)))
            }
            Predicate::Not(inner) => self.truth(inner)?.map(|holds| !holds),
            Predicate::And(inner) => self.conjunction(inner)?,
            Predicate::Or(inner) => {
                let mut any = Some(false);
                for predicate in inner.iter() {
                    any = or(any, self.truth(predicate)?);
                    if any == Some(true) {
                        break;
                    }
                }
                any
            }
            Predicate::Implies(left, right) => {
                let left = self.truth(left)?;
                let right = self.truth(right)?;
                or(left.map(|holds| !holds), right)
            }
            Predicate::Iff(left, right) => {
                let left = self.truth(left)?;
                let right = self.truth(right)?;
                left.zip(right).map(|(left, right)| left == right)
            }
            // These range over the elements of a sort or a collection's structure, which a value
            // of each term does not decide.
            Predicate::Floor(_)
            | Predicate::Exists(..)
            | Predicate::Forall(..)
            | Predicate::Absent(_) => None,
        })
    }
}

fn and(left: Option<bool>, right: Option<bool>) -> Option<bool> {
    match (left, right) {
        (Some(false), _) | (_, Some(false)) => Some(false),
        (Some(true), Some(true)) => Some(true),
        _ => None,
    }
}

fn or(left: Option<bool>, right: Option<bool>) -> Option<bool> {
    match (left, right) {
        (Some(true), _) | (_, Some(true)) => Some(true),
        (Some(false), Some(false)) => Some(false),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use k_rust_hooks::{
        BuiltinSort, Entry, FnEntry, FnProvider, HookTable, Kind, Outcome, Reading, StopPoll,
        Stopped, Value,
    };
    use k_rust_kore::kore::parser::parse_definition;

    use num_bigint::BigInt;

    use super::*;
    use crate::builtin::read_int;

    /// The residue of `value` modulo 256 in `0..256`.
    fn residue(value: &BigInt) -> BigInt {
        let modulus = BigInt::from(256);
        ((value % &modulus) + &modulus) % &modulus
    }

    /// A hash with reachable collisions: an integer modulo 256.
    fn toy_hash(readings: &[Reading], _: &mut dyn StopPoll) -> Result<Outcome, Stopped> {
        Ok(match readings {
            [Reading::Value(Value::Int(value))] => Outcome::Value(Value::Int(residue(value))),
            _ => Outcome::NotApplicable,
        })
    }

    fn table() -> HookTable {
        let int = Kind::Sort(BuiltinSort::Int);
        let provider = FnProvider::new(
            "toy-hash",
            ["TOY"],
            [FnEntry::new(
                Entry::new("TOY.hash", vec![int.clone()], int),
                toy_hash,
            )],
        )
        .expect("the toy manifest is valid");
        let mut table = crate::hook_table::new_table();
        table
            .register(Arc::new(provider))
            .expect("the toy provider registers");
        table
    }

    /// `hash` is the toy's `TOY.hash`; `eqInt`, `leInt` and `ltInt` are host hooks.
    const SYMBOLS: &str = r#"
            hooked-sort SortInt{} [hook{}("INT.Int"), hasDomainValues{}()]
            hooked-sort SortBool{} [hook{}("BOOL.Bool"), hasDomainValues{}()]
            hooked-symbol hash{}(SortInt{}) : SortInt{} [function{}(), hook{}("TOY.hash")]
            hooked-symbol eqInt{}(SortInt{}, SortInt{}) : SortBool{}
                [function{}(), total{}(), hook{}("INT.eq")]
            hooked-symbol leInt{}(SortInt{}, SortInt{}) : SortBool{}
                [function{}(), total{}(), hook{}("INT.le")]
            hooked-symbol ltInt{}(SortInt{}, SortInt{}) : SortBool{}
                [function{}(), total{}(), hook{}("INT.lt")]"#;

    /// Injectivity of `hash`, false of the toy, rooted at the host hook `INT.eq`.
    const INJECTIVITY: &str = r#"
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortBool{}, R}(
                    eqInt{}(hash{}(A:SortInt{}), hash{}(B:SortInt{})),
                    \and{SortBool{}}(eqInt{}(A:SortInt{}, B:SortInt{}), \top{SortBool{}}())
                )
            ) [simplification{}(), UNIQUE'Unds'ID{}("hash-injective"),
               org'Stop'kframework'Stop'attributes'Stop'Source{}("toy.k"),
               org'Stop'kframework'Stop'attributes'Stop'Location{}("(3,8,3,60)")]"#;

    /// Idempotence (true of the toy), a fixed range under a `requires` (true where the
    /// `requires` holds), and a lemma that mentions no provided hook.
    const CONTROLS: &str = r#"
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortInt{}, R}(
                    hash{}(hash{}(X:SortInt{})),
                    \and{SortInt{}}(hash{}(X:SortInt{}), \top{SortInt{}}())
                )
            ) [simplification{}(), UNIQUE'Unds'ID{}("hash-idempotent")]
            axiom{R} \implies{R}(
                \and{R}(
                    \equals{SortBool{}, R}(
                        leInt{}(\dv{SortInt{}}("0"), X:SortInt{}),
                        \dv{SortBool{}}("true")
                    ),
                    \equals{SortBool{}, R}(
                        ltInt{}(X:SortInt{}, \dv{SortInt{}}("256")),
                        \dv{SortBool{}}("true")
                    )
                ),
                \equals{SortInt{}, R}(
                    hash{}(X:SortInt{}),
                    \and{SortInt{}}(X:SortInt{}, \top{SortInt{}}())
                )
            ) [simplification{}(), UNIQUE'Unds'ID{}("hash-fixes-a-byte")]
            axiom{R} \implies{R}(
                \top{R}(),
                \equals{SortBool{}, R}(
                    ltInt{}(X:SortInt{}, X:SortInt{}),
                    \and{SortBool{}}(\dv{SortBool{}}("false"), \top{SortBool{}}())
                )
            ) [simplification{}(), UNIQUE'Unds'ID{}("lt-irreflexive")]"#;

    /// The toy definition with `axioms`, loaded with the toy table.
    fn loaded(axioms: &[&str]) -> BackendDefinition {
        let source = format!(
            "[]\nmodule MAIN\n{SYMBOLS}\n{}\nendmodule []",
            axioms.join("\n")
        );
        let syntax = parse_definition(&source).expect("the fixture parses");
        BackendDefinition::internalize_with_hook_table(&syntax, "MAIN", table())
            .expect("the fixture loads")
    }

    /// The injectivity lemma alone.
    fn injective() -> BackendDefinition {
        loaded(&[INJECTIVITY])
    }

    /// Every lemma.
    fn definition() -> BackendDefinition {
        loaded(&[INJECTIVITY, CONTROLS])
    }

    fn report(definition: &BackendDefinition, options: &LawCheckOptions) -> LawReport {
        check(definition, options).expect("the check is not stopped")
    }

    fn law<'r>(report: &'r LawReport, id: &str) -> &'r LawEvidence {
        report
            .laws
            .iter()
            .find(|evidence| evidence.law.unique_id.as_deref() == Some(id))
            .unwrap_or_else(|| panic!("{id} is not in the report: {:#?}", report.laws))
    }

    fn sampling<'r>(report: &'r LawReport, id: &str) -> &'r Sampling {
        match &law(report, id).verdict {
            LawVerdict::Sampled(sampling) => sampling,
            LawVerdict::NotChecked(reason) => panic!("{id} was not sampled: {reason:?}"),
        }
    }

    fn accounted(sampling: &Sampling) {
        assert_eq!(
            sampling.tried,
            sampling.agreed + sampling.skipped.total() + sampling.refuted + sampling.failed,
            "{sampling:#?}"
        );
    }

    fn int_of(binding: &Binding) -> BigInt {
        read_int(&binding.value).unwrap_or_else(|| panic!("{binding:?} is not an Int"))
    }

    #[test]
    fn the_provided_hooks_are_the_tables_not_the_hosts() {
        let hooks = provided_hooks(&definition());
        assert_eq!(
            hooks.into_iter().collect::<Vec<_>>(),
            [("TOY.hash".to_owned(), "toy-hash".to_owned())]
        );
    }

    /// The idealisation: `hash(A) ==Int hash(B) = A ==Int B` is false of a hash whose collisions
    /// the generated values reach (`0` and `256`), and the counterexample names the equation's
    /// source, the assignment and both results.
    #[test]
    fn an_injectivity_lemma_is_reported_false_of_a_hash_with_reachable_collisions() {
        let report = report(&injective(), &LawCheckOptions::default());
        let evidence = law(&report, "hash-injective");
        assert_eq!(evidence.law.kind, LawKind::Simplification);
        assert_eq!(
            evidence.hooks.get("TOY.hash").map(String::as_str),
            Some("toy-hash")
        );
        assert_eq!(evidence.law.origins[0].source.as_deref(), Some("toy.k"));
        assert!(!evidence.law.positions().is_empty());
        let sampling = sampling(&report, "hash-injective");
        accounted(sampling);
        assert!(sampling.exhaustive, "{sampling:#?}");
        assert_eq!(sampling.tried, INT_EDGES.len() * INT_EDGES.len());
        assert!(sampling.refuted > 0, "{sampling:#?}");
        assert!(sampling.agreed > 0, "{sampling:#?}");
        assert!(report.refuted());
        for counterexample in &sampling.counterexamples {
            assert_eq!(counterexample.refutation, Refutation::Sides);
            assert_eq!(counterexample.left, Side::Value(Term::bool(true)));
            assert_eq!(counterexample.right, Side::Value(Term::bool(false)));
            let mut written: Vec<&str> = counterexample
                .assignment
                .iter()
                .map(|binding| binding.written.as_str())
                .collect();
            written.sort_unstable();
            assert_eq!(written, ["A", "B"]);
            let [a, b] = [&counterexample.assignment[0], &counterexample.assignment[1]].map(int_of);
            assert_ne!(a, b);
            assert_eq!(residue(&a), residue(&b));
        }
        assert!(
            report
                .counterexamples()
                .all(|(evidence, _)| evidence.law.unique_id.as_deref() == Some("hash-injective"))
        );
    }

    #[test]
    fn a_law_true_of_the_provider_has_no_counterexample_in_its_samples() {
        let report = report(&definition(), &LawCheckOptions::default());
        let sampling = sampling(&report, "hash-idempotent");
        accounted(sampling);
        assert_eq!(sampling.refuted, 0, "{sampling:#?}");
        assert_eq!(sampling.failed, 0, "{sampling:#?}");
        assert!(sampling.agreed > 0, "{sampling:#?}");
    }

    #[test]
    fn an_assignment_that_falsifies_the_requires_says_nothing() {
        let report = report(&definition(), &LawCheckOptions::default());
        let sampling = sampling(&report, "hash-fixes-a-byte");
        accounted(sampling);
        assert_eq!(sampling.refuted, 0, "{sampling:#?}");
        assert!(sampling.skipped.requires_false > 0, "{sampling:#?}");
        assert!(sampling.agreed > 0, "{sampling:#?}");
    }

    /// `hash(X) = X` under `requires`, labelled `id`: false of the toy outside `0..256`.
    fn fixed_under(requires: &str, id: &str) -> String {
        format!(
            r#"axiom{{R}} \implies{{R}}(
                {requires},
                \equals{{SortInt{{}}, R}}(
                    hash{{}}(X:SortInt{{}}),
                    \and{{SortInt{{}}}}(X:SortInt{{}}, \top{{SortInt{{}}}}())
                )
            ) [simplification{{}}(), UNIQUE'Unds'ID{{}}("{id}")]"#
        )
    }

    /// A `requires` encoding a predicate at Bool, `\equals{Bool, R}(P, true)`, is decided only
    /// by the load's reading of it as "`P` holds" where it holds (`\top`'s encoding, which the
    /// written equality makes hold nowhere) and where its encoding under a `\not` is refuted
    /// (which the written equality makes hold everywhere): every such instance is skipped under
    /// its own name, not sampled, so the lemma, false of the toy, shows no counterexample and no
    /// agreement. A positive encoding's refutation (`\bottom`'s) refutes the written equality too
    /// and is skipped as `requires` false. The lemma with a plain Boolean `requires` beside them
    /// is sampled as before.
    #[test]
    fn an_instance_decided_only_by_a_requires_reading_is_skipped_by_name() {
        let top = r#"\equals{SortBool{}, R}(\top{SortBool{}}(), \dv{SortBool{}}("true"))"#;
        let bottom = r#"\equals{SortBool{}, R}(\bottom{SortBool{}}(), \dv{SortBool{}}("true"))"#;
        let held = fixed_under(top, "fixed-where-top");
        let negated = fixed_under(&format!(r"\not{{R}}({top})"), "fixed-where-not-top");
        let refuted = fixed_under(bottom, "fixed-where-bottom");
        let definition = loaded(&[CONTROLS, &held, &negated, &refuted]);
        let report = report(&definition, &LawCheckOptions::default());
        for id in ["fixed-where-top", "fixed-where-not-top"] {
            let sampling = sampling(&report, id);
            accounted(sampling);
            assert!(sampling.tried > 0, "{id}: {sampling:#?}");
            assert_eq!(
                (
                    sampling.skipped.requires_reading,
                    sampling.agreed,
                    sampling.refuted
                ),
                (sampling.tried, 0, 0),
                "{id}: {sampling:#?}"
            );
        }
        let positive = sampling(&report, "fixed-where-bottom");
        accounted(positive);
        assert_eq!(
            (
                positive.skipped.requires_false,
                positive.skipped.requires_reading
            ),
            (positive.tried, 0),
            "{positive:#?}"
        );
        let plain = sampling(&report, "hash-fixes-a-byte");
        accounted(plain);
        assert_eq!(plain.skipped.requires_reading, 0, "{plain:#?}");
        assert!(plain.skipped.requires_false > 0, "{plain:#?}");
        assert!(plain.agreed > 0, "{plain:#?}");
        assert_eq!(
            *plain,
            sampling_of_alone(&loaded(&[CONTROLS]), "hash-fixes-a-byte"),
            "the plain lemma is sampled as without the others"
        );
    }

    /// hookless-token-beyond-regex: a lemma listing a reading of its K text
    /// (`kRustAxiomReadings`, `RuleAttributes::rests_on_readings`) states an instance where its
    /// `requires` holds only under that reading, which the checker takes none of: every such
    /// instance is skipped by name, so `hash(X) = X`, false of the toy, shows no counterexample
    /// and no agreement. Where its `requires` is refuted (a positive encoding of `\bottom`), the
    /// lemma has no instance in any reading, and the instance is skipped as `requires` false.
    #[test]
    fn an_instance_of_a_lemma_listing_a_reading_is_skipped_where_its_requires_holds() {
        let marked = |requires: &str, id: &str| {
            format!(
                r#"axiom{{R}} \implies{{R}}(
                    {requires},
                    \equals{{SortInt{{}}, R}}(
                        hash{{}}(X:SortInt{{}}),
                        \and{{SortInt{{}}}}(X:SortInt{{}}, \top{{SortInt{{}}}}())
                    )
                ) [simplification{{}}(), UNIQUE'Unds'ID{{}}("{id}"),
                   kRustAxiomReadings{{}}("hookless-token-beyond-regex", "element")]"#
            )
        };
        let bottom = r#"\equals{SortBool{}, R}(\bottom{SortBool{}}(), \dv{SortBool{}}("true"))"#;
        let held = marked(r"\top{R}()", "marked-fixed");
        let refuted = marked(bottom, "marked-fixed-where-bottom");
        let definition = loaded(&[CONTROLS, &held, &refuted]);
        let report = report(&definition, &LawCheckOptions::default());
        let sampling_held = sampling(&report, "marked-fixed");
        accounted(sampling_held);
        assert!(sampling_held.tried > 0, "{sampling_held:#?}");
        assert_eq!(
            (
                sampling_held.skipped.requires_reading,
                sampling_held.agreed,
                sampling_held.refuted
            ),
            (sampling_held.tried, 0, 0),
            "{sampling_held:#?}"
        );
        let sampling_refuted = sampling(&report, "marked-fixed-where-bottom");
        accounted(sampling_refuted);
        assert_eq!(
            (
                sampling_refuted.skipped.requires_false,
                sampling_refuted.skipped.requires_reading
            ),
            (sampling_refuted.tried, 0),
            "{sampling_refuted:#?}"
        );
    }

    /// The sampling of `id` in the report on `definition`.
    fn sampling_of_alone(definition: &BackendDefinition, id: &str) -> Sampling {
        sampling(&report(definition, &LawCheckOptions::default()), id).clone()
    }

    #[test]
    fn a_law_that_mentions_no_provided_hook_is_not_checked() {
        let report = report(&definition(), &LawCheckOptions::default());
        assert!(
            report
                .laws
                .iter()
                .all(|evidence| evidence.law.unique_id.as_deref() != Some("lt-irreflexive")),
            "{:#?}",
            report.laws
        );
        assert!(
            report
                .laws
                .iter()
                .all(|evidence| evidence.hooks.contains_key("TOY.hash"))
        );
    }

    /// Past the cap, the assignments are a sample: the diagonal first, then pseudorandom ones,
    /// the same for the same seed.
    #[test]
    fn past_the_cap_the_assignments_are_a_reproducible_sample() {
        let options = LawCheckOptions {
            max_assignments: 30,
            ..LawCheckOptions::default()
        };
        let definition = injective();
        let first = check(&definition, &options).expect("the check is not stopped");
        let sampling = sampling(&first, "hash-injective");
        accounted(sampling);
        assert!(!sampling.exhaustive);
        assert_eq!(sampling.tried, 30);
        assert_eq!(
            first,
            check(&definition, &options).expect("the check is not stopped")
        );
    }

    #[test]
    fn the_diagonal_gives_variables_of_one_sort_equal_values() {
        let domain: Arc<[Term]> = (0..10).map(Term::int).collect::<Vec<_>>().into();
        let (chosen, exhaustive) = assignments(&[domain.clone(), domain], 20, 7);
        assert!(!exhaustive);
        assert_eq!(chosen.len(), 20);
        for index in 0..10 {
            assert!(chosen.contains(&vec![index, index]), "{chosen:?}");
        }
        let unique: BTreeSet<_> = chosen.iter().collect();
        assert_eq!(unique.len(), chosen.len());
    }
}
