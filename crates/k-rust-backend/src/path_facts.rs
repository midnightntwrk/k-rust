//! Path facts: facts about the model-dependence of a run that its leaves must carry whatever
//! became of the work that found them, collected on the thread that runs it, and the run-level
//! record of what the run met that undone work never rolls back.
//!
//! The kinds of fact:
//!
//! - an evaluation that read a value the definition leaves open ([`PathFact::ChosenValue`],
//!   `builtin::chosen_value`): a leaf whose path read one is one model's answer;
//! - an evaluation that found a claim of the definition contradicted by its own equations
//!   ([`PathFact::ContradictedClaim`]): a `total` claim one of the symbol's equations, or its
//!   hook's stated semantics, refutes,
//!   a rule's `preserves-definedness` claim its result term's normalization refutes, or a ceil
//!   equation's `\top` that an equation applied to the application it states defined refutes; a leaf
//!   whose path's decisions rest on one rests on an input where the definition has no model
//!   with the claim;
//! - a `Bytes` result the memory allowance refused ([`PathFact::AllowanceRefusal`]) and an
//!   application left unevaluated as an unsupported hook ([`PathFact::UnsupportedHook`]): facts
//!   of the run only (`PathFact::on_paths`), which reach the run record and no path;
//! - an evaluation that used the strict definedness of an operand a short-circuiting reading of
//!   the Boolean connectives and `#if` skips, and found it not to hold or left it open
//!   ([`PathFact::ShortCircuitReading`]): a fact of the run only;
//! - a step that took a reading of a parameter of KCore's registry ([`PathFact::ParameterReading`],
//!   `crate::open_point`, default mode): a leaf whose path went through it is that reading's
//!   answer. Work that noted one counts as dependent ([`PathFact::makes_dependent`]): a reading
//!   is a hypothesis, no consequence of the text.
//!
//! Such a fact is a fact about the decisions a path rests on, not about the result the work
//! contributed to, so it is never withdrawn with that work. The diagnostic channel
//! (`crate::diagnostic`) drops the reports of work on no path (an attempt that did not apply, an
//! undone `Unspecified` attempt, a speculative attempt, a superseded or retracted one); this
//! collector has no drop, rewind, discard or retraction at all. Every rule below is stated per
//! fact, so a further kind of fact is a further variant and needs no new rule.
//!
//! - A phase of a run collects what it noted (`collect`); closing a collection adds what it
//!   holds to the enclosing collection. A fact noted inside a candidate-owned scope (`owned`)
//!   is kept apart from the enclosing phase's own facts (`Facts::owned`), so that the phase can
//!   attribute it to the candidate alone; a parameter reading noted there is also the enclosing
//!   phase's own, since which successors the step has rests on it. A fact of the run only
//!   reaches no collection.
//! - A structure that lets a later step skip an evaluation stores the facts its evaluation noted
//!   (`marker`, `since`) and notes them again where it is served (`replay`), a short-circuit
//!   reading as observed by the rule whose work it is served to.
//! - An evaluation whose value only decides a definedness that is the same in every model runs
//!   with the notes of chosen values suspended (`suspend`): they reach no collection and no
//!   run record, and a memo filled there still learns them, so it replays them where they count.
//!   Every other kind is noted there too, since it can steer the definedness the evaluation
//!   decides: a definedness-only fold reads an allowance refusal as "not defined without a
//!   value" where a larger allowance gives a value (`deferred::defined_without_value`).
//! - A contradicted claim names the rewrite rule whose attempt (its match, its conditions, its
//!   right-hand side) or whose successor's normalization observed it (`observed_by`), so that
//!   the same contradiction observed by two rules is two records.
//! - The run-level record (`run`) holds every distinct fact the run noted outside a
//!   suspension, in first-observed order, whatever became of the work and the paths that met it.
//!   A result lists the definition's load record before it (`RunRecord::of`), each entry
//!   tagged with who observed it ([`ObservedIn`]); a leaf carries the run's own facts only.
//!
//! With nothing open a note reads one thread-local flag and returns.

use std::{
    cell::{Cell, RefCell},
    cmp::Ordering,
    collections::BTreeSet,
    hash::{Hash, Hasher},
    sync::Arc,
};

use crate::{
    builtin::{ChosenValue, UnsupportedHookReason},
    diagnostic::{self, BackendDiagnostic},
    rule::{RewriteRule, RuleOrigin, RuleRhs},
    simplify::ContradictedTotal,
    term::Term,
};

/// A fact a path's leaves carry whatever became of the work that found it, or, for the kinds
/// that are facts of the run only (`Self::on_paths`), that the run record holds whatever
/// became of that work.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
#[non_exhaustive]
pub enum PathFact {
    /// An evaluation took one of several values the definition admits (`builtin::chosen_value`).
    ChosenValue(ChosenValue),
    /// An evaluation found a claim of the definition contradicted by the definition's own
    /// equations ([`ContradictedClaim`]).
    ContradictedClaim(Box<ContradictedClaim>),
    /// A `Bytes` hook bounded by the memory allowance refused to build a result
    /// (`crate::allowance`): under an allowance of more bytes the application has a value.
    AllowanceRefusal(UnevaluatedHook),
    /// An application was left unevaluated as an unsupported hook, the report a
    /// `BackendDiagnostic::UnsupportedHookUnevaluated` or an unsupported-hook failure makes.
    UnsupportedHook(UnevaluatedHook),
    /// An evaluation used the strict definedness of an operand that a short-circuiting reading
    /// skips, and that definedness was not established ([`ShortCircuitReading`]).
    ShortCircuitReading(Box<ShortCircuitReading>),
    /// A step took a reading of a parameter of KCore's registry (`crate::open_point`, default
    /// mode): the paths through it are that reading's.
    ParameterReading(crate::open_point::ParameterReading),
}

impl PathFact {
    /// Whether the fact goes to the paths whose decisions rest on it, besides the run record.
    /// A refusal or an unsupported hook is a fact of the run only: its diagnostic is the path
    /// report, and the run record keeps what undone work dropped of it.
    pub(crate) fn on_paths(&self) -> bool {
        match self {
            Self::ChosenValue(_) | Self::ContradictedClaim(_) | Self::ParameterReading(_) => true,
            Self::AllowanceRefusal(_) | Self::UnsupportedHook(_) | Self::ShortCircuitReading(_) => {
                false
            }
        }
    }

    /// Whether a [`suspend`]ed evaluation leaves the fact unnoted: only a chosen value whose
    /// definedness is the same in every model ([`ChosenValue::defined`]). An `outside-domain`
    /// value of a partial symbol is not: a model may leave the application
    /// undefined, so an evaluation that reads only whether it is defined reads k-rust's pick.
    fn suspends(&self) -> bool {
        matches!(self, Self::ChosenValue(chosen) if chosen.defined)
    }

    /// The fact as the load of a definition observed it ([`ObservedIn::Load`]).
    pub(crate) fn observed_at_load(self) -> Self {
        match self {
            Self::ChosenValue(chosen) => Self::ChosenValue(chosen),
            Self::ContradictedClaim(mut claim) => {
                claim.observed_in = ObservedIn::Load;
                Self::ContradictedClaim(claim)
            }
            Self::AllowanceRefusal(hook) => Self::AllowanceRefusal(UnevaluatedHook {
                observed_in: ObservedIn::Load,
                ..hook
            }),
            Self::UnsupportedHook(hook) => Self::UnsupportedHook(UnevaluatedHook {
                observed_in: ObservedIn::Load,
                ..hook
            }),
            Self::ShortCircuitReading(mut reading) => {
                reading.observed_in = ObservedIn::Load;
                Self::ShortCircuitReading(reading)
            }
            Self::ParameterReading(reading) => Self::ParameterReading(reading),
        }
    }

    /// The fact as a diagnostic of the paths it is attributed to, `None` for a fact of the run
    /// only.
    pub(crate) fn diagnostic(&self) -> Option<BackendDiagnostic> {
        match self {
            Self::ChosenValue(chosen) => Some(BackendDiagnostic::ImplementationChosenValue {
                hook: chosen.hook.to_string(),
                class: chosen.class,
            }),
            Self::ContradictedClaim(claim) => {
                Some(BackendDiagnostic::ContradictedClaim(claim.clone()))
            }
            Self::ParameterReading(reading) => Some(BackendDiagnostic::ParameterReading(*reading)),
            Self::AllowanceRefusal(_) | Self::UnsupportedHook(_) | Self::ShortCircuitReading(_) => {
                None
            }
        }
    }

    /// The fact a diagnostic of [`Self::diagnostic`] states, `None` for any other diagnostic.
    pub(crate) fn of_diagnostic(diagnostic: &BackendDiagnostic) -> Option<Self> {
        match diagnostic {
            BackendDiagnostic::ImplementationChosenValue { hook, class } => Some(
                Self::ChosenValue(ChosenValue::new(Arc::from(hook.as_str()), *class)),
            ),
            BackendDiagnostic::ContradictedClaim(claim) => {
                Some(Self::ContradictedClaim(claim.clone()))
            }
            BackendDiagnostic::ParameterReading(reading) => Some(Self::ParameterReading(*reading)),
            _ => None,
        }
    }

    /// Whether the fact is a ground record ([`ContradictedClaim::ground`]): the work that found
    /// it depended on nothing that may differ between models, so work that observed it in turn
    /// depends on nothing through it ([`State::depends_since`]).
    fn is_ground_record(&self) -> bool {
        matches!(self, Self::ContradictedClaim(claim) if claim.ground)
    }

    /// Whether work that noted the fact depended on something that may differ between models of
    /// the definition ([`State::depends_since`]): every fact but a ground record and a
    /// short-circuit reading. A short-circuit reading records which definedness a backend that
    /// evaluates in another order would not use, a question about evaluation, not a value the
    /// definition leaves open between its models: the strict value of the six symbols is the
    /// same in every model (an application to an empty argument is empty), and noting that the
    /// work used it changes nothing the work concluded. Where the definedness itself may differ
    /// between models (an `undecided` reading's open atom, such as `p(5)`'s for a partial `p`
    /// without equations), that dependence is carried where it acts: the open atom stays a
    /// condition of the work, and a `\bottom` found only under it assumed a condition other than
    /// `\top`, which [`ground`]'s `unassumed` test reads.
    fn makes_dependent(&self) -> bool {
        !self.is_ground_record() && !matches!(self, Self::ShortCircuitReading(_))
    }

    /// Whether the fact is a reading that states the outcome it gives: any reading but `rest`,
    /// which states only what holds in every interpretation, and krust's own picks
    /// (`open_point::Parameter::krust_pick`), which are no reading of the semantics
    /// ([`depends_since_beside_stating_readings`]).
    fn is_stating_reading(&self) -> bool {
        matches!(
            self,
            Self::ParameterReading(reading)
                if reading.reading != crate::open_point::REST
                    && !crate::open_point::Parameter::listed(reading.parameter)
                        .is_some_and(|parameter| parameter.krust_pick(reading.reading))
        )
    }

    /// Whether the fact is a record of the `total` claim contradicted at `application`.
    pub(crate) fn is_total_record_of(&self, application: &Term) -> bool {
        matches!(
            self,
            Self::ContradictedClaim(claim)
                if claim.total().is_some_and(|total| total.application == *application)
        )
    }

    /// Whether the fact is a record of a ceil-equation claim contradicted at `application`.
    pub(crate) fn is_ceil_equation_record_of(&self, application: &Term) -> bool {
        matches!(
            self,
            Self::ContradictedClaim(claim)
                if claim.ceil_equation().is_some_and(|ceil| ceil.application == *application)
        )
    }

    /// Whether the fact is a short-circuit reading left undecided ([`ReadingOutcome::Undecided`]).
    pub(crate) fn is_undecided_reading(&self) -> bool {
        matches!(self, Self::ShortCircuitReading(reading) if reading.outcome == ReadingOutcome::Undecided)
    }

    /// The chosen value, when the fact is one.
    pub(crate) fn chosen_value(&self) -> Option<&ChosenValue> {
        match self {
            Self::ChosenValue(chosen) => Some(chosen),
            _ => None,
        }
    }
}

/// A claim of the definition that an evaluation found contradicted by the definition's own
/// equations, and where: the rewrite rule whose attempt or successor observed it.
///
/// A record is a fact about the definition at the contradicted application (for a
/// `preserves-definedness` claim, the rule's result term). When it is
/// [`ground`](Self::ground), the application is variable-free and the work that found it
/// `\bottom` depended on nothing that may differ between models of the definition that agree
/// with the request's inputs (on the I/O route, the console state too) and with k-rust's stated
/// readings, so the claim is false at that input in every such model. A non-ground record rests on
/// something that may differ (an assumption that is not `\top`, or a value the definition
/// leaves open) and refutes nothing.
#[derive(Clone, Debug)]
#[non_exhaustive]
pub struct ContradictedClaim {
    pub claim: Claim,
    /// The rewrite rule whose attempt (its match, its conditions, its right-hand side) or whose
    /// produced successor's normalization observed the contradiction; `None` when no rule's
    /// work did (the normalization of an initial state, or work outside a run's steps).
    pub rule: Option<ObservingRule>,
    /// Whether the record refutes the claim at a ground input (`ground`): the contradicted
    /// application is variable-free, the work that found it `\bottom` noted no path fact of any
    /// kind but ground records, and it assumed nothing but `\top`; a reading the record itself
    /// rests on (a tie's apartness, a refuted `ensures`' clash under kk:t396's
    /// `constructors-unless-equated`, [`depends_since_beside`]) is recorded on the path and the
    /// record holds under it. For a `total` claim, and for a
    /// ceil-equation claim, that work is the evaluation of the application from its equation's
    /// selection on, under no known predicate and no path condition but `\top`. For a
    /// `preserves-definedness` claim it is the
    /// step's attempt (its match and `requires`) and the normalization of its result, with every
    /// constraint of the successor (the pre-step state's and what the step added: a carried
    /// `requires`, `ensures` or obligation) simplified to `\top`.
    pub ground: bool,
    /// Whether the definition's load or the run that reports it observed the contradiction. A
    /// leaf's records are the run's; the load's are on the result's lists only.
    pub observed_in: ObservedIn,
}

/// Who observed a run-level record: the load of the definition, whose analyses' verdicts every
/// run of it reads, or the run that reports it.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum ObservedIn {
    /// The load's analyses (`BackendDefinition::internalize`): a fact about the definition, the
    /// same for every run and every leaf.
    Load,
    /// The run that reports it.
    #[default]
    Run,
}

/// The kinds of claim a [`ContradictedClaim`] can name.
#[derive(Clone, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum Claim {
    /// A symbol declared `total` (or `functional`) whose own equation reduced an application to
    /// defined arguments to bottom, or whose own hook's stated semantics give it no value there
    /// (`crate::simplify::ContradictingAxiom`). Boxed: it carries the equation's attributes
    /// whole, several times the other kinds' size.
    Total(Box<ContradictedTotal>),
    /// A rewrite rule declared `preserves-definedness` whose result term, as a step that applied
    /// it built it, the normalization found `\bottom`, or whose right-hand side is `#Bottom`.
    PreservesDefinedness(ContradictedPreservation),
    /// An unconditional ceil equation that states an application defined which the definition
    /// reduced to `\bottom`: an equation applied to it, or its own hook.
    CeilEquation(ContradictedCeilEquation),
    /// Two function equations of one priority group that both apply at one application and
    /// state values that share no element, one of which has an element: no set is both, so the
    /// application has no allowed denotation ([`ContradictedTie`]).
    EquationTie(Box<ContradictedTie>),
}

/// Two function equations of one priority group that both apply at `application` (each
/// matches it and its `requires` holds there) and whose results there, `values`, share no
/// element (`definedness::terms_apart`), where one of them is shown to have an element
/// (`BackendDefinition::ground_defined_in_scope`). An equation that applies states that the
/// application denotes its result's set there (kk:t11-eq-applies), so the two equations state
/// that one set is two sets with no element in common, one of them non-empty: no interpretation
/// of the function satisfies both, and the text has no model
/// (kk:t836-written-facts-no-denotation [ruling], clause (a); for a tie of `owise` equations
/// alone, kk:t210-eq-several-owise [ruling]: "a text whose [owise] equations disagree where both
/// apply has no model there").
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ContradictedTie {
    /// The `UNIQUE_ID` of the equation the scan applied first, in the group's order.
    pub rule_id: String,
    pub label: Option<String>,
    /// Where it is written (its first origin), when the KORE carries it.
    pub origin: Option<RuleOrigin>,
    /// The `UNIQUE_ID` of the sibling of the same group that applies too.
    pub other_rule_id: String,
    pub other_label: Option<String>,
    pub other_origin: Option<RuleOrigin>,
    /// The application both equations apply to.
    pub application: Term,
    /// The two equations' results at `application`, in that order.
    pub values: [Term; 2],
    /// Whether every equation of the group is marked `owise{}()` and nothing else: the tie is
    /// then one of `owise` equations alone, which kk:t210-eq-several-owise rules; otherwise
    /// kk:t836-written-facts-no-denotation's clause (a) does.
    pub owise: bool,
}

impl ContradictedTie {
    pub(crate) fn new(
        first: &RewriteRule,
        other: &RewriteRule,
        application: Term,
        values: [Term; 2],
        owise: bool,
    ) -> Self {
        Self {
            rule_id: first.attributes.unique_id.clone(),
            label: first.attributes.label.clone(),
            origin: first.attributes.origins.first().cloned(),
            other_rule_id: other.attributes.unique_id.clone(),
            other_label: other.attributes.label.clone(),
            other_origin: other.attributes.origins.first().cloned(),
            application,
            values,
            owise,
        }
    }
}

/// An unconditional ceil equation's claim refuted at one application. The equation
/// `\ceil(l) = q` states `\ceil(lσ) = qσ` at every instance `σ` at elements; `application` is
/// such an instance, with its arguments simplified and not `\bottom`, at which `qσ` is `\top`: as
/// written (a `#Ceil(l) => #Top` lemma), or as the definedness analysis simplifies it, judged in
/// `Proof` mode so that it holds in every model (`definedness::ceil_equations_stating_defined`).
/// An equation of the definition (an equality, true in every model) rewrote `application`, and
/// the simplification of that equation's result found `\bottom`, by any route (an undefined
/// builtin application, an equation whose own result is `\bottom`); or no equation rewrote it and
/// its own hook (a builtin's evaluation, whose semantics are axioms of the definition as its
/// equations are) gave it no value. Either way the two axioms contradict each other there: no
/// model of the definition holds both at `application`. A conditional ceil equation (one with a
/// `requires`) is not checked.
///
/// A step that showed a right-hand side defined through such a lemma (at load, or by deciding its
/// definedness obligations) rests on it, so where the lemma is false the step's commitment is the
/// lemma's, and the record names it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ContradictedCeilEquation {
    /// The ceil equation's `UNIQUE_ID`.
    pub rule_id: String,
    pub label: Option<String>,
    /// Where the ceil equation is written (its first origin), when the KORE carries it.
    pub origin: Option<RuleOrigin>,
    /// The application the ceil equation states defined, with its arguments simplified.
    pub application: Term,
    /// The undefined term the simplification of the equation's result reached, or the term at
    /// which it was found `\bottom` otherwise (`application` itself when the equation's own
    /// result is `\bottom`; where a hook gave `application` no value, the term that hook's
    /// evaluation reported undefined).
    pub undefined_term: Term,
    /// The ceil equation is a claim no site applies: it carries `simplification`, so by
    /// kk:t217 it is a claim and not a sentence of the theory, and no decider proves it at its
    /// head: at an unhooked head none does, at a hooked one no row of
    /// `builtin::HOST_HOOK_DOMAINS` decides it (`definedness::ceil_claim_gate`, withheld; a8
    /// Q51, Q-M3). The record is then a diagnostic about the text alone: no step rests on the claim,
    /// since none applied it, and the claim is no sentence whose falsity could bear on whether
    /// the text has a model, so the record bears on no verdict of the run or of the text (a8
    /// ruling A, 2026-12-04).
    ///
    /// Known limit (accepted, a8 2026-12-04): a withheld claim is checked only where its right
    /// side is `\top` as written. A guarded claim, one whose right side is `\top` at the
    /// application only once its condition is simplified, is found through the ceil theory's
    /// gated walk (`definedness::ceil_equations_stating_defined`, by `ceil_theory_instance`),
    /// which sets every withheld claim aside, so it is never checked: a false guarded claim goes
    /// unreported. Nothing rests on it, since no site applies it.
    pub withheld_claim: bool,
    /// The ceil equation is an axiom: it carries no `simplification`, so it is no claim but a
    /// sentence of the theory, true in every model (kk:t217-simp-ens [ruling.kore]: read without
    /// the attribute, the ceil sentence and the equations are axioms of one theory), and every
    /// site applies it as written (`definedness::ceil_claim_gate`'s `Axiom`, the readers' own
    /// clause). Its refutation at an instance that exists then leaves the text no model, a
    /// question of the whole text, not of the run's path alone. Never set together with
    /// [`Self::withheld_claim`].
    pub axiom: bool,
}

impl ContradictedCeilEquation {
    pub(crate) fn new(
        definition: &crate::definition::BackendDefinition,
        rule: &RewriteRule,
        application: Term,
        undefined_term: Term,
    ) -> Self {
        let gate = crate::definedness::ceil_claim_gate(definition, rule);
        Self {
            rule_id: rule.attributes.unique_id.clone(),
            label: rule.attributes.label.clone(),
            origin: rule.attributes.origins.first().cloned(),
            application,
            undefined_term,
            withheld_claim: gate.withheld(),
            axiom: gate.axiom(),
        }
    }
}

/// A rewrite rule's `preserves-definedness` claim refuted at one instance: the attribute claims
/// that the result term is defined wherever the left-hand side and the `requires` hold, so a
/// step that applied the rule (its match and its `requires` held on a defined state) and whose
/// result term the normalization found `\bottom`, by any route (an undefined builtin
/// application, an equation whose own result is `\bottom`), shows the claim false there, when
/// the premises were decided rather than carried ([`ContradictedClaim::ground`]). The
/// definedness of a disjunctive right-hand side is the disjunction of its alternatives', so
/// such a rule is named only when every alternative's result is `\bottom`. An `ensures` and a
/// condition the step carries are no part of the result term, so their failures refute nothing
/// of it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ContradictedPreservation {
    /// The rule's `UNIQUE_ID`.
    pub rule_id: String,
    pub label: Option<String>,
    /// Where the rule is written (its first origin), when the KORE carries it.
    pub origin: Option<RuleOrigin>,
    /// The rule's result term as the step built it (for a disjunctive right-hand side, its first
    /// alternative; for a `#Bottom` right-hand side, which builds none, the configuration the
    /// step applied to).
    pub instance: Term,
    /// The undefined term the normalization of `instance` reached: a subterm of it, or of a
    /// callee's equation result; where the normalization found `\bottom` otherwise (for a
    /// `#Bottom` right-hand side, the configuration the step applied to).
    pub undefined_term: Term,
}

/// A rewrite rule by the parts a report names it by, and whether it claims that its result term
/// is defined (`claims_defined_result`), the claim a normalization of its result can refute
/// (`note_contradicted_preservation`). One per rule, shared by every step that names it
/// (`RuleIdentity::of`).
#[derive(Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct RuleIdentity {
    /// The rule's `UNIQUE_ID`.
    pub unique_id: String,
    pub label: Option<String>,
    /// Where the rule is written (its first origin), when the KORE carries it.
    pub origin: Option<RuleOrigin>,
    /// Whether one successor's normalization can refute the rule's `preserves-definedness`
    /// ([`claims_defined_result`]), a function of the rule.
    pub(crate) claims_defined_result: bool,
    /// Whether the rule's left side holds a set variable, so that a step through it has its
    /// diagonal successors and, in other models, others (the registry row
    /// rewrite-free-set-variable, `rewrite::step::with_set_variable_alternative`); a function of
    /// the rule.
    pub(crate) binds_set_variable: bool,
}

impl RuleIdentity {
    fn new(rule: &RewriteRule) -> Self {
        Self {
            unique_id: rule.attributes.unique_id.clone(),
            label: rule.attributes.label.clone(),
            origin: rule.attributes.origins.first().cloned(),
            claims_defined_result: claims_defined_result(rule),
            binds_set_variable: crate::definedness::holds_set_variable(&rule.lhs),
        }
    }

    /// `rule`'s identity, built at its first use and then shared: a rule attempt, an applied
    /// candidate, its successor's producer and each rule scope of a step name the rule, so a
    /// step would otherwise copy its id, label and origin several times.
    pub(crate) fn of(rule: &RewriteRule) -> Arc<Self> {
        let identity = rule
            .computed_attributes
            .identity
            .0
            .get_or_init(|| Arc::new(Self::new(rule)));
        debug_assert_eq!(
            **identity,
            Self::new(rule),
            "a rule's shared identity is the one its attributes give"
        );
        Arc::clone(identity)
    }
}

/// A rule's [`RuleIdentity`] once it has been built (`RuleIdentity::of`): derived data, so it
/// takes no part in the rule's equality, and a clone of the rule starts without it, since a
/// clone may be changed before it is used.
#[derive(Default)]
pub struct RuleIdentityCell(std::sync::OnceLock<Arc<RuleIdentity>>);

impl RuleIdentityCell {
    /// A cell holding this one's identity, if built, for a rule that names the same rule.
    pub(crate) fn sharing(&self) -> Self {
        let cell = Self::default();
        if let Some(identity) = self.0.get() {
            let _ = cell.0.set(Arc::clone(identity));
        }
        cell
    }
}

impl Clone for RuleIdentityCell {
    fn clone(&self) -> Self {
        Self::default()
    }
}

impl PartialEq for RuleIdentityCell {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl Eq for RuleIdentityCell {}

impl std::fmt::Debug for RuleIdentityCell {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("RuleIdentityCell")
    }
}

/// A rule as the work of one of its steps names it: its shared [`RuleIdentity`], whose fields it
/// reads as its own, and what that step's work depended on.
#[derive(Clone, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ObservingRule {
    identity: Arc<RuleIdentity>,
    /// For the normalization of a successor a step built, whether the step's attempt depended on
    /// something that may differ between models ([`Dependence`]): the work that decided its
    /// premises, which a record of the rule's claim rests on too.
    pub(crate) premises_depend: Dependence,
}

impl std::ops::Deref for ObservingRule {
    type Target = RuleIdentity;

    fn deref(&self) -> &RuleIdentity {
        &self.identity
    }
}

/// The parts that name the rule; `premises_depend` is a fact of one step's work, not of the
/// rule.
impl std::fmt::Debug for ObservingRule {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("ObservingRule")
            .field("unique_id", &self.unique_id)
            .field("label", &self.label)
            .field("origin", &self.origin)
            .field("claims_defined_result", &self.claims_defined_result)
            .finish()
    }
}

/// Whether some work depended on something that may differ between models of the definition: it
/// noted a path fact other than a ground record ([`State::depends_since`]). A fact of the work that
/// carries it, not of the value that carries it: every comparison ignores it, so two steps of one
/// rule, or two equal successors, are equal whatever their work noted.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Dependence(pub(crate) bool);

impl PartialEq for Dependence {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl Eq for Dependence {}

impl PartialOrd for Dependence {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Dependence {
    fn cmp(&self, _other: &Self) -> Ordering {
        Ordering::Equal
    }
}

impl Hash for Dependence {
    fn hash<H: Hasher>(&self, _state: &mut H) {}
}

/// Whether `rule` is declared `preserves-definedness` (the author's claim, as written,
/// `RuleAttributes::preserves_definedness`, not the load's `definedness_discharged`) with one
/// right-hand side term, so that one successor's result found `\bottom` refutes the claim. The
/// definedness of a disjunctive right-hand side is the disjunction of its alternatives'
/// definedness, so its claim is refuted only when every alternative is found `\bottom`, which
/// the step that builds them all decides (`rewrite::apply`).
pub(crate) fn claims_defined_result(rule: &RewriteRule) -> bool {
    rule.attributes.preserves_definedness && matches!(rule.rhs, RuleRhs::Term(_))
}

impl ObservingRule {
    /// The rule as a record names it: without what one step's work depended on.
    fn named(&self) -> Self {
        Self {
            premises_depend: Dependence::default(),
            ..self.clone()
        }
    }

    pub(crate) fn of(rule: &RewriteRule) -> Self {
        Self::with(RuleIdentity::of(rule), Dependence::default())
    }

    /// The rule `identity`, as the work of a step that depended on `premises_depend` names it.
    pub(crate) fn with(identity: Arc<RuleIdentity>, premises_depend: Dependence) -> Self {
        Self {
            identity,
            premises_depend,
        }
    }
}

/// What tells two claims apart: for a `total` claim everything but the equation's attributes,
/// which its id and origin fix; for a `preserves-definedness` or ceil-equation claim every field.
#[derive(Eq, Hash, Ord, PartialEq, PartialOrd)]
enum ClaimPart<'a> {
    Total(
        &'a Term,
        &'a str,
        Option<&'a str>,
        Option<&'a RuleOrigin>,
        &'a Term,
    ),
    PreservesDefinedness(
        &'a str,
        Option<&'a str>,
        Option<&'a RuleOrigin>,
        &'a Term,
        &'a Term,
    ),
    CeilEquation(
        &'a str,
        Option<&'a str>,
        Option<&'a RuleOrigin>,
        &'a Term,
        &'a Term,
    ),
    EquationTie(&'a ContradictedTie),
}

/// What tells two records apart: the claim, the observing rule, groundness and who observed it.
type ClaimKey<'a> = (ClaimPart<'a>, &'a Option<ObservingRule>, bool, ObservedIn);

impl ContradictedClaim {
    fn key(&self) -> ClaimKey<'_> {
        let claim = match &self.claim {
            Claim::Total(total) => ClaimPart::Total(
                &total.application,
                &total.rule_id,
                total.label.as_deref(),
                total.origin.as_ref(),
                &total.undefined_term,
            ),
            Claim::PreservesDefinedness(preservation) => ClaimPart::PreservesDefinedness(
                &preservation.rule_id,
                preservation.label.as_deref(),
                preservation.origin.as_ref(),
                &preservation.instance,
                &preservation.undefined_term,
            ),
            Claim::CeilEquation(ceil) => ClaimPart::CeilEquation(
                &ceil.rule_id,
                ceil.label.as_deref(),
                ceil.origin.as_ref(),
                &ceil.application,
                &ceil.undefined_term,
            ),
            Claim::EquationTie(tie) => ClaimPart::EquationTie(tie),
        };
        (claim, &self.rule, self.ground, self.observed_in)
    }

    /// The contradicted `total` application, when the claim is one.
    pub fn total(&self) -> Option<&ContradictedTotal> {
        match &self.claim {
            Claim::Total(total) => Some(&**total),
            Claim::PreservesDefinedness(_) | Claim::CeilEquation(_) | Claim::EquationTie(_) => None,
        }
    }

    /// The contradicted `preserves-definedness` claim, when the claim is one.
    pub fn preservation(&self) -> Option<&ContradictedPreservation> {
        match &self.claim {
            Claim::PreservesDefinedness(preservation) => Some(preservation),
            Claim::Total(_) | Claim::CeilEquation(_) | Claim::EquationTie(_) => None,
        }
    }

    /// The contradicted ceil equation, when the claim is one.
    pub fn ceil_equation(&self) -> Option<&ContradictedCeilEquation> {
        match &self.claim {
            Claim::CeilEquation(ceil) => Some(ceil),
            Claim::Total(_) | Claim::PreservesDefinedness(_) | Claim::EquationTie(_) => None,
        }
    }

    /// The tie of two equations of one priority group, when the claim is one.
    pub fn equation_tie(&self) -> Option<&ContradictedTie> {
        match &self.claim {
            Claim::EquationTie(tie) => Some(tie),
            Claim::Total(_) | Claim::PreservesDefinedness(_) | Claim::CeilEquation(_) => None,
        }
    }
}

impl PartialEq for ContradictedClaim {
    fn eq(&self, other: &Self) -> bool {
        self.key() == other.key()
    }
}

impl Eq for ContradictedClaim {}

impl PartialOrd for ContradictedClaim {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for ContradictedClaim {
    fn cmp(&self, other: &Self) -> Ordering {
        self.key().cmp(&other.key())
    }
}

impl Hash for ContradictedClaim {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.key().hash(state);
    }
}

/// A hook application left unevaluated, by its hook and why, and who met it.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct UnevaluatedHook {
    pub hook: String,
    pub reason: UnsupportedHookReason,
    /// Whether the definition's load or the run that reports it met the application.
    pub observed_in: ObservedIn,
}

/// What k-rust found of the definedness of an operand a short-circuiting reading skips
/// ([`ShortCircuitReading::outcome`]).
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum ReadingOutcome {
    /// The operand is `\bottom`, so the strict application is: a reading that skips the
    /// operand gives the value the deciding operand determines.
    Undefined,
    /// k-rust kept the operand's definedness as an open condition (an open deferred atom, a
    /// `\ceil` obligation, or an application left as written while its deciding operand is not a
    /// literal): on an instance where it fails the strict application is `\bottom`.
    Undecided,
}

/// A place where an evaluation used the strict definedness of an operand that a
/// short-circuiting reading skips, and that definedness was not established: a fact of the run
/// only ([`PathFact::on_paths`]).
///
/// The strict reading is k-rust's: every application is strict, so `#if`, `andThenBool`,
/// `orElseBool`, `andBool`, `orBool` and `impliesBool` are `\bottom` wherever an operand is.
/// A short-circuiting reading evaluates the deciding (left) operand and, once it decides the
/// value, skips the operand after it: the branch a decided `#if` does not select, and the right
/// operand of `andThenBool` and `andBool` after `false`, of `orElseBool` and `orBool` after
/// `true`, and of `impliesBool` after `false`. Both readings evaluate the deciding operand, so
/// they differ at an application only where the skipped operand is undefined; an evaluation
/// notes the reading at every place where k-rust decides such an operand's definedness and does
/// not find it defined (`note_short_circuit_reading`), and withdraws one that rests on deferred
/// atoms alone once they are decided defined with no assumption ([`Self::rests_on`],
/// [`establish_defined`]). The record's guarantee is stated in docs/compatibility.md,
/// "Short-circuit readings".
///
/// Two readings are one record when they agree on every field but `operand`, an example of the
/// operand, so the record is bounded by the operators, heads and rules of the definition, not by
/// the instances a run meets.
#[derive(Clone, Debug)]
#[non_exhaustive]
pub struct ShortCircuitReading {
    /// The hook of the application whose operand it is (`KEQUAL.ite`, `BOOL.andThen`,
    /// `BOOL.orElse`, `BOOL.and`, `BOOL.or`, `BOOL.implies`); `None` where the reading is the
    /// decision of a deferred atom, which does not know its operator.
    pub operator: Option<Arc<str>>,
    pub outcome: ReadingOutcome,
    /// The symbol at the root of `operand`; `None` for a variable, a domain value, a collection,
    /// an injection or a term-level conjunction.
    pub head: Option<Arc<str>>,
    /// One instance of the operand found undefined or left undecided: the operand itself, or,
    /// for a deferred atom's decision, the subterm of it whose definedness k-rust decided (the
    /// atom's subject). Not part of the record's identity.
    pub operand: Term,
    /// The operand as the application wrote it, before its simplification, where that differs
    /// from `operand` (the right operand of `andBool`, `orBool` or `impliesBool`, whose
    /// simplified result is `operand`); `None` where they agree or the site has no other. Terms
    /// carry no source position, so this is how the site is found. An example, as `operand` is:
    /// not part of the record's identity.
    pub written: Option<Term>,
    /// The subject of the definedness atom left open that made the reading `undecided`: the first
    /// `\ceil` or deferred `Defined` atom of the operand's result that k-rust did not decide, or
    /// of its walk that the path does not state. `None` for an `undefined` reading, and where
    /// the open condition is no definedness atom. An example: not part of the record's identity.
    pub open_atom: Option<Term>,
    /// The subjects of the deferred `Defined` atoms that alone made an `undecided` reading of a
    /// strict connective's operand: every condition the operand's result conjoins, where each is
    /// such an atom; `None` where the reading rests on anything else (a `\ceil`, another
    /// condition, a partial application left as written, an undefined operand). Such a reading is
    /// withdrawn from the run record once each of these atoms is decided `\top` with no
    /// assumption ([`establish_defined`]): the operand is then defined, so the connective's value
    /// does not depend on whether a reading skips it. An example, as `open_atom` is: not part of
    /// the record's identity.
    pub rests_on: Option<Arc<[Term]>>,
    /// The rewrite rule whose work used the definedness: its attempt or its successor's
    /// normalization ([`observed_by`]), and, for an evaluation a memo served, the rule whose work
    /// it was served to ([`replay`]). `None` for work outside every rule's scope (an initial
    /// state's normalization, the parts of a step no one rule's attempt or successor owns, such
    /// as a remainder's or a leaf's constraints, the load), which no one rule is answerable for.
    ///
    /// A term the work put in a state is not always simplified again where later work reads it:
    /// a ground term the simplifier marked `evaluated` (no equation applies to it) is skipped.
    /// The reading its simplification noted then stays under the rule whose work put it in the
    /// state (its successor's normalization), or under none for the initial state, and is not
    /// listed again under the rule whose work reads it; that later work rests on the state the
    /// earlier work produced.
    pub rule: Option<ObservingRule>,
    /// Whether the definition's load or the run that reports it noted it.
    pub observed_in: ObservedIn,
}

/// What tells two readings apart: every field but the operand.
type ReadingKey<'a> = (
    Option<&'a str>,
    ReadingOutcome,
    Option<&'a str>,
    &'a Option<ObservingRule>,
    ObservedIn,
);

impl ShortCircuitReading {
    fn key(&self) -> ReadingKey<'_> {
        (
            self.operator.as_deref(),
            self.outcome,
            self.head.as_deref(),
            &self.rule,
            self.observed_in,
        )
    }
}

impl PartialEq for ShortCircuitReading {
    fn eq(&self, other: &Self) -> bool {
        self.key() == other.key()
    }
}

impl Eq for ShortCircuitReading {}

impl PartialOrd for ShortCircuitReading {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for ShortCircuitReading {
    fn cmp(&self, other: &Self) -> Ordering {
        self.key().cmp(&other.key())
    }
}

impl Hash for ShortCircuitReading {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.key().hash(state);
    }
}

/// The run-level lists a result reports of the facts of the run that are not chosen values:
/// each distinct one once, in first-observed order, with an unsupported hook that is also an
/// allowance refusal listed as the refusal only. A result builds them from its definition's load
/// record followed by its run's record, so a fact both observed is listed once for each
/// ([`ObservedIn`]).
#[derive(Debug, Default)]
pub(crate) struct RunRecord {
    pub(crate) contradicted_claims: Vec<ContradictedClaim>,
    pub(crate) allowance_refusals: Vec<UnevaluatedHook>,
    pub(crate) unsupported_hooks: Vec<UnevaluatedHook>,
    pub(crate) short_circuit_readings: Vec<ShortCircuitReading>,
    /// Every reading of an open parameter the run took, on a path to a result or not (the work
    /// that decided a search's end included), sorted, each once.
    pub(crate) readings: Vec<crate::open_point::ParameterReading>,
}

impl RunRecord {
    pub(crate) fn of<'a>(facts: impl IntoIterator<Item = &'a PathFact>) -> Self {
        let mut record = Self::default();
        let mut unsupported = Vec::new();
        let mut readings = BTreeSet::new();
        for fact in facts {
            match fact {
                PathFact::ChosenValue(_) => {}
                PathFact::ParameterReading(reading) => {
                    readings.insert(*reading);
                }
                PathFact::ContradictedClaim(claim) => {
                    if !record.contradicted_claims.contains(claim) {
                        record
                            .contradicted_claims
                            .push(ContradictedClaim::clone(claim));
                    }
                }
                PathFact::AllowanceRefusal(refusal) => {
                    if !record.allowance_refusals.contains(refusal) {
                        record.allowance_refusals.push(refusal.clone());
                    }
                }
                PathFact::UnsupportedHook(hook) => {
                    if !unsupported.contains(hook) {
                        unsupported.push(hook.clone());
                    }
                }
                PathFact::ShortCircuitReading(reading) => {
                    if !record.short_circuit_readings.contains(reading) {
                        record
                            .short_circuit_readings
                            .push(ShortCircuitReading::clone(reading));
                    }
                }
            }
        }
        record.unsupported_hooks = unsupported
            .into_iter()
            .filter(|hook| !record.allowance_refusals.contains(hook))
            .collect();
        record.readings = readings.into_iter().collect();
        record
    }
}

/// A set of facts, in their order (hook, then class).
pub(crate) type FactSet = BTreeSet<PathFact>;

/// What a [`collect`] scope noted: `shared`, outside every candidate-owned scope inside it, and
/// `owned`, inside one. A parameter reading noted inside one is in both (`State::close`).
#[derive(Debug, Default)]
pub(crate) struct Facts {
    pub(crate) shared: FactSet,
    pub(crate) owned: FactSet,
}

impl Facts {
    /// Every fact, shared or owned.
    pub(crate) fn all(&self) -> FactSet {
        if self.owned.is_empty() {
            return self.shared.clone();
        }
        if self.shared.is_empty() {
            return self.owned.clone();
        }
        self.shared.union(&self.owned).cloned().collect()
    }

    /// Whether nothing was noted.
    fn is_empty(&self) -> bool {
        self.shared.is_empty() && self.owned.is_empty()
    }
}

/// The facts as diagnostics, in their order.
pub(crate) fn diagnostics<'a>(
    facts: impl IntoIterator<Item = &'a PathFact>,
) -> Vec<BackendDiagnostic> {
    facts.into_iter().filter_map(PathFact::diagnostic).collect()
}

/// The facts among `diagnostics`.
pub(crate) fn of_diagnostics<'a>(
    diagnostics: impl IntoIterator<Item = &'a BackendDiagnostic>,
) -> FactSet {
    diagnostics
        .into_iter()
        .filter_map(PathFact::of_diagnostic)
        .collect()
}

struct Sink {
    facts: Facts,
    /// A candidate-owned scope ([`owned`]): its facts go to the enclosing `owned`.
    owned: bool,
}

/// The work of one rule under way ([`observed_by`]): the rule, or `None` for work of no rule's,
/// and the point at which its work began, from which a record it observes asks what that work
/// depended on ([`ground`]).
struct RuleScope {
    rule: Option<ObservingRule>,
    start: Marker,
}

#[derive(Default)]
struct State {
    sinks: Vec<Sink>,
    suspended: bool,
    /// Inside [`aside`]: notes are stamped and go nowhere.
    aside: bool,
    /// The rules whose work is under way, innermost last ([`observed_by`]).
    rules: Vec<RuleScope>,
    run: Option<Vec<PathFact>>,
    /// The number of notes made while something was open.
    sequence: u64,
    /// Each distinct fact noted, with the sequence number of its latest note.
    stamps: Vec<(PathFact, u64)>,
    /// The subjects of deferred `Defined` atoms decided `\top` with no assumption
    /// ([`establish_defined`]), cleared once nothing is open, so that no later run, perhaps of
    /// another definition, reads them.
    established: Vec<Term>,
    /// What each short-circuit reading the open record received rests on ([`Support`]), one
    /// entry per reading as the record counts readings (every field but the examples).
    supports: Vec<(ShortCircuitReading, Support)>,
    /// The index in `stamps` of the fact noted last, tried before the scan: work notes one
    /// reading many times in a row. Never stale in effect: `stamps` holds each fact once, so
    /// the entry there, if equal to the fact noted, is that fact's entry, whatever was cleared
    /// or pushed since.
    last_stamped: usize,
}

impl State {
    fn is_open(&self) -> bool {
        !self.sinks.is_empty() || self.run.is_some()
    }

    /// Whether a fact that makes work dependent ([`PathFact::makes_dependent`]) was noted since
    /// `marker`, suspended or aside included.
    fn depends_since(&self, marker: Marker) -> bool {
        self.stamps
            .iter()
            .any(|(fact, stamp)| *stamp > marker.0 && fact.makes_dependent())
    }

    /// The innermost rule whose work is under way, as a record names it; `None` when no rule's
    /// work is ([`observed_by`]).
    fn innermost_rule(&self) -> Option<ObservingRule> {
        self.rules
            .last()
            .and_then(|scope| scope.rule.as_ref().map(ObservingRule::named))
    }

    /// Whether the work of the innermost rule under way depended on something that may differ
    /// between models: since it began, or, for a successor's normalization, in the step that
    /// built the successor (`ObservingRule::premises_depend`).
    fn rule_work_depends(&self) -> bool {
        self.rules.last().is_some_and(|scope| {
            scope
                .rule
                .as_ref()
                .is_some_and(|rule| rule.premises_depend.0)
                || self.depends_since(scope.start)
        })
    }

    /// Note `fact`; returns it when it is a fact of an open run noted outside every phase of the
    /// run, which only the run record receives, so that the caller can report the stray note once
    /// the state is no longer borrowed.
    fn note(&mut self, fact: PathFact) -> Option<PathFact> {
        // A reading resting only on atoms already decided `\top` with no assumption is no
        // reading: the operand is defined wherever the note was made (a memo replaying it
        // included).
        if let PathFact::ShortCircuitReading(reading) = &fact
            && reading
                .rests_on
                .as_deref()
                .is_some_and(|atoms| atoms.iter().all(|atom| self.established.contains(atom)))
        {
            return None;
        }
        self.sequence += 1;
        let sequence = self.sequence;
        let last = self.last_stamped;
        let found = if self
            .stamps
            .get(last)
            .is_some_and(|(stamped, _)| *stamped == fact)
        {
            Some(last)
        } else {
            self.stamps.iter().position(|(stamped, _)| *stamped == fact)
        };
        self.last_stamped = found.unwrap_or(self.stamps.len());
        match found.map(|index| &mut self.stamps[index]) {
            Some((stamped, stamp)) => {
                // Equal chosen values may differ in `defined` (one hook declared at a `total` and
                // at a partial symbol). A memo learns the stamped copy (`since`) and replays it
                // anywhere, suspended evaluations included, so the stamp keeps open definedness
                // once any equal fact had it: the copy whose replay still notes the mark.
                if let (PathFact::ChosenValue(kept), PathFact::ChosenValue(noted)) =
                    (&mut *stamped, &fact)
                    && !noted.defined
                {
                    kept.defined = false;
                }
                *stamp = sequence;
            }
            None => self.stamps.push((fact.clone(), sequence)),
        }
        if self.aside || (self.suspended && fact.suspends()) {
            return None;
        }
        if let PathFact::ShortCircuitReading(reading) = &fact
            && self.run.is_some()
        {
            self.support(reading);
        }
        let on_paths = fact.on_paths();
        let stray = (on_paths && self.run.is_some() && self.sinks.is_empty()).then(|| fact.clone());
        // The run's last fact first: a fact noted again right after itself needs no scan.
        if let Some(run) = &mut self.run
            && run.last() != Some(&fact)
            && !run.contains(&fact)
        {
            run.push(fact.clone());
        }
        if on_paths && let Some(sink) = self.sinks.last_mut() {
            sink.facts.shared.insert(fact);
        }
        stray
    }

    /// Record what `reading`, noted or merged to the open record, rests on: its atoms where it
    /// rests on deferred atoms alone, so that it is withdrawn once all of them are decided (and
    /// every other note of the same reading's too), and pinned otherwise, never to be withdrawn.
    /// A reading the open record already holds with no entry here (its entry was cleared while
    /// the record was detached, `without_run_record`) is pinned: what it rested on is unknown.
    fn support(&mut self, reading: &ShortCircuitReading) {
        let index = match self.supports.iter().position(|(kept, _)| kept == reading) {
            Some(index) => index,
            None => {
                let held = self.run.as_ref().is_some_and(|run| {
                    run.iter().any(|fact| {
                        matches!(fact, PathFact::ShortCircuitReading(kept) if **kept == *reading)
                    })
                });
                let support = if held {
                    Support::Pinned
                } else {
                    Support::Atoms(Vec::new())
                };
                self.supports.push((reading.clone(), support));
                self.supports.len() - 1
            }
        };
        let support = &mut self.supports[index].1;
        match (&mut *support, &reading.rests_on) {
            (Support::Pinned, _) => {}
            (Support::Atoms(_), None) => *support = Support::Pinned,
            (Support::Atoms(sets), Some(atoms)) => {
                if !sets.contains(atoms) {
                    sets.push(atoms.clone());
                }
            }
        }
    }

    /// Record that `subject`'s deferred atom was decided `\top` with no assumption, and withdraw
    /// from the open record every reading whose every note rests on atoms so decided.
    fn establish(&mut self, subject: &Term) {
        if self.established.contains(subject) {
            return;
        }
        self.established.push(subject.clone());
        let established = &self.established;
        let mut withdrawn = Vec::new();
        self.supports.retain(|(reading, support)| match support {
            Support::Atoms(sets)
                if !sets.is_empty()
                    && sets
                        .iter()
                        .all(|atoms| atoms.iter().all(|atom| established.contains(atom))) =>
            {
                withdrawn.push(reading.clone());
                false
            }
            _ => true,
        });
        if let Some(run) = &mut self.run
            && !withdrawn.is_empty()
        {
            run.retain(|fact| {
                !matches!(fact, PathFact::ShortCircuitReading(reading)
                    if withdrawn.contains(reading))
            });
        }
    }

    /// Append each of `facts`, an inner record's, to the open record once, each reading's
    /// support recorded ([`Self::support`]); nothing where no record is open.
    fn merge_into_run(&mut self, facts: &[PathFact]) {
        if self.run.is_none() {
            return;
        }
        for fact in facts {
            if let PathFact::ShortCircuitReading(reading) = fact {
                self.support(reading);
            }
            if let Some(run) = &mut self.run
                && !run.contains(fact)
            {
                run.push(fact.clone());
            }
        }
    }

    fn close(&mut self) -> Sink {
        let sink = self.sinks.pop().expect("a collection is closed once");
        // A collection that noted nothing hands nothing on, which is what nearly every one of a
        // step's collections does.
        if !sink.facts.is_empty()
            && let Some(enclosing) = self.sinks.last_mut()
        {
            if sink.owned {
                let facts = sink.facts.all();
                // A reading taken in a candidate's own work is also the enclosing phase's: the
                // step that tried the candidate has the successors it has under that reading
                // (whether the candidate is one, or has a value at all, rests on it), so every
                // successor's path rests on it, a sibling candidate's included, and so does the
                // path of a step that gives no successor.
                enclosing.facts.shared.extend(
                    facts
                        .iter()
                        .filter(|fact| matches!(fact, PathFact::ParameterReading(_)))
                        .cloned(),
                );
                enclosing.facts.owned.extend(facts);
            } else {
                enclosing
                    .facts
                    .shared
                    .extend(sink.facts.shared.iter().cloned());
                enclosing
                    .facts
                    .owned
                    .extend(sink.facts.owned.iter().cloned());
            }
        }
        if !self.is_open() {
            self.stamps.clear();
        }
        sink
    }
}

thread_local! {
    /// Whether a collection or a run record is open, so that a note has somewhere to go.
    static OPEN: Cell<bool> = const { Cell::new(false) };
    static STATE: RefCell<State> = RefCell::new(State::default());
}

fn with_state<T>(action: impl FnOnce(&mut State) -> T) -> T {
    STATE.with_borrow_mut(|state| {
        let result = action(state);
        let open = state.is_open();
        if !open {
            state.established.clear();
            state.supports.clear();
        }
        OPEN.set(open);
        result
    })
}

/// Whether a note has somewhere to go: a collection or a run record is open, so that work done
/// only to note a fact is worth doing.
pub(crate) fn is_open() -> bool {
    OPEN.get()
}

#[cfg(feature = "test-switches")]
thread_local! {
    /// Whether this thread checks claims ([`without_claim_checks`]).
    static CLAIM_CHECKS: Cell<bool> = const { Cell::new(true) };
}

/// Run `action` with the claim checks turned off on this thread: no contradicted claim is noted,
/// and none of the work done only to find one runs (where a result term or an equation's result
/// was found `\bottom`, the normalization of a disjunctive right-hand side's alternatives, the
/// instance of a ceil equation, the prelude's included, at an application an equation or a hook
/// found `\bottom`). A
/// claim attribute's check observes and decides nothing, so every result must be the same apart
/// from the records; tests compare the two. Only with the `test-switches` feature, which no
/// normal build enables.
#[cfg(feature = "test-switches")]
pub fn without_claim_checks<T>(action: impl FnOnce() -> T) -> T {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            CLAIM_CHECKS.set(self.0);
        }
    }
    let _restore = Restore(CLAIM_CHECKS.replace(false));
    action()
}

/// Whether claims are checked: always, except under `without_claim_checks` (feature
/// `test-switches`). The bookkeeping that serves only the check (`simplify::FoundBottom`) runs
/// only then.
#[inline(always)]
pub(crate) fn claims_checked() -> bool {
    #[cfg(feature = "test-switches")]
    {
        CLAIM_CHECKS.get()
    }
    #[cfg(not(feature = "test-switches"))]
    {
        true
    }
}

/// Whether a contradicted claim found now would be noted: claims are checked
/// ([`claims_checked`]) and a note has somewhere to go ([`is_open`]). Work done only to find one
/// runs only then.
#[inline]
pub(crate) fn checking_claims() -> bool {
    is_open() && claims_checked()
}

/// Note `fact`: it reaches the innermost open collection and the run record, unless notes are
/// suspended.
pub(crate) fn note(fact: PathFact) {
    if !OPEN.get() {
        return;
    }
    let stray = with_state(|state| state.note(fact));
    report_stray(stray);
}

/// Whether a record of a claim contradicted at `application` is
/// [`ground`](ContradictedClaim::ground): the application is variable-free, the work that found
/// it `\bottom` assumed nothing but `\top` (`unassumed`), and that work depended on nothing that
/// may differ between models of the definition (`depends` is false: it noted no path fact of any
/// kind but ground records and short-circuit readings, [`PathFact::makes_dependent`]). Every dependence on a model, a value the
/// definition leaves open or anything else, is a path fact where it arises (this module's
/// guarantee), so this one test covers them all. A ground record the work observed is no such
/// dependence: the work that found it depended on nothing, and anything else the enclosing work
/// depended on is a fact or an assumption of its own.
fn ground(application: &Term, unassumed: bool, depends: bool) -> bool {
    unassumed && !depends && application.attributes().variables.is_empty()
}

/// Note that an equation or a hook reduced `total`, an application of a symbol declared `total`
/// (or one whose one value rests on `functional{}()` alone) to defined arguments, to bottom: a
/// contradicted claim, observed by the innermost rule whose work is under way
/// ([`observed_by`]). `depends` says whether the work that found it, from just before the
/// equation was selected for the application, depended on something that may differ between
/// models ([`depends_since`]), and `unconditional` whether it ran under no assumption other than
/// `\top` (no known predicate and no path condition); the record is [`ground`] by them. The
/// arguments' own evaluation is no part of that work: the claim is about the application as it
/// is, whatever built it. `depends` is read before the claim's own value count is asked: a
/// reading the one value rests on (kk:t397's `functional-axiom`) is recorded on the path, and
/// the record holds under it, as a tie's record holds under the readings its decision rests on
/// ([`note_equation_tie`]).
pub(crate) fn note_contradicted_total_depending(
    total: &ContradictedTotal,
    unconditional: bool,
    depends: bool,
) {
    if !checking_claims() {
        return;
    }
    let rule = STATE.with_borrow(State::innermost_rule);
    note(PathFact::ContradictedClaim(Box::new(ContradictedClaim {
        ground: ground(&total.application, unconditional, depends),
        claim: Claim::Total(Box::new(total.clone())),
        rule,
        observed_in: ObservedIn::Run,
    })));
}

/// Note that an equation reduced `ceil.application`, an application an unconditional ceil
/// equation states defined, to bottom: a contradicted claim, observed by the innermost rule whose
/// work is under way ([`observed_by`]), and [`ground`] by the same test as a `total` record
/// ([`note_contradicted_total_depending`]): the work from `from`, just before the equation was selected for
/// the application, and `unconditional`, whether it ran under no assumption other than `\top`.
pub(crate) fn note_contradicted_ceil_equation(
    ceil: ContradictedCeilEquation,
    unconditional: bool,
    from: Marker,
) {
    if !checking_claims() {
        return;
    }
    let (rule, depends) =
        STATE.with_borrow(|state| (state.innermost_rule(), state.depends_since(from)));
    note(PathFact::ContradictedClaim(Box::new(ContradictedClaim {
        ground: ground(&ceil.application, unconditional, depends),
        claim: Claim::CeilEquation(ceil),
        rule,
        observed_in: ObservedIn::Run,
    })));
}

/// Whether the work from `from` on depended on something that may differ between models
/// ([`PathFact::makes_dependent`]), for a record whose groundness is fixed before a reading the
/// record itself rests on is taken ([`note_equation_tie`]).
pub(crate) fn depends_since(from: Marker) -> bool {
    STATE.with_borrow(|state| state.depends_since(from))
}

/// [`depends_since`], except that a reading of `point` noted since `from` is no dependence: for
/// a record that rests on that reading itself, taken inside the work rather than after it, so
/// that the record holds under the reading, recorded on the path as a fact of its own
/// ([`note_equation_tie`]'s ground; `simplify::found_root_bottom`'s refuted `ensures`).
pub(crate) fn depends_since_beside(from: Marker, point: crate::open_point::OpenPoint) -> bool {
    STATE.with_borrow(|state| {
        state.stamps.iter().any(|(fact, stamp)| {
            *stamp > from.0
                && fact.makes_dependent()
                && !matches!(
                    fact,
                    PathFact::ParameterReading(reading)
                        if reading.parameter == point.parameter_name()
                )
        })
    })
}

/// [`depends_since`], where a reading taken since `from` that states the outcome it gives
/// (any reading but `rest` and krust's own picks: a decided reading the run records, or a named
/// one it runs under) is no dependence: it is recorded on the path as a fact of its own, and a
/// record found under it holds under it, as the readings [`note_equation_tie`] and
/// `simplify::claimed_one_value` rest on do. For a hook's record (`simplify::asked_claim`), whose
/// no value a reading of its own open point may state (kk:t836-written-facts-no-denotation (c):
/// the no model "holds only under the readings that state it"), taken inside the work whose
/// dependence is read.
pub(crate) fn depends_since_beside_stating_readings(from: Marker) -> bool {
    STATE.with_borrow(|state| {
        state.stamps.iter().any(|(fact, stamp)| {
            *stamp > from.0 && fact.makes_dependent() && !fact.is_stating_reading()
        })
    })
}

/// Note that two equations of one priority group both apply at `tie.application` with values
/// that share no element, one of them non-empty ([`ContradictedTie`]): a contradicted claim,
/// observed by the innermost rule whose work is under way ([`observed_by`]). It is [`ground`]
/// by `unconditional` (the scan assumed nothing but `\top`) and `depends`, whether the scan's
/// work depended on something that may differ between models before the tie was decided
/// ([`depends_since`]). A reading the apartness itself rests on (kk:t396's
/// `constructors-unless-equated` at a clash only `constructor{}()` states) is no such
/// dependence: it is recorded on the path as a fact of its own, and the no model holds under
/// it, as kk:t836-written-facts-no-denotation (4a') narrows it.
pub(crate) fn note_equation_tie(tie: ContradictedTie, unconditional: bool, depends: bool) {
    if !checking_claims() {
        return;
    }
    let rule = STATE.with_borrow(State::innermost_rule);
    note(PathFact::ContradictedClaim(Box::new(ContradictedClaim {
        ground: ground(&tie.application, unconditional, depends),
        claim: Claim::EquationTie(Box::new(tie)),
        rule,
        observed_in: ObservedIn::Run,
    })));
}

/// Note that the normalization of `instance`, the result term a step of the innermost rule whose
/// work is under way built ([`observed_by`]), is `\bottom`, when that rule claims its result
/// defined ([`claims_defined_result`]): `found` (called only then) gives the term where
/// `\bottom` was found and whether nothing but `\top` was assumed (every constraint `\top`), or
/// `None` when the result is not `\bottom`. The claim is refuted at this instance, a
/// contradicted claim observed by the rule itself, [`ground`] by what the step and the
/// normalization depended on ([`note_preservation`]). A rule that is not declared so claims
/// nothing (a discharged rule's obligation is a load fact, not an attribute), and nothing is
/// noted.
pub(crate) fn note_contradicted_preservation(
    instance: &Term,
    found: impl FnOnce() -> Option<(Term, bool)>,
) {
    if !checking_claims() {
        return;
    }
    let claims = STATE.with_borrow(|state| {
        state
            .rules
            .last()
            .and_then(|scope| scope.rule.as_ref())
            .is_some_and(|rule| rule.claims_defined_result)
    });
    if !claims {
        return;
    }
    let Some((undefined_term, unassumed)) = found() else {
        return;
    };
    let rule = STATE.with_borrow(|state| {
        state
            .rules
            .last()
            .and_then(|scope| scope.rule.clone())
            .expect("the rule was read above")
    });
    note_preservation(rule, instance, undefined_term, unassumed);
}

/// Note that `rule`'s result `instance` is `\bottom` at `undefined_term`: its
/// `preserves-definedness` is refuted there. The work that found it is that of the innermost rule
/// under way ([`observed_by`]): the step's attempt, whose match and `requires` decided its
/// premises, or the normalization of the successor it built, together with that step's attempt
/// (`ObservingRule::premises_depend`). The record is [`ground`] by that work and by `unassumed`,
/// whether the step's premises were decided on the instance alone (nothing but `\top` assumed).
pub(crate) fn note_preservation(
    rule: ObservingRule,
    instance: &Term,
    undefined_term: Term,
    unassumed: bool,
) {
    if !checking_claims() {
        return;
    }
    let depends = STATE.with_borrow(State::rule_work_depends);
    note(PathFact::ContradictedClaim(Box::new(ContradictedClaim {
        ground: ground(instance, unassumed, depends),
        claim: Claim::PreservesDefinedness(ContradictedPreservation {
            rule_id: rule.unique_id.clone(),
            label: rule.label.clone(),
            origin: rule.origin.clone(),
            instance: instance.clone(),
            undefined_term,
        }),
        rule: Some(rule.named()),
        observed_in: ObservedIn::Run,
    })));
}

/// Whether the work of the innermost rule under way has depended so far on something that may
/// differ between models ([`Dependence`]): what a successor that work builds inherits
/// (`ObservingRule::premises_depend`).
pub(crate) fn rule_work_depends() -> Dependence {
    Dependence(STATE.with_borrow(State::rule_work_depends))
}

/// Note that an application of `hook` was left unevaluated for `reason`, by the memory
/// allowance when `allowance` is set.
///
/// An application at a parameter of KCore's registry that the work took no reading of
/// (`UnsupportedHookReason::Unspecified` with a `point`) is noted as nothing: its value is one
/// the definition leaves open at that parameter, not one krust lacks an evaluator for, so it is
/// no unsupported hook, on any route that meets it (a rule's condition or right-hand side, an
/// equation, a simplification, a request). A run that depends on the point records it as the
/// point (its stop, or the reading it takes, `crate::open_point`). Leaving the application
/// unevaluated takes no reading, so the work that does so depends on no model through it, and
/// noting nothing marks none ([`PathFact::makes_dependent`]). So is an application held at a
/// silence of the text with no reading (`Unspecified` `at_a_silence`): the definition leaves it
/// open at no parameter, and there is nothing for an evaluator to compute nor any reading taken.
pub(crate) fn note_unevaluated_hook(hook: &str, reason: &UnsupportedHookReason, allowance: bool) {
    if !OPEN.get()
        || matches!(
            reason,
            UnsupportedHookReason::Unspecified { point: Some(_), .. }
                | UnsupportedHookReason::Unspecified {
                    at_a_silence: true,
                    ..
                }
        )
    {
        return;
    }
    let unevaluated = UnevaluatedHook {
        hook: hook.to_owned(),
        reason: reason.clone(),
        observed_in: ObservedIn::Run,
    };
    note(if allowance {
        PathFact::AllowanceRefusal(unevaluated)
    } else {
        PathFact::UnsupportedHook(unevaluated)
    });
}

/// What the short-circuit readings the open record received under one identity rest on
/// ([`State::support`]).
#[derive(Clone, Debug)]
enum Support {
    /// Some note rested on something other than deferred atoms: the reading stays.
    Pinned,
    /// Every note rested on deferred atoms alone: one set of subjects per distinct note.
    Atoms(Vec<Arc<[Term]>>),
}

/// Record that the deferred atom `Defined(subject)` was decided `\top` with no assumption (by
/// steps that read no path condition and no known fact), so that `subject` is defined on every
/// path and under every valuation of the run, and withdraw from the open run record every
/// short-circuit reading that rests on such atoms alone ([`ShortCircuitReading::rests_on`]):
/// once the operand is shown defined, the connective's value is the same whether a reading
/// skips it or not. A reading noted again later on such atoms alone is not recorded. A reading
/// also noted on anything else, or on an atom left open or refuted, stays. Only the record still
/// open is changed: what a closed record or a mark already handed on keeps it.
pub(crate) fn establish_defined(subject: &Term) {
    if !OPEN.get() {
        return;
    }
    with_state(|state| state.establish(subject));
}

/// Whether the deferred atom `Defined(subject)` was decided `\top` with no assumption in the
/// work still open ([`establish_defined`]).
pub(crate) fn is_established(subject: &Term) -> bool {
    OPEN.get() && STATE.with_borrow(|state| state.established.contains(subject))
}

/// Note that an evaluation used the strict definedness of `operand`, an operand of an
/// application of `operator` (`None` for a deferred atom's subject) that a short-circuiting
/// reading skips, and found it `outcome` ([`ShortCircuitReading`]): observed by the innermost
/// rule whose work is under way ([`observed_by`]).
pub(crate) fn note_short_circuit_reading(
    operator: Option<&str>,
    outcome: ReadingOutcome,
    operand: &Term,
) {
    note_short_circuit_reading_at(operator, outcome, operand, ReadingSite::default());
}

/// Where a short-circuit reading stands, beyond its operand: the operand as written and the
/// open atom ([`ShortCircuitReading::written`], [`ShortCircuitReading::open_atom`]), each
/// `None` where the noting site has none to give.
#[derive(Clone, Debug, Default)]
pub(crate) struct ReadingSite {
    pub(crate) written: Option<Term>,
    pub(crate) open_atom: Option<Term>,
    /// [`ShortCircuitReading::rests_on`].
    pub(crate) rests_on: Option<Vec<Term>>,
}

/// [`note_short_circuit_reading`] with its [`ReadingSite`].
pub(crate) fn note_short_circuit_reading_at(
    operator: Option<&str>,
    outcome: ReadingOutcome,
    operand: &Term,
    site: ReadingSite,
) {
    if !OPEN.get() {
        return;
    }
    let ReadingSite {
        written,
        open_atom,
        rests_on,
    } = site;
    let written = written.filter(|written| written != operand);
    let head = match operand.kind() {
        crate::term::TermKind::Application { symbol, .. } => Some(symbol.name.clone()),
        _ => None,
    };
    let rule = STATE.with_borrow(State::innermost_rule);
    note(PathFact::ShortCircuitReading(Box::new(
        ShortCircuitReading {
            operator: operator.map(Arc::from),
            outcome,
            head,
            operand: operand.clone(),
            written,
            open_atom,
            rests_on: rests_on.map(Arc::from),
            rule,
            observed_in: ObservedIn::Run,
        },
    )));
}

/// Run `action`, the work of one rewrite rule (an attempt, or the normalization of a successor
/// it produced), so that each contradicted claim noted in it names the rule ([`rule`], built only
/// when something is open). `None` names no rule, for work of no rule's inside such work.
/// Restored on every exit.
pub(crate) fn observed_by<T>(
    rule: impl FnOnce() -> Option<ObservingRule>,
    action: impl FnOnce() -> T,
) -> T {
    struct Pop;
    impl Drop for Pop {
        fn drop(&mut self) {
            with_state(|state| {
                state.rules.pop();
            });
        }
    }
    if !OPEN.get() {
        return action();
    }
    let rule = rule();
    with_state(|state| {
        let start = Marker(state.sequence);
        state.rules.push(RuleScope { rule, start });
    });
    let _pop = Pop;
    action()
}

/// [`observed_by`], for work that continues the work of the same rule begun at `from` (a
/// successor's term normalization after its constraints' own): what a record it observes rests
/// on is asked from `from` on ([`ground`]).
pub(crate) fn observed_from<T>(
    from: Marker,
    rule: impl FnOnce() -> Option<ObservingRule>,
    action: impl FnOnce() -> T,
) -> T {
    struct Pop;
    impl Drop for Pop {
        fn drop(&mut self) {
            with_state(|state| {
                state.rules.pop();
            });
        }
    }
    if !OPEN.get() {
        return action();
    }
    let rule = rule();
    with_state(|state| state.rules.push(RuleScope { rule, start: from }));
    let _pop = Pop;
    action()
}

/// Every evaluation of a run is inside one of its phases, which attribute what it notes to
/// paths; a note outside all of them would reach the run's list and no leaf. Asserted after the
/// state's borrow is released, so that a failure unwinds through the scopes' restores (which
/// borrow it again) instead of aborting.
fn report_stray(stray: Option<PathFact>) {
    debug_assert!(
        stray.is_none(),
        "a fact of a run is noted outside every phase of it: {stray:?}"
    );
}

/// Note each of `facts` again, where a stored evaluation that noted them is reused.
///
/// A short-circuit reading is noted as observed by the innermost rule whose work the evaluation
/// is now served to (none when no rule's work is), whichever rule's work first computed it: the
/// served evaluation is that rule's work, as an evaluation done anew there would be, so a client
/// that clears the readings of some rules' work (whose outcome it shows to be the same in both
/// readings) still sees every reading another rule's evaluations rest on. This is about stored
/// evaluations; a term carried in a state and not simplified again keeps its readings under the
/// rule whose work put it there ([`ShortCircuitReading::rule`]). A contradicted claim keeps the
/// rule that observed it: it is a fact about the definition at that application.
pub(crate) fn replay<'a>(facts: impl IntoIterator<Item = &'a PathFact>) {
    if !OPEN.get() {
        return;
    }
    let stray = with_state(|state| {
        let mut stray = None;
        let mut served_to = None;
        for fact in facts {
            let fact = match fact {
                PathFact::ShortCircuitReading(reading) => {
                    let rule = served_to.get_or_insert_with(|| state.innermost_rule());
                    PathFact::ShortCircuitReading(Box::new(ShortCircuitReading {
                        rule: rule.clone(),
                        ..ShortCircuitReading::clone(reading)
                    }))
                }
                fact => fact.clone(),
            };
            stray = stray.or(state.note(fact));
        }
        stray
    });
    report_stray(stray);
}

/// Closes the innermost collection on every exit, unwinding included: a fact noted is never
/// withdrawn, so even an unwinding collection hands its facts on.
struct Close {
    closed: bool,
}

impl Close {
    fn open(owned: bool) -> Self {
        with_state(|state| {
            state.sinks.push(Sink {
                facts: Facts::default(),
                owned,
            });
        });
        Self { closed: false }
    }

    fn take(mut self) -> Facts {
        self.closed = true;
        with_state(State::close).facts
    }
}

impl Drop for Close {
    fn drop(&mut self) {
        if !self.closed {
            with_state(|state| {
                state.close();
            });
        }
    }
}

/// Run `action`, a phase of a run, with a collection open, and return what it noted.
pub(crate) fn collect<T>(action: impl FnOnce() -> T) -> (T, Facts) {
    let close = Close::open(false);
    let result = action();
    (result, close.take())
}

/// Run `action`, work whose result belongs to one candidate only, with a candidate-owned
/// collection open, and return every fact it noted. The enclosing collection receives them as
/// `owned`: the caller attributes them to the candidate, or notes them again as shared work
/// ([`replay`]) when the candidate is not what the work produced. A parameter reading among them
/// it also receives as shared: the step's successor set rests on it ([`State::close`]).
pub(crate) fn owned<T>(action: impl FnOnce() -> T) -> (T, FactSet) {
    let close = Close::open(true);
    let result = action();
    let facts = close.take();
    (result, facts.all())
}

/// [`diagnostic::collect`] of `action`, followed by the facts it noted as diagnostics, in their
/// order: the list a phase attributes to the paths its result belongs to.
pub(crate) fn collect_with_diagnostics<T>(
    action: impl FnOnce() -> T,
) -> (T, Vec<BackendDiagnostic>) {
    let ((result, mut list), facts) = collect(|| diagnostic::collect(action));
    if !facts.is_empty() {
        list.extend(diagnostics(&facts.all()));
    }
    (result, list)
}

/// Emit `facts` as diagnostics into the current diagnostic collection, so that they follow the
/// attribution of the unit of work that collects them.
pub(crate) fn emit(facts: &FactSet) {
    for diagnostic in diagnostics(facts) {
        diagnostic::emit(diagnostic);
    }
}

/// Run `action`, an evaluation whose outcome decides nothing in the run, with what it notes going
/// to no collection and no run record. The notes are still stamped ([`since`], [`noted_since`]),
/// so a memo entry made inside it carries them, and a later use of the entry replays them where
/// the run does decide on it. Restored on every exit.
pub(crate) fn aside<T>(action: impl FnOnce() -> T) -> T {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            let previous = self.0;
            with_state(|state| state.aside = previous);
        }
    }
    let _restore = Restore(with_state(|state| {
        std::mem::replace(&mut state.aside, true)
    }));
    action()
}

/// Run `action` with the notes of chosen values suspended: an evaluation whose value decides
/// nothing that depends on which admitted value it took. A chosen value whose definedness is
/// itself open (`ChosenValue::defined` false: `outside-domain` at a partial symbol) is
/// still noted, since the definedness such an evaluation decides is the pick. Every other kind
/// of fact is noted as
/// anywhere else, because it can steer the definedness the evaluation decides: the
/// definedness-only fold of a pure hook reads an allowance refusal as "not defined without a
/// value" (`deferred::defined_without_value`), where a larger allowance gives the value and the
/// application is defined; one that reads a refusal as defined (`builtin::evaluated_definedness`)
/// over-reports it, which is sound. Restored on every exit.
pub(crate) fn suspend<T>(action: impl FnOnce() -> T) -> T {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            let previous = self.0;
            with_state(|state| state.suspended = previous);
        }
    }
    let _restore = Restore(with_state(|state| {
        std::mem::replace(&mut state.suspended, true)
    }));
    action()
}

/// Whether this thread is inside a [`suspend`]ed evaluation, one that reads only the
/// definedness of what it evaluates: a chosen value defined in every model is not noted
/// (`crate::choice_sampling::taken` follows the same rule), and a hook's open point is neither
/// read nor stopped at exactly where every reading the instance admits gives the application a
/// value (`crate::builtin`'s `definedness_holds_in_every_reading`): the parameter's entry says
/// so of every reading (`crate::open_point::some_reading_gives_no_value` is false), or the
/// symbol is declared `total`, which removes the readings that give none. Where some reading
/// gives no value, the definedness read differs between the readings, and the point is
/// answered as at a step that reads the value.
pub(crate) fn suspended() -> bool {
    STATE.with_borrow(|state| state.suspended)
}

/// Run `action`, work that decides nothing in the run, with the thread's notes set aside: it
/// runs with no collection, no run record and no rule scope open, so what it notes goes
/// nowhere and is stamped nowhere ([`since`], [`noted_since`] and the claim records' ground test
/// do not see it), and the thread's notes are restored as they were on every exit.
pub(crate) fn discarded<T>(action: impl FnOnce() -> T) -> T {
    struct Restore(Option<State>);
    impl Drop for Restore {
        fn drop(&mut self) {
            if let Some(state) = self.0.take() {
                OPEN.set(state.is_open());
                STATE.set(state);
            }
        }
    }
    let _restore = Restore(Some(STATE.take()));
    OPEN.set(false);
    action()
}

/// Whether the open run record holds a value the definition leaves open
/// ([`PathFact::ChosenValue`]): some work of the run so far read one, on any path.
pub(crate) fn run_read_chosen_value() -> bool {
    OPEN.get()
        && STATE.with_borrow(|state| {
            state
                .run
                .as_ref()
                .is_some_and(|run| run.iter().any(|fact| fact.chosen_value().is_some()))
        })
}

/// Whether the run so far left a hook unevaluated: the record of `load`, a definition's load
/// record, followed by the open run record lists an unsupported hook
/// ([`RunRecord::unsupported_hooks`], which leaves out a hook that is also an allowance refusal),
/// as the run's result would if it ended now.
pub(crate) fn run_left_hook_unsupported(load: &[PathFact]) -> bool {
    STATE.with_borrow(|state| {
        let run = state.run.as_deref().unwrap_or_default();
        !RunRecord::of(load.iter().chain(run))
            .unsupported_hooks
            .is_empty()
    })
}

/// The facts the open run record holds ([`run`]): every distinct fact the run noted so far
/// outside a suspension, in first-observed order, as `run` would return them had the run ended
/// now; empty where no record is open. The record grows, each fact appended once when it is
/// first noted, so what this returns is the first entries of what `run` returns, except a
/// short-circuit reading withdrawn later ([`establish_defined`]), which this may still list.
pub(crate) fn run_so_far() -> Vec<PathFact> {
    STATE.with_borrow(|state| state.run.clone().unwrap_or_default())
}

/// Snapshot of the open outer run record's facts, established atoms, and reading supports, for
/// syncing into per-target [`BranchFacts`] during multi-pattern search.
#[derive(Default)]
pub(crate) struct GraphFactsSnapshot {
    pub(crate) facts: Vec<PathFact>,
    pub(crate) established: Vec<Term>,
    supports: Vec<(ShortCircuitReading, Support)>,
}

/// Read the current [`GraphFactsSnapshot`] from the enclosing [`run`].
pub(crate) fn graph_snapshot() -> GraphFactsSnapshot {
    STATE.with_borrow(|state| GraphFactsSnapshot {
        facts: state.run.clone().unwrap_or_default(),
        established: state.established.clone(),
        supports: state.supports.clone(),
    })
}

/// Facts, supports, and newly established deferred atoms produced by an isolated branch
/// ([`run_isolated_branch`]).
#[derive(Default)]
pub(crate) struct BranchDelta {
    pub(crate) facts: Vec<PathFact>,
    pub(crate) established: Vec<Term>,
    supports: Vec<(ShortCircuitReading, Support)>,
}

fn support_satisfied(support: &Support, established: &[Term]) -> bool {
    match support {
        Support::Pinned => false,
        Support::Atoms(sets) => {
            !sets.is_empty()
                && sets
                    .iter()
                    .all(|atoms| atoms.iter().all(|atom| established.contains(atom)))
        }
    }
}

/// Per-target isolated run-record accumulator mirroring [`State`]'s `run`, `established`, and
/// `supports` semantics so multi-pattern search preserves exact `ShortCircuitReading`
/// suppression and `establish_defined` withdrawal per target independently.
#[derive(Default)]
pub(crate) struct BranchFacts {
    facts: Vec<PathFact>,
    established: Vec<Term>,
    supports: Vec<(ShortCircuitReading, Support)>,
}

impl BranchFacts {
    pub(crate) fn established(&self) -> &[Term] {
        &self.established
    }

    pub(crate) fn into_facts(self) -> Vec<PathFact> {
        self.facts
    }

    fn merge_support(&mut self, reading: &ShortCircuitReading, incoming: &Support) {
        let index = match self.supports.iter().position(|(kept, _)| kept == reading) {
            Some(index) => index,
            None => {
                let held = self.facts.iter().any(|fact| {
                    matches!(fact, PathFact::ShortCircuitReading(kept) if **kept == *reading)
                });
                let support = if held {
                    Support::Pinned
                } else {
                    Support::Atoms(Vec::new())
                };
                self.supports.push((reading.clone(), support));
                self.supports.len() - 1
            }
        };
        match (&mut self.supports[index].1, incoming) {
            (Support::Pinned, Support::Pinned | Support::Atoms(_)) => {}
            (slot @ Support::Atoms(_), Support::Pinned) => *slot = Support::Pinned,
            (Support::Atoms(sets), Support::Atoms(incoming_sets)) => {
                for atoms in incoming_sets {
                    if !sets.contains(atoms) {
                        sets.push(atoms.clone());
                    }
                }
            }
        }
    }

    fn merge_facts_with_supports(
        &mut self,
        facts: &[PathFact],
        supports: &[(ShortCircuitReading, Support)],
    ) {
        for fact in facts {
            if let PathFact::ShortCircuitReading(reading) = fact {
                let incoming = supports
                    .iter()
                    .find(|(kept, _)| kept == reading.as_ref())
                    .map(|(_, support)| support.clone())
                    .unwrap_or_else(|| match &reading.rests_on {
                        None => Support::Pinned,
                        Some(atoms) => Support::Atoms(vec![atoms.clone()]),
                    });
                if support_satisfied(&incoming, &self.established) {
                    continue;
                }
                self.merge_support(reading, &incoming);
            }
            if !self.facts.contains(fact) {
                self.facts.push(fact.clone());
            }
        }
        // Merge updated supports for readings already held in `self.facts` (e.g. a reading noted
        // a second time with a different `rests_on` or pinned without `rests_on`).
        for (reading, support) in supports {
            if self.facts.iter().any(|fact| {
                matches!(fact, PathFact::ShortCircuitReading(kept) if **kept == *reading)
            }) {
                self.merge_support(reading, support);
            }
        }
    }

    /// Record newly established deferred atoms and withdraw any `ShortCircuitReading` whose every
    /// recorded support set is now established.
    pub(crate) fn establish_all(&mut self, atoms: &[Term]) {
        for subject in atoms {
            if self.established.contains(subject) {
                continue;
            }
            self.established.push(subject.clone());
            let established = &self.established;
            let mut withdrawn = Vec::new();
            self.supports.retain(|(reading, support)| {
                if support_satisfied(support, established) {
                    withdrawn.push(reading.clone());
                    false
                } else {
                    true
                }
            });
            if !withdrawn.is_empty() {
                self.facts.retain(|fact| {
                    !matches!(fact, PathFact::ShortCircuitReading(reading)
                        if withdrawn.contains(reading))
                });
            }
        }
    }

    /// Sync newly accumulated outer-graph facts, supports, and established atoms from `current`
    /// relative to `previous`.
    pub(crate) fn sync_from_graph(
        &mut self,
        previous: &GraphFactsSnapshot,
        current: &GraphFactsSnapshot,
    ) {
        if current.facts.len() >= previous.facts.len()
            && current.facts.starts_with(&previous.facts)
            && self.established.len() == previous.established.len()
        {
            self.merge_facts_with_supports(&current.facts[previous.facts.len()..], &current.supports);
        } else {
            self.merge_facts_with_supports(&current.facts, &current.supports);
        }
        if current.established.len() > previous.established.len() {
            self.establish_all(&current.established[previous.established.len()..]);
        }
    }

    /// Merge a [`BranchDelta`] returned by [`run_isolated_branch`].
    pub(crate) fn merge_delta(&mut self, delta: &BranchDelta) {
        self.merge_facts_with_supports(&delta.facts, &delta.supports);
        self.establish_all(&delta.established);
    }
}

/// Run `action` in an isolated run-record branch that does not leak notes, stamps, or
/// established atoms into the enclosing [`run`], and does not bump [`RUN_SEGMENT`] (so per-run
/// memos such as `simplify::scan` remain warm across the enclosing run).
///
/// Seeds the child branch's `established` atoms from the enclosing state's `established` union
/// `extra_established`, and returns the child's collected facts, supports, and newly established
/// atoms in [`BranchDelta`].
pub(crate) fn run_isolated_branch<T>(
    extra_established: &[Term],
    action: impl FnOnce() -> T,
) -> (T, BranchDelta) {
    struct Restore(Option<State>);
    impl Drop for Restore {
        fn drop(&mut self) {
            if let Some(outer) = self.0.take() {
                OPEN.set(outer.is_open());
                STATE.set(outer);
            }
        }
    }
    let outer = STATE.take();
    let mut child_established = outer.established.clone();
    for atom in extra_established {
        if !child_established.contains(atom) {
            child_established.push(atom.clone());
        }
    }
    let initial_established_len = child_established.len();
    let _restore = Restore(Some(outer));
    STATE.set(State {
        run: Some(Vec::new()),
        established: child_established,
        ..State::default()
    });
    OPEN.set(true);
    let result = action();
    let delta = STATE.with_borrow_mut(|child| BranchDelta {
        facts: child.run.take().unwrap_or_default(),
        established: child.established.split_off(initial_established_len),
        supports: std::mem::take(&mut child.supports),
    });
    (result, delta)
}

/// A point in the notes of this thread, for [`since`] and [`noted_since`].
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct Marker(u64);

/// The current point.
pub(crate) fn marker() -> Marker {
    Marker(STATE.with_borrow(|state| state.sequence))
}

/// Every distinct fact noted since `marker`, suspended or not.
pub(crate) fn since(marker: Marker) -> FactSet {
    STATE.with_borrow(|state| {
        state
            .stamps
            .iter()
            .filter(|(_, stamp)| *stamp > marker.0)
            .map(|(fact, _)| fact.clone())
            .collect()
    })
}

/// Whether anything was noted since `marker`.
pub(crate) fn noted_since(marker: Marker) -> bool {
    STATE.with_borrow(|state| state.sequence > marker.0)
}

/// Run `action`, a whole run, with the run-level record open, and return every distinct fact it
/// noted outside a suspension, in first-observed order. A record open around this one receives
/// them too.
pub(crate) fn run<T>(action: impl FnOnce() -> T) -> (T, Vec<PathFact>) {
    struct Restore(Option<Option<Vec<PathFact>>>);
    impl Drop for Restore {
        fn drop(&mut self) {
            if let Some(outer) = self.0.take() {
                with_state(|state| {
                    let inner = std::mem::replace(&mut state.run, outer).unwrap_or_default();
                    state.merge_into_run(&inner);
                });
            }
        }
    }
    impl Restore {
        fn finish(mut self) -> Vec<PathFact> {
            let outer = self.0.take().expect("the record is closed once");
            with_state(|state| {
                let inner = std::mem::replace(&mut state.run, outer).unwrap_or_default();
                state.merge_into_run(&inner);
                inner
            })
        }
    }
    // A new stretch of work when the record opens and when it closes ([`run_segment`]), also
    // when it closes by unwinding.
    struct Segment;
    impl Drop for Segment {
        fn drop(&mut self) {
            RUN_SEGMENT.set(RUN_SEGMENT.get().wrapping_add(1));
        }
    }
    RUN_SEGMENT.set(RUN_SEGMENT.get().wrapping_add(1));
    let _segment = Segment;
    let restore = Restore(Some(with_state(|state| state.run.replace(Vec::new()))));
    let result = action();
    let facts = restore.finish();
    (result, facts)
}

/// Runs `action` with the enclosing run-level record and collection sinks temporarily detached so
/// facts noted inside `action` do not enter the outer [`run`] record or outer [`collect`] sinks
/// (used when `CheckScope::All` classifies non-gate pairs during definition load so `load_record`
/// stays identical to `CheckScope::Gate`).
pub(crate) fn without_run_record<T>(action: impl FnOnce() -> T) -> T {
    struct Restore {
        run: Option<Vec<PathFact>>,
        sinks: Vec<Sink>,
    }
    impl Drop for Restore {
        fn drop(&mut self) {
            let outer_run = self.run.take();
            let outer_sinks = std::mem::take(&mut self.sinks);
            with_state(|state| {
                state.run = outer_run;
                state.sinks = outer_sinks;
            });
        }
    }
    let _restore = with_state(|state| Restore {
        run: state.run.take(),
        sinks: std::mem::take(&mut state.sinks),
    });
    action()
}

/// Runs `action` with a fresh run-record buffer and isolated collection sink detached from any
/// outer [`run`] and outer [`collect`] sinks, returning its result and any facts recorded into the
/// buffer without merging them into the outer record or sinks unless the caller passes them to
/// [`merge_run_record`].
pub(crate) fn capture_run_record<T>(action: impl FnOnce() -> T) -> (T, Vec<PathFact>) {
    without_run_record(|| {
        let ((result, _facts), run_facts) = run(|| collect(action));
        (result, run_facts)
    })
}

/// Appends `facts` into the active [`run`] record (and active collection sink for `on_paths()`
/// facts), if a run record is open.
pub(crate) fn merge_run_record(facts: Vec<PathFact>) {
    if facts.is_empty() {
        return;
    }
    with_state(|state| {
        if state.run.is_some() {
            for fact in facts {
                if let PathFact::ShortCircuitReading(reading) = &fact {
                    state.support(reading);
                }
                let Some(run) = &mut state.run else {
                    unreachable!("the record is open")
                };
                if !run.contains(&fact) {
                    run.push(fact.clone());
                }
                if fact.on_paths()
                    && let Some(sink) = state.sinks.last_mut()
                {
                    sink.facts.shared.insert(fact);
                }
            }
        }
    });
}

thread_local! {
    /// How many times a run record opened or closed on this thread ([`run_segment`]).
    static RUN_SEGMENT: Cell<u64> = const { Cell::new(0) };
}

/// The stretch of this thread's work between two openings or closings of a run record
/// ([`run`]), `None` where none is open: two readings that agree name work of one run, and of no
/// run nested in it, so whatever that run fixes for its work (its options, its reading mode, its
/// definition) is the same at both.
pub(crate) fn run_segment() -> Option<u64> {
    STATE
        .with_borrow(|state| state.run.is_some())
        .then(|| RUN_SEGMENT.get())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::builtin::ChosenClass;

    /// A reading resting on deferred atoms alone is withdrawn once they are established, and
    /// not where it was also noted otherwise. A pin survives a detached record
    /// (`capture_run_record`, which leaves nothing open while it runs): the reading the open
    /// record holds keeps it, though the support table was cleared meanwhile.
    #[test]
    fn a_reading_resting_on_established_atoms_alone_is_withdrawn() {
        let atom = |value: i64| Term::int(value);
        let note = |rests_on: Option<Vec<Term>>| {
            note_short_circuit_reading_at(
                Some("BOOL.and"),
                ReadingOutcome::Undecided,
                &Term::bool(true),
                ReadingSite {
                    written: None,
                    open_atom: None,
                    rests_on,
                },
            );
        };
        let listed = |action: &dyn Fn()| {
            let ((), facts) = run(action);
            RunRecord::of(&facts).short_circuit_readings.len()
        };
        assert_eq!(
            listed(&|| {
                note(Some(vec![atom(1)]));
                establish_defined(&atom(1));
                note(Some(vec![atom(1)]));
            }),
            0
        );
        assert_eq!(
            listed(&|| {
                note(Some(vec![atom(1)]));
                note(Some(vec![atom(2)]));
                establish_defined(&atom(1));
            }),
            1
        );
        assert_eq!(
            listed(&|| {
                note(None);
                note(Some(vec![atom(1)]));
                establish_defined(&atom(1));
            }),
            1
        );
        assert_eq!(
            listed(&|| {
                note(None);
                let ((), inner) = capture_run_record(|| ());
                merge_run_record(inner);
                note(Some(vec![atom(1)]));
                establish_defined(&atom(1));
            }),
            1
        );
    }

    fn fact(hook: &str) -> PathFact {
        PathFact::ChosenValue(ChosenValue::new(Arc::from(hook), ChosenClass::Order))
    }

    #[test]
    fn a_fact_survives_every_discard_of_the_diagnostic_channel_and_reaches_the_run_record() {
        let ((), run) = run(|| {
            let ((), facts) = collect(|| {
                let mark = diagnostic::mark();
                note(fact("A"));
                // The work is undone: its diagnostics are discarded, its facts are not.
                diagnostic::discard_since(mark);
                let ((), _buffered) = diagnostic::buffer(|| note(fact("B")));
            });
            assert_eq!(facts.shared, FactSet::from([fact("A"), fact("B")]));
        });
        assert_eq!(run, [fact("A"), fact("B")]);
    }

    /// One hook declared at a `total` and at a partial symbol gives equal chosen values (a mark
    /// is its hook and its class) that differ in `defined`. Whichever is noted first, the copy a
    /// memo learns (`since`) is the one of open definedness, so a memo of the partial
    /// application replayed in a suspended evaluation elsewhere still notes its mark.
    #[test]
    fn a_memo_keeps_the_open_definedness_of_a_chosen_value_noted_after_a_defined_one() {
        let outside = |total| {
            PathFact::ChosenValue(ChosenValue::of_application(
                Arc::from("KRYPTO.bn128add"),
                ChosenClass::OutsideDomain,
                total,
            ))
        };
        let ((), _run) = run(|| {
            let ((), _facts) = collect(|| note(outside(true)));
            let marker = marker();
            let ((), _facts) = collect(|| note(outside(false)));
            let memo = since(marker);
            assert!(
                memo.iter()
                    .all(|fact| matches!(fact, PathFact::ChosenValue(chosen) if !chosen.defined)),
                "{memo:?}"
            );
            let ((), replayed) = collect(|| suspend(|| replay(&memo)));
            assert_eq!(replayed.shared, FactSet::from([outside(false)]));
        });
    }

    #[test]
    fn owned_facts_are_kept_apart_and_replay_and_suspension_follow_the_rules() {
        let ((), run) = run(|| {
            let ((), facts) = collect(|| {
                let ((), owned) = owned(|| note(fact("O")));
                assert_eq!(owned, FactSet::from([fact("O")]));
                let marker = marker();
                suspend(|| note(fact("S")));
                // A memo filled under suspension still learns what it computed.
                assert_eq!(since(marker), FactSet::from([fact("S")]));
                assert!(noted_since(marker));
                replay(&FactSet::from([fact("S")]));
            });
            assert_eq!(facts.shared, FactSet::from([fact("S")]));
            assert_eq!(facts.owned, FactSet::from([fact("O")]));
        });
        assert_eq!(run, [fact("O"), fact("S")]);
        // Nothing is open: a note goes nowhere.
        note(fact("N"));
        assert!(!OPEN.get());
    }

    /// A refusal or an unsupported hook is a fact of the run only: it reaches the run record,
    /// whatever became of the work that met it, and no collection, so no path; noted outside
    /// every phase it is no stray note. A suspension leaves it noted, as it leaves every kind but
    /// a chosen value, and a memo learns it alike.
    #[test]
    fn a_fact_of_the_run_only_reaches_the_record_and_no_path() {
        let ((), run) = run(|| {
            note_unevaluated_hook(
                "BYTES.padRight",
                &UnsupportedHookReason::NotImplemented,
                true,
            );
            let ((), facts) = collect(|| {
                let marker = marker();
                suspend(|| {
                    note_unevaluated_hook(
                        "STRING.countAllOccurrences",
                        &UnsupportedHookReason::NotImplemented,
                        false,
                    );
                    note(fact("S"));
                });
                assert_eq!(since(marker).len(), 2);
            });
            assert!(facts.owned.is_empty());
            assert!(facts.shared.is_empty(), "{facts:?}");
        });
        let refusal = UnevaluatedHook {
            hook: "BYTES.padRight".to_owned(),
            reason: UnsupportedHookReason::NotImplemented,
            observed_in: ObservedIn::Run,
        };
        let hook = UnevaluatedHook {
            hook: "STRING.countAllOccurrences".to_owned(),
            reason: UnsupportedHookReason::NotImplemented,
            observed_in: ObservedIn::Run,
        };
        assert_eq!(
            run,
            [
                PathFact::AllowanceRefusal(refusal.clone()),
                PathFact::UnsupportedHook(hook.clone())
            ]
        );
        // An unsupported hook that is also a refusal is listed as the refusal only.
        let record = RunRecord::of(&[
            PathFact::UnsupportedHook(refusal.clone()),
            PathFact::AllowanceRefusal(refusal.clone()),
            PathFact::UnsupportedHook(hook.clone()),
        ]);
        assert_eq!(record.allowance_refusals, std::slice::from_ref(&refusal));
        assert_eq!(record.unsupported_hooks, [hook]);
        assert!(record.contradicted_claims.is_empty());
        // The load's refusal and the run's are two entries, the load's first.
        let at_load = PathFact::AllowanceRefusal(refusal.clone()).observed_at_load();
        let record = RunRecord::of(&[at_load, PathFact::AllowanceRefusal(refusal.clone())]);
        assert_eq!(
            record
                .allowance_refusals
                .iter()
                .map(|refusal| refusal.observed_in)
                .collect::<Vec<_>>(),
            [ObservedIn::Load, ObservedIn::Run]
        );
    }

    /// An application left unevaluated at a registry point the work took no reading of
    /// (`Unspecified` with a `point`) is no unsupported hook: it is noted as nothing, in the
    /// run record or a path, and marks no work dependent. The same reason without a point (the
    /// definition's documents give no value, at no registry parameter) and a hook with no
    /// evaluator are still listed.
    #[test]
    fn an_application_at_an_open_point_is_no_unsupported_hook() {
        let unspecified = |point| UnsupportedHookReason::Unspecified {
            detail: "replaceAtBytes at a negative start".to_owned(),
            defined: false,
            defined_at_defined_arguments: false,
            point,
            at_a_silence: false,
        };
        let pointed = unspecified(Some(crate::open_point::OpenPoint::BYTES_NEGATIVE_START));
        let ((), run) = run(|| {
            let ((), facts) = collect(|| {
                let marker = marker();
                note_unevaluated_hook("BYTES.replaceAt", &pointed, false);
                assert!(since(marker).is_empty());
                assert!(!STATE.with_borrow(|state| state.depends_since(marker)));
                note_unevaluated_hook("BYTES.replaceAt", &unspecified(None), false);
                note_unevaluated_hook("INT.rand", &UnsupportedHookReason::NotImplemented, false);
            });
            assert!(
                facts.owned.is_empty() && facts.shared.is_empty(),
                "{facts:?}"
            );
        });
        let listed = |hook: &str, reason| {
            PathFact::UnsupportedHook(UnevaluatedHook {
                hook: hook.to_owned(),
                reason,
                observed_in: ObservedIn::Run,
            })
        };
        assert_eq!(
            run,
            [
                listed("BYTES.replaceAt", unspecified(None)),
                listed("INT.rand", UnsupportedHookReason::NotImplemented),
            ]
        );
    }

    /// A collection hands on what it noted, and one that noted nothing hands on nothing, owned or
    /// shared: the enclosing collection ends as if the empty one had never been opened.
    #[test]
    fn a_collection_hands_on_exactly_what_it_noted() {
        let fact = |hook: &str| {
            PathFact::ChosenValue(ChosenValue::new(Arc::from(hook), ChosenClass::Order))
        };
        let ((), facts) = collect(|| {
            let ((), empty) = collect(|| {});
            assert!(empty.shared.is_empty() && empty.owned.is_empty());
            let ((), owned_empty) = owned(|| {});
            assert!(owned_empty.is_empty());
            let ((), shared) = collect(|| note(fact("shared")));
            assert_eq!(shared.all(), FactSet::from([fact("shared")]));
            let ((), owned_facts) = owned(|| note(fact("owned")));
            assert_eq!(owned_facts, FactSet::from([fact("owned")]));
        });
        assert_eq!(facts.shared, FactSet::from([fact("shared")]));
        assert_eq!(facts.owned, FactSet::from([fact("owned")]));
        assert_eq!(facts.all(), FactSet::from([fact("owned"), fact("shared")]));
    }

    /// A rule scope is opened only while something is open, and closed on every exit.
    #[test]
    fn a_rule_scope_is_restored_on_every_exit() {
        let rule = || {
            Some(ObservingRule::with(
                Arc::new(RuleIdentity {
                    unique_id: "r".to_owned(),
                    label: None,
                    origin: None,
                    claims_defined_result: false,
                    binds_set_variable: false,
                }),
                Dependence::default(),
            ))
        };
        assert_eq!(observed_by(rule, || 1), 1);
        assert!(STATE.with_borrow(|state| state.rules.is_empty()));
        let ((), _) = run(|| {
            let ((), _) = collect(|| {
                let unwound = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    observed_by(rule, || {
                        assert_eq!(STATE.with_borrow(|state| state.rules.len()), 1);
                        panic!("unwinds");
                    })
                }));
                assert!(unwound.is_err());
                assert!(STATE.with_borrow(|state| state.rules.is_empty()));
            });
        });
    }

    /// A short-circuit reading names the innermost rule whose work noted it, and is one entry per
    /// operator, outcome, head and rule whatever its operand; replayed where a memo serves the
    /// evaluation that noted it, it names the rule whose work it is served to (none outside every
    /// rule's work), while a contradicted claim keeps the rule that observed it. Neither a
    /// reading nor its replay makes the work that noted it dependent on a model.
    #[test]
    fn a_replayed_reading_names_the_rule_it_is_served_to() {
        let rule = |id: &str| {
            Some(ObservingRule::with(
                Arc::new(RuleIdentity {
                    unique_id: id.to_owned(),
                    label: None,
                    origin: None,
                    claims_defined_result: false,
                    binds_set_variable: false,
                }),
                Dependence::default(),
            ))
        };
        let operand = |value: i64| Term::int(value);
        let ((), run) = run(|| {
            let marker = marker();
            observed_by(
                || rule("a"),
                || {
                    note_short_circuit_reading(
                        Some("KEQUAL.ite"),
                        ReadingOutcome::Undefined,
                        &operand(1),
                    );
                    // Another instance of the same reading is the same entry.
                    note_short_circuit_reading(
                        Some("KEQUAL.ite"),
                        ReadingOutcome::Undefined,
                        &operand(2),
                    );
                },
            );
            let memo = since(marker);
            assert_eq!(memo.len(), 1, "{memo:?}");
            STATE.with_borrow(|state| assert!(!state.depends_since(marker)));
            observed_by(|| rule("b"), || replay(&memo));
            replay(&memo);
        });
        let record = RunRecord::of(&run);
        let rules = record
            .short_circuit_readings
            .iter()
            .map(|reading| reading.rule.as_ref().map(|rule| rule.unique_id.clone()))
            .collect::<Vec<_>>();
        assert_eq!(
            rules,
            [Some("a".to_owned()), Some("b".to_owned()), None],
            "{record:?}"
        );
        assert!(
            record.contradicted_claims.is_empty()
                && record.allowance_refusals.is_empty()
                && record.unsupported_hooks.is_empty()
        );
        // A fact of the run only: no collection receives it.
        let ((), facts) = collect(|| {
            note_short_circuit_reading(None, ReadingOutcome::Undecided, &operand(3));
        });
        assert!(facts.is_empty(), "{facts:?}");
        // The load keeps it, as observed there.
        let at_load = run[0].clone().observed_at_load();
        assert!(
            matches!(&at_load, PathFact::ShortCircuitReading(reading) if reading.observed_in == ObservedIn::Load)
        );
    }

    /// A note of a run outside every phase of it fails the debug assertion as an ordinary
    /// panic, raised once the state is no longer borrowed, and the unwinding run record hands its
    /// facts on and is closed.
    #[cfg(debug_assertions)]
    #[test]
    fn a_stray_note_of_a_run_fails_cleanly_and_the_record_is_restored() {
        let ((), outer) = run(|| {
            let stray = std::panic::catch_unwind(|| run(|| note(fact("A"))));
            assert!(stray.is_err());
        });
        assert_eq!(outer, [fact("A")]);
        assert!(!OPEN.get());
    }

    #[test]
    fn capture_run_record_isolates_sinks_and_avoids_stray_panic() {
        // Outside any outer `run` or `collect`: `capture_run_record` installs its own sink so
        // `on_paths()` facts never panic in `report_stray`.
        let ((), standalone) = capture_run_record(|| {
            note(fact("STANDALONE"));
        });
        assert_eq!(standalone, [fact("STANDALONE")]);
        assert!(!OPEN.get());

        // Inside an outer `run` + `collect`: captured facts stay isolated from both outer `run`
        // and outer `collect` until explicitly merged via `merge_run_record`.
        let (((), outer_sink), outer_run) = run(|| {
            collect(|| {
                let ((), discarded) = capture_run_record(|| {
                    note(fact("DISCARDED"));
                });
                assert_eq!(discarded, [fact("DISCARDED")]);
                let ((), kept) = capture_run_record(|| {
                    note(fact("KEPT"));
                });
                merge_run_record(kept);
            })
        });
        assert_eq!(outer_run, [fact("KEPT")]);
        assert!(outer_sink.shared.contains(&fact("KEPT")));
        assert!(!outer_sink.shared.contains(&fact("DISCARDED")));
    }
}
